# Performance

Every number here comes from `Bench`, on an Apple M-series machine:

```bash
lake build bench && ./.lake/build/bin/bench
```

Last checked against `d54c828` (Lean v4.37.0, M4 Max).  Re-run the whole
bench when you touch a codec path, not just the row you aimed at — the
`address` regression below went unrecorded for two releases.

**Compiled only.** The builder rests on the `@[extern]` `ByteArray.push` and
`ByteArray.emptyWithCapacity`, so an interpreted run (`lake env lean --run
Bench.lean`) inverts most of these rows.

Each codec exists twice: a `List UInt8` *specification* that the proofs are
stated over, and a `ByteArray` *runtime* form proved equal to it. Nothing
below is a second implementation to keep in step — `encode = (put t v).toList`
and `encodeByteArray = (put t v).run` are the same encoder materialised two
ways.

## The encoder: three tiers

`Spec.encode` concatenates with `++` at every level, so a `d`-deep value has
its bytes re-copied `d` times. `Builder` makes concatenation an `O(1)`
constructor and `run` fills a pre-sized `ByteArray` in one pass.

| shape | `Spec.encode` + `toByteArray` | `Spec.encodeByteArray` | speedup |
|---|---|---|---|
| `bytes[]`, 500 × 256 B | 1590 µs | 344 µs | 4.6× |
| `bytes[]`, 2000 × 256 B | 6630 µs | 1433 µs | 4.6× |
| `uint256[]`, 1000 full-width words | 772 µs | 414 µs | 1.9× |
| nested tuples, depth 50 | 1458 µs | 40 µs | 36× |
| nested tuples, depth 200 | 19834 µs | 150 µs | 132× |

The flat rows show the constant factor; the nested rows show the asymptotics —
quadratic against linear, so the gap widens with depth.

Both are *specifications* now. `encode` builds no tree: one pass sizes every
dynamic subvalue, a second writes the encoding forward into a buffer sized
exactly once, reading each offset off that size tree in `O(1)`. Against the
builder, on packed `ValBA` payloads:

| shape | `Spec.encodeByteArray` | `encode` | speedup |
|---|---|---|---|
| `bytes[]`, 500 × 256 B | 344 µs | 15 µs | 23× |
| `bytes[]`, 2000 × 256 B | 1358 µs | 63 µs | 22× |
| `bytes[]`, 2000 × 100 B (unaligned) | 724 µs | 70 µs | 10× |

Part of that gap is the payload type — the specification's payloads are
`List UInt8` — and the rest is the tree: `putBA` builds a `Part`, two
`Builder`s and an `append` node per component for `emit` to walk.

Both columns also depend on how fast one 32-byte word is produced, which is
`lean-binary`'s job: its `Binary.Fast` peels eight bytes at a time through a
`UInt64` instead of one at a time through bignum division, and registers the
result with `@[csimp]`, so this library needed no change to benefit. That is
worth 4.1× to the specification encoder and 5.0× to `Spec.encodeByteArray` on
the `uint256[]` row — and, because it sits below both, it is why the builder's
own advantage there is only 1.9×.

## The decoder: offset cursors against list cursors

`Spec.decode` walks two `List UInt8` cursors; `decodeStrict` walks the same
layout as two *offsets* into one shared `ByteArray`, reading words with an
indexed read and materialising only the payloads that a `bytes`/`string`/
`bytesN` value actually is. Decoding a `bytes[]`:

    500 elements  (160KB)   3050 ->  758 us    4.0x
    2000 elements (640KB)  12459 -> 3020 us    4.1x

## Compiled codecs against generic ones

`abi_codec` emits a codec specialised to one type. Compilation removes the
*layout* overhead and nothing else — the `Ty` match per value, the `isStatic`
test per component and per array element — so the win depends on how much
layout there was to remove.

Encoding has none left to remove: the `Builder` that `abi_codec` emits is up to
3.6× slower than the streaming `encode`, so a compiled encoder runs `encode`
([design](design.md), §3.8). Medians of ten runs, level up to noise:

| shape | `encode` | compiled |
|---|---|---|
| `(bool × 8)` | **126 ns** | 127 ns |
| `(address, uint256)` — one call's arguments | **67 ns** | 68 ns |
| `(address, uint256, bytes)` | 188 ns | 188 ns |
| `bool[]`, 100 elements | **556 ns** | 569 ns |
| `uint256[]`, 100 full-width words | **1.49 µs** | 1.53 µs |
| `(uint256, bool)[]`, 100 elements | **4.59 µs** | 4.51 µs |
| `bytes[]`, 100 × 256 B | **2.99 µs** | 3.12 µs |

### `address`: regressed at #45, fixed here

#45 made the payload raw bytes, but `encodeAddress` is stated through the
value (`encodeUint (decodeBEU a)`) — so both codecs moved bytes the buffer
already held by way of a bignum. Against a build of #45's parent:

| generic row | #44 | #45 | fixed |
|---|---|---|---|
| `(address, uint256)` encode | 56 ns | 254 ns | **74 ns** |
| `(address, uint256, bytes)` encode | 192 ns | 403 ns | **220 ns** |
| `(address, uint256)` decode | 171 ns | 383 ns | **171 ns** |

`encodeAddress_eq` and `decodeAddress_eq_window` put the word at twelve zero
bytes then the address, so encoding is a `pushZeros32` and an append, decoding
a zero check and one `extract`.

Decoding was untouched by the streaming-encoder work and still pays on tuples:

| shape | `decodeStrict` | compiled |
|---|---|---|
| `(bool × 8)` | 400 ns | **254 ns** |
| `(uint256, bool)[]`, 100 elements | 13.36 µs | **9.42 µs** |
| `(address, uint256)` | 128 ns | **94 ns** |
| `bool[]`, 100 elements | 2.74 µs | 2.75 µs |
| `uint256[]`, 100 full-width words | 2.62 µs | 2.59 µs |
| `bytes[]`, 100 × 256 B | **5.99 µs** | 7.02 µs |

The generic walker got faster on tuples (below), so compiling one gains less
than it did; the compiled column did not get slower. Arrays of words are
level: both sides run the same fused walk. The one loss is `bytes[]`: the
generic decoder streams it (`decodeDynElems`), the compiled one binds per
element.

## Where the time goes

Every table above compares two ways of assembling the same bytes, so they
measure *layout*. `Bench`'s word-codec section measures the bytes themselves,
which for ordinary calldata is the larger half: addresses, token amounts and
hashes are all full-width, and `uint256[]` costs 2.7× per element what
`bool[]` does to encode, through the very same layout.

An ABI word used to be a `Nat` — `UInt256` wrapped `BitVec 256` = `Fin (2 ^ 256)`,
a heap GMP bignum above `2 ^ 63`, so every `n >>> 64` on the way out and every
`acc <<< 64` on the way back in allocated. `UInt256` is four `UInt64` limbs now
(lean-binary#5), which settled the write side: writing goes straight from the
limbs and no longer touches a bignum at any width. Per word:

| | full width | value < 2^63 |
|---|---|---|
| write 32 big-endian bytes | 17 ns | 17 ns |
| read 32 big-endian bytes | 659 ns | 20 ns |
| read into limbs, `ba[i]!` | 16 ns | 16 ns |

The write columns have converged and dropped: lean-binary writes a word at a
known offset with its bounds proved rather than re-checked per byte, so the
32 `ByteArray.push`es that cost 75 ns are gone. Reading is the row still to
close — `Binary.decodeBEBytesFrom` accumulates into a `Nat`, so a full-width
read is 41× a limb read, and even a small one is 4 ns above it.

That 4 ns is collectable where the value is known small, which for the ABI is
every length and offset word: `natAtBAFast` reads the four limbs and returns
the low one when the top three are zero, falling back to the accumulation when
they are not, swapped in by `@[csimp]`.

The limb read is half of it. The other half is that `beWord8At` takes its
in-bounds proof as an argument, so the eight reads are `ba[i]` and compile to
unchecked loads; `ba[i]!` would re-test `i < ba.size` and carry a panic branch
for every byte. The decoder has already checked `off + 32 ≤ ba.size` to decide
whether the word exists at all, so the proof is free — the last table row is
*not* a floor, since it is written with `ba[i]!` and the real reader is below
it. Together, on `decode bytes[]` 2000: 292 → 260 → 229 µs/op, 1.28×. The gain
tracks words read per element — `bytes32[]`, which reads one length word for a
whole array, holds at 170 either way.

What was available here is the work that never needed a bignum. The ABI writes
a word for every array length, dynamic offset, `bytes` length and `bool`, all
far below `2 ^ 64`, so `word32Small` copies the 24 leading zeros rather than
computing them (2.0× on `bytes[]`), and dynamic padding is copied rather than
pushed (`Chunks.emitZeros`, 1.16× on the unaligned row) — and, where the
payload is already word aligned, not written at all (`Builder.appendZeros`,
45 ns → 28 ns a value, the floor of writing the payload alone; 1.2× on
`bytes32[]`). `bytes[]` now encodes at 0.1 ns/byte and decodes at 0.2 —
memcpy-bound, and what is left above that floor is the word codec.

Full-width words used to pay the scratch buffer anyway: `putWord` allocated
a 32-byte `ByteArray` per word, filled it, and `emit` copied it again. The
`Chunks.word` leaf removes both — the limbs ride in the tree and
`Chunks.emitWord` pushes them straight into the pre-sized output. `encode
uint256[]` 1000: 144 → 86 µs/op, parity with go-ethereum. One sharp edge:
`Binary.pushBEChunk` takes its accumulator *borrowed*, so every call copies
the output built so far — `emitWord` unrolls it into straight-line `push`es
instead. When a linear loop measures quadratic, read the generated C: a
`lean_dec_ref` *after* an argument is passed means the callee borrows it.

### Writing a word: advance the size once, then store

The output buffer is already destination-passing style: it is allocated once
at the exact size (`emptyLinear`), and every writer appends at `acc.size`.
What was *not* cheap was the append itself. `ByteArray` has one-byte writes
(`push`, `set`) and a bulk `copySlice`; there is no 8-byte store. A word was
therefore written by `pushBELimb` (eight `push`es) or `writeBEAt` (32 `uset`s)
on top of a `copySlice` of the zeros that advance the size — and each `push`
re-reads the size, re-checks the capacity and writes the size back. Measured:
`push` ≈ 1.2 ns a byte, `set` ≈ 0.3 ns (no size write, no capacity check).

So: `growWord` advances the size once (one `copySlice` of a zero word) and
`setBELimb` overwrites bytes with `set` — 24 zeros plus the low limb for a
small word (`emitSmallWord`), four limbs for a wide one (`UInt256.pushBE`,
lean-binary's writer of the same shape).
`bool` and the fused static-element arms no longer write a word where a
constant one exists: `true`/`false` are two 32-byte constants (`acc ++ buf`,
one `copySlice`), and `address[]` is fused like the other static-element arms
— its payload had shrunk to two `copySlice`s, so the per-element `Ty` match
was the larger half.

| row | before | after | |
|---|---|---|---|
| `encode bool[]` 2000 | 34.6 µs | **12.9 µs** | 2.7× |
| `encode address[]` 500 | 9.0 µs | **6.5 µs** | 1.38× |
| `encode bytes[]` 500 | 24.3 µs | **18.5 µs** | 1.31× |
| `encode bytes[]` 2000 | 94.3 µs | **74.4 µs** | 1.27× |
| `encode bytes-unaligned` 2000 | 101.2 µs | **81.0 µs** | 1.25× |
| `encode string[]` 500 | 29.8 µs | **24.7 µs** | 1.20× |
| `encode nest/50` | 9.4 µs | **8.6 µs** | 1.09× |

`dynTailSize` and `emitPayload` also computed `(32 - n % 32) % 32`, two `Nat`
modulos where one and a branch is the same number (a modulo is a runtime
call); that is part of the `bytes[]`/`string[]` rows.

`uint256[]` and `bytes32[]` are unchanged — the first already paid one
`copySlice` plus 32 stores, the second is a single `copySlice`.

One sharp edge, and the reason CI runs under `LEAN_ABORT_ON_NONLINEAR=1`: reading
`acc.size` *after* `growWord acc` has consumed `acc` keeps a second reference
to the buffer alive, so the `copySlice` copies the whole encoding so far. The
offset has to come off the grown buffer; with the accumulator marked linear a
shared read panics under `LEAN_ABORT_ON_NONLINEAR=1` instead of quietly
costing a copy.

### Fused element walks

A static element is one word, so the generic element loop pays for a `GetBA`
bind, a `Cursor.Result`, and two `Option`s per element to read 32 bytes.  One
fused walk serves every static element type (`decodeStaticElems`, the reader
as a `@[specialize]`d parameter) and one serves the dynamic ones
(`decodeDynElems`); each is worth about 2× over the generic loop:

| row | before | after | |
|---|---|---|---|
| `decode uint256[]` 2000 | 173 µs | **66 µs** | 2.6× |
| `decode bool[]` 2000 | 142.6 µs | **69.7 µs** | 2.05× |
| `decode bytes32[]` 2000 | 160.3 µs | **80.3 µs** | 2.00× |
| `decode address[]` 500 | 45.5 µs | **24.0 µs** | 1.90× |
| `decode bytes[]` 500 × 256 B | 62.1 µs | **39.8 µs** | 1.56× |
| `decode bytes[]` 2000 × 100 B (unaligned) | 300.9 µs | **196 µs** | 1.54× |

What is left on those rows is one `extract` per element — the payload *is*
the value, so the copy is the work.

The reader must not build an `Option` the walk then matches: a `uint` reader
that went through `wordAtBA` and `Option.map` cost 15% a word.

The walk is picked inside the walkers — `runElems` in the decoder's array
clauses, `emitVals` and `emitDynRun` in the encoder's — so it applies to an
array at any depth. It used to be picked from the *top-level* type, which
fused `uint256[]` and not `(uint256[])`, the shape of every call's arguments:

| | `T[]` | `(T[])` then | `(T[])` now |
|---|---|---|---|
| `decode uint256[]` 1000 | 24.9 µs | 68.6 µs | **25.1 µs** |
| `decode bytes[]` 500 | 32.3 µs | 47.4 µs | **31.8 µs** |
| `encode bytes32[]` 2000 | 11.2 µs | 20.4 µs | **10.8 µs** |
| `encode bytes[]` 500 | 15.4 µs | 26.7 µs | **15.0 µs** |

### A walker takes its cursors as arguments

Written as `GetBA` values (`decodeElemBAVal t`, loops in `do`-notation) the
generic walkers each compiled to a function *returning a closure*: an
allocation and an indirect call per component. With the cursors as arguments:

| row | before | after | |
|---|---|---|---|
| `decode (uint256, bool)[]` 1000 | 200.8 µs | **135.8 µs** | 1.48× |
| `decode` a static 4-tuple | 304 ns | **227 ns** | 1.34× |
| `decode nest/200` | 34.5 µs | **28.7 µs** | 1.20× |

A tuple component still costs ~60 ns against ~26 for a fused array element:
`isStatic` per component, and the `Option`, pair and `Result` each allocates.

### An `int` is a word

`decode int256[]` measured **857 ns a word** against `decode uint256[]`'s 32,
with the same reader behind them. The `int` clause range-checked each value
against `2 ^ (m.bits - 1)` — 255 bignum multiplies, on a bound identically
true at width 256 — and built an `Int`, a bignum, from every word; encoding
went back through `2 ^ 256 - m`.

`ValBA (.int m)` is now the two's-complement `UInt256` itself: the range check
is `signedFits`, a shift per limb, writing one is `emitWord` as for `uint`,
and the `Int` exists only in the denotation (`ValBA.toList`). Merge base
against this branch, same machine:

| row | before | after | |
|---|---|---|---|
| `encode int256[]` 1000 | 418 µs | **14.9 µs** | 28× |
| `encode int256[]` 1000, value `-1` | 573 µs | **14.9 µs** | 38× |
| `decode int256[]` 1000 | 906 µs | **38.0 µs** | 24× |
| `decode int256[]` 1000, value `-1` | 1212 µs | **38.8 µs** | 31× |

A `2 ^ k` with a **runtime** `k` is a loop, not a constant: check the limbs.
And at width 256 check nothing — the range is every word: `decode int256[]`
1000 went 36.2 → **25.6 µs**, level with `uint256[]`.

## Measured negatives

Recorded so they are not retried. Each was implemented and benchmarked, not
reasoned about.

* **A direct chain of `ByteArray` appends for all-static types**, skipping the
  builder: ~6% faster on `(address, uint256)`, **10× slower** on `(bool × 8)`
  (176 ns → 1717 ns). `Builder.run` appends into an accumulator it uniquely
  owns; a chain of `++` does not keep that ownership, so the accumulator is
  copied instead of extended.
* **Writing a small word's leading zeros as a `zeros` run**, rather than the
  single `chunk` leaf `word32Small` builds: 1.53× on `bytes[]`, but 1.37×
  *slower* on `bool[]`, where the extra `append` node and second `emit` step
  cost more than the pushes they save.
* **`Builder.zeros 0 = empty`**, so the empty run is a nullary constructor
  rather than a `zeros` node, in place of `appendZeros` skipping the append:
  45 ns → 36 ns a value, against 28 ns for the skip. It drops the `zeros`
  leaf and the zero-length `copySlice` `emit` makes of it, but the `append`
  node, its `Builder` and the extra `emit` step stay — an operand has to
  exist to be appended. Half the win, and `toList_zeros` stops being `rfl`.
* **Chunking `allZerosBA`'s padding check** through `beWord8`: 25 ns → 15 ns
  per 28-byte check, 6% of the `decodeStrict` row it sits in — not worth the
  correctness argument.
* **Reading a word's limbs as a `UInt256`** — `(UInt256.ofBEByteArrayAt ba
  off).l3` — in place of four bare `UInt64` locals: no change at all on any
  row, twice measured. Assembling the structure costs about what the bignum
  accumulation cost, so the limb read only pays when nothing is allocated to
  hold the limbs. `Bench`'s `limbs (checked reads)` row is the shape that works
  — bare locals, no structure.
* **A `UInt64` length in place of the `Nat` one** — sound, the `2 ^ 64` cap being
  exactly `UInt64.size`. The twelve `Nat` ops an element in
  `decodeBytesPrefixBAVal` go 4.3 → 1.27 ns, 0.95 of it `len < 2 ^ 64` comparing
  against a *bignum* literal. That is 2.6% of a 117 ns element, under its row's
  own spread, bought with a `toNat` on every take/drop proof — the specification
  is `List`-indexed. And the word read spends 32 `lean_nat_add`s an element
  against these twelve: the arithmetic is in the indices, not the lengths.
* **`USize` indices and `ByteArray.uget`** for those reads — 1.48× on a limb read,
  and not reachable without a run-time guard. Nothing takes a `Nat` offset to a
  `USize` one soundly: `USize.toNat_ofNat` gives `n % 2 ^ System.Platform.numBits`,
  `usize` truncates with no lemma back, and `a.size < USize.size` is unprovable.
  lean-binary's `pushBEFast` does take that route for *writes*, behind
  `acc.size + 32 < noWrapLimit` with the `Nat` path as the fallback; the same
  guard on the read side is untried.
* **An element count on the size-tree node** (a third field on `SizeT`): +4.6%
  instructions on `encode nest/200`. A two-field node is the size of a list
  cell and the writer reuses each one it consumes; with three the writers
  borrow the tree instead and allocate a cons per tuple. The count comes off
  the node's total; walking the list for it cost up to a fifth of `encode
  bool[]`.
* **`emitValsWith (emitPrim t)` as `emitVals`' per-type arms**: the compiler
  merges them into one loop that switches on the type per element — `encode
  bool[]` 2000, 10.6 → 12.3 µs. Each arm spells its step out.
* **A call in `emitUintWord`'s cold branch**: not a tail call, so the hot branch
  takes the stack frame too — +3.2% instructions on `encode bytes[]`. The
  branch is its own definition, `emitWordOfNat`.

* **`putUint` as a `word` leaf**, like `putWord`: `bytes[]` +5%, `bool[]`
  +37%. For a *small* word the chunk path was already cheap — one
  `copySlice` beats 32 per-byte pushes. The leaf only wins where it deletes
  the full-width word's alloc-and-fill; `putUint` keeps the chunk.
* **`UInt256.ofNat` anywhere near a hot path** — ~560 ns even for tiny `n`
  (the `BitVec.ofNat` route), against 4 ns for `⟨0, 0, 0, UInt64.ofNat n⟩`.
  The old warning here said "no `ofNat` round trip per word"; it still
  bites, now with a number.
* **`ByteArray.markLinear` on the accumulator** (Lean ≥ 4.35): no row moves
  outside its spread on its own — the accumulator was already uniquely
  referenced at every write, so `push`, `copySlice` and `append` were taking
  the in-place path anyway.  It is kept because it makes the invariant
  `Chunks.emit` relies on *checked*: every accumulator is born in
  `emptyLinear`, and CI runs the bench and `lake test` with
  `LEAN_ABORT_ON_NONLINEAR=1`, where a second reference panics instead of
  quietly turning into the 10× copy of the direct-append chain above.  It
  caught one while writing `emitSmallWord` (see above).

Generating EVM bytecode rather than Lean remains the interesting direction.

## Writing a benchmark row

Lean floats closed subterms to cached top-level constants, so a row written as
`fun _ => f topLevelData` is evaluated once and then times a field read — an
early draft of the word-codec section reported 32000 `ByteArray.push`es in
"3 ns". `timed` hands every action its iteration index, and the index has to
reach the *work*, not just the returned sum. A row that closes over a function
parameter is already safe; one written against top-level definitions is not.

A loop written inline is not safe even over a local: `for _ in [0:n] do
s := s + (encode t v).size` ran 222 instructions an iteration here. Route the
work through a function that takes the index.
