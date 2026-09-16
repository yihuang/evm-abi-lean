# Spike #59: the runtime encoder defined as the specification

Issue #59 asks the encoder for the treatment #57 gave the decoder: make the
runtime *definition* the specification composition, keep the hand-written
walk as an implementation, and measure both transport families so the choice
is recorded rather than asserted.  The decoder's ledger is §3.6/§6 of
`docs/design.md`; this is the encoder's.

## Before / after

### The definition

| | before (`Runtime.lean`) | after (`Runtime.lean`) |
|---|---|---|
| definition | `def encode t v := (putBA t v).run` | `def encode t v := (Spec.encode t (ValBA.toList t v)).toByteArray` |
| implementation | — (the definition *was* the walk) | `def encodeBuilder t v := (putBA t v).run` |
| bridge | `data_toList_encode`, `encode_eq`, `size_encode`, each a `grind` over `encode` | `encodeBuilder_eq t v : encodeBuilder t v = encode t v`, one term: `Builder.run_eq_toByteArray (putBA t v) |>.trans (congrArg List.toByteArray (toList_putBA t v))` |

`encodeBuilder_eq` is one line and contains no tactic block, so the
definition change itself costs **1 declaration, 0 proof-body lines**.  The
three agreement theorems that already existed keep their statements
byte-for-byte; `encode_eq` became `rfl` (both sides are the definition now)
and `size_encode`/`data_toList_encode` lost their `grind`s, which is where
the two saved lines in the table below come from.

### The walk's correctness family (`toList_putBA` and friends)

Unchanged in this PR — it is re-measured here because it is the family the
definition is now stated against, and because the same numbers are the
"before" column of the rejected variants below.  All figures from
`scripts/proof-body-lines.py` on the two revisions (`origin/main` =
`2a26e17`):

| family | proof-body lines | declarations | per-hop |
|---|---|---|---|
| `PartsEquivalent` | 0 | 1 | — |
| `headSizes_eq_of_equiv` | 3 | 1 | per `partOfBA` |
| `tailSizes_eq_of_equiv` | 3 | 1 | per `partOfBA` |
| `encodeHeads_eq_of_equiv` | 10 | 1 | per `encodeParts` |
| `encodeTails_eq_of_equiv` | 9 | 1 | per `encodeParts` |
| `encodeParts_eq_of_equiv` | 37 | 1 | per tuple / array |
| `partOfBA_toList` | 6 | 1 | per component |
| `toList_putBA` | 62 | 1 | per array element / tuple component |
| `partsOfTupleBA_equiv` | 4 | 1 | per tuple component |
| **total** | **134** | **9** | |

The same measurement on the changed revision is byte-identical (134 / 9):
the family is the walk's proof, and the walk did not change.

### The module totals

`scripts/proof-body-lines.py --base origin/main` (tactic-block lines /
term-mode declarations):

| module | base | head | delta | term-mode |
|---|---:|---:|---:|---:|
| `EvmAbi/Codec/Runtime.lean` | 181 | 179 | −2 | 0 → 2 |
| `EvmAbi/Codec/Stream.lean` | 353 | 350 | −3 | 2 → 3 |
| `EvmAbi/Compile.lean` | 90 | 91 | +1 | 5 → 5 |
| `Tests.lean` | 346 | 370 | +24 | 34 → 35 |
| library + tests | 3579 | 3599 | **+20** | — |
| library only (`EvmAbi/**`) | 3168 | 3164 | **−4** | — |

The +24 in `Tests.lean` is the new parity rows (no library proof); the −2/−3
come from `encode_eq`/`size_encode` becoming trivial and from the `encodeFast`
proof keeping the base's shape, against the +1 the `encodeBuilder_eq_fast`
rename costs in `Compile.lean`.  The library's proof-body total moves by
four lines: this refactor hangs the encoder's correctness on a family that
already existed rather than adding one.

## The compiled path

The swap moved, and it had to be re-pointed at the *definition*:

| | before | after |
|---|---|---|
| swap theorem | `@[csimp] encode_eq_fast : @encode = @encodeFast` (20 proof-body lines, one `funext`/`match` over the arms) | `@[csimp] encode_eq_fast : @encode = @encodeFast := funext fun t => funext fun v => (encodeBuilder_eq t v).symm.trans (congrFun (congrFun encodeBuilder_eq_fast t) v)` (0 proof-body lines) |
| arm routing | `encode_*` helpers stated over `encode` (32 proof-body lines) | `encodeBuilder_eq_fast : @encodeBuilder = @encodeFast` (17 proof-body lines, the renamed statement), with the helpers (`ebStatic`, `ebAny`, `ebPlain`, `ebDyn`, `ebStaticElems`, `ebFused`) stated over the walk |

The arm proof keeps the base's shape (the six helper lemmas are unchanged
apart from their names and the statement they are about): three lines of the
`fused` arms now wrap, and the theorem statement carries the walk's name.

The rename is what makes the composition legal: the arm lemmas are about the
*walk*, so the lemma that proves them is about the walk too, and the `@[csimp]`
target is reached by transitivity through `encodeBuilder_eq` — the same
two-hop shape as the decoder's `decodeBAVal_eq_fused :=
decodeBAValFast_eq.symm.trans decodeBAValFast_eq_fused`.

Evidence that the swap still fires: the generated C for the benchmark
(`.lake/build/ir/BenchRegress.c`) contains **0** calls to
`EvmAbi_Codec_encode` and **4** to `EvmAbi_Codec_encodeFast`, and the parity
rows in `Tests.lean` compare `encode t v` evaluated by the compiler against
`Spec.encode t (ValBA.toList t v)` evaluated by the kernel.  (Within
`Runtime.c` — the module that defines `encode`, and which is compiled before
the module that carries the swap — the definition body is still the
specification composition.  That is the same shape as `decodeBAVal`, whose
definition body is also the specification; every *caller* gets the swap.)

## Rejected variants

### Keep the walk as the definition, transport only (the 1-line variant)

`putBA` is unchanged and `toList_putBA` still proves it denotes `Spec.encode`
of the denotation, so one could leave
`encode t v := (putBA t v).run` and add only the bridge in the other
direction.  Proof-body cost: the same family (134 lines, unchanged) plus a
bridge lemma stated in the other direction (the same `encodeBuilder_eq`-shaped
term), and the existing `encode_eq_fast` would be untouched.  It is *correct* — this is what the base
commit does — and it is what the "definition" bullet of #59 exists to reject.
Why it loses:

* **Every downstream statement terminates at the walk.**  `data_toList_encode`
  and `size_encode` are proved about `(putBA t v).run`, so a reader cannot
  tell whether the runtime encoder *is* the specification composition or
  merely agrees with it, and a new byte-level encoder theorem has to be routed
  through the builder family rather than being a plain `Spec.encode`
  statement.  That is exactly the drift #57 removed on the decoder side.
* **The capstones lose their route.**  `decodeStrict_encode`,
  `encode_of_decodeStrict`, `decodeStrict_eq_some_iff` and `isCanonical_iff`
  currently reach the `Spec` theorems through
  `decodeStrictBA_encodeByteArray` / `encodeByteArray_of_decodeStrictBA`,
  which mention neither implementation.  With the walk as the definition,
  each of them needs the transport family re-applied; they do not currently
  (they were written when `encode` *was* the walk, which is why the base
  commit's capstones look the way they do), so the variant is a longer roof,
  not a shorter one, the moment anything else is stated about `encode`.
* **It is a proof-only layer.**  `encodeBuilder_eq` would exist to say
  "these two implementations are equal", which is the shape #57's spike
  already measured and rejected on the decoder side ("keeps a proof-only
  layer standing in for the specification — exactly what this work set out
  to delete", `docs/design.md` §6).  The encoder's version of the same
  argument is that `Spec.encode` would have two equal definitions and no
  canonical one.

### Keep a proof-only intermediate layer (`encodeBA`, then transport)

The decoder spike measured a two-hop variant (`walker → composition →
Spec.decode`); the encoder analogue is to define a private
`encodeBA := (Spec.encode …).toByteArray`, prove the walk equal to *it*, and
let `encode` keep denoting the walk.  Cost: the same 134-line family plus the
bridge in one direction (≈1 line), and every downstream transport becomes two
hops (`encode → encodeBA → Spec.encode`).  Rejected for the same reason: the
intermediate layer has no statement of its own, so its only content is the
equality that `encodeBuilder_eq` already gives, and the hop count doubles.

### A different definition spelling, or no `toByteArray`

Two spellings were checked rather than assumed:

* `(Spec.encode t (ValBA.toList t v)).toByteArray` — taken.
* `ValBA.toByteArray t (Spec.encode t (ValBA.toList t v))` (pack the list by
  a `ValBA` operation) — no such operation; the payloads in `Spec.encode`'s
  *result* are bytes, not a `ValBA` value, and the round-trip
  `ValBA.ofList`/`toList` in the middle would be pure proof overhead.
* Leaving `encode` as a `List UInt8` and moving `toByteArray` to each caller
  — changes the public return type, so it is out of scope (issue non-goal:
  theorem statements unchanged).

`toByteArray` itself costs the encoder side one thing the list composition did
not: `size_encode`'s statement is about `ByteArray.size` of the packed
buffer, so it needs `ByteArray.size_eq_toList_length` and
`List.toList_data_toByteArray` to get back to the specification's length (2
proof-body lines, already counted).  That is the whole bill for materialising
the composition at the runtime boundary.

## What the numbers say

* The encoder-side agreement is now one 1-line bridge (`encodeBuilder_eq`)
  against `Spec.encode`; the walk's family (134 proof-body lines, 9
  declarations) stays, because the walk stays — it is the compiled
  implementation and the source of the compiler's `headSize` facts
  (`EvmAbi.Compile.size_putBA_static`).
* The library's proof-body total moves by four lines (3168 → 3164); the
  refactor buys the architecture, not lines.
* The `@[csimp]` target is still `encodeFast`, and it is still reached from
  the definition of `encode` — through the walk, which is the one place the
  two implementations meet.
