import EvmAbi
import EvmAbi.Compile.Meta

/-!
# Bench

The one benchmark.  It has two halves over one harness.

**Regression rows** — one keyed row per code path the encoder/decoder
dispatches to, printed as

```
BENCH <key> <ns/op> <bytes>
```

That is what CI compares: `scripts/cg_counts.py` counts instructions per rep
under callgrind (deterministic), `scripts/bench_ab.py` ranks wall-clock runs
against the merge base, and the `Linear writes` step runs `--once` under
`LEAN_ABORT_ON_NONLINEAR=1`.  The row set comes from what the codec
dispatches on and from where a value sits — a bare array, an array among a
call's arguments, an array of tuples, a nested array — not from what is
interesting to look at: a path with no row is a path whose regression is
invisible.  Nanoseconds, not microseconds — rounded to
microseconds a row at 11 µs/op moves in steps of 9%.  Reps come from a time
budget, so every row carries the same noise.

**Exploratory sections** — the cross-implementation comparisons (`Spec`'s
list codec against the builder and against packed `ValBA` payloads, the
compiled codecs against the generic ones) and the word-codec probes that say
where a word's time goes.  They print prose labelled per implementation, which
cannot be joined on, so they are not the CI instrument; `docs/performance.md`
quotes them.

```
bench                     # regression rows, then the exploratory sections
bench --once              # one rep per regression row, no probe
bench --reps=N <key>      # exactly N reps, no probe (callgrind: two runs that
                          # differ only in N differ by the reps and nothing else)
bench <key> [...]         # only those regression rows
bench --explore           # only the exploratory sections
```

One caveat that applies to every row here: Lean floats closed subterms to
cached top-level constants, so an `act` applied to top-level data is
evaluated once and the loop then times a field read.  `act` takes the
iteration index and must be *reachable from the work*; every row closes over
a function parameter (not closed) or threads the index.
-/

open EvmAbi
open EvmAbi.Ty
open EvmAbi.Codec
open EvmAbi.Codec.ByteArray

/-! ## harness -/

/-- Nanoseconds and bytes per operation over `n` reps.

`act` takes the iteration index and must be *reachable from the work*: Lean
floats closed subterms to cached top-level constants, so an `act` applied to
top-level data is evaluated once and the loop then times a field read.  Every
row below closes over a function parameter, which is not closed and so is
safe. -/
def timed (n : Nat) (act : Nat → Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let mut checksum := 0
  for i in [0:n] do
    checksum := checksum + act i
  let t1 ← IO.monoNanosNow
  return ((t1 - t0) / n, checksum / n)

/-- How long each row runs once it is past the probe. -/
def budgetNs : Nat := 50000000

/-- Ceiling on the rep count, so a row that probes at 0 ns does not spin. -/
def maxReps : Nat := 4000000

structure Opts where
  /-- A fixed rep count and no probe: the shape a deterministic profiler
  wants.  `--once` is `--reps=1`. -/
  reps : Option Nat := none
  /-- Run only the exploratory sections. -/
  explore : Bool := false
  /-- Run only these keys; empty runs all of them. -/
  keys : List String := []
  deriving Inhabited

def parseArgs (args : List String) : Opts :=
  args.foldl (init := {}) fun o a =>
    if a == "--once" then { o with reps := some 1 }
    else if a.startsWith "--reps=" then { o with reps := (a.drop 7).toNat? }
    else if a == "--explore" then { o with explore := true }
    else { o with keys := o.keys ++ [a] }

def Opts.wants (o : Opts) (key : String) : Bool :=
  o.keys.isEmpty || o.keys.contains key

/-- Time one row and print it.  The caller has already checked `wants`, so
that the values a skipped row would need are never built. -/
def Opts.emit (o : Opts) (key : String) (act : Nat → Nat) : IO Unit := do
  let n ← match o.reps with
    | some k => pure k
    | none => do
      -- one untimed rep pays the first-touch page faults, then a short probe
      -- sizes the real run
      let _ ← timed 1 act
      let (probe, _) ← timed 8 act
      pure (min maxReps (max 8 (budgetNs / max probe 1)))
  let (ns, sz) ← timed n act
  IO.println s!"BENCH {key} {ns} {sz}"

/-! ## values

Each builder is a function, never a top-level constant: Lean initialises
closed constants at module load, so a constant would be built even by a run
that asks for a different row. -/

/-- A `bytes` payload of `n` bytes. -/
def bytesBA (n : Nat) (h : n < 2 ^ 64) : ValBA .bytes :=
  ⟨(List.replicate n 7).toByteArray, by
    simp [Binary.ByteArray.size_eq_toList_length, List.length_replicate]
    exact h⟩

/-- The same payload as the specification's list family, for building decode
inputs.  Never timed. -/
def bytesVal (n : Nat) (h : n < 2 ^ 64) : Ty.Val .bytes :=
  ⟨List.replicate n 7, by simpa using h⟩

/-- A full-width word: token amounts, hashes and addresses all sit above
`2 ^ 63`, so this is the case the limb encoder exists for. -/
def wideWord : ValBA (.uint 32) :=
  ⟨0x123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0, by decide⟩

/-- A small `uint256`: the top three limbs are zero, which is what most
`uint` values in practice look like. -/
def smallWord : ValBA (.uint 32) := ⟨12345, by decide⟩

/-! The `int` values are built from `Int`s through `ValBA.ofList`, which every
`ValBA` representation has: the merge base must build this file too. -/

def wideInt : ValBA (.int 32) :=
  ValBA.ofList (.int 32)
    ⟨0x123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0, by decide⟩

/-- A small negative `int256`: `-1` and friends are common ABI arguments, and
the word is all ones. -/
def negSmallInt : ValBA (.int 32) := ValBA.ofList (.int 32) ⟨-1, by decide⟩

/-- A real 160-bit address.  `0xdead` would leave `Nat` unboxed and hide the
cost this row exists to watch. -/
def wideAddress : ValBA .address :=
  ⟨(List.replicate 20 0xab).toByteArray, by
    simp [Binary.ByteArray.size_eq_toList_length]⟩

/-- The payload bound is stated against `Width.bytes`, which `simp` does not
unfold on its own. -/
def word32 : ValBA (.bytesN 32) :=
  ⟨(List.replicate 32 7).toByteArray, by
    simp [Binary.ByteArray.size_eq_toList_length]; decide⟩

def text : ValBA .string := ⟨"".pushn 'a' 256, by native_decide⟩

/-- `n` copies of `v`, as the array value of `t[]`. -/
def arrayOf {t : Ty} (v : ValBA t) (n : Nat) (h : n < 2 ^ 64) : ValBA (.array t) :=
  ⟨List.replicate n v, by simpa using h⟩

/-- `n` copies of `v`, as the fixed-array value of `t[n]`. -/
def fixedOf {t : Ty} (v : ValBA t) (n : Nat) (hn : 0 < n) :
    ValBA (.fixedArray t n hn) :=
  ⟨List.replicate n v, by simp⟩

/-- A full-width `uint128`: above `2 ^ 64`, so `toNat` has to cross the bignum
boundary, while the top two limbs are zero. -/
def val128 : ValBA (.uint 16) :=
  ⟨⟨0, 0, 0x123456789abcdef0, 0x123456789abcdef0⟩, by decide⟩

/-- A positive `int128` above `2 ^ 64`. -/
def posInt128 : ValBA (.int 16) :=
  ValBA.ofList (.int 16) ⟨0x123456789abcdef0123456789abcdef0, by decide⟩

/-- A negative `int128` below `-2 ^ 64`. -/
def negInt128 : ValBA (.int 16) :=
  ValBA.ofList (.int 16) ⟨-0x123456789abcdef0123456789abcdef0, by decide⟩

/-- `nest k = (bytes, (bytes, …))`, `k` tuples deep — the dynamic general
path, where go-ethereum's re-append is `O(n · d)` and the size tree is not. -/
def nest : Nat → Ty
  | 0 => .tuple .bytes []
  | k + 1 => .tuple .bytes [nest k]

def nestVal : (k : Nat) → ValBA (nest k)
  | 0 => (bytesBA 256 (by decide), ())
  | k + 1 => (bytesBA 256 (by decide), nestVal k, ())

/-- A statically sized tuple: `encodeFast`'s static branch, which streams
through `emitVal` with no size pass. -/
def staticTy : Ty := .tuple (.uint 32) [.bool, .bytesN 32, .address]

def staticVal : ValBA staticTy := (wideWord, true, word32, wideAddress, ())

/-! Fixtures for the rows where the array is not the whole value. -/

/-- `(address, T[])`: a call that takes an array. -/
def argsTy (t : Ty) : Ty := .tuple .address [.array t]

def argsVal {t : Ty} (v : ValBA t) (n : Nat) (h : n < 2 ^ 64) : ValBA (argsTy t) :=
  (wideAddress, arrayOf v n h, ())

/-- A static struct: an array of these takes the generic element loop. -/
def structTy : Ty := .tuple (.uint 32) [.bool]

def structVal : ValBA structTy := (wideWord, true, ())

/-- A struct with a dynamic field: an array of these is the tree-driven run,
a size-tree node and an offset word per element. -/
def dynStructTy : Ty := .tuple (.uint 32) [.bytes]

def dynStructVal : ValBA dynStructTy := (wideWord, bytesBA 100 (by decide), ())

/-! ## rows

Values arrive as thunks: a row that is not selected never builds its own, so
a per-row instruction count is not diluted by the others' setup.  `mk ()` is
bound once, outside the timing loop, and the closure then captures a local —
never a closed term, which Lean would float to a cached constant and leave
the loop timing a field read. -/

def encodeRow (o : Opts) (key : String) (t : Ty) (mk : Unit → ValBA t) : IO Unit := do
  if o.wants key then
    let v := mk ()
    o.emit key (fun _ => (encode t v).size)

/-- A decode row for any decoder: `decodeStrict t`, or a compiled one. -/
def decodeRowWith {α : Type} (o : Opts) (key : String) (dec : ByteArray → Option α)
    (mk : Unit → ByteArray) : IO Unit := do
  if o.wants key then
    let ba := mk ()
    o.emit key (fun _ => if (dec ba).isSome then ba.size else 0)

def decodeRow (o : Opts) (key : String) (t : Ty) (mk : Unit → ByteArray) : IO Unit :=
  decodeRowWith o key (decodeStrict t) mk

/-- A `bytes[]` encode row.  256 pads by nothing, 100 by 28 per element. -/
def bytesArrayEncode (o : Opts) (key : String) (payload : Nat) (hp : payload < 2 ^ 64)
    (n : Nat) (h : n < 2 ^ 64) : IO Unit :=
  encodeRow o key (.array .bytes) fun _ => arrayOf (bytesBA payload hp) n h

/-- The matching decode row.  The buffer comes from the specification, not
from `encode`: sharing the subexpression would leave the encode row timing a
field read. -/
def bytesArrayDecode (o : Opts) (key : String) (payload : Nat) (hp : payload < 2 ^ 64)
    (n : Nat) (h : n < 2 ^ 64) : IO Unit :=
  decodeRow o key (.array .bytes) fun _ =>
    Spec.encodeByteArray (.array .bytes) ⟨List.replicate n (bytesVal payload hp), by simpa using h⟩

/-- An array's encode and decode rows.  `t` is explicit because `ValBA`
reduces at several of these (`ValBA .bool` *is* `Bool`), so an implicit would
have nothing to unify against. -/
def staticArrayRows (o : Opts) (encKey decKey : String) (t : Ty) (v : ValBA t)
    (n : Nat) (h : n < 2 ^ 64) : IO Unit := do
  encodeRow o encKey (.array t) fun _ => arrayOf v n h
  decodeRow o decKey (.array t) fun _ => encode (.array t) (arrayOf v n h)

/-- The rows for `(address, t[])`: the array as a call argument. -/
def argsRows (o : Opts) (encKey decKey : String) (t : Ty) (v : ValBA t)
    (n : Nat) (h : n < 2 ^ 64) : IO Unit := do
  encodeRow o encKey (argsTy t) fun _ => argsVal v n h
  decodeRow o decKey (argsTy t) fun _ => encode (argsTy t) (argsVal v n h)

/-- The `fixedArray` sibling of `staticArrayRows`: `t[n]`, no length word. -/
def fixedArrayRows (o : Opts) (encKey decKey : String) (t : Ty) (v : ValBA t)
    (n : Nat) (hn : 0 < n) : IO Unit := do
  encodeRow o encKey (.fixedArray t n hn) fun _ => fixedOf v n hn
  decodeRow o decKey (.fixedArray t n hn) fun _ =>
    encode (.fixedArray t n hn) (fixedOf v n hn)


/-! ## exploratory values and sections -/

def flatTy : Ty := .array .bytes

/-- A flat `bytes[]` of `payload`-byte packed payloads. -/
def flatValBAOf (payload : Nat) (p : payload < 2 ^ 64)
    (n : Nat) (h : n < 2 ^ 64) : {vs : List (ValBA .bytes) // vs.length < 2 ^ 64} :=
  ⟨List.replicate n (bytesBA payload p), by simpa using h⟩

/-- A `bytes` value of `payload` bytes. -/
def mkBytesOf (payload : Nat) (p : payload < 2 ^ 64) : Ty.Val .bytes :=
  ⟨List.replicate payload 7, by simpa using p⟩

/-- A flat `bytes[]` of `payload`-byte elements. -/
def flatValOf (payload : Nat) (p : payload < 2 ^ 64)
    (n : Nat) (h : n < 2 ^ 64) : flatTy.Val :=
  ⟨List.replicate n (mkBytesOf payload p), by simpa using h⟩

/-- A 16-byte `bytesN` payload: the sub-word padding check is non-trivial. -/
def word16 : ValBA (.bytesN 16) :=
  ⟨(List.replicate 16 7).toByteArray, by
    simp [Binary.ByteArray.size_eq_toList_length]; decide⟩

/-- A `bytes` value of `n` bytes. -/
def mkBytes (n : Nat) (h : n < 2 ^ 64) : Ty.Val .bytes :=
  ⟨List.replicate n 7, by simpa using h⟩

/-- A `uint256[]` of full-width values — token amounts, hashes and addresses
are all above `2 ^ 63`, so every word goes through `Nat`'s bignum path.  This
is the case `Binary.Fast`'s chunked encoder exists for. -/
def wideTy : Ty := .array (.uint 32)

def wideVal (n : Nat) (h : n < 2 ^ 64) : wideTy.Val :=
  ⟨List.replicate n ⟨0x123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0,
    by decide⟩, by simpa using h⟩

/-- `nest k = (bytes, (bytes, … ))`, `k` tuples deep. -/
def nestValList : (k : Nat) → (nest k).Val
  | 0 => (mkBytes 256 (by decide), ())
  | k + 1 => (mkBytes 256 (by decide), nestValList k, ())

/-- Reps for the exploratory sections (`--explore`); the regression rows size
their reps from a time budget instead. -/
def reps : Nat := 20

def timeIt (label : String) (act : Nat → Nat) : IO Unit := do
  let (ns, sz) ← timed reps act
  IO.println s!"  {label}: {ns / 1000} us/op  ({sz} bytes)"

def benchTy (label : String) (t : Ty) (v : t.Val) : IO Unit := do
  IO.println label
  timeIt "spec  Spec.encode ++ toByteArray" (fun _ => (Spec.encode t v).toByteArray.size)
  timeIt "fast  Spec.encodeByteArray      " (fun _ => (Spec.encodeByteArray t v).size)

/-- Decode the same buffer both ways; the `bytes` count is the buffer size. -/
def benchDecode (label : String) (ba : ByteArray) : IO Unit := do
  IO.println s!"{label} ({ba.size} bytes)"
  timeIt "spec  Spec.decodeStrict   (list)" (fun _ =>
    if (Spec.decodeStrict flatTy ba.data.toList).isSome then ba.size else 0)
  timeIt "fast  decodeStrictBA       " (fun _ =>
    if (decodeStrictBA flatTy ba).isSome then ba.size else 0)

def benchValBA (payload : Nat) (p : payload < 2 ^ 64) (n : Nat) (h : n < 2 ^ 64) : IO Unit := do
  let v := flatValOf payload p n h
  let vba := flatValBAOf payload p n h
  -- Not `Spec.encodeByteArray flatTy v`: that shares the subexpression with the
  -- encode row below, which then times a field read and prints 0 us/op.  Same
  -- bytes by `Spec.encodeByteArray_eq`.
  let ba := (Spec.encode flatTy v).toByteArray
  IO.println s!"-- {n} elements ({ba.size} bytes)"
  timeIt "decodeStrictBA (List)  " (fun _ =>
    if (decodeStrictBA flatTy ba).isSome then ba.size else 0)
  timeIt "decodeStrict (BA)    " (fun _ =>
    if (decodeStrict flatTy ba).isSome then ba.size else 0)
  timeIt "Spec.encodeByteArray (List) " (fun _ => (Spec.encodeByteArray flatTy v).size)
  timeIt "encode (BA)          " (fun _ => (encode flatTy vba).size)
  IO.println s!"  agree: {(encode flatTy vba) == (Spec.encodeByteArray flatTy v)} ∧ {(decodeStrict flatTy ba).isSome == (decodeStrictBA flatTy ba).isSome}"

/-- `bytesN` payloads — the fixed-word decode.  `decodeStrictBA` is the
`t.Val`-level decoder: the same packed walk, with every payload then denoted
back to a cons list (`ValBA.toList`).  `decodeStrict` keeps the packed
`extract`, so this row isolates the list round-trip. -/
def benchBytesN (n : Nat) (h : n < 2 ^ 64) : IO Unit := do
  let t : Ty := .array (.bytesN 32)
  let el : Ty.Val (.bytesN 32) := ⟨List.replicate 32 7, by decide⟩
  let v : t.Val := ⟨List.replicate n el, by simpa using h⟩
  let ba := Spec.encodeByteArray t v
  let elba : ValBA (.bytesN 32) := ⟨(List.replicate 32 7).toByteArray, by decide⟩
  let vba : ValBA t := ⟨List.replicate n elba, by simpa using h⟩
  IO.println s!"-- bytes32[] × {n} ({ba.size} bytes)"
  timeIt "decodeStrictBA (List)  " (fun _ =>
    if (decodeStrictBA t ba).isSome then ba.size else 0)
  timeIt "decodeStrict (BA)    " (fun _ =>
    if (decodeStrict t ba).isSome then ba.size else 0)
  timeIt "encode (BA)          " (fun _ => (encode t vba).size)
  IO.println s!"  agree: {(decodeStrict t ba).isSome == (decodeStrictBA t ba).isSome}"

/-! ## the compiled encoder (`EvmAbi.Compile.Meta`)

A compiled encoder is `encode` at its type (`foo.encode_eq`), and compiled
code runs it as exactly that (`foo.encode_stream`).  So each pair of encoder
rows below should agree: a gap means the swap stopped reaching the call.  The
decoder rows are the ones that still measure what compilation removes: the
`Ty` match per value and the `isStatic` test per component and per array
element. -/

open EvmAbi.Compile.Meta

abi_codec callArgs "transfer(address to, uint256 amount)"
abi_codec callArgsDyn "submit(address to, uint256 amount, bytes data)"
abi_codec wordArray "uint256[]"
abi_codec bytesArray "bytes[]"
abi_codec pairArray "(uint256,bool)[]"
abi_codec flags "(bool,bool,bool,bool,bool,bool,bool,bool)"
abi_codec flagArray "bool[]"

def callVal : ValBA callArgs.ty :=
  (⟨((List.replicate 18 (0 : UInt8) ++ [0xde, 0xad] : List UInt8)).toByteArray, by decide⟩, wideWord, ())

def callDynVal : ValBA callArgsDyn.ty :=
  (⟨((List.replicate 18 (0 : UInt8) ++ [0xde, 0xad] : List UInt8)).toByteArray, by decide⟩, wideWord, bytesBA 100 (by decide), ())

def flagsVal : ValBA flags.ty := (true, false, true, false, true, false, true, false, ())

def flagArrayVal (n : Nat) (h : n < 2 ^ 64) : ValBA flagArray.ty :=
  ⟨List.replicate n true, by simpa using h⟩

def wordArrayVal (n : Nat) (h : n < 2 ^ 64) : ValBA wordArray.ty :=
  ⟨List.replicate n wideWord, by simpa using h⟩

def bytesArrayVal (n : Nat) (h : n < 2 ^ 64) : ValBA bytesArray.ty :=
  ⟨List.replicate n (bytesBA 256 (by decide)), by simpa using h⟩

def pairArrayVal (n : Nat) (h : n < 2 ^ 64) : ValBA pairArray.ty :=
  ⟨List.replicate n (wideWord, true, ()), by simpa using h⟩

/-- Time `n` repetitions (the compiled rows are nanoseconds apart, so the
small shapes need many more than `reps`). -/
def timeItN (n : Nat) (label : String) (act : Nat → Nat) : IO Unit := do
  let (ns, sz) ← timed n act
  IO.println s!"  {label}: {ns} ns/op  ({sz} bytes)"

def benchCompiled (label : String) (n : Nat) (t : Ty) (v : ValBA t)
    (compiled : ValBA t → ByteArray) : IO Unit := do
  IO.println label
  timeItN n "generic  encode " (fun _ => (encode t v).size)
  timeItN n "compiled        " (fun _ => (compiled v).size)
  IO.println s!"  agree: {compiled v == encode t v}"

/-- The same for the decoder: both walk the buffer the compiled encoder
wrote, and must accept or reject it identically. -/
def benchCompiledDecode (label : String) (n : Nat) (t : Ty) (ba : ByteArray)
    (compiled : ByteArray → Option (ValBA t)) : IO Unit := do
  IO.println label
  timeItN n "generic  decodeStrict " (fun _ => if (decodeStrict t ba).isSome then ba.size else 0)
  timeItN n "compiled              " (fun _ => if (compiled ba).isSome then ba.size else 0)
  IO.println s!"  agree: {(compiled ba).isSome == (decodeStrict t ba).isSome}"

/-! ## the word codec: where a full-width word's time goes

Every row above compares two ways of assembling the same bytes — they measure
*layout*.  These rows ask what the bytes themselves cost, which is the other
half of the encoder and, for ordinary calldata, much the larger half:
addresses, token amounts and hashes are all full-width, and `uint256[]` runs
~20× the per-element cost of `bool[]` through the very same layout.

An ABI word *was* a `Nat` — `UInt256` wrapped `BitVec 256` = `Fin (2 ^ 256)`,
a heap GMP bignum above `2 ^ 63`, so every step of the codec allocated at both
ends.  `UInt256` is four `UInt64` limbs since lean-binary#5, which settled the
write side: it goes straight from the limbs and no longer touches a bignum at
any width, and the two write rows below have converged accordingly.

Reading is the half still to close.  `Binary.decodeBEBytesFrom` accumulates
into a `Nat`, so each `acc <<< 64` on the way back in allocates for a
full-width word — which is what separates the **wide** and **small** read rows.

The rows isolate that:

* **wide** — full-width words, the case the rest of the benchmark uses.
* **small** — the same codec on words below `2 ^ 63`, where `Nat` is
  unboxed.  Wide minus small is the bignum cost and nothing else, so on the
  *read* rows it is most of the time and on the *write* rows it is now
  nothing: writing goes straight from the limbs.
* **limbs** (read only) — the same 32 bytes read straight into four
  `UInt64`s.  Not a ceiling: it is written with `ba[i]!`, and
  `EvmAbi.beWord8At` takes its in-bounds proof as an argument and reads
  below this row.  There is no matching *write* row because it would not say
  anything — with the bignum gone, writing is 32 `ByteArray.push`es either
  way, which is what the floors below measure.

Then three local groups: what `Chunks.emitZeros` pays to write a dynamic
payload's padding against one `copySlice` out of a zero buffer, what an
*empty* padding run costs, and the two ways of moving 32 bytes.

Two of them are regression guards.  `emitZeros_eq_fast` makes the padding
pair the same code, so the two rows should agree, and a gap means the
`@[csimp]` swap stopped reaching `emit`.  `Builder.appendZeros` should put
the empty run on the floor row, and drifting up towards the `zeros 0` row
means the skip stopped happening. -/

open Binary

def wordCount : Nat := 1000

/-- Full-width words — every one a bignum. -/
def wideWords : Array UInt256 :=
  (Array.range wordCount).map fun i =>
    UInt256.ofNat (0x123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0 + i)

/-- The same count of words below `2 ^ 63` — every one an unboxed `Nat`. -/
def smallWords : Array UInt256 :=
  (Array.range wordCount).map fun i => UInt256.ofNat (0x1234567 + i)

def wordBuf (ws : Array UInt256) : ByteArray :=
  ws.foldl (init := ByteArray.emptyWithCapacity (32 * wordCount)) fun acc w =>
    acc ++ UInt256.toBEByteArray w

def wideBuf : ByteArray := wordBuf wideWords
def smallBuf : ByteArray := wordBuf smallWords

/-- `wordCount` words encoded the way `putUint` does, one fresh 32-byte
`ByteArray` each.  The fold starts at `seed`, so it cannot be hoisted. -/
def encodeWords (ws : Array UInt256) (seed : Nat) : Nat :=
  ws.foldl (init := seed) fun s w => s + (UInt256.toBEByteArray w)[31]!.toNat

/-- `wordCount` words read the way `natAtBA` reads them.  The result is
consumed by a comparison rather than arithmetic: `% 251` on a 256-bit result
is itself a bignum operation, and would be timed as part of the read. -/
def decodeWords (ba : ByteArray) (seed : Nat) : Nat := Id.run do
  let mut s := seed
  for i in [0:wordCount] do
    if decodeBEBytesFrom ba (32 * i) 32 == 0 then s := s + 1
  return s

/-- The same 32 bytes read into four `UInt64` limbs, with no 256-bit `Nat` ever
built.  Still `ba[i]!`, so it pays a bounds test and a panic branch per byte —
`EvmAbi.beWord8At` takes the in-bounds proof as an argument and reads below
this row. -/
def decodeWordLimbs (ba : ByteArray) (seed : Nat) : Nat := Id.run do
  let mut s := seed
  for i in [0:wordCount] do
    let o := 32 * i
    let a := beWord8 ba[o]!    ba[o+1]!  ba[o+2]!  ba[o+3]!  ba[o+4]!  ba[o+5]!  ba[o+6]!  ba[o+7]!
    let b := beWord8 ba[o+8]!  ba[o+9]!  ba[o+10]! ba[o+11]! ba[o+12]! ba[o+13]! ba[o+14]! ba[o+15]!
    let c := beWord8 ba[o+16]! ba[o+17]! ba[o+18]! ba[o+19]! ba[o+20]! ba[o+21]! ba[o+22]! ba[o+23]!
    let d := beWord8 ba[o+24]! ba[o+25]! ba[o+26]! ba[o+27]! ba[o+28]! ba[o+29]! ba[o+30]! ba[o+31]!
    if (a ||| b ||| c ||| d) == 0 then s := s + 1
  return s

/-- Padding as the encoder writes it, through `Chunks.emitZeros`.  The seeded
first push makes the accumulator — and so the whole loop — depend on the
iteration. -/
def padByEmitZeros (n seed : Nat) : Nat := Id.run do
  let mut acc := (ByteArray.emptyWithCapacity (n * wordCount + 1)).push (UInt8.ofNat seed)
  for _ in [0:wordCount] do
    acc := Chunks.emitZeros acc n
  return acc.size % 7

/-- The same padding as one `copySlice` out of `Chunks.zeroBuf` — which is
what `emitZeros` now compiles to, and at `n = 32` is also the floor for
moving a word's worth of bytes at all. -/
def padByCopy (n seed : Nat) : Nat := Id.run do
  let mut acc := (ByteArray.emptyWithCapacity (n * wordCount + 1)).push (UInt8.ofNat seed)
  for _ in [0:wordCount] do
    acc := Chunks.zeroBuf.copySlice 0 acc acc.size n false
  return acc.size % 7

/-! ### the empty padding run

A `bytesN 32`, and any `bytes` or `string` already a multiple of 32 long,
pads by nothing — which is most values, since payloads are usually word
aligned.  `Builder.appendZeros` skips the run there; these rows are what it
skips. -/

/-- 1000 distinct 32-byte payloads, so `32 - bs.size` is zero only at *run*
time: as a literal the padding — and then the whole builder — would fold
away. -/
def padPayloads : Array ByteArray :=
  (Array.range wordCount).map fun i => (List.replicate 32 (UInt8.ofNat i)).toByteArray

/-- Write each payload with `mk` and run the builder.  The rows below vary
only `mk`: the same bytes reached with the padding run built, skipped, or
never asked for.

`@[specialize]` is load-bearing.  Without it `mk` stays a closure called once
per payload, which costs ~3 ns/word on rows that are 27 to 45 — enough to
lift the floor and blur the guard. -/
@[specialize] def padEmpty (mk : ByteArray → Builder) (seed : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:wordCount] do
    s := s + (mk padPayloads[(seed + i) % wordCount]!).run.size
  return s

/-- The other way to move 32 bytes: one `push` each.  The byte is hoisted out
of the inner loop so the row times the pushes, not the arithmetic. -/
def pushFloor (seed : Nat) : Nat := Id.run do
  let mut s := 0
  for _ in [0:wordCount] do
    let byte := UInt8.ofNat seed
    let mut b := ByteArray.emptyWithCapacity 32
    for _ in [0:32] do
      b := b.push byte
    s := s + b[31]!.toNat
  return s

/-- Report nanoseconds per word rather than per operation. -/
def timeWord (label : String) (n : Nat) (act : Nat → Nat) : IO Unit := do
  let (ns, _) ← timed n act
  IO.println s!"  {label}: {ns / wordCount} ns/word"

def benchWordCodec : IO Unit := do
  IO.println s!"== the word codec ({wordCount} words per op) =="
  IO.println "-- write one uint256 as 32 big-endian bytes"
  timeWord "wide                    " 200 (encodeWords wideWords)
  timeWord "small (< 2^63)          " 200 (encodeWords smallWords)
  IO.println "-- read one uint256 from 32 big-endian bytes"
  timeWord "wide  (bignum)          " 200 (decodeWords wideBuf)
  timeWord "small (< 2^63)          " 200 (decodeWords smallBuf)
  timeWord "limbs (checked reads)   " 200 (decodeWordLimbs wideBuf)
  IO.println "-- 28 bytes of zero padding (the unaligned `bytes` tail)"
  timeWord "Chunks.emitZeros        " 200 (padByEmitZeros 28)
  timeWord "copySlice from zero buf " 200 (padByCopy 28)
  IO.println "-- an empty padding run (the word-aligned payload)"
  timeWord "b ++ zeros 0            " 200
    (padEmpty fun bs => Builder.chunk bs ++ Builder.zeros (32 - bs.size))
  timeWord "appendZeros b 0         " 200
    (padEmpty fun bs => Builder.appendZeros (Builder.chunk bs) (32 - bs.size))
  timeWord "payload alone (floor)   " 200 (padEmpty Builder.chunk)
  IO.println "-- the two ways of moving 32 bytes"
  timeWord "32x ByteArray.push      " 200 pushFloor
  timeWord "1x 32-byte copySlice    " 200 (padByCopy 32)


/-! ## running -/

/-- The regression rows: one keyed `BENCH` line each. -/
def regressionRows (o : Opts) : IO Unit := do
  -- `bytes[]` — the streamed payload run, with and without padding
  bytesArrayEncode o "encode/bytes-array/500"       256 (by decide) 500  (by decide)
  bytesArrayEncode o "encode/bytes-array/2000"      256 (by decide) 2000 (by decide)
  bytesArrayEncode o "encode/bytes-unaligned/2000"  100 (by decide) 2000 (by decide)
  bytesArrayDecode o "decode/bytes-array/500"       256 (by decide) 500  (by decide)
  bytesArrayDecode o "decode/bytes-unaligned/2000"  100 (by decide) 2000 (by decide)

  -- `string[]` — the same run, through `toUTF8` / `fromUTF8?`
  encodeRow o "encode/string-array/500" (.array .string) fun _ =>
    arrayOf text 500 (by decide)
  decodeRow o "decode/string-array/500" (.array .string) fun _ =>
    encode (.array .string) (arrayOf text 500 (by decide))

  -- the fused static-element loops, and the two signed-value paths
  staticArrayRows o "encode/uint256-array/1000" "decode/uint256-array/1000"
    (.uint 32) wideWord 1000 (by decide)
  staticArrayRows o "encode/uint256-small-array/1000" "decode/uint256-small-array/1000"
    (.uint 32) smallWord 1000 (by decide)
  staticArrayRows o "encode/int256-array/1000" "decode/int256-array/1000"
    (.int 32) wideInt 1000 (by decide)
  staticArrayRows o "encode/int256-neg-array/1000" "decode/int256-neg-array/1000"
    (.int 32) negSmallInt 1000 (by decide)
  staticArrayRows o "encode/bool-array/2000" "decode/bool-array/2000"
    .bool true 2000 (by decide)
  staticArrayRows o "encode/bytes32-array/2000" "decode/bytes32-array/2000"
    (.bytesN 32) word32 2000 (by decide)
  staticArrayRows o "encode/bytes16-array/2000" "decode/bytes16-array/2000"
    (.bytesN 16) word16 2000 (by decide)

  -- narrow integer widths: the fit check and sign range are width-dependent
  staticArrayRows o "encode/uint128-array/1000" "decode/uint128-array/1000"
    (.uint 16) val128 1000 (by decide)
  staticArrayRows o "encode/int128-array/1000" "decode/int128-array/1000"
    (.int 16) posInt128 1000 (by decide)
  staticArrayRows o "encode/int128-neg-array/1000" "decode/int128-neg-array/1000"
    (.int 16) negInt128 1000 (by decide)

  -- fixed-size arrays: no length word, and static ones skip the size pass
  fixedArrayRows o "encode/fixed-uint256/1000" "decode/fixed-uint256/1000"
    (.uint 32) wideWord 1000 (by decide)
  fixedArrayRows o "encode/fixed-int256/1000" "decode/fixed-int256/1000"
    (.int 32) wideInt 1000 (by decide)
  fixedArrayRows o "encode/fixed-bool/2000" "decode/fixed-bool/2000"
    .bool true 2000 (by decide)
  fixedArrayRows o "encode/fixed-bytes32/2000" "decode/fixed-bytes32/2000"
    (.bytesN 32) word32 2000 (by decide)
  fixedArrayRows o "encode/fixed-address/500" "decode/fixed-address/500"
    .address wideAddress 500 (by decide)
  fixedArrayRows o "encode/fixed-bytes/500" "decode/fixed-bytes/500"
    .bytes (bytesBA 256 (by decide)) 500 (by decide)
  fixedArrayRows o "encode/fixed-string/500" "decode/fixed-string/500"
    .string text 500 (by decide)

  -- `address[]` was unfused while its payload cost two orders of magnitude
  -- more than the match one would remove; the payload is two `copySlice`s
  -- now, and this row says the match was the larger half (17.4 -> 12.8 ns an
  -- element).
  staticArrayRows o "encode/address-array/500" "decode/address-array/500"
    .address wideAddress 500 (by decide)

  -- an array among a call's arguments
  argsRows o "encode/args-uint256-array/1000" "decode/args-uint256-array/1000"
    (.uint 32) wideWord 1000 (by decide)
  argsRows o "encode/args-bytes-array/500" "decode/args-bytes-array/500"
    .bytes (bytesBA 256 (by decide)) 500 (by decide)

  -- arrays of structs
  staticArrayRows o "encode/struct-array/1000" "decode/struct-array/1000"
    structTy structVal 1000 (by decide)
  staticArrayRows o "encode/dyn-struct-array/500" "decode/dyn-struct-array/500"
    dynStructTy dynStructVal 500 (by decide)

  -- a nested array
  staticArrayRows o "encode/nested-uint256-array/100" "decode/nested-uint256-array/100"
    (.array (.uint 32)) (arrayOf wideWord 10 (by decide)) 100 (by decide)

  -- compiled decoders: their element loop is specialised at the `abi_codec` site
  decodeRowWith o "decode/compiled-uint256-array/2000" wordArray.decodeStrict
    fun _ => wordArray.encode (wordArrayVal 2000 (by decide))
  decodeRowWith o "decode/compiled-bool-array/2000" flagArray.decodeStrict
    fun _ => flagArray.encode (flagArrayVal 2000 (by decide))

  -- the general paths: static through `emitVal`, dynamic through `emitAnyRun`
  encodeRow o "encode/static-tuple" staticTy fun _ => staticVal
  decodeRow o "decode/static-tuple" staticTy fun _ => encode staticTy staticVal
  encodeRow o "encode/nest/50"  (nest 50)  fun _ => nestVal 50
  encodeRow o "encode/nest/200" (nest 200) fun _ => nestVal 200
  decodeRow o "decode/nest/50"  (nest 50)  fun _ => encode (nest 50) (nestVal 50)
  decodeRow o "decode/nest/200" (nest 200) fun _ => encode (nest 200) (nestVal 200)


/-- The exploratory sections, as prose. -/
def explore : IO Unit := do
  IO.println "== flat bytes[], 256-byte elements (constant factor) =="
  benchTy "-- 500 elements"  flatTy (flatValOf 256 (by decide) 500 (by decide))
  benchTy "-- 2000 elements" flatTy (flatValOf 256 (by decide) 2000 (by decide))
  IO.println "== uint256[], full-width values (bignum word encoding) =="
  benchTy "-- 1000 words" wideTy (wideVal 1000 (by decide))
  IO.println "== nested tuples (bytes, (bytes, ...)) (asymptotics) =="
  benchTy "-- depth 50"  (nest 50)  (nestValList 50)
  benchTy "-- depth 200" (nest 200) (nestValList 200)
  -- the two encoders must agree byte for byte — this is `encodeByteArray_eq`
  let v := flatValOf 256 (by decide) 50 (by decide)
  let w := nestValList 20
  IO.println "== decode: list cursors vs offset cursors =="
  -- `Spec.decodeStrict` converts the buffer to a list and slices it; `decodeStrictBA`
  -- walks the same buffer by offset.  Same theorem, same answer.
  benchDecode "-- 500 elements"  (Spec.encodeByteArray flatTy (flatValOf 256 (by decide) 500 (by decide)))
  benchDecode "-- 2000 elements" (Spec.encodeByteArray flatTy (flatValOf 256 (by decide) 2000 (by decide)))
  IO.println s!"agree(flat)   = {(Spec.encode flatTy v).toByteArray == Spec.encodeByteArray flatTy v}"
  IO.println s!"agree(nested) = {(Spec.encode (nest 20) w).toByteArray == Spec.encodeByteArray (nest 20) w}"
  IO.println "== ValBA vs Val: aligned 256-byte payloads (pad 0) =="
  benchValBA 256 (by decide) 500 (by decide)
  benchValBA 256 (by decide) 2000 (by decide)
  IO.println "== ValBA vs Val: unaligned 100-byte payloads (pad 28 — the list-free pad check) =="
  benchValBA 100 (by decide) 2000 (by decide)
  IO.println "== compiled encoder vs generic encoder =="
  benchCompiled "-- (address, uint256): one call's arguments" 200000
    callArgs.ty callVal callArgs.encode
  benchCompiled "-- (address, uint256, bytes): one call's arguments, dynamic" 100000
    callArgsDyn.ty callDynVal callArgsDyn.encode
  benchCompiled "-- uint256[], 100 elements" 20000
    wordArray.ty (wordArrayVal 100 (by decide)) wordArray.encode
  benchCompiled "-- (uint256, bool)[], 100 elements" 10000
    pairArray.ty (pairArrayVal 100 (by decide)) pairArray.encode
  benchCompiled "-- bytes[], 100 × 256 B" 5000
    bytesArray.ty (bytesArrayVal 100 (by decide)) bytesArray.encode
  benchCompiled "-- (bool × 8): cheap words, layout-bound" 200000
    flags.ty flagsVal flags.encode
  benchCompiled "-- bool[], 100 elements: cheap words, layout-bound" 20000
    flagArray.ty (flagArrayVal 100 (by decide)) flagArray.encode
  IO.println "== compiled decoder vs generic decoder =="
  benchCompiledDecode "-- (address, uint256): one call's arguments" 200000
    callArgs.ty (callArgs.encode callVal) callArgs.decodeStrict
  benchCompiledDecode "-- (bool × 8): cheap words, layout-bound" 200000
    flags.ty (flags.encode flagsVal) flags.decodeStrict
  benchCompiledDecode "-- bool[], 100 elements" 20000
    flagArray.ty (flagArray.encode (flagArrayVal 100 (by decide))) flagArray.decodeStrict
  benchCompiledDecode "-- uint256[], 100 elements" 20000
    wordArray.ty (wordArray.encode (wordArrayVal 100 (by decide))) wordArray.decodeStrict
  benchCompiledDecode "-- (uint256, bool)[], 100 elements" 10000
    pairArray.ty (pairArray.encode (pairArrayVal 100 (by decide))) pairArray.decodeStrict
  benchCompiledDecode "-- bytes[], 100 × 256 B" 5000
    bytesArray.ty (bytesArray.encode (bytesArrayVal 100 (by decide))) bytesArray.decodeStrict
  IO.println "== bytesN: fixed-word payloads (list round-trip vs one extract) =="
  benchBytesN 2000 (by decide)
  benchWordCodec


def main (args : List String) : IO Unit := do
  let o := parseArgs args
  if !o.explore || !o.keys.isEmpty then
    regressionRows o
  if o.explore || (o.keys.isEmpty && o.reps.isNone) then
    explore
