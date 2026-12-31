import EvmAbi.Compile
import EvmAbi.Compile.Decode
import EvmAbi.HumanReadable.Meta
import Lean

/-!
# EvmAbi.Compile.Meta

The **ABI compiler**: `abi_encoder foo "…"` reads an ABI type (or a whole
function signature) at elaboration time, walks it once, and emits Lean
definitions specialised to that type — plus, for each one, a machine-checked
theorem that it encodes exactly what the verified generic encoder encodes.

What the type decides, the compiler decides *once*, at compile time, instead
of once per call (or, for arrays, once per element):

* which clause of `putBA` applies — the emitted code has no `Ty` to match on;
* whether each component is static or dynamic — no `isStatic` at run time;
* the size of the head section, and therefore the first tail offset — a
  numeral in the emitted code;
* that the components form a list at all — `partsOfTupleBA` allocates a
  `List Part` which `putParts` then walks three times (`headSizes`,
  `putHeads`, `putTails`); compiled tuples are straight-line code and
  compiled arrays are a single loop.

The emitted code is written against the abstract machine in `EvmAbi.Compile`
(`Acc.start`/`static`/`dyn`/`finish` and the element loop, `cons`/`elems` on
the decoder side), whose steps are proved correct there once and for all.  This module never invents a
proof: for every definition it prints, it prints the corresponding lemma
application, and Lean's kernel checks it.  A compiled encoder that is wrong
therefore cannot be produced — the command fails at compile time instead.

```lean
import EvmAbi.Compile.Meta
open EvmAbi.Compile.Meta

abi_encoder transferArgs "transfer(address to, uint256 amount)"

#check @transferArgs      -- ValBA transferArgs.ty → ByteArray
#check @transferArgs_eq   -- ∀ v, transferArgs v = EvmAbi.Codec.encode transferArgs.ty v
#print transferArgs.put   -- the generated code
```

Appending `trace` prints every *specialised* definition and its correctness
theorem as the command emits it — the raw syntax the emitter wrote, before
elaboration, so a `Bool` is `EvmAbi.putBool (v).1` and a dynamic component
is `Acc.dyn`, with no `Ty` dispatch left anywhere.  The trace is a `logInfo`
message, so it shows when the file is elaborated (`lake env lean`, or the
Lean Messages panel in an editor); a build that does not re-elaborate the
file prints nothing:

```lean
abi_codec flags "(bool, bool)" trace
-- ┌─ emitted flags.put
-- │def flags.put : … := fun v =>
-- │  (((EvmAbi.Compile.Acc.start 64).static (EvmAbi.putBool (v).1)).
-- │     static (EvmAbi.putBool ((v).2).1)).finish
-- │theorem flags.put_denotes : …
-- ┌─ emitted flags.read
-- │def flags.read : … :=
-- │  EvmAbi.Compile.Decode.readTuple 64
-- │    (EvmAbi.Compile.Decode.cons EvmAbi.Compile.Decode.elemStatic EvmAbi.Compile.Decode.readBool
-- │      (…consNil))
-- │theorem flags.read_reads : …
```

The `64` is `headSizeSum` folded to a numeral; the `static`/`dyn` words are
the static/dynamic decision made once; and each `theorem` is exactly the
clause lemmas of `EvmAbi.Compile` applied to the sub-nodes' theorems — one
lemma application per instruction, never a proof the emitter built.

The declarations the command emits, for a name `foo`:

| name | what it is |
|---|---|
| `foo.ty` | the `Ty` that was compiled (an `abbrev`) |
| `foo.node…` | the compiled encoder of each compound sub-type |
| `foo.node…_denotes` | `Denotes` for each of those — its correctness |
| `foo.put` / `foo.put_denotes` | the compiled encoder in builder form |
| `foo` | the encoder users call: `ValBA foo.ty → ByteArray` |
| `foo_eq` | `foo v = EvmAbi.Codec.encode foo.ty v` |
| `foo_stream` / `foo_eq_stream` | what compiled code runs for `foo`: `encode foo.ty`, by `@[csimp]` |
| `foo_decodeStrict` | the roundtrip, inherited from `decodeStrict_encode` |
-/

open Lean Elab Command Term Meta

namespace EvmAbi.Compile.Meta

open EvmAbi (Ty)
open EvmAbi.HumanReadable.Meta (mkTyStx)

/-! ## the leaves

A leaf compiles to a single `put…` call, so it is inlined at its use site
rather than given a definition of its own. -/

/-- The compiled encoder of a leaf type, as a function. -/
def leafFn : Ty → TermElabM Term
  | .uint _ => `(fun v => EvmAbi.Builder.putWord v.val)
  | .int _ => `(fun v => EvmAbi.Builder.putWord v.val)
  | .bool => `(fun v => EvmAbi.putBool v)
  | .address => `(fun v => EvmAbi.Codec.putAddressBA v.val)
  | .bytesN _ => `(fun v => EvmAbi.Codec.putBytesNBA v.val)
  | .bytes => `(fun v => EvmAbi.Codec.putBytesBA v.val)
  | .string => `(fun v => EvmAbi.putString v.val)
  | t => throwError "abi_encoder: {repr t} is not a leaf type"

/-- The compiled encoder of a leaf type, applied to a value. -/
def leafApp (t : Ty) (x : Term) : TermElabM Term :=
  match t with
  | .uint _ => `(EvmAbi.Builder.putWord ($x).val)
  | .int _ => `(EvmAbi.Builder.putWord ($x).val)
  | .bool => `(EvmAbi.putBool $x)
  | .address => `(EvmAbi.Codec.putAddressBA ($x).val)
  | .bytesN _ => `(EvmAbi.Codec.putBytesNBA ($x).val)
  | .bytes => `(EvmAbi.Codec.putBytesBA ($x).val)
  | .string => `(EvmAbi.putString ($x).val)
  | t => throwError "abi_encoder: {repr t} is not a leaf type"

/-- The correctness of a leaf's compiled encoder — a lemma from
`EvmAbi.Compile`, never a proof this module builds. -/
def leafProof : Ty → TermElabM Term
  | .uint m => `(EvmAbi.Compile.denotes_uint $(quote m.bytes))
  | .int m => `(EvmAbi.Compile.denotes_int $(quote m.bytes))
  | .bool => `(EvmAbi.Compile.denotes_bool)
  | .address => `(EvmAbi.Compile.denotes_address)
  | .bytesN m => `(EvmAbi.Compile.denotes_bytesN $(quote (m.idx.val + 1)))
  | .bytes => `(EvmAbi.Compile.denotes_bytes)
  | .string => `(EvmAbi.Compile.denotes_string)
  | t => throwError "abi_encoder: {repr t} is not a leaf type"

/-! ## compiled nodes -/

/-- What the compiler produced for a sub-type: a leaf, inlined at its use
sites, or a compound node with a definition and its correctness theorem. -/
inductive Node where
  /-- A leaf type: emitted inline. -/
  | leaf (t : Ty)
  /-- A compound type: `fn` is its encoder, `thm` its `Denotes` theorem. -/
  | node (t : Ty) (fn thm : Name)

/-- The node's code: the definition it was emitted as, or the leaf's inline
form.  `leaf` is how the backend doing the compiling renders a leaf. -/
def Node.code (leaf : Ty → TermElabM Term) : Node → TermElabM Term
  | .leaf t => leaf t
  | .node _ fn _ => pure (mkIdent fn)

/-- The node's correctness, the same way. -/
def Node.proof (leafPf : Ty → TermElabM Term) : Node → TermElabM Term
  | .leaf t => leafPf t
  | .node _ _ thm => pure (mkIdent thm)

/-- The node's encoder applied to a value — a leaf is applied *inline*, so
compiled tuples read `putWord v.1.val` rather than a beta-redex. -/
def Node.appStx : Node → Term → TermElabM Term
  | .leaf t, x => leafApp t x
  | .node _ fn _, x => `($(mkIdent fn) $x)

/-! ## the emitter -/

/-- `v.2.….2.1`: the `i`-th component of a tuple value. -/
private def projStx (x : Term) : Nat → TermElabM Term
  | 0 => `(($x).1)
  | n + 1 => do projStx (← `(($x).2)) n

/-- Erase the macro scopes the quotations introduced from every identifier in
an emitted definition, so the trace reads the code instead of `v✝`/`Acc.static✝`.
This is display-only: the declarations themselves keep their hygienic names. -/
private def eraseMacroScopes (stx : Syntax) : Syntax :=
  stx.rewriteBottomUp fun s =>
    match s with
    | .ident info raw val pre => .ident info raw val.eraseMacroScopes pre
    | _ => s

/-- Pretty-print a definition and its theorem exactly as the emitter wrote
them, before elaboration — the `trace` flag's window into the compiler. -/
private def logEmitted (trace : Bool) (fn thm : Name) (sig contract body proof : Term) :
    CommandElabM Unit := do
  if trace then
    let d ← `(def $(mkIdent fn) : $sig := $body)
    let t ← `(theorem $(mkIdent thm) : $contract := $proof)
    logInfo m!"┌─ emitted {fn}\n│{MessageData.ofSyntax (eraseMacroScopes d)}\n│{MessageData.ofSyntax (eraseMacroScopes t)}"

/-- Emit one compiled node: the definition, then the theorem that says what
it is.  `sig` is the type of the code, `contract` the statement it satisfies —
`Denotes` when compiling an encoder, `Reads` when compiling a decoder.
`trace` prints each emitted pair as it is written. -/
private def emitNode (trace : Bool) (fn thm : Name) (sig contract body proof : Term) :
    CommandElabM Unit := do
  logEmitted trace fn thm sig contract body proof
  elabCommand (← `(def $(mkIdent fn) : $sig := $body))
  elabCommand (← `(theorem $(mkIdent thm) : $contract := $proof))

/-- The type and contract of compiled code, per direction. -/
private def encSig (tyStx : Term) : TermElabM Term :=
  `(EvmAbi.ValBA $tyStx → EvmAbi.Builder)

private def encContract (tyStx : Term) (fn : Name) : TermElabM Term :=
  `(EvmAbi.Compile.Denotes $tyStx $(mkIdent fn))

private def decSig (tyStx : Term) : TermElabM Term :=
  `(ByteArray → Nat → Option (EvmAbi.ValBA $tyStx × Nat))

private def decContract (tyStx : Term) (fn : Name) : TermElabM Term :=
  `(EvmAbi.Compile.Decode.Reads $tyStx $(mkIdent fn))

/-- The names of the `i`-th compiled node: `foo.node3` and `foo.node3_denotes`
(`dnode`/`_reads` for a decoder), unless this is the root, which is named. -/
private def nodeNames (root : Name) (tag suffix : String) (i : Nat) (top? : Option Name) :
    Name × Name :=
  let fn := top?.getD (root ++ Name.mkSimple s!"{tag}{i}")
  (fn, Name.appendAfter fn suffix)

/-- Compile one type: emit a definition (and its correctness theorem) for
every compound sub-type, bottom up, and return the node for `t` itself.
`i` is the next free node index. -/
private partial def compileTy (root : Name) (trace : Bool) (t : Ty) (i : Nat)
    (top? : Option Name := none) : CommandElabM (Node × Nat) := do
  match t with
  | .uint _ | .int _ | .bool | .address | .bytesN _ | .bytes | .string => return (.leaf t, i)
  | .array e | .fixedArray e _ _ =>
      let (en, i) ← compileTy root trace e i
      let (fn, thm) := nodeNames root "node" "_denotes" i top?
      let tyStx ← liftTermElabM (mkTyStx t)
      let elemFn ← liftTermElabM (en.code leafFn)
      let elemPf ← liftTermElabM (en.proof leafProof)
      let hs := quote e.headSize
      let isArray := match t with | .array _ => true | _ => false
      -- the instruction the loop runs is picked here, not per element at run
      -- time; `T[]` prefixes the length word, `T[k]` does not
      let (step, stepPf) ← liftTermElabM do
        if e.isStatic then
          pure (← `(EvmAbi.Compile.Acc.static),
            ← `(EvmAbi.Compile.Acc.Inv.stepStatic (by decide) $elemPf))
        else
          pure (← `(EvmAbi.Compile.Acc.dyn),
            ← `(EvmAbi.Compile.Acc.Inv.stepDyn (by decide) $elemPf))
      let section_ ← liftTermElabM
        `(((EvmAbi.Compile.Acc.start (v.val.length * $hs)).elems $step $elemFn v.val).finish)
      let body ← liftTermElabM (do
        if isArray then `(fun v => EvmAbi.putUint v.val.length ++ $section_)
        else `(fun v => $section_))
      let proof ← liftTermElabM (do
        if isArray then `(EvmAbi.Compile.denotes_array $stepPf)
        else `(EvmAbi.Compile.denotes_fixedArray (by decide) $stepPf))
      emitNode trace fn thm (← liftTermElabM (encSig tyStx)) (← liftTermElabM (encContract tyStx fn))
        body proof
      return (.node t fn thm, i + 1)
  | .tuple head tail =>
      let comps := head :: tail
      let mut i := i
      let mut nodes : Array Node := #[]
      for c in comps do
        let (cn, i') ← compileTy root trace c i
        nodes := nodes.push cn
        i := i'
      let (fn, thm) := nodeNames root "node" "_denotes" i top?
      let tyStx ← liftTermElabM (mkTyStx t)
      -- the head section is a compile-time constant, so the first tail
      -- offset is a numeral and every later one an `O(1)` addition
      let hss := quote (head.headSize + Ty.headSizeSum tail)
      let vId := mkIdent (← MonadQuotation.addMacroScope `v)
      let (body, proof) ← liftTermElabM do
        let mut st ← `(EvmAbi.Compile.Acc.start $hss)
        let mut pf ← `(EvmAbi.Compile.Acc.start_inv $hss)
        let mut k := 0
        for (c, cn) in comps.zip nodes.toList do
          let x ← projStx vId k
          k := k + 1
          let cb ← cn.appStx x
          let cp ← do let p ← cn.proof leafProof; `($p $x)
          if c.isStatic then
            st ← `(($st).static $cb)
            pf ← `(($pf).static (by decide) $cp)
          else
            st ← `(($st).dyn $cb)
            pf ← `(($pf).dyn (by decide) $cp)
        let body ← `(fun $vId:ident => ($st).finish)
        let unfold ← `(tactic| simp only [EvmAbi.Compile.partsOfTupleBA_cons,
            EvmAbi.Compile.partsOfTupleBA_nil])
        let proof ← `(by
          intro $vId:ident
          refine EvmAbi.Compile.toList_tuple _ ?_
          $unfold:tactic
          exact $pf)
        return (body, proof)
      emitNode trace fn thm (← liftTermElabM (encSig tyStx)) (← liftTermElabM (encContract tyStx fn))
        body proof
      return (.node t fn thm, i + 1)

/-! ## the command -/

/-- Read a type, or the argument list of a whole signature: `"(uint256,bool)"`
and `"transfer(address,uint256)"` both name the type of a call's arguments. -/
def parseTarget (s : String) : Option Ty :=
  match EvmAbi.parseTypeFromString s with
  | some t => some t
  | none =>
      -- `transfer(address,uint256)` is how a signature is usually written;
      -- the item parser wants the keyword, so supply it.
      match EvmAbi.parseAbiItem s <|> EvmAbi.parseAbiItem ("function " ++ s) with
      | some (.function _ (h :: t) _ _) | some (.event _ (h :: t))
      | some (.error _ (h :: t)) | some (.constructor (h :: t) _) =>
          some (.tuple h.ty (t.map (·.ty)))
      | _ => none

/-! ## the decoder side

Same shape: leaves are the readers of `EvmAbi.Compile.Decode`, compound nodes
get a definition and a `Reads` theorem, and the head sizes the emitter folds
to numerals are justified by `rfl` against `Ty.headSize`/`headSizeSum`. -/

/-- The reader of a leaf type. -/
def leafRead : Ty → TermElabM Term
  | .uint m => `(EvmAbi.Compile.Decode.readUint $(quote m.bytes))
  | .int m => `(EvmAbi.Compile.Decode.readInt $(quote m.bytes))
  | .bool => `(EvmAbi.Compile.Decode.readBool)
  | .address => `(EvmAbi.Compile.Decode.readAddress)
  | .bytesN m => `(EvmAbi.Compile.Decode.readBytesN $(quote (m.idx.val + 1)))
  | .bytes => `(EvmAbi.Compile.Decode.readBytes)
  | .string => `(EvmAbi.Compile.Decode.readString)
  | t => throwError "abi_decoder: {repr t} is not a leaf type"

/-- The correctness of a leaf's reader. -/
def leafReadProof : Ty → TermElabM Term
  | .uint m => `(EvmAbi.Compile.Decode.reads_uint $(quote m.bytes))
  | .int m => `(EvmAbi.Compile.Decode.reads_int $(quote m.bytes))
  | .bool => `(EvmAbi.Compile.Decode.reads_bool)
  | .address => `(EvmAbi.Compile.Decode.reads_address)
  | .bytesN m => `(EvmAbi.Compile.Decode.reads_bytesN $(quote (m.idx.val + 1)))
  | .bytes => `(EvmAbi.Compile.Decode.reads_bytes)
  | .string => `(EvmAbi.Compile.Decode.reads_string)
  | t => throwError "abi_decoder: {repr t} is not a leaf type"

/-- How one component of type `t` is read — `elemStatic` or `elemDyn` — and
the proof that reading it that way is what the generic decoder does.  This is
the only place the static/dynamic split survives compilation: the tuple chain
and the element loop are the same code either way. -/
def elemReader (t : Ty) (dp : Term) : TermElabM (Term × Term) := do
  if t.isStatic then
    return (← `(EvmAbi.Compile.Decode.elemStatic),
      ← `(EvmAbi.Compile.Decode.elemStatic_eq (by decide) $dp))
  else
    return (← `(EvmAbi.Compile.Decode.elemDyn),
      ← `(EvmAbi.Compile.Decode.elemDyn_eq (by decide) $dp))

/-- The pair-free reader for a static primitive leaf, when one exists, with the
proof that it is the decoder's clause — what `readerGetBA_eq` asks for. -/
def directReader? (t : Ty) : TermElabM (Option (Term × Term)) := do
  match t with
  | .uint m =>
      if 256 ≤ m.bits then
        return some (← `(EvmAbi.Codec.ByteArray.readUintBAWide $(quote m.bytes) (by decide)),
          ← `(EvmAbi.Codec.ByteArray.leaf_uint_wide $(quote m.bytes) (by decide)))
      else
        return some (← `(EvmAbi.Codec.ByteArray.readUintBANarrow $(quote m.bytes)),
          ← `(EvmAbi.Codec.ByteArray.leaf_uint_narrow $(quote m.bytes) (by decide)))
  | .int m =>
      if 256 ≤ m.bits then
        return some (← `(EvmAbi.Codec.ByteArray.readIntBAWide $(quote m.bytes) (by decide)),
          ← `(EvmAbi.Codec.ByteArray.leaf_int_wide $(quote m.bytes) (by decide)))
      else
        return some (← `(EvmAbi.Codec.ByteArray.readIntBANarrow $(quote m.bytes)),
          ← `(EvmAbi.Codec.ByteArray.leaf_int_narrow $(quote m.bytes) (by decide)))
  | .bool =>
      return some (← `(EvmAbi.Codec.ByteArray.readBoolBA),
        ← `(EvmAbi.Compile.Decode.reads_bool))
  | .address =>
      return some (← `(EvmAbi.Codec.ByteArray.readAddressBA),
        ← `(EvmAbi.Compile.Decode.reads_address))
  | .bytesN m =>
      return some (← `(EvmAbi.Codec.ByteArray.readBytesNBA $(quote (m.idx.val + 1))),
        ← `(EvmAbi.Compile.Decode.reads_bytesN $(quote (m.idx.val + 1))))
  | _ => return none

/-- Compile a decoder for one type: a definition (and its `Reads` theorem)
per compound sub-type, bottom up. -/
private partial def compileDec (root : Name) (trace : Bool) (t : Ty) (i : Nat)
    (top? : Option Name := none) : CommandElabM (Node × Nat) := do
  match t with
  | .uint _ | .int _ | .bool | .address | .bytesN _ | .bytes | .string => return (.leaf t, i)
  | .array e | .fixedArray e _ _ =>
      let (en, i) ← compileDec root trace e i
      let (fn, thm) := nodeNames root "dnode" "_reads" i top?
      let tyStx ← liftTermElabM (mkTyStx t)
      let elemRead ← liftTermElabM (en.code leafRead)
      let elemPf ← liftTermElabM (en.proof leafReadProof)
      let hs := quote e.headSize
      let isArray := match t with | .array _ => true | _ => false
      -- the reader the loop runs is picked here, not per element at run time
      let (mk, erPf) ← liftTermElabM (elemReader e elemPf)
      let (loop, loopPf) ← liftTermElabM do
        match ← directReader? e with
        | some (read, readPf) =>
            pure (← `(EvmAbi.Compile.Decode.readerGetBA $read),
              ← `(EvmAbi.Compile.Decode.readerGetBA_eq (by decide) $readPf))
        | none =>
            if e.isStatic then
              pure (← `(EvmAbi.Compile.Decode.elemsStatic $elemRead),
                ← `(EvmAbi.Compile.Decode.elemsStatic_eq $erPf))
            else
              pure (← `(EvmAbi.Compile.Decode.elems $mk $elemRead),
                ← `(EvmAbi.Compile.Decode.elems_eq $erPf))
      let (body, proof) ← liftTermElabM (do
        if isArray then
          pure (← `(EvmAbi.Compile.Decode.readArray $hs $loop),
            ← `(EvmAbi.Compile.Decode.reads_array rfl $loopPf))
        else
          pure (← `(EvmAbi.Compile.Decode.readFixedArray (by decide) $hs $loop),
            ← `(EvmAbi.Compile.Decode.reads_fixedArray (by decide) rfl $loopPf)))
      emitNode trace fn thm (← liftTermElabM (decSig tyStx)) (← liftTermElabM (decContract tyStx fn))
        body proof
      return (.node t fn thm, i + 1)
  | .tuple head tail =>
      let comps := head :: tail
      let mut i := i
      let mut nodes : Array Node := #[]
      for c in comps do
        let (cn, i') ← compileDec root trace c i
        nodes := nodes.push cn
        i := i'
      let (fn, thm) := nodeNames root "dnode" "_reads" i top?
      let tyStx ← liftTermElabM (mkTyStx t)
      let hss := quote (head.headSize + Ty.headSizeSum tail)
      let (body, proof) ← liftTermElabM do
        -- the component chain, built from the right: each link knows at
        -- compile time whether its component sits in the head or behind an
        -- offset word
        let mut chain ← `(EvmAbi.Compile.Decode.consNil)
        let mut chainPf ← `(EvmAbi.Compile.Decode.consNil_eq)
        for (c, cn) in (comps.zip nodes.toList).reverse do
          let (mk, erPf) ← elemReader c (← cn.proof leafReadProof)
          chain ← `(EvmAbi.Compile.Decode.cons $mk $(← cn.code leafRead) $chain)
          chainPf ← `(EvmAbi.Compile.Decode.cons_eq $erPf $chainPf)
        pure (← `(EvmAbi.Compile.Decode.readTuple $hss $chain),
          ← `(EvmAbi.Compile.Decode.reads_tuple rfl $chainPf))
      emitNode trace fn thm (← liftTermElabM (decSig tyStx)) (← liftTermElabM (decContract tyStx fn))
        body proof
      return (.node t fn thm, i + 1)

/-! ## the commands -/

/-- Emit the type abbreviation and return its identifier. -/
private def emitTy (root : Name) (t : Ty) : CommandElabM Ident := do
  let tyStx ← liftTermElabM (mkTyStx t)
  let tyId := mkIdent (root ++ `ty)
  elabCommand (← `(abbrev $tyId : EvmAbi.Ty := $tyStx))
  return tyId

/-- Emit the compiled encoder and its theorems, under the name `encName`.
`trace` prints each emitted definition and theorem. -/
private def emitEncoder (root : Name) (trace : Bool) (t : Ty) (tyId : Ident) (encName : Name) :
    CommandElabM Unit := do
  let putId := mkIdent (root ++ `put)
  let putThmId := mkIdent (root ++ `put_denotes)
  let (node, _) ← compileTy root trace t 0 (top? := some (root ++ `put))
  -- a leaf root has no definition of its own yet: give it one, so that
  -- `foo.put` names the compiled encoder whatever the type is
  if let .leaf _ := node then
    emitNode trace (root ++ `put) (root ++ `put_denotes) (← liftTermElabM (encSig tyId))
      (← liftTermElabM (encContract tyId (root ++ `put)))
      (← liftTermElabM (node.code leafFn)) (← liftTermElabM (node.proof leafProof))
  let encId := mkIdent encName
  elabCommand (← `(def $encId : EvmAbi.ValBA $tyId → ByteArray := fun v => ($putId v).run))
  elabCommand (← `(theorem $(mkIdent (Name.appendAfter encName "_eq")) :
    ∀ (v : EvmAbi.ValBA $tyId), $encId v = EvmAbi.Codec.encode $tyId v :=
      EvmAbi.Compile.run_eq_encode $putThmId))
  -- what compiled code runs in its place: `encode` at this type
  -- (`run_eq_encode_fun`)
  let streamId := mkIdent (Name.appendAfter encName "_stream")
  elabCommand (← `(def $streamId : EvmAbi.ValBA $tyId → ByteArray :=
    fun v => EvmAbi.Codec.encode $tyId v))
  elabCommand (← `(@[csimp] theorem $(mkIdent (Name.appendAfter encName "_eq_stream")) :
    @$encId = @$streamId := EvmAbi.Compile.run_eq_encode_fun $putThmId))
  elabCommand (← `(theorem $(mkIdent (Name.appendAfter encName "_decodeStrict")) :
    ∀ (v : EvmAbi.ValBA $tyId), ($encId v).size < 2 ^ 256 →
      EvmAbi.Codec.decodeStrict $tyId ($encId v) = some v :=
      fun v hb => EvmAbi.Compile.decodeStrict_run $putThmId v hb))

/-- Emit the compiled strict decoder and its theorems, under the name
`decName`.  `trace` prints each emitted definition and theorem. -/
private def emitDecoder (root : Name) (trace : Bool) (t : Ty) (tyId : Ident) (decName : Name)
    (wholeApi : Bool := false) : CommandElabM Unit := do
  let readId := mkIdent (root ++ `read)
  let readThmId := mkIdent (root ++ `read_reads)
  let (node, _) ← compileDec root trace t 0 (top? := some (root ++ `read))
  if let .leaf _ := node then
    emitNode trace (root ++ `read) (root ++ `read_reads) (← liftTermElabM (decSig tyId))
      (← liftTermElabM (decContract tyId (root ++ `read)))
      (← liftTermElabM (node.code leafRead)) (← liftTermElabM (node.proof leafReadProof))
  let decId := mkIdent decName
  elabCommand (← `(def $decId : ByteArray → Option (EvmAbi.ValBA $tyId) :=
    fun ba => EvmAbi.Compile.Decode.runStrict $readId ba))
  elabCommand (← `(theorem $(mkIdent (Name.appendAfter decName "_eq")) :
    ∀ (ba : ByteArray), $decId ba = EvmAbi.Codec.decodeStrict $tyId ba :=
      EvmAbi.Compile.Decode.runStrict_eq $readThmId))
  elabCommand (← `(theorem $(mkIdent (Name.appendAfter decName "_encode")) :
    ∀ (v : EvmAbi.ValBA $tyId), (EvmAbi.Codec.encode $tyId v).size < 2 ^ 256 →
      $decId (EvmAbi.Codec.encode $tyId v) = some v :=
      fun v hb => EvmAbi.Compile.Decode.runStrict_encode $readThmId v hb))
  elabCommand (← `(theorem $(mkIdent (Name.appendAfter decName "_uniq")) :
    ∀ (ba : ByteArray) (v : EvmAbi.ValBA $tyId), $decId ba = some v →
      EvmAbi.Codec.encode $tyId v = ba :=
      fun ba v h => EvmAbi.Compile.Decode.encode_of_runStrict $readThmId ba v h))
  -- the runtime API has four public names; a codec compiles all of them
  if wholeApi then
    let preId := mkIdent (root ++ `decode)
    let canId := mkIdent (root ++ `isCanonical)
    elabCommand (← `(def $preId : ByteArray → Option (EvmAbi.ValBA $tyId × Nat) :=
      fun ba => $readId ba 0))
    elabCommand (← `(theorem $(mkIdent (root ++ `decode_eq)) :
      ∀ (ba : ByteArray), $preId ba = EvmAbi.Codec.decode $tyId ba :=
        fun ba => EvmAbi.Compile.Decode.reads_decode $readThmId ba))
    elabCommand (← `(def $canId : ByteArray → Bool := fun ba => ($decId ba).isSome))
    elabCommand (← `(theorem $(mkIdent (root ++ `isCanonical_eq)) :
      ∀ (ba : ByteArray), $canId ba = true ↔ EvmAbi.Codec.IsCanonical $tyId ba := by
      intro ba
      show ($decId ba).isSome = true ↔ _
      rw [$(mkIdent (Name.appendAfter decName "_eq")):ident ba]
      exact Iff.rfl))

/-- Parse the command's string argument, or fail with a useful message.

The human-readable parser only produces well-formed `Ty` values — it rejects
`uint7`, `bytes33`, empty tuples and zero-length fixed arrays — so no
additional validity check is needed here. -/
private def targetOf (cmd : String) (s : TSyntax `str) : CommandElabM Ty := do
  let str := s.getString
  let some t := parseTarget str
    | throwErrorAt s "{cmd}: not an ABI type or signature: {str}"
  return t

/--
Compile an ABI encoder for a type, at elaboration time.

`abi_encoder foo "(address, uint256)"` emits a `ByteArray` encoder `foo`
specialised to that type — no `Ty` dispatch, no `List Part`, offsets folded
to numerals — together with `foo_eq`, the machine-checked proof that it
agrees with `EvmAbi.Codec.encode`, and `foo_decodeStrict`, the roundtrip inherited
from it.  A signature (`"transfer(address to, uint256 amount)"`) compiles the
encoder of its argument list.  See the module docstring for the full list of
emitted names.

Appending `trace` prints each specialised definition and its correctness
theorem as the emitter writes it: `abi_encoder foo "…" trace`.  The output is
the raw generated syntax, before elaboration — the compiler's output, not a
delaborated view of it.
-/

elab "abi_encoder " nm:ident s:str flag:("trace")? : command => do
  let t ← targetOf "abi_encoder" s
  let root := nm.getId
  let tyId ← emitTy root t
  emitEncoder root (not flag.isNone) t tyId root

/--
Compile an ABI decoder for a type, at elaboration time.

`abi_decoder foo "(address, uint256)"` emits a strict decoder
`foo : ByteArray → Option (ValBA foo.ty)` specialised to that type — no `Ty`
dispatch, no `isStatic` per component or element — together with `foo_eq`
(it *is* `EvmAbi.Codec.decodeStrict`), `foo_encode` (it reads back what `encode`
wrote) and `foo_uniq` (a buffer it accepts is the encoding of what it read).

Appending `trace` prints each specialised definition and its correctness
theorem as the emitter writes it: `abi_decoder foo "…" trace`.
-/

elab "abi_decoder " nm:ident s:str flag:("trace")? : command => do
  let t ← targetOf "abi_decoder" s
  let root := nm.getId
  let tyId ← emitTy root t
  emitDecoder root (not flag.isNone) t tyId root

/--
Compile both directions at once.

`abi_codec foo "(address, uint256)"` compiles all four names of the runtime API
— `foo.encode`, `foo.decode` (prefix), `foo.decodeStrict`, `foo.isCanonical` —
each with the theorem that it *is* its `EvmAbi` counterpart, plus
`foo.roundtrip`: what the compiled encoder writes, the compiled decoder reads
back.

Appending `trace` prints each specialised definition and its correctness
theorem as the emitter writes it, in both directions: `abi_codec foo "…" trace`.
-/

elab "abi_codec " nm:ident s:str flag:("trace")? : command => do
  let t ← targetOf "abi_codec" s
  let root := nm.getId
  let tyId ← emitTy root t
  emitEncoder root (not flag.isNone) t tyId (root ++ `encode)
  emitDecoder root (not flag.isNone) t tyId (root ++ `decodeStrict) (wholeApi := true)
  let encId := mkIdent (root ++ `encode)
  let decId := mkIdent (root ++ `decodeStrict)
  let encEqId := mkIdent (Name.appendAfter (root ++ `encode) "_eq")
  let decEncId := mkIdent (Name.appendAfter (root ++ `decodeStrict) "_encode")
  elabCommand (← `(theorem $(mkIdent (root ++ `roundtrip)) :
    ∀ (v : EvmAbi.ValBA $tyId), ($encId v).size < 2 ^ 256 →
      $decId ($encId v) = some v := by
    intro v hb
    rw [$encEqId:ident v] at hb ⊢
    exact $decEncId v hb))

end EvmAbi.Compile.Meta
