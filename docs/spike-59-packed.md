# Spike: the packed layer and issue #59

*Scope.* GitHub issue #59 ("Problem: encoder duplicates") asks that no
hand-copied `Ty`-case walk survive in more than one place per wire format, and
says for packed:

> `Packed.lean` hand-copies the walk a third time for the packed/static wire
> format (`decodePackedElem` / `decodePackedTuple` / `encodePacked`), held to
> the spec by `PrefixCodec` instances and manual agreement lemmas.

with the goal "ByteArray packed decoder **defined as** a list-level packed
specification decoder composed at the offset; the packed walker swapped in by
`@[csimp]`".  This document measures the current packed layer, lists the design
options, picks one with numbers, and names exactly what changes.

## 1. Measurement

Method: `scripts/proof-body-lines.py` (the metric CONTRIBUTING.md defines —
the line carrying a `by`, plus the tactic block it opens), plus a per-declaration
attribution of the same measure.  Counts are proof-body lines; "term-mode" is
the number of theorems whose body is a term, which any tactic-line count scores
as zero.

```
$ scripts/proof-body-lines.py EvmAbi/Packed.lean EvmAbi/Codec/ByteArray.lean EvmAbi/ValBA.lean
EvmAbi/Packed.lean                    217          5
EvmAbi/Codec/ByteArray.lean           501          4
EvmAbi/ValBA.lean                     109          0
```

The standard codec's post-#57 ledger (`docs/design.md` §6) is the comparison
point: 501 proof-body lines in `Codec/ByteArray.lean`, of which the single
merged agreement family (`decodeBAValFast_eq_spec` 107 +
`decodeElemBAVal_eq_spec` 41 + `decodeElemsBAVal_eq_spec` 15 +
`decodeTupleBAVal_eq_spec` 12) is 175, the swap/definition plumbing
(`decodeBAValFast_eq` 9 + `decodeBAValFast_eq_fused` 35 +
`decodeStrictBA_eq_fast` 25) 69, and the rest is the shared offset primitives.

### 1.1 Where the packed layer's 217 lines go

| Family | Declarations | Proof-body lines |
|---|---|---|
| Primitive packed `PrefixCodec`s and their width algebra | `pow_eq_256` 6, `twoComp_neg_range` 14, `decodeUintPacked_take` 2, `decodeBoolPacked_take` 7, `decodeBytesNPacked_take` 2, `uintPackedPrefix` 7, `intPackedPrefix` 40, `boolPackedPrefix` 2, `addressPackedPrefix` 5, `bytesNPackedPrefix` 4 | **89** |
| Primitive read-backs over a suffix (term-mode, one line each) | `decodeUintPacked_append`, `decodeIntPacked_append`, `decodeBoolPacked_append`, `decodeAddressPacked_append`, `decodeBytesNPacked_append` | **0** (5 term-mode) |
| Encoder length lemmas | `length_map_encode_static` 6, `length_encodePacked` 25, `length_encodePackedTuple` 8 | **39** |
| Encoder denotation | `toList_putPackedElems` 4 | **4** |
| **Transport/roundtrip family** | `encodeHeads_map_partOf_static` 6, `decodePackedElem_append` 60, `decodePackedTuple_append` 13, `decodePacked_encodePacked_append` 4, `roundtrip_packed_static` 2 | **85** |
| total | 43 declarations | **217** (5 term-mode) |

The per-hop duplication is not spread evenly.  It is:

* **the `Ty`-case walk itself** — `decodePackedElem` (44 lines of definition,
  9 constructors) plus `decodePackedTuple` (a 7-line do-block) — the third walk
  in the repository after `Spec.decode` and `decodeBAValFast`;
* **the per-primitive coupling** — 89 lines of `PrefixCodec` instances and
  their width algebra, of which `intPackedPrefix` alone is 40 (the
  two's-complement range proof).  This is *not* duplication of the standard
  codec: packed scalars read at their tight widths, the standard ones at 32
  bytes, so the atoms are genuinely different and their `PrefixCodec`s are
  genuinely different.  What the packed atoms lack is a `ByteArray` form — the
  `…BA`/`…BAVal` layer `Codec/ByteArray.lean` has;
* **the append-agreement family** — 85 lines, of which
  `decodePackedElem_append` is 60: the walker's `.run` form is stated
  constructor by constructor against `encodePacked`, so the statement of every
  packed fact names the walker, and the walker is the definition.

### 1.2 What the numbers do *not* show

The repo has **no runtime packed API at all**: `EvmAbi/Packed.lean` is
list-level (`encodePacked` / `decodePacked` over `List UInt8`), and there is no
`ByteArray` packed decoder, no packed `ValBA` walker and no packed offset
primitive.  So the issue's "third copy of the walk" is, in this tree, the
packed *specification* walk: there is exactly one packed walk, sitting where
the standard codec's `Spec.decode` sits.  What packed lacks is the layer #57
created for the standard codec: a runtime decoder **defined** as the
specification composed at an offset, plus an implementation of it that the
compiler runs.  That is the refactor this spike decides on.

## 2. Options

**(a) A runtime packed API, defined as the specification at the offset.**
Add `EvmAbi/Codec/Packed.lean` with packed offset primitives
(`decodeUintPackedBA`, …, with agreement lemmas against the list primitives),
the packed `ValBA` walker `decodePackedBAElem` / `decodePackedTupleBA` /
`decodePackedBAValFast`, the definition
`decodePackedBAVal t ba off := (decodePacked t (ba.data.toList.drop off)).map (ValBA.ofList t)`,
and the `@[csimp]` swap `decodePackedBAVal_eq_fast`.  The transport family for
the runtime decoder is then one family, `decodePackedBAValFast_eq_spec` with
its two `GetBA` companions, stated against the specification directly.
The prototype was measured at 377 source lines while the case proofs were
still being shaped; the finished module is 158 proof-body lines (the
declaration-level ledger is in `docs/design.md` §6).  The packed agreement
family has only eight `Ty` clauses (five scalar, one array, one tuple, one
`none`) because packed decoding rejects every dynamic type, so it is
materially smaller than the standard codec's 175-line family.

**(b) No new `ByteArray` API; keep the packed layer list-level only.**
This is the status quo of the walk: the packed decoder's only definition *is*
the walk, so the append family (85 lines) can at best be re-stated against
`Spec.decodeElems` and `Spec.decode_static_append` for the array clause —
those delegations already exist (`length_map_encode_static`,
`encodeHeads_map_partOf_static`).  Nothing about the walk disappears: the
packed wire format still has its own `Ty`-case decoder in the definition
position, and the deferral of the issue's stated goal ("the packed walker
swapped in by `@[csimp]`") is exactly what a spike is supposed to record.
Measured: 0 lines saved, 0 walks removed — the option is the null hypothesis,
not a design.

**(c) A proof-only intermediate layer.** Keep a second packed decoder
definition whose only role is to be the target of the transports, with the
walker proved equal to it and the transports transported through it.
This is the variant #57 measured and rejected for the standard codec
(`docs/design.md` §6: "keep `decodeBA` as a two-line `Spec.decode` composition
and transport the walker to *it* … keeps a proof-only layer standing in for
the specification … and routes every downstream transport through two hops").
For packed it is worse than for standard: there is no second decoder to
compose, so the "intermediate layer" would have to be a *third* walk over the
same bytes, cost about the same as the walk it stands in for, and add a hop to
every downstream fact.

**(d) Define packed decoding by repadding to the standard layout.**
`decodePacked` as "take the packed prefix, left/right-pad each scalar to its
word, then run the standard `Spec.decode`".  This removes the packed walk from
the definition position entirely — the standard specification becomes the only
decoder definition.  It is the most attractive idea on paper and loses on
engineering grounds:

* packed layouts are not compositional at the value level, so the repadder is
  not a padded variant of one function: array elements are *already* standard
  padded words (`putPackedElems` uses `put`, not `putPacked`), so
  `pad(.fixedArray t n)` must be the identity while `pad(.tuple …)` must split
  by each component's `packedSize` and recurse — a `Ty`-directed byte walk of
  its own, which is precisely the artifact the issue wants removed;
* `intM` needs sign extension (a packed `int8` `0xFF` is `-1`; zero-extended to
  a word it is `255`, out of the `int8` range), and `bytesN`/`address` are
  right-padded where `uint`/`int` are left-padded, so the repadder has one
  case per primitive — the same 89 lines of width algebra the `PrefixCodec`s
  already pay, restated on the way in;
* the walker then still needs a general (all buffers, including garbage)
  agreement with the composition for the `@[csimp]` swap, *plus* a repadder
  correctness family for the roundtrip: two families instead of one.

## 3. Decision

**Take (a).**  It is the only option that (i) makes the packed runtime decoder
*defined* as the specification at the offset, so its agreement with the
specification is the definition and cannot drift; (ii) states the runtime
transport family once, against `decodePacked` directly; (iii) leaves the
wire format, the public list-level API and the kernel-reducibility of the
packed walk alone; and (iv) mirrors an already-reviewed shape (#57) rather
than inventing one.

Numbers: the packed runtime layer is ~160–200 proof-body lines (prototype
measured 162 before the final proof shapes).  Of those, ~30 are the offset
primitives' agreement lemmas — each is `windowList_eq` plus clamped length
arithmetic, since the packed atoms read windows, not slices — and ~120 are the
single agreement family and the swap.  The *list-level* 217 lines are
untouched: they are the packed specification and its correctness family
(the analogue of `Spec.decode_static_append` and friends), not a runtime clone.
The purchase is the same one #57 bought: `decodePacked` becomes the only packed
decoder definition, the runtime entry point is a composition of it, and the
compiled walk is a proved implementation rather than a second definition.

### 3.1 Declaration-level ledger

New (`EvmAbi/Codec/Packed.lean`, namespace `EvmAbi.Codec`):

| Declaration | Role |
|---|---|
| `decodeUintPackedBA`, `decodeIntPackedBA`, `decodeBoolPackedBA`, `decodeAddressPackedBAVal`, `decodeBytesNPackedBAVal` | packed primitives at an offset (window reads) |
| `decodeUintPackedBA_eq`, `decodeIntPackedBA_eq`, `decodeBoolPackedBA_eq`, `decodeAddressPackedBAVal_eq`, `decodeBytesNPackedBAVal_eq` | their agreement with the list primitives |
| `decodePackedElemBA`, `decodePackedTupleBA`, `decodePackedBAValFast` | the packed `ValBA` walk (structurally recursive, as the AGENTS.md quirk requires) |
| `decodePackedElemBA_eq`, `decodePackedTupleBA_eq` | the single agreement family's `GetBA` companions |
| `decodePackedBAValFast_eq_spec` | the agreement: walker = specification at the offset |
| `decodePackedBAVal` | **the runtime decoder, defined as** `decodePacked` at the offset with `ValBA.ofList` |
| `decodePackedBA` | the runtime entry point over the whole buffer |
| `decodePackedBAValFast_eq`, `@[csimp] decodePackedBAVal_eq_fast` | walker = definition, and the swap compiled code acts on |

Changed: `EvmAbi/Codec.lean` and `EvmAbi.lean` gain the import and a module
bullet; `docs/design.md` §3.5 and §6 gain the before/after ledger;
`AGENTS.md`'s architecture paragraph gains the packed runtime sentence.

**Byte-identical:** every existing declaration.  `putPacked`, `encodePacked`,
`encodePackedTuple`, `packedSize`, `PackedSupported`, `PackedScalar`,
`decodePackedElem`, `decodePackedTuple`, `decodePacked`, the five
`PrefixCodec`s and their read-backs, the length lemmas and the transport
family (`decodePackedElem_append`, `decodePackedTuple_append`,
`decodePacked_encodePacked_append`, `roundtrip_packed_static`) are untouched:
no statement, name, argument order or proof body changes in
`EvmAbi/Packed.lean`.  The wire format and both public APIs are unchanged;
(a) only adds the runtime side the issue's goal describes.

**Tests:** `Tests.lean` gains rows that execute the swap against the
specification (a packed counterpart of `decodesLikeSpec`) on values whose
array, tuple and scalar clauses are all reached, plus a trailing-junk row: the
runtime decoder is prefix-tolerant like `decodePacked`, and the rows pin that
the swap preserves it.
