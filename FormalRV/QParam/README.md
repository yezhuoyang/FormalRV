# QParam: the `.prog` circuit language

[FormalRV](../../README.md) · [Specifications: QParamSpec](../QParamSpec/README.md) · [Next layer: QParamPPM](../QParamPPM/README.md) · [Compilation: Descent](../Descent/README.md)

This folder defines `Circ`, the parametric circuit language a paper's algorithm is written in (`.prog`):
`X`, `CX`, `CCX`, `H`, `Rz`, measurement into a record, record-conditioned blocks, controlled blocks,
bounded loops and gadget calls with a placement map, all indexed by symbolic parameters. It also holds
elaboration to a ground circuit (`elabAt`), the unitary extractor (`circUnitary?`) and worked exercises
on the one proof path `elabAt → Circ.toBaseCom → c_eval`. The `.prog` reader, printer and specification
logic are in [QParamSpec](../QParamSpec/README.md); the lowering `Circ.toBaseCom` into the density IR
`BaseCom` is in [Shor/Program/GateLangLower.lean](../Shor/Program/GateLangLower.lean); the passes to
`.qppm` are in [Descent](../Descent/README.md).

## Example

The Primer's measure-and-reset gadget, from
[primer.prog/mz.prog](../Examples/Primer/primer.prog/mz.prog):

```
gadget mz[q: q0 + 1, c: cb + 1](q0, cb):
  measure q0 ↦ c[cb]
  when c[cb]:
    X(q0)
```

The header declares the quantum width `q0 + 1` and the record width `cb + 1`; the parser compares
every wire expression with `q:` and the body's measurement sites with `c:`. The parse is the `Circ` term
`.seq (.measure (.var "q0") (.var "cb")) (.cif (.var "cb") (.X (.var "q0")))` (pinned by
`source_body_pin` in [MzCompilerCertificate](../Examples/Primer/MzCompilerCertificate.lean)).
`Circ.toBaseCom` keeps records on wires: `measure` flips the record wire on outcome 1 and `when`
measures that wire to branch, which is the command `mz_correct` proves against the spec
([QParamSpec](../QParamSpec/README.md)).

## Layout

| Path | What it holds |
|---|---|
| [GateLang.lean](GateLang.lean), [GateLang/](GateLang/) | The language, namespace `FormalRV.QParam.GateLang`: [ExprsAndWireMaps](GateLang/ExprsAndWireMaps.lean) (parameter expressions `GExpr`, predicates `GPred`, wire maps `MapExpr`), [CircAndGadgets](GateLang/CircAndGadgets.lean) (`Circ`, derived gates, `GadgetDef` and `GadgetEnv`, placement, reversal, inlining), [GuardsAndSemantics](GateLang/GuardsAndSemantics.lean) (decidable guards, wire footprints, the bit-value semantics `Circ.denote`, the lowering `Circ.toGate?`), [CostAndInstantiation](GateLang/CostAndInstantiation.lean) (the cost walk `Circ.cost?`, `Circ.instantiate`). |
| [GateLangLemmas.lean](GateLangLemmas.lean) | `gateShift` and `GExpr.eval` lemmas shared by the consumers. |
| [Elab.lean](Elab.lean), [Elab/Rules.lean](Elab/Rules.lean) | Elaboration `elabAt` (equal to `Circ.instantiate`, `elabAt_eq_instantiate`): one equation per constructor, loop peeling, idempotence and fuel saturation. |
| [Unitary.lean](Unitary.lean) | The extractor `comUnitary`, the one-call entry point `circUnitary?` with `circUnitary?_sound`, and the symbolic cost `circCostSym?`. |
| [EmbedIsAMap.lean](EmbedIsAMap.lean) | `Circ.embed o b` is placement by the shift map, in cost (`embed_place_cost`) and in `toBaseCom` (`embed_is_a_wire_map`). |
| [RenameSemantics.lean](RenameSemantics.lean) | Renaming wires by a permutation conjugates the unitary and the channel (`uc_eval_renameWires`, `c_eval_renameWires`). |
| [ExprBounds.lean](ExprBounds.lean) | Conservative bounds that eliminate a loop binder from a parameter expression (`upperBound_spec`). |
| [DepthOne.lean](DepthOne.lean) | The exercises' depth functions are one function (`all_gate_depth_is_one`), and the ripple rule of the layering. |
| [Ex1HBandWires](Ex1HBandWires.lean), [Ex1ParallelH](Ex1ParallelH.lean), [ExAReversible](ExAReversible.lean), [ExBHPhase](ExBHPhase.lean), [ExELoops](ExELoops.lean) with [their elaboration and lowering](ExELoops/Meaning.lean), [ExGNestedShape](ExGNestedShape.lean), [ExHQFT](ExHQFT.lean), [ExJKModExp](ExJKModExp.lean) | Worked exercises, each proving the specification of a construct on the canonical path: Hadamard bands, reversible leaves, `H` and `Rz`, the three loop forms, a nested loop over a borrowing call, the inverse QFT, controlled modular multiplication and exponentiation. The library uses some of their lemmas (the `hLayer` band, loop unrolling). |
| [CANONICAL.md](CANONICAL.md), [NORM.md](NORM.md), [SEMANTICS_ALLOWLIST.txt](SEMANTICS_ALLOWLIST.txt) | The canonical proof path for `Circ` and the rule that it is the only semantics; the allowlist of functions from `Circ` to a semantic object, enforced by `scripts/checks/check_semantics_rails.py`. |
| [SPEC_NORM.md](SPEC_NORM.md), [SPECS.md](SPECS.md), [SPECS_SHOR.md](SPECS_SHOR.md) | The W/S/A/R/N format of Lean-stated gadget obligations and the exercise and Shor specifications written in it; the exercises and `QParamSpec/Norm.lean` cite them by section. |

## Entry points

- `Circ`, `GadgetDef`, `GadgetEnv` ([GateLang/CircAndGadgets.lean](GateLang/CircAndGadgets.lean)); `GExpr`, `MapExpr` ([GateLang/ExprsAndWireMaps.lean](GateLang/ExprsAndWireMaps.lean)).
- `elabAt`, `elabAt_eq_instantiate` ([Elab.lean](Elab.lean)).
- `circUnitary?`, `circUnitary?_sound` ([Unitary.lean](Unitary.lean)).
- `Circ.toBaseCom` ([Shor/Program/GateLangLower.lean](../Shor/Program/GateLangLower.lean)), the lowering every proof column uses.

## Check

- `lake build FormalRV.QParam` builds the aggregator [FormalRV/QParam.lean](../QParam.lean): `Elab`, `Unitary`, `EmbedIsAMap`, `DepthOne` and the exercises.
- Every module here is in the default target `lake build FormalRV`.
- `python3 scripts/check_duplication.py` (run in CI) includes `scripts/checks/check_semantics_rails.py`, which fails on a function from `Circ` to a semantic object that is not in the allowlist.
