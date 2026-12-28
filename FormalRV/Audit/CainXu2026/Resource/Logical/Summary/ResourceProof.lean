import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Bindings
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Leaves
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Composites
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Loops
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.MulSigma
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Program
import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Program.AdmissiblePoint

/-!
# Cain–Xu `resource` column, gadget by gadget

This module is the entry point of the Cain–Xu resource proof. It declares nothing itself: it imports
the modules under `Resource/Logical/Gadgets/`, whose declarations all live in
`FormalRV.Audit.CainXu2026.ResourceProof`.

## The two judgments

Every column theorem has one of two shapes:

  `specCostOK <parsedReq> cxDefs 64 <ctx> <cost>`   the parsed `resource` block holds of a cost
  `SpecCost env aenv <circ> <parsedReq> cxDefs 64 <ctx>`   and the circuit prices to it

The second is the welded judgment of `QParamCompose`,
`∃ cost, Circ.cost? env aenv circ = some cost ∧ specCostOK …`. The existential matters: `Circ.cost?`
is `none` on any un-inlined `.call`, so a `∀`-shaped statement would also hold of a program that
does not price.

## Composition

The columns compose with `SpecCost.intro`, `.seq`, `.unrollAsc` and `.conseq` (`QParamCompose`),
which are independent of the program. The proofs here supply `ResourceSum` / `ResourceScale`,
arithmetic facts about the values of the parsed lines, discharged by `push_cast`/`omega`.

## Nine keys, five constrained

Cain–Xu writes nine `resource` keys (`toffoli t clifford rot meas depth width ops qubits`).
`specCostOK` constrains only the first five (`depth`, `width`, `ops` and `qubits` are `True`), so
the depth, width, ops and qubit columns are not proved.

## Leaf costs

`xCtrlCost 2 = some { t := 7, toff := 1 }` and `xCtrlCost 1 = hCtrlCost 0 = some { cliff := 1 }`
(`GateLang`), so a body of `n` `CCX`s costs `{ t := 7*n, toff := n }`, which is what `qclaInitG`'s
`resource` line states (`toffoli: n, t: 7*n`).

## Section map

- `Bindings` (§1-§3): the context, the parse pins and the cost witnesses.
- `Leaves` (§4-§9): the leaf columns, welded, with their `*_defines` pins, pricing lemmas,
  anti-vacuity witnesses and negative controls, and §8, a refuted resource line and its resolution.
- `Composites` (§11-§13): `cxExpMeasure` (the first measuring column), `relocAdder` (the first
  composite and the first `define`-valued line), `cPrepConst` / `cPrepMasked` (the first
  data-dependent columns).
- `Loops` (§15-§18): the carry tree, Draper out-of-place, Draper mod-2ⁿ in-place, the runway adders.
- `MulSigma` (§19): `mulInPlaceConst` / `cosetPrepFromZero`, the Σ over a moving constant, including
  the `low`-wide family.
- `Program` (§20-§21): the whole-program column `cainxu2026` and its controls;
  `Program/AdmissiblePoint`, the column at a point the program's parsed `requires` admits.
The gadget columns hold for all arguments of the gadget. The whole-program column holds at one
admissible point (`cainxu2026_column_is_satisfiable`), because `Circ.cost?` prices a program only
after every call is inlined; its spec half holds in every context that satisfies the row's side
conditions (`cainxu2026_R_count_at`). The nine gadgets inside the carry tree (`qclaPLevel`,
`qclaGLevel`, `qclaCLevel` and the six families of rounds) have no spec block, so they have a cost
lemma and no column.

`specCostOK` is not conditioned on `requires`, so a column can be true and vacuous. The anti-vacuity
witnesses and negative controls stand beside the column each one guards.
-/
