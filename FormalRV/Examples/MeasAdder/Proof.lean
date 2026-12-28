import FormalRV.Examples.MeasAdder.Proof.BlocksAndDefines
import FormalRV.Examples.MeasAdder.Proof.CellRows
import FormalRV.Examples.MeasAdder.Proof.ForwardRows
import FormalRV.Examples.MeasAdder.Proof.MeasLastRevRow
import FormalRV.Examples.MeasAdder.Proof.MeasInteriorRevRow
import FormalRV.Examples.MeasAdder.Proof.FirstRevAndReleaseRows
import FormalRV.Examples.MeasAdder.Proof.ReverseRow
import FormalRV.Examples.MeasAdder.Proof.AddMeasuredRow
import FormalRV.Examples.MeasAdder.Proof.ProgramRow

/-!
# `MeasAdder.prog` bound to Lean: the thirteen spec rows

This module parses `MeasAdder.prog` into the gadget environment `maGadgets` and the spec table
`maDefs`, pins its thirteen `assumes`/`ensures` blocks and its `define` table (`bit`, `flip`,
`xorInto`, `cxV`, `ccxV` and cell values such as `vFirst`, `vInt`, `vCas`, `vFwd`) against `Nat`
models, and proves a `specTriple` row `*_meets_its_spec` for each block. The six basis rows
(`gidneyFirst`, `gidneyInterior`, `gidneyLast`, `finalCxCascade`, `gidneyForwardProp`,
`gidneyForward`) go through the basis drivers of `BasisRail`; the four measuring release rows
(`gidneyMeasLastRev`, `gidneyMeasInteriorRev`, `gidneyMeasFirstRev`, `measANDNRelease`) use the
release calculus imported from `MeasAdder.State` and `MeasAdder.Ancilla`, with the release channel
as an explicit two-term mixture. The composite rows `gidneyMeasReverse_meets_its_spec` and
`gidneyAddMeasured_meets_its_spec` and the program row `measAdder_meets_its_spec` compose these
through the `bandMix` mixture ledger `MxLC`.

## Structure

§6–§11 are the six basis rows, through `BasisRail.specTriple_of_basis_relabel`. §12–§16 are the four
measuring rows: a release cell's output is a two-term mixture (the record wire carries the outcome),
and `StL_release_refuted` proves it has no basis-function ledger entry, so these rows are outside
the relabelling driver's scope and use the support driver `specTriple_of_basis_support` instead. §17
and P1–P13 build the composite rows. The parts, in order:

- `BlocksAndDefines` (§1–§5) reads the program and spec halves, pins the blocks and the `define`
  table, and reads each define as a `Nat` value.
- `CellRows` (§6–§8) proves the `gidneyFirst`, `gidneyInterior` and `gidneyLast` rows.
- `ForwardRows` (§9–§11) proves the `finalCxCascade`, `gidneyForwardProp` and `gidneyForward` rows.
- `MeasLastRevRow` (§12–§13) holds the shared support driver and proves the `gidneyMeasLastRev` row.
- `MeasInteriorRevRow` (§14) proves the `gidneyMeasInteriorRev` row.
- `FirstRevAndReleaseRows` (§15–§16) proves the `gidneyMeasFirstRev` row and the `measANDNRelease`
  row as an explicit mixture.
- `ReverseRow` (§17, P1–P8) gives `vRevSeg` as a value and proves row (a), `gidneyMeasReverse`.
- `AddMeasuredRow` (P9–P11) proves row (b), `gidneyAddMeasured`.
- `ProgramRow` (P12–P13) proves row (c), the program block `measAdder`.

## Fuel

The `define` table nests (`cxV` and `ccxV` call `xorInto`, which calls `flip`, which calls `bit`),
and `.app` is the only fuel-consuming arm of `evalF`, so a row mentioning these defines carries fuel
`F + k` with `k` at least the call depth; a `∀ m` claim about a recursive define is false past its
fuel. The pins are `rfl`, so they fail as soon as `MeasAdder.prog` drifts, and an unresolved define
evaluates silently to `0`, so rows are stated against `maDefs`, never `[]`.
-/
