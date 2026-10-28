import FormalRV.Examples.Primer.Proof.BasisRows
import FormalRV.Examples.Primer.Proof.PhaseRows
import FormalRV.Examples.Primer.Proof.SumRows
import FormalRV.Examples.Primer.Proof.LadderAndReleaseRows

/-!
# The `primer.prog` shared-cell library bound to Lean

This module parses the `primer.prog` library into the gadget environment `primerGadgets`, its spec blocks
(such as `probeReq`) and its `define` table `primerDefs`, pins the parsed bodies and the `binders`, `assumes`
and `ensures` shapes by `rfl`, and proves a `specTriple` row for each gadget it covers. The rows are `probe`
(`probe_meets_its_spec`), the basis rows `deferMz_correct`, `qubitSwap_correct` and `maj_correct`, the phase
rows `kickbackCX_correct` and `djOracle_correct` (with the parsed `djF` equal to `maskParity`, given enough
fuel), the sum and relative-phase rows `nparH_correct`, `hLayer_correct`, `rzLadder_correct` and
`rungCell_correct`, and the measuring release row `mz_correct`, which uses the release calculus of
`MeasAdder.Ancilla`. The block `gadgetPaper` is bound and pinned but not proved: its superposition `ensures`
has no writer form, so `specTriple` falls on the full-density arm (`gadgetPaper_is_on_the_none_arm`).

The parts, in order: `BasisRows` binds the library and proves `probe` and the basis rows, `PhaseRows`
proves `kickbackCX` and `djOracle`, `SumRows` proves `nparH` and `hLayerCollapsed`, and
`LadderAndReleaseRows` proves `rzLadder`, `rungCell` and `mz` and binds `gadgetPaper`.
-/
