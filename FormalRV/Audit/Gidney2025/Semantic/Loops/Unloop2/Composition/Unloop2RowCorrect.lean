import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.State.Unloop2FoldState
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.Loop2RowCorrect

/-!
# Full-triple pin of the parsed gUnloop2 row

This module pins `gU2Row_is_a_full_triple`: the parsed `gUnloop2` row has both an `assumes` and an `ensures`,
since `specTriple` reads a missing `ensures` as `False`. The coherent, spectator-scoped `gUnloop2` row is
proved one trip at a time from the step row by `parsed_contract` in `HoareUnloop2Source`.

## Ingredients of the row

This row is not the mirror of `gLoop2`'s. Its `assumes` writes `pyLoop2(D, cl, modulus, x0)` onto the band and
its `ensures` demands `x0` back, so the row holds only because `Loop2Inverse.pyUnloop2_inverts_pyLoop2` holds,
arithmetic the forward row does not need. The other ingredients follow the forward recipe: the channel
`Unloop2Row.MxLC_gUnloop2_full`, the lowering `Unloop2Row.gUnloop2_lower`, the values
`Unloop2LoopValue.gPyUnloop2_value` and `Loop2LoopValue.gPyLoop2_value` (the `assumes` cites the forward
function, the circuit runs the inverse), and the join `Unloop2FoldState.u2Fold_target_inverts` and
`Unloop2FoldState.u2Fold_target_carry`. The `ensures`' second factor is a one-wire band,
`q[dlogBase + 3*(D-1)]`, not a strided one; it lands on the `%3 = 0` residue, so the same carry lemma
discharges it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Unloop2RowCorrect

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec (BasisFn writeBits SExpr Band Ctx Writer Space)
open FormalRV.QParamSpec.QParamSpec.Meaning (basisOf specTriple)
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisMxLCFold (foldMap)
open FormalRV.Examples.MeasAdder.Spec (bandMix)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs gGadgets)
open FormalRV.Audit.Gidney2025.Loop2Arith (loop2StepNat unloop2StepNat)
open FormalRV.Audit.Gidney2025.Loop2LoopValue (gPyLoop2_value)
open FormalRV.Audit.Gidney2025.Unloop2LoopValue (gPyUnloop2_value)
open FormalRV.Audit.Gidney2025.Loop2Row (gU2Row)
open FormalRV.Audit.Gidney2025.Unloop2Row (u2F u2Cell MxLC_gUnloop2_full gUnloop2_lower)
open FormalRV.Audit.Gidney2025.Unloop2FoldState (u2Fold_target_inverts u2Fold_target_carry)
open FormalRV.Audit.Gidney2025.Loop2RowCorrect (writerCells_strided_const_mem)

/-! ## §1 THE PIN -/

/-- ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gU2Row_is_a_full_triple :
    (gU2Row.assumes.isSome && gU2Row.ensures.isSome) = true := rfl

/-! RETIRED (2026-09-16): the basis-lane loop row proof `gUnloop2_correct` (a `specTriple` on the
old `∀ x0 < 2^D .` writer shape, read off the trips' channels) and its call-bound restatement are
gone with the spec: `spec gUnloop2` is a coherent, spectator-scoped row at the gadget's declared
`D+2`-cell register now, proved ONE TRIP AT A TIME FROM THE STEP ROW in `HoareUnloop2Coherent`
(`parsed_contract`), the final label by `Loop2Inverse.pyUnloop2_inverts_pyLoop2`. -/

end FormalRV.Audit.Gidney2025.Unloop2RowCorrect
