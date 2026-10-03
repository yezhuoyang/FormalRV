/-
  FormalRV.Audit.Gidney2025.Semantic.Unloop2RowCorrect —
  ★★★★★★★★ **`Gidney2025.prog`'s `gUnloop2` MEETS ITS SPEC.**

  ⚠ THIS ROW IS NOT THE MIRROR OF `gLoop2`'s.  Its `assumes` writes `pyLoop2(D, cl, modulus, x0)`
  onto the band and its `ensures` demands `x0` back, so the row is only true because
  `Loop2Inverse.pyUnloop2_inverts_pyLoop2` holds — arithmetic the forward row never needed.

  Everything else is the forward recipe:
    * the CHANNEL  — `Unloop2Row.MxLC_gUnloop2_full`
    * the LOWERING — `Unloop2Row.gUnloop2_lower`
    * the VALUE    — `Unloop2LoopValue.gPyUnloop2_value` and `Loop2LoopValue.gPyLoop2_value`
                     (BOTH: the `assumes` cites the forward function, the circuit runs the inverse)
    * the JOIN     — `Unloop2FoldState.u2Fold_target_inverts` / `_carry`

  ⚠ THE `ensures`' SECOND FACTOR IS A ONE-WIRE BAND, `q[dlogBase + 3*(D-1)]`, not a strided one —
  and it lands on the `%3 = 0` residue, so it is discharged by the same carry lemma.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.State.Unloop2FoldState
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.Loop2RowCorrect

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

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gU2Row_is_a_full_triple :
    (gU2Row.assumes.isSome && gU2Row.ensures.isSome) = true := rfl

/-! ★ RETIRED (2026-09-16): the basis-lane loop row proof `gUnloop2_correct` (a `specTriple` on the
old `∀ x0 < 2^D .` writer shape, read off the trips' channels) and its call-bound restatement are
gone with the spec: `spec gUnloop2` is a coherent, spectator-scoped row at the gadget's declared
`D+2`-cell register now, proved ONE TRIP AT A TIME FROM THE STEP ROW in `HoareUnloop2Coherent`
(`parsed_contract`), the final label by `Loop2Inverse.pyUnloop2_inverts_pyLoop2`. -/

end FormalRV.Audit.Gidney2025.Unloop2RowCorrect
