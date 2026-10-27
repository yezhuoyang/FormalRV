import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.State.Loop2FoldState
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.HoareLoop2Core

/-!
# `gLoop2` row pin and strided constant-band cells

This module keeps two facts about `gLoop2`'s parsed row. `gL2Row_is_a_full_triple` pins that the row has
both an `assumes` and an `ensures` (`specTriple` reads a missing `ensures` as `False`), and
`writerCells_strided_const_mem` reads one cell of a strided `ketConst` band, the cleanliness companion of
`StridedBand.writerCells_strided_mem`, which the reverse loop reuses. The loop's row is not proved here:
`spec gLoop2` is a coherent, spectator-scoped row at the gadget's declared `D+2`-cell register, proved
one trip at a time from the step row in `HoareLoop2Source` (`parsed_contract`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.Loop2RowCorrect

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec (BasisFn writeBits SExpr Band Ctx Writer Space)
open FormalRV.QParamSpec.QParamSpec.Meaning (basisOf specTriple)
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisMxLCFold (foldMap)
open FormalRV.Examples.MeasAdder.Spec (bandMix)
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.Loop2Arith (loop2StepNat)
open FormalRV.Audit.Gidney2025.Loop2LoopValue (gPyLoop2_value)
open FormalRV.Audit.Gidney2025.Loop2Row (gL2Row l2Cell l2F l2LoopCom_eq_comAsc MxLC_gLoop2_full gLoop2_lower)
open FormalRV.Audit.Gidney2025.Loop2FoldState
  (l2Fold_target l2Fold_target_carry l2Fold_target_helper)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)

/-! ## §1 THE PIN -/

/-- ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gL2Row_is_a_full_triple :
    (gL2Row.assumes.isSome && gL2Row.ensures.isSome) = true := rfl

/-! ## §3 ONE CELL OF A STRIDED `ketConst`

`StridedBand.writerCells_strided_mem` does the `ketE` factor.  The two cleanliness factors need the
same fact for a `ketConst`, which is the easier half — the value is the constant. -/

theorem writerCells_strided_const_mem (de : FormalRV.QParamSpec.QParamSpec.DefEnv) (FF : Nat)
    (cx : Ctx) (LO HI ST : SExpr) (lo hi st n : Nat) (bit : Bool)
    (hlo : SExpr.evalF de FF cx LO = (lo : ℂ)) (hhi : SExpr.evalF de FF cx HI = (hi : ℂ))
    (hst : SExpr.evalF de FF cx ST = (st : ℂ)) (hst0 : 0 < st)
    (hn : (hi - lo + st - 1) / st = n) :
    ∀ p ∈ writerCells de FF cx (Writer.ketConst bit (Band.strided Space.q LO HI ST)),
      ∃ j, j < n ∧ p.1 = lo + st * j ∧ p.2 = bit := by
  intro p hp
  simp only [writerCells,
    FormalRV.QParamSpec.BasisStridedBand.wires_strided_q de FF cx LO HI ST lo hi st n
      hlo hhi hst hst0 hn, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hq
  simp only [List.length_map, List.length_range, Nat.zero_add] at hlt
  refine ⟨q.2, hlt, ?_, rfl⟩
  simp only [List.getElem_map, List.getElem_range] at hget
  simp [hget]

/-! RETIRED (2026-09-16): the basis-lane loop row proof `gLoop2_correct` (a `specTriple` on the
old `∀ x0 < modulus * 2^(D-cl) .` writer shape, read off the trips' channels) and its two
call-bound restatements are gone with the spec: `spec gLoop2` is a coherent, spectator-scoped
row at the gadget's declared `D+2`-cell register now, proved ONE TRIP AT A TIME FROM THE STEP ROW
in `HoareLoop2Coherent` (`parsed_contract`).  §3 above stays: the reverse loop reuses it. -/

end FormalRV.Audit.Gidney2025.Loop2RowCorrect
