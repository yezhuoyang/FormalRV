import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1CopyRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1ProductRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1MarginalRules

/-!
# Release and uncopy of the first loop from their rows

This module proves `tail_of_rows`: the first loop's release and uncopy consume their source rows. From a
supplied copy row and release row, the window's last two statements carry a family of window-`j` labels
to the family of window-`(j+1)` labels with the readout record word written, once the window's records
`winRecs` are forgotten.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.Loop1TailRows

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParam.Ex1W (bandOverW)
open HoareLoop1Coherent HoareLoop1Lowering
open HoareLoop1LookupContract (recordStride)
open HoareAddNoCarryCoherent (recs mem_recs)

theorem tail_of_rows (F : Nat) (c : Ctx) (v : String → Nat) (G : Geo v)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (j : Nat) (hj : j < v "W1")
    (copyRow : Block SemanticProof.gCxCascReq ResourceProof.gDefs
      (F + (HoareLoop1CopyContract.width v j + 1))
      (HoareCascadeContract.context c (HoareLoop1CopyContract.values v j))
      (v "dim") (copyCommand v j))
    (releaseRow : Block HoarePowerProductRelease.releaseReq TransplantedLeafSpecs.Row.gDefsHere
      (F + 2) (Loop1ProductRows.context c v j) (v "dim") (releaseCommand v j))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (tanf : Nat → Nat)
    (sp : ι → Nat → Bool) (x0 y : ι → Nat) (m : Nat) :
    forgetRest (v "dim") (winRecs v j)
      (c_eval (.useq (releaseCommand v j) (copyCommand v j))
        (superOf (v "dim") S a (fun x ↦ g5 v tanf (sp x) (x0 x) (y x) j m))) =
      forgetRest (v "dim") (winRecs v j)
        (superOf (v "dim") S a (fun x ↦ bandOverW
          (lab v tanf (sp x) (x0 x) (y x) (j + 1)) (fun k ↦ mxBase v j + k) (v "D") m)) := by
  have hstride := G.stride
  have hD := G.D2
  have hdim := G.cb_dim
  have hm : (j + 1) * recordStride v ≤ v "W1" * recordStride v :=
    Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hr : relBase v j = v "cb" + j * recordStride v + (2 * v "D" - 1) := rfl
  rw [c_eval_useq]
  trans forgetRest (v "dim") (winRecs v j)
    (c_eval (copyCommand v j)
      (superOf (v "dim") S a (fun x ↦ g6 v tanf (sp x) (x0 x) (y x) j m)))
  · apply Loop1MarginalRules.transport_subset (v "dim") (recs (relBase v j) (lk v))
      (winRecs v j)
    · exact Loop1MarginalRules.record_subset v G j (relBase v j) (lk v)
        (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    · intro q hq
      obtain ⟨k, hk, rfl⟩ := (mem_recs _ _ _).mp hq
      omega
    · intro q hq
      obtain ⟨k, hk, rfl⟩ := (mem_recs _ _ _).mp hq
      exact copy_avoids v j G _ (by omega)
    · exact Loop1ProductRows.release_of_row F c v G hv j hj releaseRow S a tanf sp x0 y m
  rw [Loop1CopyRows.copy_of_row F c v G j hj copyRow]
  exact congrArg (forgetRest (v "dim") (winRecs v j))
    (FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr (v "dim") S a _ _
      (fun x _ ↦ winAct_lab v tanf (sp x) (x0 x) (y x) j m G hj))

#verify_clean tail_of_rows

end FormalRV.Audit.Gidney2025.Loop1TailRows
