import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1Coherent
import FormalRV.QParamSpec.Hoare.MarginalComposition
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance

/-!
# Record forgetting and locality for chaining first-loop rows

This module proves the record-forgetting and locality rules for chaining the first loop's source rows.
`transport_subset` transports an equality of marginals through a command that avoids the smaller
forgotten set, `record_subset` and `past_frame` let a window's command ignore the records of earlier
windows, and `pass_of_windows` composes per-window marginal rows into the whole loop's command
`HoareLoop1Lowering.command`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.Loop1MarginalRules

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.Basis (mix)
open HoareLoop1Coherent
open HoareLoop1Lowering (iterationCommand)
open HoareLoop1LookupContract (recordStride)
open HoareAddNoCarryCoherent (recs mem_recs)

theorem transport_subset (dim : Nat) (small big : List Nat)
    (hs : ∀ q ∈ small, q ∈ big) (hd : ∀ q ∈ small, q < dim)
    (C : BaseCom dim) (ha : ∀ q ∈ small, ComAvoids q C)
    (rho sigma : DensityMat dim)
    (hm : forgetRest dim small rho = forgetRest dim small sigma) :
    forgetRest dim big (c_eval C rho) = forgetRest dim big (c_eval C sigma) := by
  have absorb := forgetRest_absorb_subset dim small big hs hd
  have comm := c_eval_forgetRest_comm small ha
  calc
    _ = forgetRest dim big (forgetRest dim small (c_eval C rho)) := (absorb _).symm
    _ = forgetRest dim big (c_eval C (forgetRest dim small rho)) := by rw [comm]
    _ = forgetRest dim big (c_eval C (forgetRest dim small sigma)) := by rw [hm]
    _ = _ := by rw [comm, absorb]

theorem forget_mix (dim base width : Nat) (rs : List Nat)
    (hs : ∀ q ∈ recs base width, q ∈ rs) (rho : DensityMat dim) :
    forgetRest dim rs ((1 / 2 : ℂ) ^ width • mix dim (recs base width) rho) =
      forgetRest dim rs rho := by
  simpa only [recs, List.length_map, List.length_range] using!
    FormalRV.QParamSpec.BasisMixedEventDistance.forgetRest_normalized_mix
      dim (recs base width) rs hs rho

theorem record_subset (v : String → Nat) (G : Geo v) (j base width : Nat)
    (hb : v "cb" + j * recordStride v ≤ base)
    (he : base + width ≤ v "cb" + (j + 1) * recordStride v) :
    ∀ q ∈ recs base width, q ∈ winRecs v j := by
  intro q hq
  obtain ⟨k, hk, rfl⟩ := (mem_recs _ _ _).mp hq
  exact (mem_winRecs v G j _).mpr ⟨by omega, by omega⟩

theorem past_frame (v : String → Nat) (G : Geo v)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (j : Nat) (hj : j < v "W1")
    (rho : DensityMat (v "dim")) :
    forgetRest (v "dim") (allRecs v (j + 1)) (c_eval (iterationCommand v j aenv) rho) =
      forgetRest (v "dim") (allRecs v (j + 1))
        (c_eval (iterationCommand v j aenv) (forgetRest (v "dim") (allRecs v j) rho)) := by
  have hs : ∀ q ∈ allRecs v j, q ∈ allRecs v (j + 1) :=
    fun q hq ↦ List.mem_append_left _ hq
  have hd : ∀ q ∈ allRecs v j, q < v "dim" := by
    intro q hq
    have := (mem_allRecs v G j q).mp hq
    have := G.cb_dim
    have := Nat.mul_le_mul_right (recordStride v) (Nat.le_of_lt hj)
    omega
  have ha : ∀ q ∈ allRecs v j, ComAvoids q (iterationCommand v j aenv) :=
    fun q hq ↦ iteration_avoids v aenv G j hj q ((mem_allRecs v G j q).mp hq)
  rw [c_eval_forgetRest_comm _ ha]
  exact (forgetRest_absorb_subset (v "dim") _ _ hs hd _).symm

theorem pass_of_windows (v : String → Nat) (G : Geo v)
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (state : Nat → DensityMat (v "dim"))
    (rows : ∀ j, j < v "W1" →
      forgetRest (v "dim") (winRecs v j) (c_eval (iterationCommand v j aenv) (state j)) =
        forgetRest (v "dim") (winRecs v j) (state (j + 1))) :
    forgetRest (v "dim") (allRecs v (v "W1"))
      (c_eval (HoareLoop1Lowering.command v aenv) (state 0)) =
        forgetRest (v "dim") (allRecs v (v "W1")) (state (v "W1")) := by
  apply Triple.marginal_range (iterationCommand v · aenv) (allRecs v) state (v "W1")
    (past_frame v G aenv) ?_ (state 0) rfl
  intro j hj
  have hs : ∀ q ∈ winRecs v j, q ∈ allRecs v (j + 1) :=
    fun q hq ↦ List.mem_append_right _ hq
  have hd : ∀ q ∈ winRecs v j, q < v "dim" := by
    intro q hq
    have := (mem_winRecs v G j q).mp hq
    have := G.cb_dim
    have hm : (j + 1) * recordStride v ≤ v "W1" * recordStride v :=
      Nat.mul_le_mul_right (recordStride v) hj
    omega
  have he := congrArg (forgetRest (v "dim") (allRecs v (j + 1))) (rows j hj)
  simpa only [forgetRest_absorb_subset (v "dim") _ _ hs hd] using! he

#verify_clean transport_subset
#verify_clean forget_mix
#verify_clean record_subset
#verify_clean past_frame
#verify_clean pass_of_windows

end FormalRV.Audit.Gidney2025.Loop1MarginalRules
