import FormalRV.QParamSpec.Hoare.MarginalComposition
import FormalRV.QParamSpec.Hoare.Frame.ResetFrameCells
import FormalRV.QParamSpec.Triple.SpecTripleSeqBasisWriter

/-!
# Prepared coherent rows through the reset frame

This module lifts prepared coherent rows through the reset frame. All states and assertions keep their
shared meanings, and no positivity or spectator preparation assumption is needed. The reset lemmas
`resetAt_idempotent`, `forgetRest_resetAt_mem` and `forgetRest_absorb_subset` feed
`PreparedAt.block_of_forget_comm` and `PreparedAt.block_of_avoids`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (resetCell mzChan)

/-- Idempotence follows from the already proved reset and double-reset pair actions. -/
theorem resetAt_idempotent (dim w : Nat) (hw : w < dim) (ρ : DensityMat dim) :
    c_eval (resetAt dim w) (c_eval (resetAt dim w) ρ) = c_eval (resetAt dim w) ρ := by
  rw [SeqBasisWriter.expand_outerOf dim ρ]
  simp only [c_eval_finset_sum, c_eval_smul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  refine congrArg (_ • ·) ?_
  change c_eval (mzChan dim w) _ = c_eval (resetCell dim w) _
  rw [mzChan_pair dim w hw, resetCell_pair dim w hw]

theorem forgetRest_resetAt_mem (dim w : Nat) (rs : List Nat) (hw : w < dim)
    (hm : w ∈ rs) (ρ : DensityMat dim) :
    forgetRest dim rs (c_eval (resetAt dim w) ρ) = forgetRest dim rs ρ := by
  induction rs generalizing ρ with
  | nil => simp at hm
  | cons v rs ih =>
    by_cases he : w = v
    · subst v
      rw [forgetRest_cons, forgetRest_cons, resetAt_idempotent dim w hw]
    · have ht : w ∈ rs := (List.mem_cons.mp hm).resolve_left he
      rw [forgetRest_cons, forgetRest_cons,
        c_eval_resetAt_comm_of_avoids (ComAvoids.resetAt w v (Ne.symm he)), ih ht]

/-- Resetting a subset twice does not change the retained marginal. -/
theorem forgetRest_absorb_subset (dim : Nat) (before after : List Nat)
    (hsub : ∀ w ∈ before, w ∈ after) (hfit : ∀ w ∈ before, w < dim) (ρ : DensityMat dim) :
    forgetRest dim after (forgetRest dim before ρ) = forgetRest dim after ρ := by
  induction before generalizing ρ with
  | nil => rfl
  | cons w before ih =>
    rw [forgetRest_cons, ih (fun q hq ↦ hsub q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ hfit q (List.mem_cons_of_mem _ hq)),
      forgetRest_resetAt_mem dim w after (hfit w List.mem_cons_self)
        (hsub w List.mem_cons_self)]

/-- A prepared coherent row is local when its actual command avoids input spectators
and its output names no additional wires. -/
theorem PreparedAt.block_of_forget_comm {dim : Nat} (b : SpecBlock) (de : DefEnv)
    (fuel : Nat) (c : Ctx) (C : BaseCom dim) (pre post : Assertion)
    (hpre : b.assumes = some pre) (hpost : b.ensures = some post)
    (hpk : Assertion.asWriter pre = none) (hqk : Assertion.asWriter post = none)
    (hsub : ∀ q ∈ Ket.wires de fuel c post.ket, q ∈ Ket.wires de fuel c pre.ket)
    (hcomm : ∀ ρ, c_eval C (forgetRest dim (restWires dim
      (Ket.wires de fuel c pre.ket)) ρ) = forgetRest dim (restWires dim
      (Ket.wires de fuel c pre.ket)) (c_eval C ρ))
    (hrow : PreparedAt b de fuel c dim C) : BlockAt b de fuel c dim C := by
  let before := restWires dim (Ket.wires de fuel c pre.ket)
  let after := restWires dim (Ket.wires de fuel c post.ket)
  have hba : ∀ q ∈ before, q ∈ after := by
    intro q hq
    simp only [before, after, restWires, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hq ⊢
    exact ⟨hq.1, fun hp ↦ hq.2 (hsub q hp)⟩
  have hbf : ∀ q ∈ before, q < dim := by
    intro q hq
    exact (List.mem_range.mp (List.mem_filter.mp hq).1)
  have hf (ρ : DensityMat dim) : forgetRest dim after (c_eval C ρ) =
      forgetRest dim after (c_eval C (forgetRest dim before ρ)) := by
    rw [hcomm, forgetRest_absorb_subset dim before after hba hbf]
  have hr := hrow (PreparedState de fuel c dim pre) ⟨pre, hpre, rfl⟩
  have result := Triple.of_marginal_row C before after
    (PreparedState de fuel c dim pre) (PreparedState de fuel c dim post) hf
    (by simpa only [postHolds, hpre, hpost, hqk] using! hr)
  intro ρ hρ
  have hin : forgetRest dim before ρ =
      forgetRest dim before (PreparedState de fuel c dim pre) := by
    simpa only [AssertionHolds, postHolds, hpre, hpk] using! hρ
  simpa only [AssertionHolds, postHolds, hpost, hqk] using! result ρ hin

theorem PreparedAt.block_of_avoids {dim : Nat} (b : SpecBlock) (de : DefEnv)
    (fuel : Nat) (c : Ctx) (C : BaseCom dim) (pre post : Assertion)
    (hpre : b.assumes = some pre) (hpost : b.ensures = some post)
    (hpk : Assertion.asWriter pre = none) (hqk : Assertion.asWriter post = none)
    (hsub : ∀ q ∈ Ket.wires de fuel c post.ket, q ∈ Ket.wires de fuel c pre.ket)
    (havoid : ∀ q ∈ restWires dim (Ket.wires de fuel c pre.ket), ComAvoids q C)
    (hrow : PreparedAt b de fuel c dim C) : BlockAt b de fuel c dim C :=
  hrow.block_of_forget_comm b de fuel c C pre post hpre hpost hpk hqk hsub
    (c_eval_forgetRest_comm _ havoid)

#verify_clean resetAt_idempotent
#verify_clean forgetRest_absorb_subset
#verify_clean PreparedAt.block_of_forget_comm
#verify_clean PreparedAt.block_of_avoids

end FormalRV.QParamSpec.Hoare
