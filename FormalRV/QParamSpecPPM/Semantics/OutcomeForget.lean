import FormalRV.QParamSpec.Basis.ForgetBasis
import FormalRV.QParamPPM.MeasureResetCore

/-!
# Probability readouts depend only on retained wires

The existing retained-marginal equality implies equality of the actual Born readouts, provided
the retained set includes their classical record wires. This derives readout transparency from
local applied-frame closure, without assuming equality of a whole-program outcome assertion.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.OutcomeForget

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisForget FormalRV.QParamPPM.MeasureResetCore
open Matrix

private theorem mul_left_conjugate {dim : Nat} (P K R S : Square dim)
    (h : P * K = K * P) : P * (K * R * S) = K * (P * R) * S := by
  simpa only [Matrix.mul_assoc] using congrArg (fun U ↦ U * R * S) h

private theorem fold_commutes (dim w : Nat) (xs : List (Nat × Nat))
    (bitAt : Nat → Bool) (P : Square dim)
    (hP : ∀ N : Matrix (Fin 2) (Fin 2) ℂ, P * pad_u dim w N = pad_u dim w N * P)
    (hw : ∀ p ∈ xs, p.1 ≠ w) :
    ∀ N : Matrix (Fin 2) (Fin 2) ℂ,
      xs.foldl (fun R p ↦ R * BaseUCom.proj p.1 dim (bitAt p.2)) P * pad_u dim w N =
        pad_u dim w N * xs.foldl (fun R p ↦ R * BaseUCom.proj p.1 dim (bitAt p.2)) P := by
  induction xs generalizing P with
  | nil => exact hP
  | cons p xs ih =>
      apply ih
      · intro N
        have hc : BaseUCom.proj p.1 dim (bitAt p.2) * pad_u dim w N =
            pad_u dim w N * BaseUCom.proj p.1 dim (bitAt p.2) :=
          pad_u_disjoint_comm' _ _ _ _ _ (hw p (by simp))
        rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hP N, Matrix.mul_assoc]
      · exact fun p hp ↦ hw p (by simp [hp])

theorem bandProj_commutes_resource (dim w : Nat) (ws : List Nat) (bitAt : Nat → Bool)
    (hw : w ∉ ws) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    bandProj dim ws bitAt * pad_u dim w N = pad_u dim w N * bandProj dim ws bitAt := by
  apply fold_commutes dim w ws.zipIdx bitAt 1 (by intro K; simp)
  intro p hp he
  have hm : p.1 ∈ ws := by
    have hm : p.1 ∈ ws.zipIdx.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    simpa using hm
  exact hw (he ▸ hm)

theorem bandProj_reset_left_mul (dim w : Nat) (ws : List Nat) (bitAt : Nat → Bool)
    (hw : w ∉ ws) (ρ : DensityMat dim) :
    bandProj dim ws bitAt * c_eval (resetAt dim w) ρ =
      c_eval (resetAt dim w) (bandProj dim ws bitAt * ρ) := by
  let P := bandProj dim ws bitAt
  have hX := bandProj_commutes_resource dim w ws bitAt hw σx
  have h1 : P * BaseUCom.proj w dim true = BaseUCom.proj w dim true * P :=
    bandProj_commutes_resource dim w ws bitAt hw _
  have h0 : P * BaseUCom.proj w dim false = BaseUCom.proj w dim false * P :=
    bandProj_commutes_resource dim w ws bitAt hw _
  simp only [resetAt, c_eval_meas, c_eval_embedU, c_eval_skip, uc_eval_X_eq,
    Matrix.mul_add]
  rw [mul_left_conjugate _ _ _ _ hX, mul_left_conjugate _ _ _ _ h1,
    mul_left_conjugate _ _ _ _ h0]

theorem bandProj_forgetRest_left_mul (dim : Nat) (ws rs : List Nat)
    (bitAt : Nat → Bool) (hdis : List.Disjoint rs ws) (ρ : DensityMat dim) :
    bandProj dim ws bitAt * forgetRest dim rs ρ =
      forgetRest dim rs (bandProj dim ws bitAt * ρ) := by
  induction rs generalizing ρ with
  | nil => rfl
  | cons w rs ih =>
      have hw : w ∉ ws := List.disjoint_left.mp hdis (by simp)
      have ht : List.Disjoint rs ws :=
        List.disjoint_left.mpr (fun x hx ↦ List.disjoint_left.mp hdis (by simp [hx]))
      rw [forgetRest_cons, ih ht, bandProj_reset_left_mul dim w ws bitAt hw,
        forgetRest_cons]

theorem bandReadsProb_forgetRest (dim : Nat) (ws rs : List Nat) (v : Nat)
    (hrs : ∀ w ∈ rs, w < dim) (hdis : List.Disjoint rs ws) (ρ : DensityMat dim) :
    bandReadsProb dim ws v (forgetRest dim rs ρ) = bandReadsProb dim ws v ρ := by
  unfold bandReadsProb
  rw [bandProj_forgetRest_left_mul dim ws rs _ hdis, trace_forgetRest dim rs hrs]

/-- Retaining the read wires suffices; other data and resource wires may also be retained. -/
theorem bandReadsProb_eq_of_forget_eq (dim : Nat) (kept ws : List Nat) (v : Nat)
    (hws : ∀ w ∈ ws, w ∈ kept) (ρ σ : DensityMat dim)
    (he : forgetRest dim (restWires dim kept) ρ = forgetRest dim (restWires dim kept) σ) :
    bandReadsProb dim ws v ρ = bandReadsProb dim ws v σ := by
  have hd : List.Disjoint (restWires dim kept) ws := by
    apply List.disjoint_left.mpr
    intro w hw hww
    exact (mem_restWires dim kept w hw).2 (hws w hww)
  rw [← bandReadsProb_forgetRest dim ws _ v (restWires_lt dim kept) hd ρ, he,
    bandReadsProb_forgetRest dim ws _ v (restWires_lt dim kept) hd σ]

theorem eventProb_eq_of_forget_eq (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (pr : SProp') (kept : List Nat)
    (hw : ∀ j < eventWidth de fuel c pr, c.recBase + j ∈ kept)
    (ρ σ : DensityMat dim)
    (he : forgetRest dim (restWires dim kept) ρ = forgetRest dim (restWires dim kept) σ) :
    eventProb de fuel c dim ρ pr = eventProb de fuel c dim σ pr := by
  classical
  unfold eventProb eventProbAtWidth
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  split_ifs
  · apply bandReadsProb_eq_of_forget_eq dim kept _ v ?_ ρ σ he
    intro w hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
    exact hw j (List.mem_range.mp hj)
  · rfl

#verify_clean FormalRV.QParamSpecPPM.OutcomeForget.bandReadsProb_eq_of_forget_eq
#verify_clean FormalRV.QParamSpecPPM.OutcomeForget.eventProb_eq_of_forget_eq

end FormalRV.QParamSpecPPM.OutcomeForget

