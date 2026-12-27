import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.QftFramedTrip

/-!
# The whole framed `gQftMeasure` readout on the branch invariant

This module runs the whole framed `gQftMeasure` readout on the branch invariant. The unit is its first stage
followed by `w - 1` trips (`commandG`), with the stage and adder calls abstract commands that meet their
rows (`StageRows`, `AdderRows`). `trip_step` moves the canonical family of `u` stages to the pre-stage
family, and `run` shows that from the canonical family of no stage the unit ends in the canonical family of
`w` stages: classical on the `w` readout slots, each reading `r` holding the spectator family at readout
word `r`, with every adder's records forgotten.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.QftMeasureFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareQftMeasureState (Inst Geo lab kickT kickAct kickWord rail2 lab_rail2 lab_zero)
open HoareQftMeasureLowering (kick kickTrips adderRec)
open HoareQftMeasureSteps (kickFold_rest)
open HoareAddNoCarryLabels (addAct)
open HoareAddNoCarryChain (recsD mem_recsD)
open HoareLoop3Coherent (BrInv keyL)
open HoareLoop1Coherent (trunc trunc_lt brInv_start AdderAdm)

/-! ### The unit with abstract callee commands -/

noncomputable def tripG (Q : Inst) (Ca Cs : BaseCom Q.dim) (u : Nat) : BaseCom Q.dim :=
  Com.useq (kick Q.dim Q.base Q.w Q.gradBase Q.g Q.cb u)
    (Com.useq Ca (Com.useq (kick Q.dim Q.base Q.w Q.gradBase Q.g Q.cb u) Cs))

noncomputable def tripsG (Q : Inst) (Ca Cs : Nat → BaseCom Q.dim) (n : Nat) : BaseCom Q.dim :=
  (List.range n).foldl (fun acc k ↦ Com.useq acc (tripG Q (Ca (1 + k)) (Cs (1 + k)) (1 + k)))
    Com.cskip

noncomputable def commandG (Q : Inst) (Ca Cs : Nat → BaseCom Q.dim) : BaseCom Q.dim :=
  Com.useq (Cs 0) (tripsG Q Ca Cs (Q.w - 1))

/-- the adder records forgotten after `n` trips -/
def Bn (Q : Inst) : Nat → List Nat
  | 0 => []
  | n + 1 => recsD (adderRec Q.w Q.g Q.cb (1 + n)) (Q.g - 2 + 1) ++ Bn Q n

@[simp] theorem Qr_g (Q : Inst) (m : Nat) : (Qr Q m).g = Q.g := rfl
@[simp] theorem Qr_w (Q : Inst) (m : Nat) : (Qr Q m).w = Q.w := rfl
@[simp] theorem Qr_base (Q : Inst) (m : Nat) : (Qr Q m).base = Q.base := rfl
@[simp] theorem Qr_cb (Q : Inst) (m : Nat) : (Qr Q m).cb = Q.cb := rfl
@[simp] theorem Qr_gradBase (Q : Inst) (m : Nat) : (Qr Q m).gradBase = Q.gradBase := rfl
@[simp] theorem Qr_dim (Q : Inst) (m : Nat) : (Qr Q m).dim = Q.dim := rfl

section run
variable (Q : Inst) (G : Geo Q) (α : Nat → ℂ)
include G

theorem mem_Bn (n w : Nat) (hw : w ∈ Bn Q n) :
    Q.cb + Q.w ≤ w ∧ w < adderRec Q.w Q.g Q.cb (1 + n) := by
  have hg := G.g2
  induction n with
  | zero => exact absurd hw List.not_mem_nil
  | succ n ih =>
    rcases List.mem_append.mp hw with h | h
    · have := (mem_recsD _ _ _).mp h
      unfold adderRec at this ⊢
      constructor
      · omega
      · have e : (1 + (n + 1) - 1) * (Q.g - 1) = (1 + n - 1) * (Q.g - 1) + (Q.g - 1) := by
          rw [show 1 + (n + 1) - 1 = (1 + n - 1) + 1 by omega, Nat.succ_mul]
        omega
    · have := ih h
      unfold adderRec at this ⊢
      constructor
      · omega
      · have : (1 + n - 1) * (Q.g - 1) ≤ (1 + (n + 1) - 1) * (Q.g - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega

theorem adm_after_kick (u m : Nat) (hu : 1 ≤ u) (huw : u < Q.w) (hm : m < 2 ^ Q.w) (i : Idx) :
    AdderAdm (Q.g - 2) (adderRec Q.w Q.g Q.cb u) Q.gradBase
      (kickAct Q u (trunc Q.dim (clab Q u m i))) := by
  have hg := G.g2; have hgb := G.grad_sep; have hbc := G.base_cb; have hcd := G.cb_dim
  have htop := adderRec_top Q G u hu huw
  have hge := adderRec_ge Q G u
  have hG' := geo_r Q G m hm
  have hin : adderRec Q.w Q.g Q.cb u + (Q.g - 2 + 1) ≤ Q.cb + (Q.w + (Q.w - 1) * (Q.g - 1)) := by
    unfold adderRec
    have : (u - 1) * (Q.g - 1) + (Q.g - 1) ≤ (Q.w - 1) * (Q.g - 1) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩
  · unfold kickAct
    rw [kickFold_rest Q u _ _ _ (fun m' hm' ↦ by unfold kickT; omega), trunc_lt _ (by omega)]
    unfold clab
    rw [labZ_named _ _ _ _ _ _ _ (by left; simp only [Qr_g, Qr_gradBase]; omega)]
    exact lab_rail2 (Qr Q m) hG' _ _ _ _ j (by simp only [Qr_g]; omega)
  · unfold kickAct
    rw [kickFold_rest Q u _ _ _ (fun m' hm' ↦ by unfold kickT; omega), trunc_lt _ (by omega)]
    unfold clab
    rw [labZ_named _ _ _ _ _ _ _ (by right; right; simp only [Qr_cb, Qr_w, Qr_g]; omega)]
    exact lab_zero (Qr Q m) _ _ _ _ _ (fun j hj ↦ by simp only [Qr_g, Qr_gradBase] at hj ⊢; omega)
      (fun j hj ↦ by simp only [Qr_w, Qr_base] at hj ⊢; omega)
      (fun j hj ↦ by simp only [Qr_cb] at hj ⊢; omega)

/-- Trip `u` moves the canonical family of `u` stages to the pre-stage family. -/
theorem trip_step (u : Nat) (hu : 1 ≤ u) (huw : u < Q.w)
    (B : List Nat) (hB : ∀ w ∈ B, Q.cb + Q.w ≤ w ∧ w < adderRec Q.w Q.g Q.cb u)
    (C : BaseCom Q.dim) (R : AdderRows Q u C) (rho : DensityMat Q.dim)
    (I : BrInv (Wr Q u) B (SS Q u) (camp Q α u) (clab Q u) rho) :
    BrInv (Wr Q u) (recsD (adderRec Q.w Q.g Q.cb u) (Q.g - 2 + 1) ++ B) (SS Q u) (pamp Q α u)
      (clab Q u) (c_eval (kick Q.dim Q.base Q.w Q.gradBase Q.g Q.cb u)
        (c_eval C (c_eval (kick Q.dim Q.base Q.w Q.gradBase Q.g Q.cb u) rho))) := by
  have htop := adderRec_top Q G u hu huw
  have hge := adderRec_ge Q G u
  have hB1 : ∀ w ∈ B, Q.cb + Q.w ≤ w ∧ w < Q.dim :=
    fun w hw ↦ ⟨(hB w hw).1, by have := (hB w hw).2; omega⟩
  have I1 := kick_step Q G u huw B hB1 (SS Q u) (camp Q α u) (clab Q u) rho I
  have I2 := adder_step Q G u hu huw B hB C R (SS Q u) (camp Q α u) _ _ I1
    (fun m hm i _ ↦ adm_after_kick Q G u m hu huw
      (lt_of_lt_of_le (by rwa [Wr_length] at hm) (Nat.pow_le_pow_right (by decide) huw.le)) i)
  have hB2 : ∀ w ∈ recsD (adderRec Q.w Q.g Q.cb u) (Q.g - 2 + 1) ++ B,
      Q.cb + Q.w ≤ w ∧ w < Q.dim := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · have := (mem_recsD _ _ _).mp h; constructor <;> omega
    · exact hB1 w h
  have I3 := kick_step Q G u huw _ hB2 (SS Q u) (camp Q α u) _ _ I2
  refine brInv_family I3 (fun m hm ↦ ?_)
    (fun m hm i _ ↦ keyL_clab Q G u m i huw.le (by rwa [Wr_length] at hm))
  rw [Wr_length] at hm
  have hmw : m < 2 ^ Q.w := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) huw.le)
  rw [FormalRV.QParamSpec.BasisTransport.superOf_eq_ket,
    FormalRV.QParamSpec.BasisTransport.superOf_eq_ket]
  have hv : ∑ i ∈ SS Q u, camp Q α u m i • f_to_vec Q.dim (kickAct Q u (trunc Q.dim
        (addAct Q.gradBase (Q.g - 2) (trunc Q.dim (kickAct Q u (trunc Q.dim (clab Q u m i))))))) =
      ∑ i ∈ SS Q u, pamp Q α u m i • f_to_vec Q.dim (clab Q u m i) := by
    rw [sum_SS, sum_SS]
    refine Finset.sum_congr rfl (fun z _ ↦ Finset.sum_congr rfl (fun s _ ↦
      Finset.sum_congr rfl (fun x _ ↦ ?_)))
    have e := reindex_core Q u m s x z (α (z + 2 ^ Q.dim * s))
    refine Eq.trans (Finset.sum_congr rfl (fun k _ ↦ ?_)) (e.trans rfl)
    rw [trip_labels_clab Q G u m huw hmw (z, s, x, k)]
    rfl
  rw [hv]

/-- the invariant after the first stage and `n` trips -/
theorem run_trips (Ca Cs : Nat → BaseCom Q.dim)
    (hA : ∀ u, 1 ≤ u → u < Q.w → AdderRows Q u (Ca u))
    (hS : ∀ u, u < Q.w → StageRows Q u (Cs u)) (rho : DensityMat Q.dim)
    (I0 : BrInv (Wr Q 1) [] (SS Q 1) (camp Q α 1) (clab Q 1) rho) :
    ∀ n, n + 1 ≤ Q.w →
      BrInv (Wr Q (n + 1)) (Bn Q n) (SS Q (n + 1)) (camp Q α (n + 1)) (clab Q (n + 1))
        (c_eval (tripsG Q Ca Cs n) rho)
  | 0, _ => I0
  | n + 1, hn => by
    have ih := run_trips Ca Cs hA hS rho I0 n (by omega)
    have hcd := G.cb_dim
    unfold tripsG
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, c_eval_useq]
    unfold tripG
    simp only [c_eval_useq]
    have hB : ∀ w ∈ Bn Q n, Q.cb + Q.w ≤ w ∧ w < adderRec Q.w Q.g Q.cb (1 + n) :=
      fun w hw ↦ mem_Bn Q G n w hw
    have I1 := trip_step Q G α (1 + n) (by omega) (by omega) (Bn Q n) hB (Ca (1 + n))
      (hA (1 + n) (by omega) (by omega)) _ (by rw [show 1 + n = n + 1 by omega]; exact ih)
    have htop := adderRec_top Q G (1 + n) (by omega) (by omega)
    have I2 := stage_step Q G α (1 + n) (by omega) _ (fun w hw ↦ by
        rcases List.mem_append.mp hw with h | h
        · have := (mem_recsD _ _ _).mp h
          have := adderRec_ge Q G (1 + n)
          constructor <;> omega
        · have := hB w h; constructor <;> omega)
      (Cs (1 + n)) (hS (1 + n) (by omega)) _ I1
    rw [show 1 + n + 1 = n + 1 + 1 by omega] at I2
    exact I2

/-- The whole unit: from the canonical family of no stage to that of `w` stages. -/
theorem run (Ca Cs : Nat → BaseCom Q.dim)
    (hA : ∀ u, 1 ≤ u → u < Q.w → AdderRows Q u (Ca u))
    (hS : ∀ u, u < Q.w → StageRows Q u (Cs u)) (rho : DensityMat Q.dim)
    (hpos : rho.PosSemidef)
    (h0 : rho = superOf Q.dim (SS Q 0) (pamp Q α 0 0) (clab Q 0 0)) :
    BrInv (Wr Q Q.w) (Bn Q (Q.w - 1)) (SS Q Q.w) (camp Q α Q.w) (clab Q Q.w)
      (c_eval (commandG Q Ca Cs) rho) := by
  have hw := G.w_pos
  have hst := brInv_start (dim := Q.dim) [] (SS Q 0) (pamp Q α 0 0) (clab Q 0 0) rho hpos
    (by rw [h0])
  have I00 : BrInv (Wr Q 0) [] (SS Q 0) (pamp Q α 0) (clab Q 0) rho :=
    FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr (W := Wr Q 0) hst (fun w hw ↦ absurd hw List.not_mem_nil)
      (fun m hm x _ ↦ by
        have : m = 0 := by simpa [Wr] using! hm
        subst this; rfl)
      (fun m hm x _ q _ ↦ by
        have : m = 0 := by simpa [Wr] using! hm
        subst this; rfl)
  have I0 := stage_step Q G α 0 hw [] (fun w hw ↦ absurd hw List.not_mem_nil) (Cs 0)
    (hS 0 hw) rho I00
  have I := run_trips Q G α Ca Cs hA hS _ I0 (Q.w - 1) (by omega)
  rw [show Q.w - 1 + 1 = Q.w by omega] at I
  unfold commandG
  rw [c_eval_useq]
  exact I

end run

#verify_clean trip_step
#verify_clean run_trips
#verify_clean run

end FormalRV.Audit.Gidney2025.QftMeasureFramed
