import FormalRV.Audit.AliceBob.Semantic.Clean.Loop1

/-!
# Clean targets in `AliceBob.prog`: the third loop

The coarse contracts of `gLoop3Step` (`gLoop3Step_clean`: two address windows, the power product on
the doubled band, the table's column added modulo into the helper register, its measurement, the
release, the conditional add-back that records its wrap in a slot from `recBase` on), of one round
of `gLoop3` (`gLoop3_round`: `W3b` steps, the swap into the result register and the measurement of
the helper register) and of `gLoop3` (`gLoop3_clean`), which `Clean/OnePrime` consumes.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.AliceBob.Semantic.Clean

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.AliceBob.Compilation

variable {ae : ArrEnv} {dim : Nat}

set_option maxHeartbeats 300000 in
/-- **`gLoop3Step`**: from a start with its lanes and its window of `2^(2 w3) - 2 w3 + 3 ell`
records at `0`, a step ends in the coarse state over that window, with its wrap record in slot `rs`
from `recBase` on. -/
theorem gLoop3Step_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (rs cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ : GExpr) (he₁ : e₁.eval env ae = L.w3)
    (he₂ : e₂.eval env ae = L.ell) (he₆ : e₆.eval env ae = L.addrBase)
    (he₇ : e₇.eval env ae = L.ppBase) (he₈ : e₈.eval env ae = L.helpBase)
    (he₁₂ : e₁₂.eval env ae = rs) (he₁₃ : e₁₃.eval env ae = cb) (hrs : L.recBase ≤ rs)
    (hcb : L.top ≤ cb) (hcbe : cb + (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) ≤ L.recBase)
    (K : Know) (hK : ZeroOn K (L.W cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell)))) :
    CleanJ abSourceGadgets ae dim env 0 K
      (.call "gLoop3Step" [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell)))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  obtain ⟨hcl, hclD, hf, hell, hdlog, hacc, hres, hhelp, haddr, hpp', hrec, hw1', hw3, hw4, ha1,
    ha3, ha4, hp1, hp3, hp4, hres3, hres4, -⟩ := hL
  have hpw := Nat.one_le_two_pow (n := 2 * L.w3)
  have hpw2 : 2 * L.w3 < 2 ^ (2 * L.w3) := Nat.lt_two_pow_self
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.weaken (K := K.coarse L.top L.Z (L.R cb cb)) ?_ (Know.coarse_le_self hZ)
    (Know.Le.refl _)
  have hZ0 : ZeroOn (K.coarse L.top L.Z (L.R cb cb))
      (fun w ↦ L.Z w || decide (cb ≤ w ∧ w < cb + (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell))) :=
    zeroOn_coarse (zeroOn_mono hK (by lay_tac)) (by lay_tac)
  have hA0 : Agree L.top (L.R cb (cb + 2 * L.ell + 1 + (2 ^ (2 * L.w3) - 2 * L.w3 - 1))) K
      (K.coarse L.top L.Z (L.R cb cb)) := (Agree.coarse K (by lay_tac)).mono (by lay_tac)
  -- the address register gets the two windows
  refine CleanJ.seq (CleanJ.weaken (cxCascade_clean _ 0 L.w3 1 (L.addrBase + L.w3) _ _ _ _ _
      (by ev_simp [he₁]) (by ev_simp) (by ev_simp [he₁, he₆]) (Or.inl rfl) _) (Know.Le.refl _)
      (K₁ := (K.coarse L.top L.Z (L.R cb cb)).forget
        (fun w ↦ decide (L.addrBase ≤ w ∧ w < L.ppBase)))
      (Know.forget_mono (by intro w hw; simp only [decide_eq_true_eq] at hw ⊢; omega))) ?_
  refine CleanJ.seq (CleanJ.weaken (cxCascade_clean _ 0 L.w3 1 L.addrBase _ _ _ _ _
      (by ev_simp [he₁]) (by ev_simp) (by ev_simp [he₆]) (Or.inl rfl) _) (Know.Le.refl _)
      (K₁ := (K.coarse L.top L.Z (L.R cb cb)).forget
        (fun w ↦ decide (L.addrBase ≤ w ∧ w < L.ppBase)))
      (by
        refine ⟨fun w c hw ↦ ?_, fun x y hx ↦ ?_⟩
        · obtain ⟨h1, h2⟩ := Know.forget_bits.mp hw
          exact Know.forget_bits.mpr ⟨by simp only [decide_eq_false_iff_not] at h1 ⊢; omega, hw⟩
        · obtain ⟨h1, h2, h3⟩ := Know.forget_pars.mp hx
          exact Know.forget_pars.mpr ⟨by simp only [decide_eq_false_iff_not] at h1 ⊢; omega,
            by simp only [decide_eq_false_iff_not] at h2 ⊢; omega, hx⟩)) ?_
  -- the power product
  refine CleanJ.seq (powerProduct_core _ 0 (2 * L.w3) L.addrBase L.ppBase _ _ _
    (by ev_simp [he₁]) (by ev_simp [he₆]) (by ev_simp [he₇]) (by omega) (by omega) _
    (((K.coarse L.top L.Z (L.R cb cb)).forget
      (fun w ↦ decide (L.addrBase ≤ w ∧ w < L.ppBase))).forget
      (fun w ↦ decide (0 + L.ppBase ≤ w ∧ w < 0 + L.ppBase + 2 ^ (2 * L.w3)))).pars
    (zeroOn_forget (zeroOn_mono hZ0 (by lay_tac)) (by lay_tac))
    (fun x y hx ↦ by
      obtain ⟨h1, h2, h3⟩ := Know.forget_pars.mp hx
      simp only [decide_eq_false_iff_not] at h1 h2
      exact ⟨h3, h1, h2⟩)) ?_
  -- the table: `CNOT`s from the band onto the helper register
  refine CleanJ.seq (CleanJ.weaken (CleanJ.loop_const (fun S hS ↦ CleanJ.loop_const
    (fun jo hjo ↦ CleanJ.ite (by
      split
      · refine CleanJ.CX_forget ?_
        ev_simp [he₂, he₈] at hjo ⊢
        simp only [decide_eq_true_eq]; omega
      · exact CleanJ.skip (Know.Le.refl _)))))
    (Know.forget_le (F := fun w ↦ decide (L.helpBase ≤ w ∧ w < L.helpBase + 3 * (L.ell + 1) ∧
      (w - L.helpBase) % 3 = 0)) _) (Know.Le.refl _)) ?_
  -- the modular addition into the helper register
  refine CleanJ.seq (CleanJ.embed (modAddSub_clean _ _ L.ell cb _ _ (by ev_simp [he₂])
    (by ev_simp [he₁₃]) (by ev_simp [he₈]; omega) _ ?hadd)) ?_
  case hadd =>
    refine zeroOn_forget (zeroOn_ppSt (zeroOn_forget (zeroOn_mono hZ0 ?_) ?_) hpw ?_) ?_
    all_goals (ev_simp [he₈]; lay_tac)
  -- the measurements of the helper register's other lanes
  refine CleanJ.seq (mxDescending_clean _ 0 (L.ell + 1) L.helpBase (cb + L.ell) _ _ _ _
    (by ev_simp [he₂]) (by ev_simp [he₈]) (by ev_simp) (by ev_simp [he₂, he₁₃]) _) ?_
  -- the phase fix-ups on the band
  refine CleanJ.seq (CleanJ.loop_const (fun b hb ↦ CleanJ.cifK (CleanJ.loop_const (fun S hS ↦
    CleanJ.ite (by
      split
      · exact CleanJ.Rz (Know.Le.refl _)
      · exact CleanJ.skip (Know.Le.refl _)))) (Know.Le.refl _) (Know.Le.refl _))) ?_
  -- the lanes nothing here touches
  have hU : ZeroOn (K.coarse L.top L.Z (L.R cb cb))
      (fun w ↦ decide ((L.dlogBase ≤ w ∧ w < L.dlogBase + 3 * (L.D - 1) ∧
        (w - L.dlogBase) % 3 = 2) ∨
        (L.accBase ≤ w ∧ w < L.accBase + 3 * (L.f + 1) ∧ (w - L.accBase) % 3 = 2) ∨
        w = L.helpBase + 3 * L.ell + 2 ∨ (L.ppBase + 2 ^ (2 * L.w3) ≤ w ∧ w < L.top))) :=
    zeroOn_mono zeroOn_coarse_lanes (by lay_tac)
  -- the release of the band, after which the state is coarse again
  refine CleanJ.seq (CleanJ.weaken (release_clean _ 0 (2 * L.w3) L.addrBase L.ppBase
    (cb + 2 * L.ell + 1) _ _ _ _ (by ev_simp [he₁]) (by ev_simp [he₆]) (by ev_simp [he₇])
    (by ev_simp [he₂, he₁₃]) (by omega) (by omega) (by omega) _ ?hB ?hpow ?hrec)
    (Know.Le.refl _) (K₁ := K.coarse L.top L.Z
      (L.R cb (cb + 2 * L.ell + 1 + (2 ^ (2 * L.w3) - 2 * L.w3 - 1))))
    (Know.coarse_le_of ?hZr ?hAr)) ?_
  case hB =>
    refine Know.bits_forget (Know.bits_zeroOn (Know.bits_forget (Know.bits_forget ppSt_bits_base
      ?_) ?_) ?_) ?_
    all_goals (ev_simp [he₈]; simp only [decide_eq_false_iff_not, not_or, not_and, not_lt]; omega)
  case hpow =>
    intro j' hj'
    have := Nat.one_le_two_pow (n := j')
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hj'
    refine Know.pars_forget ?_ ?_ ?_
    · rw [Know.zeroOn_pars]
      refine Know.pars_forget (Know.pars_forget ?_ ?_ ?_) ?_ ?_
      · rw [ppSt_pars]; exact powPars_at hj'
      all_goals (ev_simp [he₈]; simp only [decide_eq_false_iff_not, not_or, not_and, not_lt]; omega)
    all_goals (ev_simp [he₈]; simp only [decide_eq_false_iff_not, not_or, not_and, not_lt]; omega)
  case hrec =>
    refine zeroOn_forget (zeroOn_zeroOn (zeroOn_forget (zeroOn_forget (zeroOn_ppSt (zeroOn_forget
      (zeroOn_mono hZ0 ?_) ?_) hpw ?_) ?_) ?_) (fun w hw ↦ Or.inr hw)) ?_
    all_goals (ev_simp [he₈]; lay_tac)
  case hZr =>
    refine zeroOn_zeroOn (Z₁ := fun w ↦ decide ((L.dlogBase ≤ w ∧
      w < L.dlogBase + 3 * (L.D - 1) ∧ (w - L.dlogBase) % 3 = 2) ∨ (L.accBase ≤ w ∧
      w < L.accBase + 3 * (L.f + 1) ∧ (w - L.accBase) % 3 = 2) ∨ (L.helpBase ≤ w ∧
      w < L.helpBase + 3 * (L.ell + 1) ∧ (w - L.helpBase) % 3 = 2) ∨
      (L.ppBase + 2 ^ (2 * L.w3) ≤ w ∧ w < L.top))) ?_ ?_
    · refine zeroOn_forget (zeroOn_forget ?_ ?_) ?_
      · refine zeroOn_zeroOn (Z₁ := fun w ↦ decide ((L.dlogBase ≤ w ∧
          w < L.dlogBase + 3 * (L.D - 1) ∧ (w - L.dlogBase) % 3 = 2) ∨
          (L.accBase ≤ w ∧ w < L.accBase + 3 * (L.f + 1) ∧ (w - L.accBase) % 3 = 2) ∨
          w = L.helpBase + 3 * L.ell + 2 ∨ (L.ppBase + 2 ^ (2 * L.w3) ≤ w ∧ w < L.top))) ?_ ?_
        · refine zeroOn_forget (zeroOn_forget (zeroOn_ppSt (zeroOn_forget hU ?_) hpw ?_) ?_) ?_
          all_goals (ev_simp [he₈]; lay_tac)
        all_goals (ev_simp [he₈]; lay_tac)
      all_goals (ev_simp [he₈]; lay_tac)
    all_goals (ev_simp [he₈]; lay_tac)
  case hAr =>
    refine Agree.zeroOn (Agree.forget (Agree.forget (Agree.zeroOn (Agree.forget
      (Agree.forget (Agree.ppSt (hA0.forget ?_) (by omega)) ?_) ?_) ?_) ?_) ?_) ?_
    all_goals (ev_simp [he₈]; lay_tac)
  -- the conditional add-back, which records the wrap in the slot `rs`
  refine CleanJ.seq (CleanJ.embed (CleanJ.weaken (modAddBackRec_clean _ _ L.ell
    (cb + 2 * L.ell + 1 + (2 ^ (2 * L.w3) - 2 * L.w3 - 1)) rs _ _ _ _ (by ev_simp [he₂])
    (by ev_simp [he₁, he₂, he₁₂, he₁₃]; omega) (by ev_simp [he₁, he₂, he₁₃]; omega)
    (by ev_simp [he₈]; omega) _ ?hmab) (Know.Le.refl _)
    (K₁ := K.coarse L.top L.Z (L.R cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell))))
    (Know.coarse_step (R₂ := L.R (cb + 2 * L.ell + 1 + (2 ^ (2 * L.w3) - 2 * L.w3 - 1))
      (cb + (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell))) ?_ ?_ ?_ ?_))) ?_
  case hmab =>
    refine zeroOn_coarse (R' := fun w ↦ decide (cb + 2 * L.ell + 1 + (2 ^ (2 * L.w3) -
      2 * L.w3 - 1) ≤ w ∧ w < cb + (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell)))
      (zeroOn_mono hK ?_) ?_ |> fun h ↦ zeroOn_mono h ?_
    all_goals (ev_simp [he₈]; lay_tac)
  rotate_left 4
  -- the address register is cleared
  refine CleanJ.seq (CleanJ.weaken (cxCascade_clean _ 0 L.w3 1 L.addrBase _ _ _ _ _
      (by ev_simp [he₁]) (by ev_simp) (by ev_simp [he₆]) (Or.inl rfl) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell))))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) ?_ ?_ ?_)) ?_
  rotate_left 3
  refine CleanJ.weaken (cxCascade_clean _ 0 L.w3 1 (L.addrBase + L.w3) _ _ _ _ _
      (by ev_simp [he₁]) (by ev_simp) (by ev_simp [he₁, he₆]) (Or.inl rfl) _) (Know.Le.refl _)
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) ?_ ?_ ?_)
  all_goals (ev_simp [he₈]; lay_tac)

set_option maxHeartbeats 400000 in
/-- One round of `gLoop3` (`hb` names the loop's body `b`): `W3b` steps, the swap of the result and
the measurement of the helper register. -/
theorem gLoop3_round (L : Lay) (hL : L.Ok) (K : Know) (rb cb j' : Nat) (envj : VarEnv)
    (b : Circ) (hb : ∀ d, GadgetEnv.find abSourceGadgets "gLoop3" = some d → ∃ x y z u,
      d.body = .seq x (.seq y (.seq z (.seq (.forRange "j" (.lit 2) (.var "W3a") b) u))))
    (hj : (GExpr.var "j").eval envj ae = 2 + j') (hw3 : (GExpr.var "w3").eval envj ae = L.w3)
    (hW3b : (GExpr.var "W3b").eval envj ae = L.W3b) (hell : (GExpr.var "ell").eval envj ae = L.ell)
    (hrs : (GExpr.var "resBase").eval envj ae = L.resBase)
    (had : (GExpr.var "addrBase").eval envj ae = L.addrBase)
    (hpp : (GExpr.var "ppBase").eval envj ae = L.ppBase)
    (hhp : (GExpr.var "helpBase").eval envj ae = L.helpBase)
    (hrbe : (GExpr.var "recBase").eval envj ae = rb) (hc : (GExpr.var "cb").eval envj ae = cb)
    (hj' : j' < L.W3a - 2) (hrb : L.recBase ≤ rb) (hcb : L.top ≤ cb)
    (hcbe : cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) -
      2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) ≤ L.recBase)
    (hK : ZeroOn K (L.W cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
      (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1)))) :
    CleanJ abSourceGadgets ae dim envj 0
      (K.coarse L.top L.Z (L.R cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + j' * (L.W3b *
        (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1)))) b
      (K.coarse L.top L.Z (L.R cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + (j' + 1) * (L.W3b *
        (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1)))) := by
  obtain ⟨x, y, z, u, h⟩ := hb _ rfl
  simp only [Circ.seq.injEq, Circ.forRange.injEq] at h
  obtain ⟨-, -, -, ⟨-, -, -, rfl⟩, -⟩ := h
  ev_simp at hj hw3 hW3b hell hrs had hpp hhp hrbe hc
  have hL' := hL
  obtain ⟨hcl, hclD, hf, hell', hdlog, hacc, hres, hhelp, haddr, hpp', hrec, hw1', hw3', hw4, ha1,
    ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  have hpw2 : 2 * L.w3 < 2 ^ (2 * L.w3) := Nat.lt_two_pow_self
  have hY1 : (j' + 1) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) =
      j' * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) +
      (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) := Nat.succ_mul _ _
  have hY2 : (j' + 1) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) ≤
      (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  refine CleanJ.seq (CleanJ.forRange_le (fun k ↦ K.coarse L.top L.Z (L.R cb
      (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + j' * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 +
      3 * L.ell) + L.ell + 1) + k * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell))))
      (fun k hk ↦ ?_) (Know.coarse_mono (by lay_tac)) (Know.Le.refl _)) ?_
  · ev_simp [hW3b] at hk
    have hZ1 : (k + 1) * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) =
        k * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) :=
      Nat.succ_mul _ _
    have hZ2 : (k + 1) * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) ≤
        L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) := Nat.mul_le_mul_right _ (by omega)
    refine CleanJ.weaken (gLoop3Step_clean L hL' _ (rb + j' * L.W3b + k)
      (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + j' * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 +
      3 * L.ell) + L.ell + 1) + k * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell))
      _ _ _ _ _ _ _ _ _ _ _ _ _ (by ev_simp [hw3]) (by ev_simp [hell]) (by ev_simp [had])
      (by ev_simp [hpp]) (by ev_simp [hhp])
      (by ev_simp [hW3b, hrbe, hj]; simp only [Nat.add_sub_cancel_left])
      (by ev_simp [hw3, hW3b, hell, hc, hj]; simp only [Nat.add_sub_cancel_left]; omega)
      (by omega) (by omega) (by omega) _ ?hstep) (Know.Le.refl _)
      ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))
    case hstep =>
      exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (cb + (2 ^ (2 * L.w3) -
        2 * L.w3 - 1) + j' * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) +
        k * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) ≤ w ∧ w < cb + (2 ^ (2 * L.w3) -
        2 * L.w3 - 1) + j' * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) +
        (k + 1) * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell)))
        (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  -- the swap of the result into the helper register, and its measurement
  ev_simp [hW3b]
  refine CleanJ.seq (CleanJ.weaken (accYSwapG_clean _ 0 (L.ell + 1) (L.resBase + 1)
      (L.helpBase + 1) _ _ _ _ _ (by ev_simp [hell]) (by ev_simp [hrs]) (by ev_simp)
      (by ev_simp [hhp]) (by ev_simp) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + j' * (L.W3b *
        (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.W3b * (2 ^ (2 * L.w3) -
        2 * L.w3 + 3 * L.ell))))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by lay_tac) (by lay_tac))) ?_
  refine CleanJ.weaken (mxDescending_clean _ 0 (L.ell + 1) (L.helpBase + 1)
      (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + j' * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 +
      3 * L.ell) + L.ell + 1) + L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell)) _ _ _ _
      (by ev_simp [hell]) (by ev_simp [hhp]) (by ev_simp)
      (by ev_simp [hw3, hW3b, hell, hc, hj]; simp only [Nat.add_sub_cancel_left]; omega) _)
      (Know.Le.refl _) (Know.coarse_step_forget (R₂ := L.R (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1) +
        j' * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.W3b *
        (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell)) (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1) +
        (j' + 1) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1)))
        (by lay_tac) (by lay_tac) (by lay_tac))

/-- **`gLoop3`**: from a start with its lanes and its window of records at `0`, the first lookup and
`W3a - 2` rounds end in the coarse state over that window. -/
theorem gLoop3_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (rb cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ : GExpr) (he₁ : e₁.eval env ae = L.w3)
    (he₂ : e₂.eval env ae = L.W3a) (he₃ : e₃.eval env ae = L.W3b) (he₄ : e₄.eval env ae = L.ell)
    (he₇ : e₇.eval env ae = L.resBase)
    (he₈ : e₈.eval env ae = L.addrBase) (he₉ : e₉.eval env ae = L.ppBase)
    (he₁₀ : e₁₀.eval env ae = L.helpBase) (he₁₂ : e₁₂.eval env ae = rb)
    (he₁₃ : e₁₃.eval env ae = cb) (hrb : L.recBase ≤ rb) (hcb : L.top ≤ cb)
    (hcbe : cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) -
      2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1) ≤ L.recBase) (K : Know)
    (hK : ZeroOn K (L.W cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
      (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1)))) :
    CleanJ abSourceGadgets ae dim env 0 K
      (.call "gLoop3" [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) *
        (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1) + L.ell + 1)))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  have hL' := hL
  obtain ⟨hcl, hclD, hf, hell, hdlog, hacc, hres, hhelp, haddr, hpp', hrec, hw1', hw3, hw4, ha1,
    ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  have hpw2 : 2 * L.w3 < 2 ^ (2 * L.w3) := Nat.lt_two_pow_self
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  intro d hd
  have hbody := hd
  simp only [abSourceGadgets, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  refine CleanJ.weaken (K := K.coarse L.top L.Z (L.R cb cb)) ?_ (Know.coarse_le_self hZ)
    (Know.Le.refl _)
  -- the dlog window into the address register, the first lookup, and its undoing
  refine CleanJ.seq (CleanJ.weaken (cxCascade_clean _ 0 (2 * L.w3) 1 L.addrBase _ _ _ _ _
      (by ev_simp [he₁]) (by ev_simp) (by ev_simp [he₈]) (Or.inl rfl) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb cb))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by ev_simp; lay_tac)
        (by ev_simp; lay_tac))) ?_
  refine CleanJ.seq (CleanJ.weaken (lookupPP_clean _ 0 (2 * L.w3) (L.ell + 1) L.addrBase
      L.ppBase (L.resBase + 1) cb _ _ _ _ _ _ _ _ (by ev_simp [he₁]) (by ev_simp [he₄])
      (by ev_simp [he₈]) (by ev_simp [he₉]) (by ev_simp [he₇]) (by ev_simp) (by ev_simp [he₁₃])
      (by omega) (by omega) (by omega) (by omega) _ ?hlk) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1))))
      (Know.coarse_step (R₂ := L.R cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1))) (by lay_tac)
        (by lay_tac) (by lay_tac) (by lay_tac))) ?_
  case hlk =>
    exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (cb ≤ w ∧ w < cb +
      (2 ^ (2 * L.w3) - 2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 +
      3 * L.ell) + L.ell + 1) + L.ell + 1))) (zeroOn_mono hK (by lay_tac)) (by lay_tac))
      (by lay_tac)
  refine CleanJ.seq (CleanJ.weaken (cxCascade_clean _ 0 (2 * L.w3) 1 L.addrBase _ _ _ _ _
      (by ev_simp [he₁]) (by ev_simp) (by ev_simp [he₈]) (Or.inl rfl) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1))))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by ev_simp; lay_tac)
        (by ev_simp; lay_tac))) ?_
  -- the rounds `2 ≤ j < W3a`
  refine CleanJ.seq (K₁ := K.coarse L.top L.Z (L.R cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1) +
      (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1))))
    (CleanJ.forRange_le (fun j' ↦ K.coarse L.top L.Z (L.R cb
      (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + j' * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 +
      3 * L.ell) + L.ell + 1)))) (fun j' hj' ↦ ?_) (Know.coarse_mono (by lay_tac)) ?_) ?_
  · ev_simp [he₂] at hj'
    exact gLoop3_round L hL' K rb cb j' _ _ (fun d hd ↦ by rw [hbody] at hd; cases hd; exact ⟨_, _, _, _, rfl⟩)
      (by ev_simp) (by ev_simp [he₁]) (by ev_simp [he₃]) (by ev_simp [he₄])
      (by ev_simp [he₇]) (by ev_simp [he₈]) (by ev_simp [he₉]) (by ev_simp [he₁₀])
      (by ev_simp [he₁₂]) (by ev_simp [he₁₃]) hj' hrb hcb hcbe hK
  · ev_simp [he₂]
    exact Know.Le.refl _
  -- the final measurement of the helper register's data lanes
  refine CleanJ.weaken (mzDescending_clean _ 0 (L.ell + 1) (L.helpBase + 1)
      (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) -
      2 * L.w3 + 3 * L.ell) + L.ell + 1)) _ _ _ _ (by ev_simp [he₄]) (by ev_simp [he₁₀])
      (by ev_simp) (by ev_simp [he₁, he₂, he₃, he₄, he₁₃]; omega) _) (Know.Le.refl _)
      (Know.coarse_step_forget (R₂ := L.R (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + (L.W3a - 2) *
        (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell + 1)) (cb + (2 ^ (2 * L.w3) -
        2 * L.w3 - 1 + (L.W3a - 2) * (L.W3b * (2 ^ (2 * L.w3) - 2 * L.w3 + 3 * L.ell) + L.ell +
        1) + L.ell + 1))) (by lay_tac) (by lay_tac) (by lay_tac))

#verify_clean gLoop3Step_clean
#verify_clean gLoop3_round
#verify_clean gLoop3_clean

end FormalRV.Audit.AliceBob.Semantic.Clean
