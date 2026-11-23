import FormalRV.Audit.AliceBob.Semantic.Clean.Frame

/-!
# Clean targets in `AliceBob.prog`: the first loop

The coarse contract of `gLoop1` (`gLoop1_clean`): each of its `W1` iterations (`gLoop1_step`) loads
an exponent window into the address register, runs the power product on the band, adds the table's
column into the dlog register, measures the column out, releases the band and clears the address
register.  Inside an iteration the state is tracked against its start (`ZeroOn`, `Agree`): the
band's entries `ppBase + 2^j` agree with the address wires from the power product to the release.
`Clean/OnePrime` and `Clean/Tail` consume `gLoop1_clean`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.AliceBob.Semantic.Clean

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.AliceBob.Compilation

variable {ae : ArrEnv} {dim : Nat}

set_option maxHeartbeats 300000 in
/-- One iteration of `gLoop1` (`hb` names the loop's body `b`), in the iteration's window of
records. -/
theorem gLoop1_step (L : Lay) (hL : L.Ok) (K : Know) (cb j : Nat) (envj : VarEnv) (b : Circ)
    (hb : ∀ d, GadgetEnv.find abSourceGadgets "gLoop1" = some d →
      d.body = .forRange "j" (.lit 0) (.var "W1") b)
    (hj : (GExpr.var "j").eval envj ae = j) (hw1 : (GExpr.var "w1").eval envj ae = L.w1)
    (hD : (GExpr.var "D").eval envj ae = L.D)
    (hdl : (GExpr.var "dlogBase").eval envj ae = L.dlogBase)
    (had : (GExpr.var "addrBase").eval envj ae = L.addrBase)
    (hpp : (GExpr.var "ppBase").eval envj ae = L.ppBase) (hc : (GExpr.var "cb").eval envj ae = cb)
    (hjW : j < L.W1) (hcb : L.top ≤ cb)
    (hcbe : cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) ≤ L.recBase)
    (hK : ZeroOn K (L.W cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2)))) :
    CleanJ abSourceGadgets ae dim envj 0
      (K.coarse L.top L.Z (L.R cb (cb + j * (2 ^ L.w1 - L.w1 + 2 * L.D - 2)))) b
      (K.coarse L.top L.Z (L.R cb (cb + (j + 1) * (2 ^ L.w1 - L.w1 + 2 * L.D - 2)))) := by
  have h := hb _ rfl
  simp only [Circ.forRange.injEq, true_and] at h
  subst h
  ev_simp at hj hw1 hD hdl had hpp hc
  obtain ⟨hcl, hclD, hf, hell, hdlog, hacc, hres, hhelp, haddr, hpp', hrec, hw1', hw3, hw4, ha1,
    ha3, ha4, hp1, hp3, hp4, hres3, hres4, -⟩ := hL
  have hs : (j + 1) * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) =
      j * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + (2 ^ L.w1 - L.w1 + 2 * L.D - 2) := Nat.succ_mul _ _
  have hj1 : (j + 1) * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) ≤
      L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) := Nat.mul_le_mul_right _ (by omega)
  have hX : 2 ^ L.w1 - L.w1 + 2 * L.D - 2 = (L.D - 1) + L.D + (2 ^ L.w1 - L.w1 - 1) := by
    have := Nat.lt_two_pow_self (n := L.w1); omega
  have hpw := Nat.one_le_two_pow (n := L.w1)
  -- the state at the start: its lanes and the iteration's records at `0`
  have hZ0 : ZeroOn (K.coarse L.top L.Z (L.R cb (cb + j * (2 ^ L.w1 - L.w1 + 2 * L.D - 2))))
      (fun w ↦ L.Z w || decide (cb + j * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) ≤ w ∧
        w < cb + (j + 1) * (2 ^ L.w1 - L.w1 + 2 * L.D - 2))) :=
    zeroOn_coarse (zeroOn_mono hK (by lay_tac)) (by lay_tac)
  have hA0 : Agree L.top (L.R cb (cb + (j + 1) * (2 ^ L.w1 - L.w1 + 2 * L.D - 2))) K
      (K.coarse L.top L.Z (L.R cb (cb + j * (2 ^ L.w1 - L.w1 + 2 * L.D - 2)))) :=
    (Agree.coarse K (by lay_tac)).mono (by lay_tac)
  -- the address register gets the exponent window
  have hn : (FormalRV.Symbolic.NExpr.ifLt (.var "w1") ((FormalRV.Symbolic.NExpr.var "m").sub
      ((FormalRV.Symbolic.NExpr.var "j").mul (.var "w1"))) (.var "w1")
      ((FormalRV.Symbolic.NExpr.var "m").sub ((FormalRV.Symbolic.NExpr.var "j").mul
      (.var "w1")))).eval envj ae ≤ L.w1 := by
    ev_simp [hw1]
    split <;> omega
  obtain ⟨cnt, hcnt⟩ : ∃ cnt, (FormalRV.Symbolic.NExpr.ifLt (.var "w1")
      ((FormalRV.Symbolic.NExpr.var "m").sub ((FormalRV.Symbolic.NExpr.var "j").mul (.var "w1")))
      (.var "w1") ((FormalRV.Symbolic.NExpr.var "m").sub ((FormalRV.Symbolic.NExpr.var "j").mul
      (.var "w1")))).eval envj ae = cnt := ⟨_, rfl⟩
  rw [hcnt] at hn
  refine CleanJ.seq (CleanJ.weaken (cxCascade_clean _ 0 cnt 1 L.addrBase _ _ _ _ _ hcnt
      (by ev_simp) (by ev_simp [had]) (Or.inl rfl) _) (Know.Le.refl _)
      (K₁ := (K.coarse L.top L.Z (L.R cb (cb + j * (2 ^ L.w1 - L.w1 + 2 * L.D - 2)))).forget
        (fun w ↦ decide (L.addrBase ≤ w ∧ w < L.ppBase)))
      (Know.forget_mono (by intro w hw; simp only [decide_eq_true_eq] at hw ⊢; omega))) ?_
  -- the power product
  refine CleanJ.seq (powerProduct_core _ 0 L.w1 L.addrBase L.ppBase _ _ _ (by ev_simp [hw1])
    (by ev_simp [had]) (by ev_simp [hpp]) (by omega) (by omega) _
    (((K.coarse L.top L.Z (L.R cb (cb + j * (2 ^ L.w1 - L.w1 + 2 * L.D - 2)))).forget
      (fun w ↦ decide (L.addrBase ≤ w ∧ w < L.ppBase))).forget
      (fun w ↦ decide (0 + L.ppBase ≤ w ∧ w < 0 + L.ppBase + 2 ^ L.w1))).pars
    (zeroOn_forget (zeroOn_mono hZ0 (by lay_tac)) (by lay_tac))
    (fun x y hx ↦ by
      obtain ⟨h1, h2, h3⟩ := Know.forget_pars.mp hx
      simp only [decide_eq_false_iff_not] at h1 h2
      exact ⟨h3, h1, h2⟩)) ?_
  -- the table: `CNOT`s from the band onto the dlog register
  refine CleanJ.seq (CleanJ.weaken (CleanJ.loop_const (fun S hS ↦ CleanJ.loop_const
    (fun jo hjo ↦ CleanJ.ite (by
      split
      · refine CleanJ.CX_forget ?_
        ev_simp [hD, hdl] at hjo ⊢
        simp only [decide_eq_true_eq]; omega
      · exact CleanJ.skip (Know.Le.refl _)))))
    (Know.forget_le (F := fun w ↦ decide (L.dlogBase ≤ w ∧ w < L.dlogBase + 3 * L.D ∧
      (w - L.dlogBase) % 3 = 0)) _) (Know.Le.refl _)) ?_
  -- the addition into the dlog register
  refine CleanJ.seq (CleanJ.embed (addNoCarry_clean _ _ L.D
    (cb + j * (2 ^ L.w1 - L.w1 + 2 * L.D - 2)) _ _ (by ev_simp [hD]) (by ev_simp [hw1, hD, hc, hj])
    (by ev_simp [hdl]; omega) _ ?hadd)) ?_
  case hadd =>
    refine zeroOn_forget (zeroOn_ppSt (zeroOn_forget (zeroOn_mono hZ0 ?_) ?_) hpw ?_) ?_
    all_goals (ev_simp [hdl]; lay_tac)
  -- the measurements of the dlog register's other lanes
  refine CleanJ.seq (mxDescending_clean _ 0 L.D L.dlogBase
    (cb + j * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D - 1) _ _ _ _ (by ev_simp [hD])
    (by ev_simp [hdl]) (by ev_simp) (by ev_simp [hw1, hD, hc, hj]) _) ?_
  -- the phase fix-ups on the band
  refine CleanJ.seq (CleanJ.loop_const (fun b hb ↦ CleanJ.cifK (CleanJ.loop_const (fun S hS ↦
    CleanJ.ite (by
      split
      · exact CleanJ.Rz (Know.Le.refl _)
      · exact CleanJ.skip (Know.Le.refl _)))) (Know.Le.refl _) (Know.Le.refl _))) ?_
  -- the acc and help lanes, which nothing here touches
  have hZah : ZeroOn (K.coarse L.top L.Z (L.R cb (cb + j * (2 ^ L.w1 - L.w1 + 2 * L.D - 2))))
      (fun w ↦ decide ((L.accBase ≤ w ∧ w < L.accBase + 3 * (L.f + 1) ∧ (w - L.accBase) % 3 = 2) ∨
        (L.helpBase ≤ w ∧ w < L.helpBase + 3 * (L.ell + 1) ∧ (w - L.helpBase) % 3 = 2) ∨
        (L.ppBase + 2 ^ L.w1 ≤ w ∧ w < L.top))) :=
    zeroOn_mono zeroOn_coarse_lanes (by lay_tac)
  -- the release of the band
  refine CleanJ.seq (release_clean _ 0 L.w1 L.addrBase L.ppBase
    (cb + j * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + 2 * L.D - 1) _ _ _ _ (by ev_simp [hw1])
    (by ev_simp [had]) (by ev_simp [hpp]) (by ev_simp [hw1, hD, hc, hj]) (by omega) (by omega)
    (by omega) _ ?hB ?hpow ?hrec) ?_
  case hB =>
    refine Know.bits_forget (Know.bits_zeroOn (Know.bits_forget (Know.bits_forget ppSt_bits_base
      ?_) ?_) ?_) ?_
    all_goals (ev_simp [hdl]; simp only [decide_eq_false_iff_not, not_or, not_and, not_lt]; omega)
  case hpow =>
    intro j' hj'
    have := Nat.one_le_two_pow (n := j')
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hj'
    refine Know.pars_forget ?_ ?_ ?_
    · rw [Know.zeroOn_pars]
      refine Know.pars_forget (Know.pars_forget ?_ ?_ ?_) ?_ ?_
      · rw [ppSt_pars]; exact powPars_at hj'
      all_goals (ev_simp [hdl]; simp only [decide_eq_false_iff_not, not_or, not_and, not_lt]; omega)
    all_goals (ev_simp [hdl]; simp only [decide_eq_false_iff_not, not_or, not_and, not_lt]; omega)
  case hrec =>
    refine zeroOn_forget (zeroOn_zeroOn (zeroOn_forget (zeroOn_forget (zeroOn_ppSt (zeroOn_forget
      (zeroOn_mono hZ0 ?_) ?_) hpw ?_) ?_) ?_) (fun w hw ↦ Or.inr hw)) ?_
    all_goals (ev_simp [hdl]; lay_tac)
  -- the address register is cleared
  refine CleanJ.weaken (cxCascade_clean _ 0 cnt 1 L.addrBase _ _ _ _ _ hcnt (by ev_simp)
    (by ev_simp [had]) (Or.inl rfl) _) (Know.Le.refl _) (Know.coarse_le_of ?hZ7 ?hA7)
  case hZ7 =>
    refine zeroOn_forget ?_ ?_
    · refine zeroOn_zeroOn (Z₁ := fun w ↦ decide ((L.dlogBase ≤ w ∧
        w < L.dlogBase + 3 * (L.D - 1) ∧ (w - L.dlogBase) % 3 = 2) ∨ (L.accBase ≤ w ∧
        w < L.accBase + 3 * (L.f + 1) ∧ (w - L.accBase) % 3 = 2) ∨ (L.helpBase ≤ w ∧
        w < L.helpBase + 3 * (L.ell + 1) ∧ (w - L.helpBase) % 3 = 2) ∨
        (L.ppBase + 2 ^ L.w1 ≤ w ∧ w < L.top))) ?_ ?_
      · refine zeroOn_forget (zeroOn_forget ?_ ?_) ?_
        · refine zeroOn_zeroOn (Z₁ := fun w ↦ decide ((L.accBase ≤ w ∧
            w < L.accBase + 3 * (L.f + 1) ∧ (w - L.accBase) % 3 = 2) ∨ (L.helpBase ≤ w ∧
            w < L.helpBase + 3 * (L.ell + 1) ∧ (w - L.helpBase) % 3 = 2) ∨
            (L.ppBase + 2 ^ L.w1 ≤ w ∧ w < L.top))) ?_ ?_
          · refine zeroOn_forget (zeroOn_forget (zeroOn_ppSt (zeroOn_forget hZah ?_) hpw ?_) ?_) ?_
            all_goals (ev_simp [hdl]; lay_tac)
          all_goals (ev_simp [hdl]; lay_tac)
        all_goals (ev_simp [hdl]; lay_tac)
      all_goals (ev_simp [hdl]; lay_tac)
    all_goals (ev_simp [hdl, had]; lay_tac)
  case hA7 =>
    refine Agree.forget (Agree.zeroOn (Agree.forget (Agree.forget (Agree.zeroOn (Agree.forget
      (Agree.forget (Agree.ppSt (hA0.forget ?_) (by omega)) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    all_goals (ev_simp [hdl, had]; lay_tac)

/-- **`gLoop1`**: from a start with its lanes and its window of records at `0`, `W1` iterations,
each in its own window of `2^w1 - w1 + 2D - 2` records, end in the coarse state over that window. -/
theorem gLoop1_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ : GExpr) (he₁ : e₁.eval env ae = L.W1)
    (he₂ : e₂.eval env ae = L.w1) (he₄ : e₄.eval env ae = L.D)
    (he₆ : e₆.eval env ae = L.dlogBase) (he₇ : e₇.eval env ae = L.addrBase)
    (he₈ : e₈.eval env ae = L.ppBase) (he₁₀ : e₁₀.eval env ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) ≤ L.recBase) (K : Know)
    (hK : ZeroOn K (L.W cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2)))) :
    CleanJ abSourceGadgets ae dim env 0 K
      (.call "gLoop1" [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2)))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  intro d hd
  have hbody := hd
  simp only [abSourceGadgets, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  refine CleanJ.forRange_le (fun j ↦ K.coarse L.top L.Z
      (L.R cb (cb + j * (2 ^ L.w1 - L.w1 + 2 * L.D - 2)))) (fun j hj ↦ ?_)
    (Know.coarse_le_self hZ) ?_
  · ev_simp [he₁] at hj
    exact gLoop1_step L hL K cb j _ _ (fun d hd ↦ by rw [hbody] at hd; cases hd; rfl)
      (by ev_simp) (by ev_simp [he₂]) (by ev_simp [he₄]) (by ev_simp [he₆]) (by ev_simp [he₇])
      (by ev_simp [he₈]) (by ev_simp [he₁₀]) hj hcb hcbe hK
  · ev_simp [he₁]
    exact Know.coarse_mono (by lay_tac)

#verify_clean gLoop1_step
#verify_clean gLoop1_clean

end FormalRV.Audit.AliceBob.Semantic.Clean
