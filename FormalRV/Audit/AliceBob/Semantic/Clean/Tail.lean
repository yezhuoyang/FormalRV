import FormalRV.Audit.AliceBob.Semantic.Clean.Loop1

/-!
# Clean targets in `AliceBob.prog`: the Fourier transform and the tail

* `gQftStage_clean`, `gGradientPrep_clean`, `gQftMeasure_clean`: the semiclassical Fourier
  transform and its phase gradient;
* `tailAfterPrimes_step`, `tailAfterPrimes_clean`: the tail after the primes (the first loop again,
  the dlog register's data lanes measured, a split lookup of the correction per exponent window).

`Clean/Modexp` and `Clean/Program` consume them.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Clean

open FormalRV.QParam.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.AliceBob.Compilation

variable {ae : ArrEnv} {dim : Nat}

/-- `gQftStage`: an `H` and a measurement of wire `base + k` into record `mb`, without reset; the
wire and the record are forgotten. -/
theorem gQftStage_clean (env : VarEnv) (o base k mb : Nat) (e₁ e₂ e₃ : GExpr)
    (he₁ : e₁.eval env ae = base) (he₂ : e₂.eval env ae = k) (he₃ : e₃.eval env ae = mb)
    (K : Know) :
    CleanJ abSourceGadgets ae dim env o K (.call "gQftStage" [e₁, e₂, e₃] MapExpr.idM)
      ((K.forget (fun w ↦ decide (w = o + (base + k)))).forget (fun w ↦ decide (w = mb))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (CleanJ.H (K' := K.forget (fun w ↦ decide (w = o + (base + k)))) ?_ ?_)
    (CleanJ.measure ?_ ?_)
  all_goals (ev_simp [he₁, he₂, he₃]; know_tac)

/-- `gGradientPrep`: `H` and `Rz` on the gradient register's data lanes, which are forgotten. -/
theorem gGradientPrep_clean (env : VarEnv) (o g gB : Nat) (e₁ e₂ : GExpr)
    (he₁ : e₁.eval env ae = g) (he₂ : e₂.eval env ae = gB) (K : Know) :
    CleanJ abSourceGadgets ae dim env o K (.call "gGradientPrep" [e₁, e₂] MapExpr.idM)
      (K.forget (fun w ↦ decide (o + gB ≤ w ∧ w < o + gB + 3 * g ∧ (w - (o + gB)) % 3 = 1))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (CleanJ.forRange_le (fun k ↦ K.forget (fun w ↦ decide
      (o + gB ≤ w ∧ w < o + gB + 3 * k ∧ (w - (o + gB)) % 3 = 1))) (fun k hk ↦ ?_) ?_ ?_)
    (CleanJ.loop_const (fun _ _ ↦ CleanJ.Rz (Know.Le.refl _)))
  all_goals ev_simp [he₁, he₂]
  all_goals first
    | le_tac
    | exact CleanJ.H (by ev_simp [he₁, he₂]; know_tac) (by ev_simp [he₁, he₂]; know_tac)

/-- **`gQftMeasure`**: the semiclassical Fourier transform of `w` exponent wires from `base` into
records from `cb`, with the phase gradient of `g` lanes added at `gradBase = dlogBase`. -/
theorem gQftMeasure_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (base w g cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ : GExpr) (he₁ : e₁.eval env ae = base) (he₂ : e₂.eval env ae = w)
    (he₃ : e₃.eval env ae = L.dlogBase) (he₄ : e₄.eval env ae = g) (he₅ : e₅.eval env ae = cb)
    (hw : 1 ≤ w) (hbase : base + w ≤ L.dlogBase) (hg : 2 ≤ g) (hgD : g ≤ L.D)
    (hcb : L.top ≤ cb) (hcbe : cb + (w + (w - 1) * (g - 1)) ≤ L.recBase) (K : Know)
    (hK : ZeroOn K (L.W cb (cb + (w + (w - 1) * (g - 1))))) :
    CleanJ abSourceGadgets ae dim env 0 K (.call "gQftMeasure" [e₁, e₂, e₃, e₄, e₅] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb (cb + (w + (w - 1) * (g - 1))))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1, hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.weaken (K := K.coarse L.top L.Z (L.R cb cb)) ?_ (Know.coarse_le_self hZ)
    (Know.Le.refl _)
  -- the first stage
  refine CleanJ.seq (CleanJ.weaken (gQftStage_clean _ 0 base (w - 1) cb _ _ _ (by ev_simp [he₁])
      (by ev_simp [he₂]) (by ev_simp [he₅]) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + w)))
      (Know.coarse_le_of (zeroOn_forget (zeroOn_forget zeroOn_coarse_lanes (by lay_tac))
        (by lay_tac)) (Agree.forget (Agree.forget ((Agree.coarse (T := L.top) (Z := L.Z)
          (R := L.R cb cb) K (by lay_tac)).mono (by lay_tac)) (by lay_tac)) (by lay_tac)))) ?_
  -- the rounds `1 ≤ u < w`
  refine CleanJ.forRange_le (fun k ↦ K.coarse L.top L.Z (L.R cb (cb + w + k * (g - 1))))
    (fun k hk ↦ ?_) (Know.coarse_mono (by lay_tac)) ?_
  · ev_simp [he₂] at hk
    have hZ1 : (k + 1) * (g - 1) = k * (g - 1) + (g - 1) := Nat.succ_mul _ _
    have hZ2 : (k + 1) * (g - 1) ≤ (w - 1) * (g - 1) := Nat.mul_le_mul_right _ (by omega)
    -- the controlled copies of the earlier records' corrections onto the gradient's lanes
    refine CleanJ.seq (CleanJ.loop_const (fun d hd ↦ CleanJ.cifK (CleanJ.weaken (CleanJ.CX_forget
      (K := K.coarse L.top L.Z (L.R cb (cb + w + k * (g - 1))))
      (F := fun x ↦ decide (L.dlogBase ≤ x ∧ x < L.dlogBase + 3 * g ∧ (x - L.dlogBase) % 3 = 0))
      (by ev_simp [he₃, he₄]; simp only [decide_eq_true_eq]; omega)) (Know.forget_le _ _)
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by lay_tac) (by lay_tac)))
      (Know.Le.refl _) (Know.Le.refl _))) ?_
    -- the addition of the gradient
    refine CleanJ.seq (CleanJ.embed (CleanJ.weaken (addNoCarry_clean _ _ g (cb + w + k * (g - 1))
        _ _ (by ev_simp [he₄]) (by ev_simp [he₂, he₄, he₅, Nat.add_sub_cancel_left])
        (by ev_simp [he₃]; omega) _ ?hadd) (Know.Le.refl _)
        (K₁ := K.coarse L.top L.Z (L.R cb (cb + w + (k + 1) * (g - 1))))
        (Know.coarse_step (R₂ := L.R (cb + w + k * (g - 1)) (cb + w + (k + 1) * (g - 1)))
          (by lay_tac) (by ev_simp [he₃]; lay_tac) (by ev_simp [he₃]; lay_tac)
          (by ev_simp [he₃]; lay_tac)))) ?_
    case hadd =>
      exact zeroOn_mono (zeroOn_coarse (R' := fun x ↦ decide (cb + w + k * (g - 1) ≤ x ∧
        x < cb + (w + (w - 1) * (g - 1)))) (zeroOn_mono hK (by lay_tac)) (by lay_tac))
        (by ev_simp [he₃]; lay_tac)
    refine CleanJ.seq (CleanJ.loop_const (fun d hd ↦ CleanJ.cifK (CleanJ.weaken (CleanJ.CX_forget
      (K := K.coarse L.top L.Z (L.R cb (cb + w + (k + 1) * (g - 1))))
      (F := fun x ↦ decide (L.dlogBase ≤ x ∧ x < L.dlogBase + 3 * g ∧ (x - L.dlogBase) % 3 = 0))
      (by ev_simp [he₃, he₄]; simp only [decide_eq_true_eq]; omega)) (Know.forget_le _ _)
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by lay_tac) (by lay_tac)))
      (Know.Le.refl _) (Know.Le.refl _))) ?_
    -- the next stage
    exact CleanJ.weaken (gQftStage_clean _ 0 base (w - 1 - (1 + k)) (cb + (1 + k)) _ _ _
      (by ev_simp [he₁]) (by ev_simp [he₂]) (by ev_simp [he₅]) _) (Know.Le.refl _)
      (Know.coarse_le_of (zeroOn_forget (zeroOn_forget zeroOn_coarse_lanes (by lay_tac))
        (by lay_tac)) (Agree.forget (Agree.forget ((Agree.coarse (T := L.top) (Z := L.Z)
          (R := L.R cb (cb + w + (k + 1) * (g - 1))) K (by lay_tac)).mono (by lay_tac))
          (by lay_tac)) (by lay_tac)))
  · ev_simp [he₂]
    exact Know.coarse_mono (by lay_tac)

/-- One window of the exponent in `tailAfterPrimes`: the window into the address register, the
split lookup of the correction on the dlog register's records, the clearing. -/
theorem tailAfterPrimes_step (L : Lay) (hL : L.Ok) (K : Know) (cb j : Nat) (envj : VarEnv)
    (b : Circ) (hb : ∀ d, GadgetEnv.find abSourceGadgets "tailAfterPrimes" = some d →
      ∃ x y, d.body = .seq x (.seq y (.forRange "j" (.lit 0) (.var "W1") b)))
    (hj : (GExpr.var "j").eval envj ae = j) (hw1 : (GExpr.var "w1").eval envj ae = L.w1)
    (hD : (GExpr.var "D").eval envj ae = L.D) (hW1 : (GExpr.var "W1").eval envj ae = L.W1)
    (had : (GExpr.var "addrBase").eval envj ae = L.addrBase)
    (hpp : (GExpr.var "ppBase").eval envj ae = L.ppBase) (hc : (GExpr.var "cb").eval envj ae = cb)
    (hjW : j < L.W1) (hcb : L.top ≤ cb)
    (hcbe : cb + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 *
    (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2)) ≤ L.recBase)
    (hK : ZeroOn K (L.W cb (cb +
    (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 *
    (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))))) : CleanJ abSourceGadgets ae dim envj 0
      (K.coarse L.top L.Z (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + j *
      (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2)))) b
      (K.coarse L.top L.Z (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + (j + 1) *
      (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2)))) := by
  obtain ⟨x, y, h⟩ := hb _ rfl
  simp only [Circ.seq.injEq, Circ.forRange.injEq, true_and] at h
  obtain ⟨-, -, rfl⟩ := h
  ev_simp at hj hw1 hD hW1 had hpp hc
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1', hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  have hPh : L.w1 / 2 < 2 ^ (L.w1 / 2) := Nat.lt_two_pow_self
  have hPm : L.w1 - L.w1 / 2 < 2 ^ (L.w1 - L.w1 / 2) := Nat.lt_two_pow_self
  have hPP := half_pow_le L.w1 hw1'
  have hs : (j + 1) * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2) =
    j * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2) +
    (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2) := Nat.succ_mul _ _
  have hj1 : (j + 1) * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2) ≤
    L.W1 * (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2) := Nat.mul_le_mul_right _ (by omega)
  -- the exponent window into the address register
  have hn : (Core.Symbolic.NExpr.ifLt (.var "w1") ((FormalRV.Core.Symbolic.NExpr.var "m").sub
      ((FormalRV.Core.Symbolic.NExpr.var "j").mul (.var "w1"))) (.var "w1")
      ((FormalRV.Core.Symbolic.NExpr.var "m").sub ((FormalRV.Core.Symbolic.NExpr.var "j").mul
      (.var "w1")))).eval envj ae ≤ L.w1 := by
    ev_simp [hw1]
    split <;> omega
  obtain ⟨cnt, hcnt⟩ : ∃ cnt, (FormalRV.Core.Symbolic.NExpr.ifLt (.var "w1")
      ((Core.Symbolic.NExpr.var "m").sub ((FormalRV.Core.Symbolic.NExpr.var "j").mul (.var "w1")))
      (.var "w1") ((Core.Symbolic.NExpr.var "m").sub ((FormalRV.Core.Symbolic.NExpr.var "j").mul
      (.var "w1")))).eval envj ae = cnt := ⟨_, rfl⟩
  rw [hcnt] at hn
  refine CleanJ.seq (CleanJ.weaken (cxCascade_clean _ 0 cnt 1 L.addrBase _ _ _ _ _ hcnt
      (by ev_simp) (by ev_simp [had]) (Or.inl rfl) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z
        (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + j *
        (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by ev_simp; lay_tac)
        (by ev_simp; lay_tac))) ?_
  -- the split lookup
  refine halfPair_open _ 0 (L.w1 / 2) (L.w1 - L.w1 / 2) L.addrBase L.ppBase
    (L.addrBase + L.w1 / 2) (L.ppBase + 2 ^ (L.w1 / 2)) _ _ _ _ _ _ (by ev_simp [hw1])
    (by ev_simp [had]) (by ev_simp [hpp]) (by ev_simp [hw1]) (by ev_simp [had, hw1])
    (by ev_simp [hpp, hw1]) (by omega) (by omega) rfl (by omega) (by omega) _ _ _
    (zeroOn_mono zeroOn_coarse_lanes (by lay_tac)) ?_
  refine CleanJ.seq (by pair_loop) ?_
  refine halfPair_close _ 0 (L.w1 / 2) (L.w1 - L.w1 / 2) L.addrBase L.ppBase
    (L.addrBase + L.w1 / 2) (L.ppBase + 2 ^ (L.w1 / 2))
    (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + j *
    (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))
    (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + j *
      (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2) + 2 ^ (L.w1 / 2) - L.w1 / 2 - 1) _ _ _
      _ _ _ _ _
    (by ev_simp [hw1]) (by ev_simp [had]) (by ev_simp [hpp]) (by ev_simp [hw1, hD, hW1, hc, hj])
    (by ev_simp [hw1]) (by ev_simp [had, hw1]) (by ev_simp [hpp, hw1])
    (by ev_simp [hw1, hD, hW1, hc, hj]) (by omega) (by omega) rfl (by omega) (by omega) (by omega)
    (by omega) L.top L.Z (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + (j + 1) *
      (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) _ _ _ (by omega) (by lay_tac)
    zeroOn_coarse_lanes (by lay_tac) ?hrec (fun S hS hA ↦ ?_)
  case hrec =>
    exact zeroOn_mono (zeroOn_coarse
      (R' := fun w ↦ decide (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + j *
      (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2) ≤ w ∧
      w < cb + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 *
      (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2)))) (zeroOn_mono hK (by lay_tac))
      (by lay_tac)) (by lay_tac)
  exact CleanJ.weaken (cxCascade_clean _ 0 cnt 1 L.addrBase _ _ _ _ _ hcnt (by ev_simp)
    (by ev_simp [had]) (Or.inl rfl) _) (Know.Le.refl _)
    (Know.coarse_le_of (zeroOn_forget hS (by ev_simp; lay_tac))
      (Agree.forget (Agree.trans ((Agree.coarse (T := L.top) (Z := L.Z)
        (R := L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + j *
        (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))) K (by lay_tac)).mono (by lay_tac)) hA)
        (by ev_simp; lay_tac)))

/-- **`tailAfterPrimes`**: the first loop again, the dlog register's data lanes measured into
records, and a split lookup of the correction per exponent window. -/
theorem tailAfterPrimes_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (hE : L.Env env ae) (cb : Nat)
    (e₁ : GExpr) (he₁ : e₁.eval env ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 *
    (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2)) ≤ L.recBase)
    (K : Know) (hK : ZeroOn K
    (L.W cb (cb + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 *
    (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))))) :
    CleanJ abSourceGadgets ae dim env 0 K (.call "tailAfterPrimes" [e₁] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb
      (cb + (L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + L.W1 *
      (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))))) := by
  have hL' := hL
  obtain ⟨eD, ecl, ef, eell, eW1, ew1, ew3, eW3b, ew4, eW4, eW3a, edl, eacc, eres, ehelp, eaddr,
    epp, etop, erec⟩ := hE
  ev_simp at eD ecl ef eell eW1 ew1 ew3 eW3b ew4 eW4 eW3a edl eacc eres ehelp eaddr epp etop erec
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1', hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  intro d hd
  have hbody := hd
  simp only [abSourceGadgets, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  -- the first loop
  refine CleanJ.seq (gLoop1_clean L hL' _ cb _ _ _ _ _ _ _ _ _ _ (by ev_simp [eW1])
    (by ev_simp [ew1]) (by ev_simp [eD]) (by ev_simp [edl]) (by ev_simp [eaddr]) (by ev_simp [epp])
    (by ev_simp [he₁]) hcb (by omega) K (zeroOn_mono hK (by lay_tac))) ?_
  -- the dlog register's data lanes measured and reset
  refine CleanJ.seq (K₁ := K.coarse L.top L.Z
    (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D)))
    (CleanJ.forRange_le (fun b ↦ K.coarse L.top L.Z
    (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + b)))
      (fun b hb ↦ ?_) (Know.Le.refl _) ?_) ?_
  · ev_simp [eD] at hb
    exact CleanJ.weaken CleanJ.mx (Know.Le.refl _)
      (Know.coarse_le_of (zeroOn_forget (zeroOn_forget zeroOn_coarse_lanes
        (by ev_simp [edl]; lay_tac)) (by ev_simp [eW1, ew1, eD, he₁]; lay_tac))
        (Agree.forget (Agree.forget ((Agree.coarse (T := L.top) (Z := L.Z)
          (R := L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + b)) K (by lay_tac)).mono
          (by lay_tac)) (by ev_simp [edl]; lay_tac)) (by ev_simp [eW1, ew1, eD, he₁]; lay_tac)))
  · ev_simp [eD]
    exact Know.Le.refl _
  -- the exponent windows
  refine CleanJ.forRange_le
    (fun j ↦ K.coarse L.top L.Z
    (L.R cb (cb + L.W1 * (2 ^ L.w1 - L.w1 + 2 * L.D - 2) + L.D + j *
    (2 ^ (L.w1 / 2) + 2 ^ (L.w1 - L.w1 / 2) - L.w1 - 2))))
    (fun j hj ↦ ?_) (Know.coarse_mono (by lay_tac)) ?_
  · ev_simp [eW1] at hj
    exact tailAfterPrimes_step L hL' K cb j _ _
      (fun d hd ↦ by rw [hbody] at hd; cases hd; exact ⟨_, _, rfl⟩)
      (by ev_simp) (by ev_simp [ew1]) (by ev_simp [eD]) (by ev_simp [eW1]) (by ev_simp [eaddr])
      (by ev_simp [epp]) (by ev_simp [he₁]) hj hcb hcbe hK
  · ev_simp [eW1]
    exact Know.coarse_mono (by lay_tac)

#verify_clean gQftStage_clean
#verify_clean gGradientPrep_clean
#verify_clean gQftMeasure_clean
#verify_clean tailAfterPrimes_step
#verify_clean tailAfterPrimes_clean

end FormalRV.Audit.AliceBob.Semantic.Clean
