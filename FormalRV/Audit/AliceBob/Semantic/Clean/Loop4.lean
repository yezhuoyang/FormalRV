import FormalRV.Audit.AliceBob.Semantic.Clean.Frame

/-!
# Clean targets in `AliceBob.prog`: the fourth loop

The coarse contracts of `gLoop4Step` and of `gLoop4`.  A step copies a window of the result into
the address register, adds a table column into the accumulator modulo the truncation (the first
lookup, `gidneyModAddSub`, the measurements of the data lanes, the conditional add on the copied
top lane), measures that control lane into the wrap record, and under the record runs the second
lookup and the comparison; then the split lookup (`halfPair_open`, the controlled phases of both
tables, `halfPair_close`) and the clearing of the address register.

* `gLoop4Step_tail`: from the wrap record on (the gadget's body after its ninth part);
* `gLoop4Step_clean`, `gLoop4_clean`: the window of a step is
  `2 (2^w4 - w4) + 5 f + 2^(w4/2) + 2^(w4 - w4/2) - w4` records, and step `j` writes the `j`-th
  window from `cb` on.

`Clean/OnePrime` consumes `gLoop4_clean`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Clean

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.AliceBob.Compilation

variable {ae : ArrEnv} {dim : Nat}

set_option maxHeartbeats 400000 in
/-- The end of a `gLoop4Step`, from the branch on the wrap record (`hb` names the body's tail
`X`). -/
theorem gLoop4Step_tail (L : Lay) (hL : L.Ok) (K : Know) (cb : Nat) (envb : VarEnv) (X : Circ)
    (hb : ∀ d, GadgetEnv.find abSourceGadgets "gLoop4Step" = some d → ∃ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉,
      d.body = .seq c₁ (.seq c₂ (.seq c₃ (.seq c₄ (.seq c₅ (.seq c₆ (.seq c₇ (.seq c₈
        (.seq c₉ X)))))))))
    (hw4 : (GExpr.var "w4").eval envb ae = L.w4) (hf : (GExpr.var "f").eval envb ae = L.f)
    (hacc : (GExpr.var "accBase").eval envb ae = L.accBase)
    (had : (GExpr.var "addrBase").eval envb ae = L.addrBase)
    (hpp : (GExpr.var "ppBase").eval envb ae = L.ppBase)
    (hc : (GExpr.var "cb").eval envb ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) -
      L.w4) ≤ L.recBase)
    (hK : ZeroOn K (L.W cb (cb + (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) +
      2 ^ (L.w4 - L.w4 / 2) - L.w4)))) :
    CleanJ abSourceGadgets ae dim envb 0
      (K.coarse L.top L.Z (L.R cb (cb + 2 ^ L.w4 - L.w4 + 3 * L.f + 1))) X
      (K.coarse L.top L.Z (L.R cb (cb + (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) +
        2 ^ (L.w4 - L.w4 / 2) - L.w4)))) := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, h⟩ := hb _ rfl
  simp only [Circ.seq.injEq] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, rfl⟩ := h
  ev_simp at hw4 hf hacc had hpp hc
  obtain ⟨hcl, hclD, hf', hell, hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1, hw3, hw4', ha1,
    ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  have hP1 : L.w4 < 2 ^ L.w4 := Nat.lt_two_pow_self
  have hPh : L.w4 / 2 < 2 ^ (L.w4 / 2) := Nat.lt_two_pow_self
  have hPm : L.w4 - L.w4 / 2 < 2 ^ (L.w4 - L.w4 / 2) := Nat.lt_two_pow_self
  have hPP := half_pow_le L.w4 hw4'
  -- the branch on the wrap record: the second lookup, the comparison, its measurements
  refine CleanJ.seq (CleanJ.cifK (K₁ := K.coarse L.top L.Z (L.R cb
      (cb + 2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2))) ?big (Know.Le.refl _)
      (Know.coarse_mono (by lay_tac))) ?_
  case big =>
    refine CleanJ.seq (CleanJ.weaken (lookupPP_clean _ 0 L.w4 (L.f + 1) L.addrBase L.ppBase
        L.accBase (cb + 2 ^ L.w4 - L.w4 + 3 * L.f + 1) _ _ _ _ _ _ _ _ (by ev_simp [hw4])
        (by ev_simp [hf]) (by ev_simp [had]) (by ev_simp [hpp]) (by ev_simp [hacc]) (by ev_simp)
        (by ev_simp [hw4, hf, hc]) (by omega) (by omega) (by omega) (by omega) _ ?hlk)
        (Know.Le.refl _)
        (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 * (2 ^ L.w4 - L.w4) + 3 * L.f)))
        (Know.coarse_step (R₂ := L.R (cb + 2 ^ L.w4 - L.w4 + 3 * L.f + 1)
          (cb + 2 * (2 ^ L.w4 - L.w4) + 3 * L.f)) (by lay_tac) (by lay_tac) (by lay_tac)
          (by lay_tac))) ?_
    case hlk =>
      exact zeroOn_mono (zeroOn_coarse
        (R' := fun w ↦ decide (cb + 2 ^ L.w4 - L.w4 + 3 * L.f + 1 ≤ w ∧
        w < cb + (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) -
        L.w4))) (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
    refine CleanJ.seq (CleanJ.embed (CleanJ.weaken (compare_clean _ _ (L.f + 1)
        (cb + 2 * (2 ^ L.w4 - L.w4) + 3 * L.f) _ _ (by ev_simp [hf]) (by ev_simp [hw4, hf, hc])
        (by omega) (by ev_simp [hacc]; omega) _ ?hcmp) (Know.Le.refl _)
        (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 * (2 ^ L.w4 - L.w4) + 4 * L.f + 1)))
        (Know.coarse_step (R₂ := L.R (cb + 2 * (2 ^ L.w4 - L.w4) + 3 * L.f)
          (cb + 2 * (2 ^ L.w4 - L.w4) + 4 * L.f + 1)) (by lay_tac) (by ev_simp [hacc]; lay_tac)
          (by ev_simp [hacc]; lay_tac) (by ev_simp [hacc]; lay_tac)))) ?_
    case hcmp =>
      exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (cb + 2 * (2 ^ L.w4 - L.w4) +
        3 * L.f ≤ w ∧ w < cb + (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) +
        2 ^ (L.w4 - L.w4 / 2) - L.w4))) (zeroOn_mono hK (by lay_tac)) (by lay_tac))
        (by ev_simp [hacc]; lay_tac)
    exact CleanJ.weaken (mxDescending_clean _ 0 (L.f + 1) L.accBase
        (cb + 2 * (2 ^ L.w4 - L.w4) + 4 * L.f + 1) _ _ _ _ (by ev_simp [hf]) (by ev_simp [hacc])
        (by ev_simp) (by ev_simp [hw4, hf, hc]) _) (Know.Le.refl _)
        (Know.coarse_step_forget (R₂ := L.R (cb + 2 * (2 ^ L.w4 - L.w4) + 4 * L.f + 1)
          (cb + 2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2)) (by lay_tac) (by lay_tac) (by lay_tac))
  -- the two power products of the split lookup
  refine halfPair_open _ 0 (L.w4 / 2) (L.w4 - L.w4 / 2) L.addrBase L.ppBase
    (L.addrBase + L.w4 / 2) (L.ppBase + 2 ^ (L.w4 / 2)) _ _ _ _ _ _ (by ev_simp [hw4])
    (by ev_simp [had]) (by ev_simp [hpp]) (by ev_simp [hw4]) (by ev_simp [had, hw4])
    (by ev_simp [hpp, hw4]) (by omega) (by omega) rfl (by omega) (by omega) _ _ _
    (zeroOn_mono zeroOn_coarse_lanes (by lay_tac)) ?_
  -- the controlled phases of both tables
  refine CleanJ.seq (by pair_loop) (CleanJ.seq (by pair_loop) ?_)
  -- the two releases, then the address register is cleared
  refine halfPair_close _ 0 (L.w4 / 2) (L.w4 - L.w4 / 2) L.addrBase L.ppBase
    (L.addrBase + L.w4 / 2) (L.ppBase + 2 ^ (L.w4 / 2))
    (cb + 2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2)
    (cb + 2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 + 2 ^ (L.w4 / 2) - L.w4 / 2 - 1)
    _ _ _ _ _ _ _ _ (by ev_simp [hw4]) (by ev_simp [had]) (by ev_simp [hpp])
    (by ev_simp [hw4, hf, hc]) (by ev_simp [hw4]) (by ev_simp [had, hw4]) (by ev_simp [hpp, hw4])
    (by ev_simp [hw4, hf, hc]) (by omega) (by omega) rfl (by omega) (by omega) (by omega)
    (by omega) L.top L.Z (L.R cb (cb + (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) +
      2 ^ (L.w4 - L.w4 / 2) - L.w4))) _ _ _ (by omega) (by lay_tac) zeroOn_coarse_lanes
    (by lay_tac) ?hrec (fun S hS hA ↦ ?_)
  case hrec =>
    exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (cb + 2 * (2 ^ L.w4 - L.w4) +
      5 * L.f + 2 ≤ w ∧ w < cb + (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) +
      2 ^ (L.w4 - L.w4 / 2) - L.w4))) (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  exact CleanJ.weaken (cxCascade_clean _ 0 L.w4 1 L.addrBase _ _ _ _ _ (by ev_simp [hw4])
    (by ev_simp) (by ev_simp [had]) (Or.inl rfl) _) (Know.Le.refl _)
    (Know.coarse_le_of (zeroOn_forget hS (by ev_simp; lay_tac))
      (Agree.forget (Agree.trans ((Agree.coarse (T := L.top) (Z := L.Z)
        (R := L.R cb (cb + 2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2)) K (by lay_tac)).mono
        (by lay_tac)) hA) (by ev_simp; lay_tac)))

set_option maxHeartbeats 400000 in
/-- **`gLoop4Step`**: from a start with its lanes and its window of records at `0`, a step ends in
the coarse state over that window. -/
theorem gLoop4Step_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ : GExpr) (he₁ : e₁.eval env ae = L.w4)
    (he₂ : e₂.eval env ae = L.f) (he₅ : e₅.eval env ae = L.accBase)
    (he₆ : e₆.eval env ae = L.addrBase) (he₇ : e₇.eval env ae = L.ppBase)
    (he₁₀ : e₁₀.eval env ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) ≤
    L.recBase) (K : Know)
    (hK : ZeroOn K (L.W cb (cb +
    (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4)))) :
    CleanJ abSourceGadgets ae dim env 0 K
      (.call "gLoop4Step" [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb
      (cb + (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) -
      L.w4)))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  have hL' := hL
  obtain ⟨hcl, hclD, hf', hell, hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1, hw3, hw4', ha1,
    ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  have hP1 : L.w4 < 2 ^ L.w4 := Nat.lt_two_pow_self
  have hPh : L.w4 / 2 < 2 ^ (L.w4 / 2) := Nat.lt_two_pow_self
  have hPm : L.w4 - L.w4 / 2 < 2 ^ (L.w4 - L.w4 / 2) := Nat.lt_two_pow_self
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  intro d hd
  have hbody := hd
  simp only [abSourceGadgets, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  refine CleanJ.weaken (K := K.coarse L.top L.Z (L.R cb cb)) ?_ (Know.coarse_le_self hZ)
    (Know.Le.refl _)
  -- the result window into the address register
  refine CleanJ.seq (CleanJ.weaken (cxCascade_clean _ 0 L.w4 1 L.addrBase _ _ _ _ _
      (by ev_simp [he₁]) (by ev_simp) (by ev_simp [he₆]) (Or.inl rfl) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb cb))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by ev_simp; lay_tac)
        (by ev_simp; lay_tac))) ?_
  -- the first lookup into the accumulator's data lanes
  refine CleanJ.seq (CleanJ.weaken (lookupPP_clean _ 0 L.w4 (L.f + 1) L.addrBase L.ppBase
      L.accBase cb _ _ _ _ _ _ _ _ (by ev_simp [he₁]) (by ev_simp [he₂]) (by ev_simp [he₆])
      (by ev_simp [he₇]) (by ev_simp [he₅]) (by ev_simp) (by ev_simp [he₁₀]) (by omega)
      (by omega) (by omega) (by omega) _ ?hlk) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + (2 ^ L.w4 - L.w4 - 1))))
      (Know.coarse_step (R₂ := L.R cb (cb + (2 ^ L.w4 - L.w4 - 1))) (by lay_tac) (by lay_tac)
        (by lay_tac) (by lay_tac))) ?_
  case hlk =>
    exact zeroOn_mono (zeroOn_coarse
      (R' := fun w ↦ decide (cb ≤ w ∧ w <
      cb + (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4)))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  -- the modular addition, the measurements of the data lanes
  refine CleanJ.seq (CleanJ.embed (CleanJ.weaken (modAddSub_clean _ _ L.f
      (cb + 2 ^ L.w4 - L.w4 - 1) _ _ (by ev_simp [he₂]) (by ev_simp [he₁, he₁₀])
      (by ev_simp [he₅]; omega) _ ?hms) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ L.w4 - L.w4 - 1 + L.f)))
      (Know.coarse_step (R₂ := L.R (cb + 2 ^ L.w4 - L.w4 - 1) (cb + 2 ^ L.w4 - L.w4 - 1 + L.f))
        (by lay_tac) (by ev_simp [he₅]; lay_tac) (by ev_simp [he₅]; lay_tac)
        (by ev_simp [he₅]; lay_tac)))) ?_
  case hms =>
    exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (cb + 2 ^ L.w4 - L.w4 - 1 ≤ w ∧
      w < cb + (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4)))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by ev_simp [he₅]; lay_tac)
  refine CleanJ.seq (CleanJ.weaken (mxDescending_clean _ 0 (L.f + 1) L.accBase
      (cb + 2 ^ L.w4 - L.w4 - 1 + L.f) _ _ _ _ (by ev_simp [he₂]) (by ev_simp [he₅]) (by ev_simp)
      (by ev_simp [he₁, he₂, he₁₀]) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ L.w4 - L.w4 + 2 * L.f)))
      (Know.coarse_step_forget (R₂ := L.R (cb + 2 ^ L.w4 - L.w4 - 1 + L.f)
        (cb + 2 ^ L.w4 - L.w4 + 2 * L.f)) (by lay_tac) (by lay_tac) (by lay_tac))) ?_
  -- the top data lane copied onto the control lane, the conditional add of the truncation
  refine CleanJ.seq (CleanJ.weaken (CleanJ.CX_forget
      (K := K.coarse L.top L.Z (L.R cb (cb + 2 ^ L.w4 - L.w4 + 2 * L.f)))
      (F := fun w ↦ decide (w = L.accBase + 3 * L.f + 5))
      (by ev_simp [he₂, he₅]; simp only [decide_eq_true_eq]; omega)) (Know.forget_le _ _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ L.w4 - L.w4 + 2 * L.f)))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by lay_tac) (by lay_tac))) ?_
  refine CleanJ.seq (CleanJ.embed (CleanJ.weaken (condAdd_clean _ _ (L.f + 1)
      (cb + 2 ^ L.w4 - L.w4 + 2 * L.f) _ _ _ _ (by ev_simp [he₂]) (by ev_simp [he₁, he₂, he₁₀])
      (by ev_simp [he₅]; omega) _ ?hca) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ L.w4 - L.w4 + 3 * L.f)))
      (Know.coarse_step (R₂ := L.R (cb + 2 ^ L.w4 - L.w4 + 2 * L.f)
        (cb + 2 ^ L.w4 - L.w4 + 3 * L.f)) (by lay_tac) (by ev_simp [he₅]; lay_tac)
        (by ev_simp [he₅]; lay_tac) (by ev_simp [he₅]; lay_tac)))) ?_
  case hca =>
    exact zeroOn_mono (zeroOn_coarse (R' := fun w ↦ decide (cb + 2 ^ L.w4 - L.w4 + 2 * L.f ≤ w ∧
      w < cb + (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4)))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by ev_simp [he₅]; lay_tac)
  -- the control lane measured in the `X` basis into the wrap record and reset
  refine CleanJ.seq (CleanJ.weaken (CleanJ.H_forget
      (K := K.coarse L.top L.Z (L.R cb (cb + 2 ^ L.w4 - L.w4 + 3 * L.f)))
      (F := fun w ↦ decide (w = L.accBase + 3 * L.f + 5))
      (by ev_simp [he₂, he₅]; simp only [decide_eq_true_eq]; omega)) (Know.forget_le _ _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ L.w4 - L.w4 + 3 * L.f)))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by lay_tac) (by lay_tac))) ?_
  refine CleanJ.reassoc (CleanJ.seq (CleanJ.weaken CleanJ.mx (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ L.w4 - L.w4 + 3 * L.f + 1)))
      (Know.coarse_le_of (zeroOn_forget (zeroOn_forget zeroOn_coarse_lanes
        (by ev_simp [he₂, he₅]; lay_tac)) (by ev_simp [he₁, he₂, he₁₀]; lay_tac))
        (Agree.forget (Agree.forget ((Agree.coarse (T := L.top) (Z := L.Z)
          (R := L.R cb (cb + 2 ^ L.w4 - L.w4 + 3 * L.f)) K (by lay_tac)).mono (by lay_tac))
          (by ev_simp [he₂, he₅]; lay_tac)) (by ev_simp [he₁, he₂, he₁₀]; lay_tac)))) ?_)
  -- the branch on the wrap record and the split lookup
  exact gLoop4Step_tail L hL' K cb _ _
    (fun d hd ↦ by rw [hbody] at hd; cases hd; exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩)
    (by ev_simp [he₁]) (by ev_simp [he₂]) (by ev_simp [he₅]) (by ev_simp [he₆])
    (by ev_simp [he₇]) (by ev_simp [he₁₀]) hcb hcbe hK

/-- **`gLoop4`**: `W4` steps, each in its own window. -/
theorem gLoop4_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ : GExpr) (he₁ : e₁.eval env ae = L.w4)
    (he₂ : e₂.eval env ae = L.W4) (he₃ : e₃.eval env ae = L.f)
    (he₆ : e₆.eval env ae = L.accBase) (he₇ : e₇.eval env ae = L.addrBase)
    (he₈ : e₈.eval env ae = L.ppBase) (he₁₀ : e₁₀.eval env ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) -
    L.w4) ≤ L.recBase) (K : Know)
    (hK : ZeroOn K (L.W cb (cb + L.W4 *
    (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4)))) :
    CleanJ abSourceGadgets ae dim env 0 K
      (.call "gLoop4" [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb
      (cb + L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) -
      L.w4)))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  have hL' := hL
  obtain ⟨hcl, hclD, hf', hell, hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1, hw3, hw4', ha1,
    ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.weaken (K := K.coarse L.top L.Z (L.R cb cb)) ?_ (Know.coarse_le_self hZ)
    (Know.Le.refl _)
  refine CleanJ.forRange_le
    (fun j ↦ K.coarse L.top L.Z
    (L.R cb (cb + j * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) -
    L.w4)))) (fun j hj ↦ ?_) (Know.coarse_mono (by lay_tac)) ?_
  · ev_simp [he₂] at hj
    have hZ1 : (j + 1) * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) -
    L.w4) = j * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) +
    (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) :=
    Nat.succ_mul _ _
    have hZ2 : (j + 1) * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) -
      L.w4) ≤ L.W4 * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) -
      L.w4) := Nat.mul_le_mul_right _ (by omega)
    refine CleanJ.weaken (gLoop4Step_clean L hL' _
      (cb + j * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4)) _
      _ _ _ _ _ _ _ _ _ (by ev_simp [he₁]) (by ev_simp [he₃]) (by ev_simp [he₆]) (by ev_simp [he₇])
      (by ev_simp [he₈]) (by ev_simp [he₁, he₃, he₁₀, Nat.zero_add]) (by omega) (by omega) _
      ?hstep) (Know.Le.refl _) ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))
    case hstep =>
      exact zeroOn_mono (zeroOn_coarse
        (R' := fun w ↦ decide (cb + j *
        (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4) ≤ w ∧
        w < cb + j * (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) -
        L.w4) + (2 * (2 ^ L.w4 - L.w4) + 5 * L.f + 2 ^ (L.w4 / 2) + 2 ^ (L.w4 - L.w4 / 2) - L.w4)))
        (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  · ev_simp [he₂]
    exact Know.Le.refl _

#verify_clean gLoop4Step_tail
#verify_clean gLoop4Step_clean
#verify_clean gLoop4_clean

end FormalRV.Audit.AliceBob.Semantic.Clean
