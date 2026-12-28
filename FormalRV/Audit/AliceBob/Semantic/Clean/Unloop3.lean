import FormalRV.Audit.AliceBob.Semantic.Clean.Frame

/-!
# Clean targets in `AliceBob.prog`: the uncomputation of the third loop

The coarse contracts of `gUnloop3Step`, its two halves `gUnloop3HalfA` and `gUnloop3HalfB`, a
round `gUnloop3Round`, the rounds `gUnloop3Rounds`, and `gUnloop3`.  A step copies two windows into
the address register, adds a table column into the helper register modulo `p`, measures the data
lanes, adds `p` back under the copied top lane, measures that control lane twice (with corrections
from its first record and from the wrap record of the matching `gLoop3Step`), and under the second
record runs the second lookup and the comparison of the complement; then the split lookup on the two
halves of the address register (`halfPair_open`, the controlled phases, `halfPair_close`) and the
clearing of the address register.

* `gUnloop3Step_clean` (through `gUnloop3Step_mid` and `gUnloop3Step_tail`, the body after its
  seventh and after its fourteenth part): a step's window is
  `2 (2^(2 w3) - 2 w3 - 1) + 5 ell + 5 + 2 (2^w3 - w3 - 1)` records;
* `gUnloop3HalfA_clean`, `gUnloop3HalfB_clean`: `W3b` steps; `gUnloop3Round_clean`: two halves;
  `gUnloop3Rounds_clean`: `W3a - 2` rounds;
* `gUnloop3_clean`: the rounds, the measurements of the helper and result registers, and the split
  lookup of the dlog correction (`2 ell + 2 + 2 (2^w3 - w3 - 1)` more records), which
  `Clean/OnePrime` consumes.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Clean

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.AliceBob.Compilation

variable {ae : ArrEnv} {dim : Nat}

set_option maxHeartbeats 400000 in
/-- The end of a `gUnloop3Step`, from the branch on its second measurement record (`hb` names the
body's tail `Y`). -/
theorem gUnloop3Step_tail (L : Lay) (hL : L.Ok) (K : Know) (cb : Nat) (envb : VarEnv) (Y : Circ)
    (hb : ∀ d, GadgetEnv.find abSourceGadgets "gUnloop3Step" = some d →
      ∃ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄, d.body = .seq c₁ (.seq c₂ (.seq c₃
        (.seq c₄ (.seq c₅ (.seq c₆ (.seq c₇ (.seq c₈ (.seq c₉ (.seq c₁₀ (.seq c₁₁ (.seq c₁₂
        (.seq c₁₃ (.seq c₁₄ Y))))))))))))))
    (hw3 : (GExpr.var "w3").eval envb ae = L.w3) (hell : (GExpr.var "ell").eval envb ae = L.ell)
    (had : (GExpr.var "addrBase").eval envb ae = L.addrBase)
    (hpp : (GExpr.var "ppBase").eval envb ae = L.ppBase)
    (hhp : (GExpr.var "helpBase").eval envb ae = L.helpBase)
    (hc : (GExpr.var "cb").eval envb ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) ≤
    L.recBase)
    (hK : ZeroOn K (L.W cb (cb +
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))) :
    CleanJ abSourceGadgets ae dim envb 0
    (K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 3))) Y
      (K.coarse L.top L.Z (L.R cb
      (cb + (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
      (2 ^ L.w3 - L.w3 - 1))))) := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, c₁₃, c₁₄, h⟩ := hb _ rfl
  simp only [Circ.seq.injEq] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  ev_simp at hw3 hell had hpp hhp hc
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1, hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  have hQ : 2 * L.w3 < 2 ^ (2 * L.w3) := Nat.lt_two_pow_self
  have hP : L.w3 < 2 ^ L.w3 := Nat.lt_two_pow_self
  have hPP : 2 ^ L.w3 + 2 ^ L.w3 ≤ 2 ^ (2 * L.w3) := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show L.w3 + 1 ≤ 2 * L.w3 by omega)
    rw [pow_succ] at this; omega
  -- the branch on the second record: the second lookup and the comparison of the complement
  refine CleanJ.seq (CleanJ.cifK
    (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5)))
    ?big (Know.Le.refl _) (Know.coarse_mono (by lay_tac))) ?_
  case big =>
    refine CleanJ.seq (CleanJ.weaken (lookupPP_clean _ 0 (2 * L.w3) (L.ell + 1) L.addrBase
        L.ppBase L.helpBase (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 3) _ _ _ _ _ _ _ _
        (by ev_simp [hw3])
        (by ev_simp [hell]) (by ev_simp [had]) (by ev_simp [hpp]) (by ev_simp [hhp]) (by ev_simp)
        (by ev_simp [hw3, hell, hc]) (by omega) (by omega) (by omega) (by omega) _ ?hlk)
        (Know.Le.refl _) (K₁ := K.coarse L.top L.Z
          (L.R cb (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 3 * L.ell + 3)))
        (Know.coarse_step (R₂ := L.R (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 3)
          (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 3 * L.ell + 3)) (by lay_tac) (by lay_tac)
          (by lay_tac) (by lay_tac))) ?_
    case hlk =>
      exact zeroOn_mono (zeroOn_coarse
        (R' := fun w ↦ decide (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 3 ≤ w ∧
        w < cb + (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))
        (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
    refine CleanJ.seq (CleanJ.loop_const (fun b hb ↦ CleanJ.weaken (CleanJ.X_forget
      (K := K.coarse L.top L.Z (L.R cb (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 3 * L.ell + 3)))
      (F := fun w ↦ decide (L.helpBase ≤ w ∧ w < L.helpBase + 3 * (L.ell + 1) ∧
        (w - L.helpBase) % 3 = 1))
      (by ev_simp [hhp, hell] at hb ⊢; simp only [decide_eq_true_eq]; omega))
      (Know.forget_le _ _) (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac)
        (by lay_tac) (by lay_tac)))) ?_
    refine CleanJ.seq (CleanJ.embed
      (CleanJ.weaken (compare_clean _ _ (L.ell + 1)
      (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 3 * L.ell + 3) _ _
        (by ev_simp [hell]) (by ev_simp [hw3, hell, hc]) (by omega)
        (by ev_simp [hhp]; omega) _ ?hcmp) (Know.Le.refl _)
        (K₁ := K.coarse L.top L.Z
          (L.R cb (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 4 * L.ell + 4)))
        (Know.coarse_step (R₂ := L.R (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 3 * L.ell + 3)
          (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 4 * L.ell + 4)) (by lay_tac)
          (by ev_simp [hhp]; lay_tac) (by ev_simp [hhp]; lay_tac) (by ev_simp [hhp]; lay_tac)))) ?_
    case hcmp =>
      exact zeroOn_mono (zeroOn_coarse
        (R' := fun w ↦ decide (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 3 * L.ell + 3 ≤ w ∧ w <
        cb + (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))
        (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by ev_simp [hhp]; lay_tac)
    refine CleanJ.seq (CleanJ.loop_const (fun b hb ↦ CleanJ.weaken (CleanJ.X_forget
      (K := K.coarse L.top L.Z (L.R cb (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 4 * L.ell + 4)))
      (F := fun w ↦ decide (L.helpBase ≤ w ∧ w < L.helpBase + 3 * (L.ell + 1) ∧
        (w - L.helpBase) % 3 = 1))
      (by ev_simp [hhp, hell] at hb ⊢; simp only [decide_eq_true_eq]; omega))
      (Know.forget_le _ _) (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac)
        (by lay_tac) (by lay_tac)))) ?_
    exact CleanJ.weaken (mxDescending_clean _ 0 (L.ell + 1) L.helpBase
      (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 4 * L.ell + 4) _ _ _ _
      (by ev_simp [hell]) (by ev_simp [hhp]) (by ev_simp) (by ev_simp [hw3, hell, hc]) _)
      (Know.Le.refl _) (Know.coarse_step_forget
        (R₂ := L.R (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 4 * L.ell + 4)
        (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5)) (by lay_tac) (by lay_tac)
        (by lay_tac))
  -- the split lookup on the two halves of the address register
  refine halfPair_open _ 0 L.w3 L.w3 L.addrBase L.ppBase (L.addrBase + L.w3)
    (L.ppBase + 2 ^ L.w3) _ _ _ _ _ _ (by ev_simp [hw3]) (by ev_simp [had]) (by ev_simp [hpp])
    (by ev_simp [hw3]) (by ev_simp [had, hw3]) (by ev_simp [hpp, hw3]) (by omega) (by omega) rfl
    (by omega) (by omega) _ _ _ (zeroOn_mono zeroOn_coarse_lanes (by lay_tac)) ?_
  refine CleanJ.seq (by pair_loop) (CleanJ.seq (by pair_loop) ?_)
  refine halfPair_close _ 0 L.w3 L.w3 L.addrBase L.ppBase (L.addrBase + L.w3) (L.ppBase + 2 ^ L.w3)
    (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5)
    (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 ^ L.w3 - L.w3 - 1) _ _ _ _ _ _ _ _
    (by ev_simp [hw3]) (by ev_simp [had])
    (by ev_simp [hpp]) (by ev_simp [hw3, hell, hc]) (by ev_simp [hw3])
    (by ev_simp [had, hw3]) (by ev_simp [hpp, hw3]) (by ev_simp [hw3, hell, hc])
    (by omega) (by omega) rfl (by omega) (by omega) (by omega) (by omega) L.top L.Z
    (L.R cb (cb + (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
      (2 ^ L.w3 - L.w3 - 1)))) _ _ _ (by omega) (by lay_tac) zeroOn_coarse_lanes (by lay_tac) ?hrec
    (fun S hS hA ↦ ?_)
  case hrec =>
    exact zeroOn_mono (zeroOn_coarse
      (R' := fun w ↦ decide (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 ≤ w ∧ w <
      cb + (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  -- the address register is cleared
  refine CleanJ.seq (cxCascade_clean _ 0 L.w3 1 L.addrBase _ _ _ _ _ (by ev_simp [hw3])
    (by ev_simp) (by ev_simp [had]) (Or.inl rfl) S) ?_
  exact CleanJ.weaken (cxCascade_clean _ 0 L.w3 1 (L.addrBase + L.w3) _ _ _ _ _ (by ev_simp [hw3])
    (by ev_simp) (by ev_simp [had, hw3]) (Or.inl rfl) _) (Know.Le.refl _)
    (Know.coarse_le_of (zeroOn_forget (zeroOn_forget hS (by ev_simp; lay_tac))
      (by ev_simp; lay_tac))
      (Agree.forget (Agree.forget (Agree.trans ((Agree.coarse (T := L.top) (Z := L.Z)
        (R := L.R cb (cb + 2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5)) K
        (by lay_tac)).mono (by lay_tac)) hA) (by ev_simp; lay_tac)) (by ev_simp; lay_tac)))

set_option maxHeartbeats 300000 in
/-- The middle of a `gUnloop3Step`: the control lane measured twice, with its corrections (`hb`
names the body after its seventh part, `X`). -/
theorem gUnloop3Step_mid (L : Lay) (hL : L.Ok) (K : Know) (cb : Nat) (envb : VarEnv) (X : Circ)
    (hb : ∀ d, GadgetEnv.find abSourceGadgets "gUnloop3Step" = some d →
      ∃ c₁ c₂ c₃ c₄ c₅ c₆ c₇, d.body = .seq c₁ (.seq c₂ (.seq c₃ (.seq c₄ (.seq c₅ (.seq c₆
        (.seq c₇ X)))))))
    (hw3 : (GExpr.var "w3").eval envb ae = L.w3) (hell : (GExpr.var "ell").eval envb ae = L.ell)
    (had : (GExpr.var "addrBase").eval envb ae = L.addrBase)
    (hpp : (GExpr.var "ppBase").eval envb ae = L.ppBase)
    (hhp : (GExpr.var "helpBase").eval envb ae = L.helpBase)
    (hc : (GExpr.var "cb").eval envb ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) ≤
    L.recBase)
    (hK : ZeroOn K (L.W cb (cb +
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))) :
    CleanJ abSourceGadgets ae dim envb 0
    (K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 1))) X
      (K.coarse L.top L.Z (L.R cb
      (cb + (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
      (2 ^ L.w3 - L.w3 - 1))))) := by
  have hL' := hL
  have hb' := hb
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, h⟩ := hb _ rfl
  simp only [Circ.seq.injEq] at h
  obtain ⟨-, -, -, -, -, -, -, rfl⟩ := h
  have hw3₀ := hw3
  have hell₀ := hell
  have had₀ := had
  have hpp₀ := hpp
  have hhp₀ := hhp
  have hc₀ := hc
  ev_simp at hw3 hell had hpp hhp hc
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1, hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  have hQ : 2 * L.w3 < 2 ^ (2 * L.w3) := Nat.lt_two_pow_self
  have hP : L.w3 < 2 ^ L.w3 := Nat.lt_two_pow_self
  -- the control lane measured into the first record, reset, and corrected twice
  refine CleanJ.seq (CleanJ.weaken (CleanJ.H_forget
      (K := K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 1)))
      (F := fun w ↦ decide (w = L.helpBase + 3 * L.ell + 5))
      (by ev_simp [hell, hhp]; simp only [decide_eq_true_eq]; omega)) (Know.forget_le _ _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 1)))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by lay_tac) (by lay_tac))) ?_
  refine CleanJ.reassoc (CleanJ.seq (CleanJ.weaken CleanJ.mx (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 2)))
      (Know.coarse_le_of (zeroOn_forget (zeroOn_forget zeroOn_coarse_lanes
        (by ev_simp [hell, hhp]; lay_tac)) (by ev_simp [hw3, hell, hc]; lay_tac))
        (Agree.forget (Agree.forget ((Agree.coarse (T := L.top) (Z := L.Z)
          (R := L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 1)) K (by lay_tac)).mono
          (by lay_tac))
          (by ev_simp [hell, hhp]; lay_tac)) (by ev_simp [hw3, hell, hc]; lay_tac)))) ?_)
  refine CleanJ.seq (CleanJ.cifK (CleanJ.weaken (CleanJ.X_forget
      (K := K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 2)))
      (F := fun w ↦ decide (w = L.helpBase + 3 * L.ell + 5))
      (by ev_simp [hell, hhp]; simp only [decide_eq_true_eq]; omega)) (Know.forget_le _ _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 2)))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by lay_tac) (by lay_tac)))
      (Know.Le.refl _) (Know.Le.refl _)) ?_
  refine CleanJ.seq (CleanJ.cifK (CleanJ.weaken (CleanJ.X_forget
      (K := K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 2)))
      (F := fun w ↦ decide (w = L.helpBase + 3 * L.ell + 5))
      (by ev_simp [hell, hhp]; simp only [decide_eq_true_eq]; omega)) (Know.forget_le _ _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 2)))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by lay_tac) (by lay_tac)))
      (Know.Le.refl _) (Know.Le.refl _)) ?_
  -- measured again into the second record and reset
  refine CleanJ.reassoc (CleanJ.seq (CleanJ.weaken CleanJ.mx (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 3)))
      (Know.coarse_le_of (zeroOn_forget (zeroOn_forget zeroOn_coarse_lanes
        (by ev_simp [hell, hhp]; lay_tac)) (by ev_simp [hw3, hell, hc]; lay_tac))
        (Agree.forget (Agree.forget ((Agree.coarse (T := L.top) (Z := L.Z)
          (R := L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 2)) K (by lay_tac)).mono
          (by lay_tac))
          (by ev_simp [hell, hhp]; lay_tac)) (by ev_simp [hw3, hell, hc]; lay_tac)))) ?_)
  exact gUnloop3Step_tail L hL' K cb envb _
    (fun d hd ↦ by
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, h⟩ := hb' d hd
      exact ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, _, _, _, _, _, _, _, h⟩)
    hw3₀ hell₀ had₀ hpp₀ hhp₀ hc₀ hcb hcbe hK

set_option maxHeartbeats 300000 in
/-- **`gUnloop3Step`**: from a start with its lanes and its window of records at `0`, a step of the
uncomputation ends in the coarse state over that window. -/
theorem gUnloop3Step_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ : GExpr) (he₁ : e₁.eval env ae = L.w3)
    (he₂ : e₂.eval env ae = L.ell) (he₆ : e₆.eval env ae = L.addrBase)
    (he₇ : e₇.eval env ae = L.ppBase) (he₈ : e₈.eval env ae = L.helpBase)
    (he₁₃ : e₁₃.eval env ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) ≤
    L.recBase) (K : Know)
    (hK : ZeroOn K (L.W cb (cb +
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))) :
    CleanJ abSourceGadgets ae dim env 0 K
      (.call "gUnloop3Step" [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb
      (cb + (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
      (2 ^ L.w3 - L.w3 - 1))))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  have hL' := hL
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1, hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  have hQ : 2 * L.w3 < 2 ^ (2 * L.w3) := Nat.lt_two_pow_self
  have hP : L.w3 < 2 ^ L.w3 := Nat.lt_two_pow_self
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  intro d hd
  have hbody := hd
  simp only [abSourceGadgets, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  refine CleanJ.weaken (K := K.coarse L.top L.Z (L.R cb cb)) ?_ (Know.coarse_le_self hZ)
    (Know.Le.refl _)
  -- the two windows into the address register
  refine CleanJ.seq (CleanJ.weaken (cxCascade_clean _ 0 L.w3 1 (L.addrBase + L.w3) _ _ _ _ _
      (by ev_simp [he₁]) (by ev_simp) (by ev_simp [he₁, he₆]) (Or.inl rfl) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb cb))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by ev_simp; lay_tac)
        (by ev_simp; lay_tac))) ?_
  refine CleanJ.seq (CleanJ.weaken (cxCascade_clean _ 0 L.w3 1 L.addrBase _ _ _ _ _
      (by ev_simp [he₁]) (by ev_simp) (by ev_simp [he₆]) (Or.inl rfl) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb cb))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by ev_simp; lay_tac)
        (by ev_simp; lay_tac))) ?_
  -- the first lookup into the helper register
  refine CleanJ.seq (CleanJ.weaken (lookupPP_clean _ 0 (2 * L.w3) (L.ell + 1) L.addrBase L.ppBase
      L.helpBase cb _ _ _ _ _ _ _ _ (by ev_simp [he₁]) (by ev_simp [he₂]) (by ev_simp [he₆])
      (by ev_simp [he₇]) (by ev_simp [he₈]) (by ev_simp) (by ev_simp [he₁₃]) (by omega)
      (by omega) (by omega) (by omega) _ ?hlk) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1))))
      (Know.coarse_step (R₂ := L.R cb (cb + (2 ^ (2 * L.w3) - 2 * L.w3 - 1))) (by lay_tac)
        (by lay_tac) (by lay_tac) (by lay_tac))) ?_
  case hlk =>
    exact zeroOn_mono (zeroOn_coarse
      (R' := fun w ↦ decide (cb ≤ w ∧ w <
      cb + (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  -- the modular addition and the measurements of the data lanes
  refine CleanJ.seq (CleanJ.embed
    (CleanJ.weaken (modAddSub_clean _ _ L.ell (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1) _ _
      (by ev_simp [he₂]) (by ev_simp [he₁, he₁₃]) (by ev_simp [he₈]; omega) _ ?hms)
      (Know.Le.refl _) (K₁ := K.coarse L.top L.Z
        (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + L.ell)))
      (Know.coarse_step (R₂ := L.R (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1)
        (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + L.ell)) (by lay_tac) (by ev_simp [he₈]; lay_tac)
        (by ev_simp [he₈]; lay_tac) (by ev_simp [he₈]; lay_tac)))) ?_
  case hms =>
    exact zeroOn_mono (zeroOn_coarse
      (R' := fun w ↦ decide (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 ≤ w ∧ w <
      cb + (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by ev_simp [he₈]; lay_tac)
  refine CleanJ.seq (CleanJ.weaken
    (mxDescending_clean _ 0 (L.ell + 1) L.helpBase (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + L.ell)
      _ _ _ _ (by ev_simp [he₂]) (by ev_simp [he₈]) (by ev_simp)
      (by ev_simp [he₁, he₂, he₁₃]) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 2 * L.ell + 1)))
      (Know.coarse_step_forget
        (R₂ := L.R (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + L.ell)
        (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 2 * L.ell + 1)) (by lay_tac)
        (by lay_tac) (by lay_tac))) ?_
  -- the top data lane copied onto the control lane, the conditional add of the modulus
  refine CleanJ.seq (CleanJ.weaken (CleanJ.CX_forget
      (K := K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 2 * L.ell + 1)))
      (F := fun w ↦ decide (w = L.helpBase + 3 * L.ell + 5))
      (by ev_simp [he₂, he₈]; simp only [decide_eq_true_eq]; omega)) (Know.forget_le _ _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 2 * L.ell + 1)))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by lay_tac) (by lay_tac))) ?_
  refine CleanJ.seq (CleanJ.embed (CleanJ.weaken (condAdd_clean _ _ (L.ell + 1)
      (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 2 * L.ell + 1) _ _ _ _ (by ev_simp [he₂])
      (by ev_simp [he₁, he₂, he₁₃]) (by ev_simp [he₈]; omega) _ ?hca) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z (L.R cb (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 1)))
      (Know.coarse_step (R₂ := L.R (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 2 * L.ell + 1)
        (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 3 * L.ell + 1)) (by lay_tac)
        (by ev_simp [he₈]; lay_tac) (by ev_simp [he₈]; lay_tac) (by ev_simp [he₈]; lay_tac)))) ?_
  case hca =>
    exact zeroOn_mono (zeroOn_coarse
      (R' := fun w ↦ decide (cb + 2 ^ (2 * L.w3) - 2 * L.w3 - 1 + 2 * L.ell + 1 ≤ w ∧
      w < cb + (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))
      (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by ev_simp [he₈]; lay_tac)
  exact gUnloop3Step_mid L hL' K cb _ _
    (fun d hd ↦ by rw [hbody] at hd; cases hd; exact ⟨_, _, _, _, _, _, _, rfl⟩)
    (by ev_simp [he₁]) (by ev_simp [he₂]) (by ev_simp [he₆]) (by ev_simp [he₇])
    (by ev_simp [he₈]) (by ev_simp [he₁₃]) hcb hcbe hK

/-- **`gUnloop3HalfA`**: `W3b` steps of the uncomputation, each in its own window. -/
theorem gUnloop3HalfA_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ e₁₄ : GExpr) (he₁ : e₁.eval env ae = L.w3)
    (he₃ : e₃.eval env ae = L.W3b) (he₄ : e₄.eval env ae = L.ell)
    (he₈ : e₈.eval env ae = L.addrBase) (he₉ : e₉.eval env ae = L.ppBase)
    (he₁₀ : e₁₀.eval env ae = L.helpBase) (he₁₄ : e₁₄.eval env ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
    (2 ^ L.w3 - L.w3 - 1)) ≤ L.recBase) (K : Know)
    (hK : ZeroOn K (L.W cb (cb + L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))) :
    CleanJ abSourceGadgets ae dim env 0 K
      (.call "gUnloop3HalfA" [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄]
        MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb
      (cb + L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
      (2 ^ L.w3 - L.w3 - 1))))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  have hL' := hL
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1, hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.weaken (K := K.coarse L.top L.Z (L.R cb cb)) ?_ (Know.coarse_le_self hZ)
    (Know.Le.refl _)
  refine CleanJ.forRange_le
    (fun k ↦ K.coarse L.top L.Z
    (L.R cb (cb + k * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
    (2 ^ L.w3 - L.w3 - 1))))) (fun k hk ↦ ?_) (Know.coarse_mono (by lay_tac)) ?_
  · ev_simp [he₃] at hk
    have hZ1 : (k + 1) * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
    (2 ^ L.w3 - L.w3 - 1)) =
    k * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) +
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) :=
    Nat.succ_mul _ _
    have hZ2 : (k + 1) * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
      (2 ^ L.w3 - L.w3 - 1)) ≤
      L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    refine CleanJ.weaken (gUnloop3Step_clean L hL' _
      (cb + k * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) _
      _ _ _ _ _ _ _ _ _ _ _ _
      (by ev_simp [he₁]) (by ev_simp [he₄]) (by ev_simp [he₈]) (by ev_simp [he₉])
      (by ev_simp [he₁₀]) (by ev_simp [he₁, he₄, he₁₄, Nat.zero_add]) (by omega) (by omega) _
      ?hstep) (Know.Le.refl _) ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))
    case hstep =>
      exact zeroOn_mono (zeroOn_coarse
        (R' := fun w ↦ decide (cb + k *
        (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) ≤ w ∧
        w < cb + k * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
        (2 ^ L.w3 - L.w3 - 1)) +
        (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))
        (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  · ev_simp [he₃]
    exact Know.Le.refl _

/-- **`gUnloop3HalfB`**: the second `W3b` steps of a round, each in its own window. -/
theorem gUnloop3HalfB_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ e₁₄ e₁₅ : GExpr) (he₁ : e₁.eval env ae = L.w3)
    (he₃ : e₃.eval env ae = L.W3b) (he₄ : e₄.eval env ae = L.ell)
    (he₈ : e₈.eval env ae = L.addrBase) (he₉ : e₉.eval env ae = L.ppBase)
    (he₁₀ : e₁₀.eval env ae = L.helpBase) (he₁₅ : e₁₅.eval env ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
    (2 ^ L.w3 - L.w3 - 1)) ≤ L.recBase) (K : Know)
    (hK : ZeroOn K (L.W cb (cb + L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))) :
    CleanJ abSourceGadgets ae dim env 0 K
      (.call "gUnloop3HalfB" [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅]
        MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb
      (cb + L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
      (2 ^ L.w3 - L.w3 - 1))))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  have hL' := hL
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1, hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.weaken (K := K.coarse L.top L.Z (L.R cb cb)) ?_ (Know.coarse_le_self hZ)
    (Know.Le.refl _)
  refine CleanJ.forRange_le
    (fun k ↦ K.coarse L.top L.Z
    (L.R cb (cb + k * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
    (2 ^ L.w3 - L.w3 - 1))))) (fun k hk ↦ ?_) (Know.coarse_mono (by lay_tac)) ?_
  · ev_simp [he₃] at hk
    have hZ1 : (k + 1) * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
    (2 ^ L.w3 - L.w3 - 1)) =
    k * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) +
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) :=
    Nat.succ_mul _ _
    have hZ2 : (k + 1) * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
      (2 ^ L.w3 - L.w3 - 1)) ≤
      L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    refine CleanJ.weaken (gUnloop3Step_clean L hL' _
      (cb + k * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) _
      _ _ _ _ _ _ _ _ _ _ _ _
      (by ev_simp [he₁]) (by ev_simp [he₄]) (by ev_simp [he₈]) (by ev_simp [he₉])
      (by ev_simp [he₁₀]) (by ev_simp [he₁, he₄, he₁₅, Nat.zero_add]) (by omega) (by omega) _
      ?hstep) (Know.Le.refl _) ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))
    case hstep =>
      exact zeroOn_mono (zeroOn_coarse
        (R' := fun w ↦ decide (cb + k *
        (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) ≤ w ∧
        w < cb + k * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
        (2 ^ L.w3 - L.w3 - 1)) +
        (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))
        (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  · ev_simp [he₃]
    exact Know.Le.refl _

/-- **`gUnloop3Round`**: the two halves of a round, with the phase corrections and the swap of
the result into the helper register between them. -/
theorem gUnloop3Round_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ e₁₄ e₁₅ : GExpr) (he₁ : e₁.eval env ae = L.w3)
    (he₃ : e₃.eval env ae = L.W3b) (he₄ : e₄.eval env ae = L.ell)
    (he₇ : e₇.eval env ae = L.resBase) (he₈ : e₈.eval env ae = L.addrBase)
    (he₉ : e₉.eval env ae = L.ppBase) (he₁₀ : e₁₀.eval env ae = L.helpBase)
    (he₁₅ : e₁₅.eval env ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + 2 * L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) ≤ L.recBase)
    (K : Know) (hK : ZeroOn K
    (L.W cb (cb + 2 * L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))) :
    CleanJ abSourceGadgets ae dim env 0 K
      (.call "gUnloop3Round" [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅]
        MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb
      (cb + 2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
      (2 ^ L.w3 - L.w3 - 1))))) := by
  have hL' := hL
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1, hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  have h2 : 2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
    (2 ^ L.w3 - L.w3 - 1)) =
    L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) +
    L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) := by
    ring
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (gUnloop3HalfA_clean L hL' _ cb _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by ev_simp [he₁])
    (by ev_simp [he₃]) (by ev_simp [he₄]) (by ev_simp [he₈]) (by ev_simp [he₉])
    (by ev_simp [he₁₀]) (by ev_simp [he₁₅]) hcb (by omega) K (zeroOn_mono hK (by lay_tac))) ?_
  refine CleanJ.seq (ventCorrectAt_clean _ 0 _ _ _ _ _ _) ?_
  refine CleanJ.seq (CleanJ.weaken (accYSwapG_clean _ 0 (L.ell + 1) (L.resBase + 1)
      (L.helpBase + 1) _ _ _ _ _ (by ev_simp [he₄]) (by ev_simp [he₇]) (by ev_simp)
      (by ev_simp [he₁₀]) (by ev_simp) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z
        (L.R cb (cb + L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
        (2 ^ L.w3 - L.w3 - 1)))))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by ev_simp; lay_tac)
        (by ev_simp; lay_tac))) ?_
  refine CleanJ.weaken (gUnloop3HalfB_clean L hL' _
    (cb + L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ev_simp [he₁]) (by ev_simp [he₃]) (by ev_simp [he₄]) (by ev_simp [he₈]) (by ev_simp [he₉])
    (by ev_simp [he₁₀]) (by ev_simp [he₁, he₃, he₄, he₁₅]) (by omega) (by omega) _ ?hB)
    (Know.Le.refl _) ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))
  case hB =>
    exact zeroOn_mono (zeroOn_coarse
      (R' := fun w ↦ decide (cb + L.W3b *
      (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) ≤ w ∧
      w < cb + 2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
      (2 ^ L.w3 - L.w3 - 1)))) (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)

/-- **`gUnloop3Rounds`**: `W3a - 2` rounds, each in its own window. -/
theorem gUnloop3Rounds_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ e₁₄ : GExpr) (he₁ : e₁.eval env ae = L.w3)
    (he₂ : e₂.eval env ae = L.W3a) (he₃ : e₃.eval env ae = L.W3b) (he₄ : e₄.eval env ae = L.ell)
    (he₇ : e₇.eval env ae = L.resBase) (he₈ : e₈.eval env ae = L.addrBase)
    (he₉ : e₉.eval env ae = L.ppBase) (he₁₀ : e₁₀.eval env ae = L.helpBase)
    (he₁₄ : e₁₄.eval env ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + (L.W3a - 2) *
    (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
    (2 ^ L.w3 - L.w3 - 1))) ≤ L.recBase) (K : Know)
    (hK : ZeroOn K (L.W cb (cb + (L.W3a - 2) *
    (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
    (2 ^ L.w3 - L.w3 - 1)))))) : CleanJ abSourceGadgets ae dim env 0 K
      (.call "gUnloop3Rounds" [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄]
        MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb
      (cb + (L.W3a - 2) * (2 * L.W3b *
      (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)))))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  have hL' := hL
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1, hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.weaken (K := K.coarse L.top L.Z (L.R cb cb)) ?_ (Know.coarse_le_self hZ)
    (Know.Le.refl _)
  refine CleanJ.forRange_le
    (fun u ↦ K.coarse L.top L.Z
    (L.R cb (cb + u * (2 * L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))))
    (fun u hu ↦ ?_) (Know.coarse_mono (by lay_tac)) ?_
  · ev_simp [he₂] at hu
    have hZ1 : (u + 1) * (2 * L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) =
    u * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
    (2 ^ L.w3 - L.w3 - 1))) + 2 * L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)) :=
      Nat.succ_mul _ _
    have hZ2 : (u + 1) * (2 * L.W3b *
      (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) ≤
      (L.W3a - 2) * (2 * L.W3b *
      (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) :=
      Nat.mul_le_mul_right _ (by omega)
    refine CleanJ.weaken (gUnloop3Round_clean L hL' _
      (cb + u * (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
      (2 ^ L.w3 - L.w3 - 1))))
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by ev_simp [he₁]) (by ev_simp [he₃]) (by ev_simp [he₄])
      (by ev_simp [he₇]) (by ev_simp [he₈]) (by ev_simp [he₉]) (by ev_simp [he₁₀])
      (by ev_simp [he₁, he₃, he₄, he₁₄, Nat.zero_add]) (by omega) (by omega) _ ?hstep)
      (Know.Le.refl _) ((Know.coarse_mono (by lay_tac)).trans (Know.coarse_twice K))
    case hstep =>
      exact zeroOn_mono (zeroOn_coarse
        (R' := fun w ↦ decide (cb + u *
        (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
        (2 ^ L.w3 - L.w3 - 1))) ≤ w ∧
        w < cb + u * (2 * L.W3b *
        (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 *
        L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))))
        (zeroOn_mono hK (by lay_tac)) (by lay_tac)) (by lay_tac)
  · ev_simp [he₂]
    exact Know.Le.refl _

set_option maxHeartbeats 300000 in
/-- **`gUnloop3`**: the rounds, the measurements of the helper and result registers, and the
split lookup of the correction on the dlog register. -/
theorem gUnloop3_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ e₁₄ e₁₅ : GExpr) (he₁ : e₁.eval env ae = L.w3)
    (he₂ : e₂.eval env ae = L.W3a) (he₃ : e₃.eval env ae = L.W3b) (he₄ : e₄.eval env ae = L.ell)
    (he₇ : e₇.eval env ae = L.resBase) (he₈ : e₈.eval env ae = L.addrBase)
    (he₉ : e₉.eval env ae = L.ppBase) (he₁₀ : e₁₀.eval env ae = L.helpBase)
    (he₁₅ : e₁₅.eval env ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + ((L.W3a - 2) *
    (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
    (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)) ≤ L.recBase) (K : Know)
    (hK : ZeroOn K (L.W cb (cb +
    ((L.W3a - 2) * (2 * L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell +
    2 + 2 * (2 ^ L.w3 - L.w3 - 1))))) : CleanJ abSourceGadgets ae dim env 0 K
      (.call "gUnloop3" [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄, e₁₅]
        MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb
      (cb + ((L.W3a - 2) * (2 * L.W3b *
      (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 *
      L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1))))) := by
  have hL' := hL
  obtain ⟨hcl, hclD, hf', hell', hdlog, hacc', hres, hhelp, haddr, hpp', hrec, hw1, hw3', hw4,
    ha1, ha3, ha4, hp1, hp3, hp4, hres3, hres4, hW3a⟩ := hL
  have hP : L.w3 < 2 ^ L.w3 := Nat.lt_two_pow_self
  have hPP : 2 ^ L.w3 + 2 ^ L.w3 ≤ 2 ^ (2 * L.w3) := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show L.w3 + 1 ≤ 2 * L.w3 by omega)
    rw [pow_succ] at this; omega
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  -- the rounds
  refine CleanJ.seq (gUnloop3Rounds_clean L hL' _ cb _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by ev_simp [he₁])
    (by ev_simp [he₂]) (by ev_simp [he₃]) (by ev_simp [he₄]) (by ev_simp [he₇]) (by ev_simp [he₈])
    (by ev_simp [he₉]) (by ev_simp [he₁₀]) (by ev_simp [he₁₅]) hcb (by omega) K
    (zeroOn_mono hK (by lay_tac))) ?_
  -- the helper register's data lanes, then the result register, measured
  refine CleanJ.seq (CleanJ.weaken
    (mzDescending_clean _ 0 (L.ell + 1) (L.helpBase + 1)
    (cb + (L.W3a - 2) * (2 * L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1)))) _ _ _ _
      (by ev_simp [he₄]) (by ev_simp [he₁₀]) (by ev_simp)
      (by ev_simp [he₁, he₂, he₃, he₄, he₁₅]) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z
        (L.R cb (cb + (L.W3a - 2) *
        (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
        (2 ^ L.w3 - L.w3 - 1))) + L.ell + 1)))
      (Know.coarse_step_forget
        (R₂ := L.R (cb + (L.W3a - 2) *
        (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
        (2 ^ L.w3 - L.w3 - 1))))
        (cb + (L.W3a - 2) * (2 * L.W3b *
        (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + L.ell +
        1)) (by lay_tac) (by lay_tac) (by lay_tac))) ?_
  refine CleanJ.seq (K₁ := K.coarse L.top L.Z
    (L.R cb (cb + (L.W3a - 2) *
    (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
    (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2)))
    (CleanJ.forRange_le (fun b ↦ K.coarse L.top L.Z
    (L.R cb (cb + (L.W3a - 2) *
    (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
    (2 ^ L.w3 - L.w3 - 1))) + L.ell + 1 + b))) (fun b hb ↦ ?_) (Know.Le.refl _) ?_) ?_
  · ev_simp [he₄] at hb
    exact CleanJ.weaken CleanJ.hmx (Know.Le.refl _)
      (Know.coarse_le_of (zeroOn_forget (zeroOn_forget zeroOn_coarse_lanes
        (by ev_simp [he₇]; lay_tac)) (by ev_simp [he₁, he₂, he₃, he₄, he₁₅]; lay_tac))
        (Agree.forget (Agree.forget ((Agree.coarse (T := L.top) (Z := L.Z)
          (R := L.R cb (cb + (L.W3a - 2) *
          (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
          (2 ^ L.w3 - L.w3 - 1))) + L.ell + 1 + b)) K (by lay_tac)).mono (by lay_tac))
          (by ev_simp [he₇]; lay_tac)) (by ev_simp [he₁, he₂, he₃, he₄, he₁₅]; lay_tac)))
  · ev_simp [he₄]
    exact Know.coarse_mono (by lay_tac)
  -- the dlog register's window into the address register, the split lookup of the correction
  refine CleanJ.seq (CleanJ.weaken (cxCascade_clean _ 0 (2 * L.w3) 1 L.addrBase _ _ _ _ _
      (by ev_simp [he₁]) (by ev_simp) (by ev_simp [he₈]) (Or.inl rfl) _) (Know.Le.refl _)
      (K₁ := K.coarse L.top L.Z
        (L.R cb (cb + (L.W3a - 2) *
        (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
        (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2)))
      (Know.coarse_step_forget (R₂ := fun _ ↦ false) (by lay_tac) (by ev_simp; lay_tac)
        (by ev_simp; lay_tac))) ?_
  refine halfPair_open _ 0 L.w3 L.w3 L.addrBase L.ppBase (L.addrBase + L.w3)
    (L.ppBase + 2 ^ L.w3) _ _ _ _ _ _ (by ev_simp [he₁]) (by ev_simp [he₈]) (by ev_simp [he₉])
    (by ev_simp [he₁]) (by ev_simp [he₈, he₁]) (by ev_simp [he₉, he₁]) (by omega) (by omega) rfl
    (by omega) (by omega) _ _ _ (zeroOn_mono zeroOn_coarse_lanes (by lay_tac)) ?_
  refine CleanJ.seq (by pair_loop) ?_
  refine halfPair_close _ 0 L.w3 L.w3 L.addrBase L.ppBase (L.addrBase + L.w3) (L.ppBase + 2 ^ L.w3)
    (cb + (L.W3a - 2) * (2 * L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell +
    2) (cb + (L.W3a - 2) * (2 * L.W3b *
    (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell +
    2 + 2 ^ L.w3 - L.w3 - 1) _ _ _ _ _ _ _ _
    (by ev_simp [he₁]) (by ev_simp [he₈]) (by ev_simp [he₉])
    (by ev_simp [he₁, he₂, he₃, he₄, he₁₅]) (by ev_simp [he₁]) (by ev_simp [he₈, he₁])
    (by ev_simp [he₉, he₁]) (by ev_simp [he₁, he₂, he₃, he₄, he₁₅]) (by omega) (by omega) rfl
    (by omega) (by omega) (by omega) (by omega) L.top L.Z
      (L.R cb (cb + ((L.W3a - 2) *
      (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
      (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)))) _ _ _ (by omega)
    (by lay_tac) zeroOn_coarse_lanes (by lay_tac) ?hrec (fun S hS hA ↦ ?_)
  case hrec =>
    exact zeroOn_mono (zeroOn_coarse
      (R' := fun w ↦ decide (cb + (L.W3a - 2) *
      (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
      (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2 ≤ w ∧
      w < cb + ((L.W3a - 2) * (2 * L.W3b *
      (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 * (2 ^ L.w3 - L.w3 - 1))) + 2 *
      L.ell + 2 + 2 * (2 ^ L.w3 - L.w3 - 1)))) (zeroOn_mono hK (by lay_tac)) (by lay_tac))
      (by lay_tac)
  exact CleanJ.weaken (cxCascade_clean _ 0 (2 * L.w3) 1 L.addrBase _ _ _ _ _ (by ev_simp [he₁])
    (by ev_simp) (by ev_simp [he₈]) (Or.inl rfl) _) (Know.Le.refl _)
    (Know.coarse_le_of (zeroOn_forget hS (by ev_simp; lay_tac))
      (Agree.forget (Agree.trans ((Agree.coarse (T := L.top) (Z := L.Z)
        (R := L.R cb (cb + (L.W3a - 2) *
        (2 * L.W3b * (2 * (2 ^ (2 * L.w3) - 2 * L.w3 - 1) + 5 * L.ell + 5 + 2 *
        (2 ^ L.w3 - L.w3 - 1))) + 2 * L.ell + 2)) K (by lay_tac)).mono (by lay_tac)) hA)
        (by ev_simp; lay_tac)))

#verify_clean gUnloop3Step_tail
#verify_clean gUnloop3Step_mid
#verify_clean gUnloop3Step_clean
#verify_clean gUnloop3HalfA_clean
#verify_clean gUnloop3HalfB_clean
#verify_clean gUnloop3Round_clean
#verify_clean gUnloop3Rounds_clean
#verify_clean gUnloop3_clean

end FormalRV.Audit.AliceBob.Semantic.Clean
