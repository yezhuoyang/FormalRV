import FormalRV.Audit.AliceBob.Semantic.Clean.Frame

/-!
# Clean targets in `AliceBob.prog`: the reduction loops

The coarse contracts of `gLoop2Step` and `gUnloop2Step` (an add-constant and a conditional add on a
`cl`-bit window of the dlog register) and of the loops `abReduce` and `abUnreduce` over them;
`Clean/OnePrime` consumes the two loops.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.AliceBob.Semantic.Clean

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.AliceBob.Compilation

variable {ae : ArrEnv} {dim : Nat}

/-- **`gLoop2Step`**: the constant addition and the conditional add on the dlog window at `d`, in a
window of `2 cl - 1` records, end in the coarse state over it. -/
theorem gLoop2Step_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (d cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ : GExpr) (he₁ : e₁.eval env ae = L.cl) (he₂ : e₂.eval env ae = L.cl)
    (he₄ : e₄.eval env ae = L.dlogBase + 3 * d) (he₅ : e₅.eval env ae = cb)
    (hd : d + L.cl + 1 ≤ L.D) (hcb : L.top ≤ cb) (hcbe : cb + (2 * L.cl - 1) ≤ L.recBase)
    (K : Know) (hK : ZeroOn K (L.W cb (cb + (2 * L.cl - 1)))) :
    CleanJ abSourceGadgets ae dim env 0 K (.call "gLoop2Step" [e₁, e₂, e₃, e₄, e₅] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb (cb + (2 * L.cl - 1)))) := by
  obtain ⟨hcl, hclD, hf, hell, hdlog, hacc, hres, hhelp, haddr, hpp, hrec, -⟩ := hL
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (K₁ := K.coarse L.top L.Z (L.R cb (cb + L.cl)))
    (CleanJ.embed (CleanJ.weaken (addConst_clean _ _ (L.cl + 1) cb _ _ _ ?_ ?_ ?_ K ?_)
      (Know.Le.refl _) ?_))
    (CleanJ.embed (CleanJ.weaken (condAdd_clean _ _ L.cl (cb + L.cl) _ _ _ _ ?_ ?_ ?_ _ ?_)
      (Know.Le.refl _) ?_))
  all_goals ev_simp [he₁, he₂, he₄, he₅]
  · omega
  · intro w hw; apply hK; revert w; lay_tac
  · refine Know.coarse_of hZ ?_ ?_ ?_ <;> lay_tac
  · omega
  · intro w hw
    refine zeroOn_coarse (R' := fun w ↦ decide (cb + L.cl ≤ w ∧ w < cb + (2 * L.cl - 1)))
      (fun w hw ↦ hK w ?_) ?_ w ?_
    · revert w; lay_tac
    · lay_tac
    · revert w; lay_tac
  · refine Know.coarse_step (R₂ := L.R (cb + L.cl) (cb + (2 * L.cl - 1))) ?_ ?_ ?_ ?_ <;> lay_tac

/-- **`gUnloop2Step`**: the conditional add and the constant addition on the dlog window at `d`, in
a window of `2 cl - 1` records, end in the coarse state over it. -/
theorem gUnloop2Step_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (d cb : Nat)
    (e₁ e₂ e₃ e₄ e₅ : GExpr) (he₁ : e₁.eval env ae = L.cl) (he₂ : e₂.eval env ae = L.cl)
    (he₄ : e₄.eval env ae = L.dlogBase + 3 * d) (he₅ : e₅.eval env ae = cb)
    (hd : d + L.cl + 1 ≤ L.D) (hcb : L.top ≤ cb) (hcbe : cb + (2 * L.cl - 1) ≤ L.recBase)
    (K : Know) (hK : ZeroOn K (L.W cb (cb + (2 * L.cl - 1)))) :
    CleanJ abSourceGadgets ae dim env 0 K (.call "gUnloop2Step" [e₁, e₂, e₃, e₄, e₅] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb (cb + (2 * L.cl - 1)))) := by
  obtain ⟨hcl, hclD, hf, hell, hdlog, hacc, hres, hhelp, haddr, hpp, hrec, -⟩ := hL
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (K₁ := K.coarse L.top L.Z (L.R cb (cb + (L.cl - 1))))
    (CleanJ.embed (CleanJ.weaken (condAdd_clean _ _ L.cl cb _ _ _ _ ?_ ?_ ?_ K ?_)
      (Know.Le.refl _) ?_))
    (CleanJ.embed (CleanJ.weaken (addConst_clean _ _ (L.cl + 1) (cb + (L.cl - 1)) _ _ _ ?_ ?_ ?_
      _ ?_) (Know.Le.refl _) ?_))
  all_goals ev_simp [he₁, he₂, he₄, he₅]
  · omega
  · intro w hw; apply hK; revert w; lay_tac
  · refine Know.coarse_of hZ ?_ ?_ ?_ <;> lay_tac
  · omega
  · intro w hw
    refine zeroOn_coarse (R' := fun w ↦ decide (cb + (L.cl - 1) ≤ w ∧ w < cb + (2 * L.cl - 1)))
      (fun w hw ↦ hK w ?_) ?_ w ?_
    · revert w; lay_tac
    · lay_tac
    · revert w; lay_tac
  · refine Know.coarse_step (R₂ := L.R (cb + (L.cl - 1)) (cb + (2 * L.cl - 1))) ?_ ?_ ?_ ?_ <;>
      lay_tac

/-- **`abReduce`**: `D - cl` steps, in a window of `(D - cl)(D + cl - 2)` records, end in the coarse
state over it. -/
theorem abReduce_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (cb : Nat) (e₁ e₂ e₃ e₄ e₅ : GExpr)
    (he₁ : e₁.eval env ae = L.D) (he₂ : e₂.eval env ae = L.cl)
    (he₄ : e₄.eval env ae = L.dlogBase) (he₅ : e₅.eval env ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + (L.D - L.cl) * (L.D + L.cl - 2) ≤ L.recBase) (K : Know)
    (hK : ZeroOn K (L.W cb (cb + (L.D - L.cl) * (L.D + L.cl - 2)))) :
    CleanJ abSourceGadgets ae dim env 0 K (.call "abReduce" [e₁, e₂, e₃, e₄, e₅] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb (cb + (L.D - L.cl) * (L.D + L.cl - 2)))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  have hle : (L.D - L.cl) * (2 * L.cl - 1) ≤ (L.D - L.cl) * (L.D + L.cl - 2) := by
    rcases Nat.eq_zero_or_pos (L.D - L.cl) with h | h
    · rw [h]; simp
    · exact Nat.mul_le_mul_left _ (by omega)
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.forRange_le (fun u ↦ K.coarse L.top L.Z (L.R cb (cb + u * (2 * L.cl - 1))))
    (fun u hu ↦ ?_) (Know.coarse_le_self hZ) ?_
  · ev_simp [he₁, he₂] at hu ⊢
    have hs : (u + 1) * (2 * L.cl - 1) = u * (2 * L.cl - 1) + (2 * L.cl - 1) := Nat.succ_mul _ _
    have hu1 : (u + 1) * (2 * L.cl - 1) ≤ (L.D - L.cl) * (2 * L.cl - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    refine CleanJ.weaken (gLoop2Step_clean L hL _ (L.D - 1 - u - L.cl) (cb + u * (2 * L.cl - 1))
      _ _ _ _ _ ?_ ?_ ?_ ?_ (by have := hL.hclD; omega) (by have := hL.hrec; omega) (by omega)
      _ ?_) (Know.Le.refl _) ?_
    all_goals ev_simp [he₁, he₂, he₄, he₅]
    · intro w hw
      refine zeroOn_coarse (R' := fun w ↦ decide (cb + u * (2 * L.cl - 1) ≤ w ∧
          w < cb + u * (2 * L.cl - 1) + (2 * L.cl - 1))) (fun w hw ↦ hK w ?_) ?_ w ?_
      · revert w; lay_tac
      · have := hL.hrec; lay_tac
      · revert w; lay_tac
    · refine (Know.coarse_mono (R := fun w ↦ L.R cb (cb + u * (2 * L.cl - 1)) w ||
        L.R (cb + u * (2 * L.cl - 1)) (cb + u * (2 * L.cl - 1) + (2 * L.cl - 1)) w) ?_).trans
        (Know.coarse_twice K)
      lay_tac
  · ev_simp [he₁, he₂]
    refine Know.coarse_mono ?_
    lay_tac

/-- **`abUnreduce`**: `D - cl` steps, in a window of `(D - cl)(D + cl - 2)` records, end in the
coarse state over it. -/
theorem abUnreduce_clean (L : Lay) (hL : L.Ok) (env : VarEnv) (cb : Nat) (e₁ e₂ e₃ e₄ e₅ : GExpr)
    (he₁ : e₁.eval env ae = L.D) (he₂ : e₂.eval env ae = L.cl)
    (he₄ : e₄.eval env ae = L.dlogBase) (he₅ : e₅.eval env ae = cb) (hcb : L.top ≤ cb)
    (hcbe : cb + (L.D - L.cl) * (L.D + L.cl - 2) ≤ L.recBase) (K : Know)
    (hK : ZeroOn K (L.W cb (cb + (L.D - L.cl) * (L.D + L.cl - 2)))) :
    CleanJ abSourceGadgets ae dim env 0 K (.call "abUnreduce" [e₁, e₂, e₃, e₄, e₅] MapExpr.idM)
      (K.coarse L.top L.Z (L.R cb (cb + (L.D - L.cl) * (L.D + L.cl - 2)))) := by
  have hZ : ZeroOn K L.Z := fun w hw ↦ hK w (by simp [Lay.W, hw])
  have hle : (L.D - L.cl) * (2 * L.cl - 1) ≤ (L.D - L.cl) * (L.D + L.cl - 2) := by
    rcases Nat.eq_zero_or_pos (L.D - L.cl) with h | h
    · rw [h]; simp
    · exact Nat.mul_le_mul_left _ (by omega)
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.forRange_le (fun u ↦ K.coarse L.top L.Z (L.R cb (cb + u * (2 * L.cl - 1))))
    (fun u hu ↦ ?_) (Know.coarse_le_self hZ) ?_
  · ev_simp [he₁, he₂] at hu ⊢
    have hs : (u + 1) * (2 * L.cl - 1) = u * (2 * L.cl - 1) + (2 * L.cl - 1) := Nat.succ_mul _ _
    have hu1 : (u + 1) * (2 * L.cl - 1) ≤ (L.D - L.cl) * (2 * L.cl - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    refine CleanJ.weaken (gUnloop2Step_clean L hL _ u (cb + u * (2 * L.cl - 1))
      _ _ _ _ _ ?_ ?_ ?_ ?_ (by have := hL.hclD; omega) (by have := hL.hrec; omega) (by omega)
      _ ?_) (Know.Le.refl _) ?_
    all_goals ev_simp [he₁, he₂, he₄, he₅]
    · intro w hw
      refine zeroOn_coarse (R' := fun w ↦ decide (cb + u * (2 * L.cl - 1) ≤ w ∧
          w < cb + u * (2 * L.cl - 1) + (2 * L.cl - 1))) (fun w hw ↦ hK w ?_) ?_ w ?_
      · revert w; lay_tac
      · have := hL.hrec; lay_tac
      · revert w; lay_tac
    · refine (Know.coarse_mono (R := fun w ↦ L.R cb (cb + u * (2 * L.cl - 1)) w ||
        L.R (cb + u * (2 * L.cl - 1)) (cb + u * (2 * L.cl - 1) + (2 * L.cl - 1)) w) ?_).trans
        (Know.coarse_twice K)
      lay_tac
  · ev_simp [he₁, he₂]
    refine Know.coarse_mono ?_
    lay_tac

#verify_clean gLoop2Step_clean
#verify_clean gUnloop2Step_clean
#verify_clean abReduce_clean
#verify_clean abUnreduce_clean

end FormalRV.Audit.AliceBob.Semantic.Clean
