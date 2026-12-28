import FormalRV.Descent.Passes.CczLeaf.AndClean
import FormalRV.Audit.AliceBob.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# Clean targets in `AliceBob.prog`: the adder gadgets

The contracts of the clean-target judgment `CleanJ` (`Descent/Passes/CczLeaf/AndClean`) for the
adder gadgets of `AliceBob.prog` (`abSourceGadgets`; the gadgets are Gidney2025's, named by `use`).
Each contract is stated at any offset `o` and any start `K` meeting a precondition `ZeroOn K Z`, the
wires the gadget needs at `|0⟩`: its carry lanes `o + 3·j + 2` and its record window.  It ends in
`K` with the wires the gadget writes forgotten (`Know.forget`) and, for the adders, the carry lanes
known at `0` again (`Know.zeroOn`): each carry is returned by a measured reset into a record known
at `0` (`CleanJ.mreset`).

* the forward sweep: `first_clean`, `interior_clean`, `last_clean`, `fp_clean`
  (`gidneyForwardProp`), `forward_clean`, and `fcc_clean` (`finalCxCascade`);
* the measured reverse sweep: `mir_clean` (`gidneyMeasInteriorRev`), `mfr_clean`
  (`gidneyMeasFirstRev`);
* the adders: `addNoCarry_clean` (`gidneyAddNoCarry`), `condAdd_clean` (`conditionalAddPNC`, with
  `prepMaskedP_clean`), `addConst_clean` (`addConstNoCarry`, with `prepConst_clean`),
  `modAddSub_clean` (`gidneyModAddSub`), `modAddBackRec_clean` (`gidneyModAddBackRec`);
* the comparator: `compare_clean` (`gidneyCompare`, its loop step `compare_step`).

`Clean/Lookup` and the loop gadgets build on these.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Clean

open FormalRV.QParam.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.AliceBob.Compilation

/-- Unfold a call of `abSourceGadgets` to its body. -/
macro "unfold_gadget" : tactic => `(tactic| (
  intro d hd
  simp only [abSourceGadgets, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd))

variable {ae : ArrEnv} {dim : Nat}

/-- `gidneyFirst` at offset `o`, with carry `o + 2` at `0`: its Toffoli is clean, and it ends with
the wires `[o + 2, o + 5)` forgotten. -/
theorem first_clean (env : VarEnv) (o : Nat) (K : Know) (h2 : K.bits (o + 2) = some false) :
    CleanJ abSourceGadgets ae dim env o K (.call "gidneyFirst" [] MapExpr.idM)
      (K.forget (fun w ↦ decide (o + 2 ≤ w ∧ w < o + 5))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 2 ≤ w ∧ w < o + 3)))
    (CleanJ.CCX ?_ ?_ ?_ ?_ ?_ ?_)
    (CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 2 ≤ w ∧ w < o + 4)))
      (CleanJ.CX ?_ ?_) (CleanJ.CX ?_ ?_))
  all_goals ev_simp
  all_goals first | omega | exact h2 | know_tac

/-- `gidneyInterior i`, with carry `o + 3i + 2` at `0`: its Toffoli is clean, and it ends with the
wires `[o + 3i + 2, o + 3i + 5)` forgotten. -/
theorem interior_clean (env : VarEnv) (o i : Nat) (e : GExpr) (he : e.eval env ae = i)
    (hi : 1 ≤ i) (K : Know) (h2 : K.bits (o + 3 * i + 2) = some false) :
    CleanJ abSourceGadgets ae dim env o K (.call "gidneyInterior" [e] MapExpr.idM)
      (K.forget (fun w ↦ decide (o + 3 * i + 2 ≤ w ∧ w < o + 3 * i + 5))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 3 * i + 2 ≤ w ∧ w < o + 3 * i + 3)))
    (CleanJ.CCX ?_ ?_ ?_ ?_ ?_ ?_)
    (CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 3 * i + 2 ≤ w ∧ w < o + 3 * i + 3)))
      (CleanJ.CX ?_ ?_)
      (CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 3 * i + 2 ≤ w ∧ w < o + 3 * i + 4)))
        (CleanJ.CX ?_ ?_) (CleanJ.CX ?_ ?_)))
  all_goals ev_simp [he]
  all_goals first | omega | exact h2 | know_tac

/-- `gidneyLast i`, with carry `o + 3i + 2` at `0`: its Toffoli is clean, and it ends with that
carry forgotten. -/
theorem last_clean (env : VarEnv) (o i : Nat) (e : GExpr) (he : e.eval env ae = i)
    (K : Know) (h2 : K.bits (o + 3 * i + 2) = some false) :
    CleanJ abSourceGadgets ae dim env o K (.call "gidneyLast" [e] MapExpr.idM)
      (K.forget (fun w ↦ decide (o + 3 * i + 2 ≤ w ∧ w < o + 3 * i + 3))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 3 * i + 2 ≤ w ∧ w < o + 3 * i + 3)))
    (CleanJ.CCX ?_ ?_ ?_ ?_ ?_ ?_) (CleanJ.ite ?_)
  all_goals ev_simp [he]
  all_goals first | omega | exact h2 | know_tac | skip
  split_ifs
  all_goals first
    | exact CleanJ.skip (Know.Le.refl _)
    | exact CleanJ.CX (by ev_simp [he]; know_tac) (by ev_simp [he]; know_tac)

/-- `gidneyForwardProp n`, with the carries of its `n` cells at `0`: every Toffoli is clean, and it
ends with the wires `[o + 2, o + 3n + 2)` forgotten. -/
theorem fp_clean (env : VarEnv) (o n : Nat) (e : GExpr) (he : e.eval env ae = n) (K : Know)
    (hK : ZeroOn K (fun w ↦ decide (o ≤ w ∧ w < o + 3 * n ∧ (w - o) % 3 = 2))) :
    CleanJ abSourceGadgets ae dim env o K (.call "gidneyForwardProp" [e] MapExpr.idM)
      (K.forget (fun w ↦ decide (o + 2 ≤ w ∧ w < o + 3 * n + 2))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.forRange_le (fun k ↦ K.forget (fun w ↦ decide (o + 2 ≤ w ∧ w < o + 3 * k + 2)))
    (fun k hk ↦ ?_) ?_ ?_
  · ev_simp [he] at hk ⊢
    refine CleanJ.ite ?_
    ev_simp
    split_ifs with hk0
    · subst hk0
      refine CleanJ.weaken (first_clean _ o _ ?_) (Know.Le.refl _) ?_
      · bit_tac hK
      · le_tac
    · refine CleanJ.weaken (interior_clean _ o k (.var "i") ?_ ?_ _ ?_) (Know.Le.refl _) ?_
      · ev_simp
      · omega
      · bit_tac hK
      · le_tac
  · le_tac
  · ev_simp [he]
    le_tac

/-- `gidneyForward n` (`n ≥ 1`), with the carries of its cells at `0`: every Toffoli is clean, and
it ends with the wires `[o + 2, o + 3n)` forgotten. -/
theorem forward_clean (env : VarEnv) (o n : Nat) (e : GExpr) (he : e.eval env ae = n) (hn : 1 ≤ n)
    (K : Know) (hK : ZeroOn K (fun w ↦ decide (o ≤ w ∧ w < o + 3 * n ∧ (w - o) % 3 = 2))) :
    CleanJ abSourceGadgets ae dim env o K (.call "gidneyForward" [e] MapExpr.idM)
      (K.forget (fun w ↦ decide (o + 2 ≤ w ∧ w < o + 3 * n))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (fp_clean _ o (n - 1) _ ?_ K ?_)
    (CleanJ.weaken (last_clean _ o (n - 1) _ ?_ _ ?_) (Know.Le.refl _) ?_)
  · ev_simp [he]
  · intro w hw; apply hK; simp only [decide_eq_true_eq] at hw ⊢; omega
  · ev_simp [he]
  · bit_tac hK
  · le_tac

/-- `finalCxCascade n` ends with the target lanes `o + 3x + 1` (`x < n`) forgotten. -/
theorem fcc_clean (env : VarEnv) (o n : Nat) (e : GExpr) (he : e.eval env ae = n) (K : Know) :
    CleanJ abSourceGadgets ae dim env o K (.call "finalCxCascade" [e] MapExpr.idM)
      (K.forget (fun w ↦ decide (o ≤ w ∧ w < o + 3 * n ∧ (w - o) % 3 = 1))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.forRange_le
    (fun k ↦ K.forget (fun w ↦ decide (o ≤ w ∧ w < o + 3 * k ∧ (w - o) % 3 = 1)))
    (fun k hk ↦ ?_) ?_ ?_
  · ev_simp [he] at hk ⊢
    exact CleanJ.CX (by ev_simp; know_tac) (by ev_simp; know_tac)
  · le_tac
  · ev_simp [he]
    le_tac

/-- `gidneyMeasInteriorRev i`, with record `cb` at `0`: carry `o + 3i + 2` returns to `0` by a
measured reset; the wires `[o + 3i + 1, o + 3i + 5)` and the record are forgotten otherwise. -/
theorem mir_clean (env : VarEnv) (o i cb : Nat) (e₁ e₂ : GExpr) (he₁ : e₁.eval env ae = i)
    (he₂ : e₂.eval env ae = cb) (hi : 1 ≤ i) (hcb : o + 3 * i + 5 ≤ cb) (K : Know)
    (hk : K.bits cb = some false) :
    CleanJ abSourceGadgets ae dim env o K (.call "gidneyMeasInteriorRev" [e₁, e₂] MapExpr.idM)
      ((K.forget (fun w ↦ decide ((o + 3 * i + 1 ≤ w ∧ w < o + 3 * i + 5) ∨ w = cb))).zeroOn
        (fun w ↦ decide (w = o + 3 * i + 2))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 3 * i + 4 ≤ w ∧ w < o + 3 * i + 5)))
    (CleanJ.CX ?_ ?_)
    (CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 3 * i + 3 ≤ w ∧ w < o + 3 * i + 5)))
      (CleanJ.CX ?_ ?_)
      (CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 3 * i + 2 ≤ w ∧ w < o + 3 * i + 5)))
        (CleanJ.CX ?_ ?_)
        (CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 3 * i + 2 ≤ w ∧ w < o + 3 * i + 5)))
          (CleanJ.H ?_ ?_)
          (CleanJ.mreset (G := fun w ↦ decide ((o + 3 * i + 1 ≤ w ∧ w < o + 3 * i + 5) ∨ w = cb))
            ?_ ?_ ?_ ?_ (K₁ := ((K.forget
            (fun w ↦ decide (o + 3 * i + 2 ≤ w ∧ w < o + 3 * i + 5))).forget
              (fun w ↦ decide ((o + 3 * i + 1 ≤ w ∧ w < o + 3 * i + 5) ∨ w = cb))).setBit
                (o + 3 * i + 2) false) ?_ ?_ ?_))))
  all_goals ev_simp [he₁, he₂]
  all_goals first
    | side_tac
    | (simp only [Know.forget_bits, decide_eq_false_iff_not]; exact ⟨by omega, hk⟩)
    | skip
  refine CleanJ.seqK (CleanJ.X ?_ ?_) (CleanJ.seqK (CleanJ.cRz ?_ (Know.Le.refl _))
    (CleanJ.seqK (CleanJ.X ?_ ?_) (CleanJ.X ?_ ?_)))
  all_goals ev_simp [he₁, he₂]
  all_goals first | omega | know_tac

/-- `gidneyMeasFirstRev`, with record `cb` at `0`: carry `o + 2` returns to `0` by a measured reset;
the wires `[o + 1, o + 5)` and the record are forgotten otherwise. -/
theorem mfr_clean (env : VarEnv) (o cb : Nat) (e₂ : GExpr) (he₂ : e₂.eval env ae = cb)
    (hcb : o + 5 ≤ cb) (K : Know) (hk : K.bits cb = some false) :
    CleanJ abSourceGadgets ae dim env o K (.call "gidneyMeasFirstRev" [e₂] MapExpr.idM)
      ((K.forget (fun w ↦ decide ((o + 1 ≤ w ∧ w < o + 5) ∨ w = cb))).zeroOn
        (fun w ↦ decide (w = o + 2))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 4 ≤ w ∧ w < o + 5)))
    (CleanJ.CX ?_ ?_)
    (CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 3 ≤ w ∧ w < o + 5)))
      (CleanJ.CX ?_ ?_)
      (CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 2 ≤ w ∧ w < o + 5)))
        (CleanJ.H ?_ ?_)
        (CleanJ.mreset (G := fun w ↦ decide ((o + 1 ≤ w ∧ w < o + 5) ∨ w = cb))
          ?_ ?_ ?_ ?_ (K₁ := ((K.forget (fun w ↦ decide (o + 2 ≤ w ∧ w < o + 5))).forget
            (fun w ↦ decide ((o + 1 ≤ w ∧ w < o + 5) ∨ w = cb))).setBit (o + 2) false) ?_ ?_ ?_)))
  all_goals ev_simp [he₂]
  all_goals first
    | side_tac
    | (simp only [Know.forget_bits, decide_eq_false_iff_not]; exact ⟨by omega, hk⟩)
    | skip
  refine CleanJ.seqK (CleanJ.X ?_ ?_) (CleanJ.seqK (CleanJ.cRz ?_ (Know.Le.refl _))
    (CleanJ.seqK (CleanJ.X ?_ ?_) (CleanJ.X ?_ ?_)))
  all_goals ev_simp [he₂]
  all_goals first | omega | know_tac

/-- **`gidneyAddNoCarry n`**: with its `n - 1` carries and its `n - 1` records at `0`, every Toffoli
is clean; it ends with the wires `[o, o + 3n - 1)` and the records forgotten and the carries back at
`0`. -/
theorem addNoCarry_clean (env : VarEnv) (o n cb : Nat) (e₁ e₂ : GExpr) (he₁ : e₁.eval env ae = n)
    (he₂ : e₂.eval env ae = cb) (hcb : o + 3 * n ≤ cb) (K : Know)
    (hK : ZeroOn K (fun w ↦ decide ((o ≤ w ∧ w < o + 3 * (n - 1) ∧ (w - o) % 3 = 2) ∨
      (cb ≤ w ∧ w < cb + (n - 1))))) :
    CleanJ abSourceGadgets ae dim env o K (.call "gidneyAddNoCarry" [e₁, e₂] MapExpr.idM)
      ((K.forget (fun w ↦ decide
      ((o ≤ w ∧ w < o + 3 * n - 1) ∨ (cb ≤ w ∧ w < cb + (n - 1))))).zeroOn
        (fun w ↦ decide (o ≤ w ∧ w < o + 3 * (n - 1) ∧ (w - o) % 3 = 2))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (fp_clean _ o (n - 1) _ ?_ K ?_)
    (CleanJ.seq (CleanJ.weaken (fcc_clean _ o n _ ?_ _) (Know.Le.refl _)
      (K₁ := K.forget (fun w ↦ decide (o ≤ w ∧ w < o + 3 * n - 1))) ?_)
    (CleanJ.forRange_le (fun k ↦ (K.forget (fun w ↦ decide ((o ≤ w ∧ w < o + 3 * n - 1) ∨
        (cb ≤ w ∧ w < cb + k)))).zeroOn
        (fun w ↦ decide (o ≤ w ∧ w < o + 3 * (n - 1) ∧ (w - o) % 3 = 2 ∧ o + 3 * (n - 1 - k) ≤ w)))
      (fun k hk ↦ ?_) ?_ ?_))
  · ev_simp [he₁]
  · intro w hw; apply hK; simp only [decide_eq_true_eq] at hw ⊢; omega
  · ev_simp [he₁]
  · le_tac
  · ev_simp [he₁, he₂] at hk ⊢
    refine CleanJ.ite ?_
    ev_simp [he₁, he₂]
    by_cases hi : n - 2 - k = 0
    · simp only [hi]
      refine CleanJ.weaken (mfr_clean _ o (cb + k) _ ?_ (by omega) _ ?_) (Know.Le.refl _) ?_
      · ev_simp [he₁, he₂]
      · bit_tac hK
      · le_tac
    · simp only [hi]
      refine CleanJ.weaken (mir_clean _ o (n - 2 - k) (cb + k) _ _ ?_ ?_ (by omega) (by omega) _ ?_)
        (Know.Le.refl _) ?_
      · ev_simp [he₁, he₂]
      · ev_simp [he₁, he₂]
      · bit_tac hK
      · le_tac
  · le_tac
  · ev_simp [he₁]
    le_tac

/-- `prepMaskedP W` ends with the operand lanes `o + 3x` (`x < W`) forgotten. -/
theorem prepMaskedP_clean (env : VarEnv) (o W : Nat) (e₁ e₂ e₃ : GExpr) (he₁ : e₁.eval env ae = W)
    (K : Know) :
    CleanJ abSourceGadgets ae dim env o K (.call "prepMaskedP" [e₁, e₂, e₃] MapExpr.idM)
      (K.forget (fun w ↦ decide (o ≤ w ∧ w < o + 3 * W ∧ (w - o) % 3 = 0))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.forRange_le
    (fun k ↦ K.forget (fun w ↦ decide (o ≤ w ∧ w < o + 3 * k ∧ (w - o) % 3 = 0)))
    (fun k hk ↦ ?_) ?_ ?_
  · refine CleanJ.ite ?_
    split
    · exact CleanJ.CX (by ev_simp; know_tac) (by ev_simp; know_tac)
    · exact CleanJ.skip (by le_tac)
  · le_tac
  · ev_simp [he₁]
    le_tac

/-- `prepConst W` ends with the operand lanes `o + 3x` (`x < W`) forgotten. -/
theorem prepConst_clean (env : VarEnv) (o W : Nat) (e₁ e₂ : GExpr) (he₁ : e₁.eval env ae = W)
    (K : Know) :
    CleanJ abSourceGadgets ae dim env o K (.call "prepConst" [e₁, e₂] MapExpr.idM)
      (K.forget (fun w ↦ decide (o ≤ w ∧ w < o + 3 * W ∧ (w - o) % 3 = 0))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.forRange_le
    (fun k ↦ K.forget (fun w ↦ decide (o ≤ w ∧ w < o + 3 * k ∧ (w - o) % 3 = 0)))
    (fun k hk ↦ ?_) ?_ ?_
  · refine CleanJ.ite ?_
    split
    · exact CleanJ.X (by ev_simp; know_tac) (by ev_simp; know_tac)
    · exact CleanJ.skip (by le_tac)
  · le_tac
  · ev_simp [he₁]
    le_tac

/-- **`conditionalAddPNC W`**: `gidneyAddNoCarry W` between two preparations of the masked operand,
with the same contract. -/
theorem condAdd_clean (env : VarEnv) (o W cb : Nat) (e₁ e₂ e₃ e₄ : GExpr)
    (he₁ : e₁.eval env ae = W) (he₄ : e₄.eval env ae = cb) (hcb : o + 3 * W ≤ cb) (K : Know)
    (hK : ZeroOn K (fun w ↦ decide ((o ≤ w ∧ w < o + 3 * (W - 1) ∧ (w - o) % 3 = 2) ∨
      (cb ≤ w ∧ w < cb + (W - 1))))) :
    CleanJ abSourceGadgets ae dim env o K (.call "conditionalAddPNC" [e₁, e₂, e₃, e₄] MapExpr.idM)
      ((K.forget (fun w ↦ decide
      ((o ≤ w ∧ w < o + 3 * W - 1) ∨ (cb ≤ w ∧ w < cb + (W - 1))))).zeroOn
        (fun w ↦ decide (o ≤ w ∧ w < o + 3 * (W - 1) ∧ (w - o) % 3 = 2))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (prepMaskedP_clean _ o W _ _ _ ?_ K)
    (CleanJ.seq (addNoCarry_clean _ o W cb _ _ ?_ ?_ hcb _ ?_)
      (CleanJ.weaken (prepMaskedP_clean _ o W _ _ _ ?_ _) (Know.Le.refl _) ?_))
  all_goals ev_simp [he₁, he₄]
  · intro w hw; simp only [decide_eq_true_eq] at hw; bit_tac hK
  · le_tac

/-- **`addConstNoCarry W`**: `gidneyAddNoCarry W` between two preparations of the constant, with the
same contract. -/
theorem addConst_clean (env : VarEnv) (o W cb : Nat) (e₁ e₂ e₃ : GExpr)
    (he₁ : e₁.eval env ae = W) (he₃ : e₃.eval env ae = cb) (hcb : o + 3 * W ≤ cb) (K : Know)
    (hK : ZeroOn K (fun w ↦ decide ((o ≤ w ∧ w < o + 3 * (W - 1) ∧ (w - o) % 3 = 2) ∨
      (cb ≤ w ∧ w < cb + (W - 1))))) :
    CleanJ abSourceGadgets ae dim env o K (.call "addConstNoCarry" [e₁, e₂, e₃] MapExpr.idM)
      ((K.forget (fun w ↦ decide
      ((o ≤ w ∧ w < o + 3 * W - 1) ∨ (cb ≤ w ∧ w < cb + (W - 1))))).zeroOn
        (fun w ↦ decide (o ≤ w ∧ w < o + 3 * (W - 1) ∧ (w - o) % 3 = 2))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (prepConst_clean _ o W _ _ ?_ K)
    (CleanJ.seq (addNoCarry_clean _ o W cb _ _ ?_ ?_ hcb _ ?_)
      (CleanJ.weaken (prepConst_clean _ o W _ _ ?_ _) (Know.Le.refl _) ?_))
  all_goals ev_simp [he₁, he₃]
  · intro w hw; simp only [decide_eq_true_eq] at hw; bit_tac hK
  · le_tac

/-- **`gidneyModAddSub bits`**: the addition over `bits + 1` cells with `bits` records; it ends with
the wires `[o, o + 3(bits + 1) - 1)` and the records forgotten and the carries back at `0`. -/
theorem modAddSub_clean (env : VarEnv) (o bits cb : Nat) (e₁ e₂ : GExpr)
    (he₁ : e₁.eval env ae = bits) (he₂ : e₂.eval env ae = cb) (hcb : o + 3 * (bits + 1) ≤ cb)
    (K : Know) (hK : ZeroOn K (fun w ↦ decide ((o ≤ w ∧ w < o + 3 * bits ∧ (w - o) % 3 = 2) ∨
      (cb ≤ w ∧ w < cb + bits)))) :
    CleanJ abSourceGadgets ae dim env o K (.call "gidneyModAddSub" [e₁, e₂] MapExpr.idM)
      ((K.forget (fun w ↦ decide
      ((o ≤ w ∧ w < o + 3 * (bits + 1) - 1) ∨ (cb ≤ w ∧ w < cb + bits)))).zeroOn
        (fun w ↦ decide (o ≤ w ∧ w < o + 3 * bits ∧ (w - o) % 3 = 2))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.weaken (addNoCarry_clean _ o (bits + 1) cb _ _ ?_ ?_ hcb K ?_) (Know.Le.refl _) ?_
  all_goals ev_simp [he₁, he₂]
  · intro w hw; apply hK; simp only [decide_eq_true_eq] at hw ⊢; omega
  · le_tac

/-- **`gidneyModAddBackRec bits`**: the copy of the top lane onto the control lane, the conditional
add-back and the measured reset of the control lane into slot `rk`, with every Toffoli clean. -/
theorem modAddBackRec_clean (env : VarEnv) (o bits cb : Nat) (rk : Nat) (e₁ e₂ e₃ e₄ : GExpr)
    (he₁ : e₁.eval env ae = bits) (he₃ : e₄.eval env ae + e₃.eval env ae = rk)
    (he₄ : e₄.eval env ae = cb) (hcb : o + 3 * (bits + 2) ≤ cb) (K : Know)
    (hK : ZeroOn K (fun w ↦ decide ((o ≤ w ∧ w < o + 3 * bits ∧ (w - o) % 3 = 2) ∨
      (cb ≤ w ∧ w < cb + bits)))) :
    CleanJ abSourceGadgets ae dim env o K
      (.call "gidneyModAddBackRec" [e₁, e₂, e₃, e₄] MapExpr.idM)
      ((K.forget (fun w ↦ decide ((o ≤ w ∧ w < o + 3 * (bits + 2) ∧ w ≠ o + 3 * bits + 2) ∨
        (cb ≤ w ∧ w < cb + bits) ∨ w = rk))).zeroOn
        (fun w ↦ decide (o ≤ w ∧ w < o + 3 * bits ∧ (w - o) % 3 = 2))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (K₁ := K.forget (fun w ↦ decide (w = o + 3 * bits + 5))) (CleanJ.CX ?_ ?_)
    (CleanJ.seq (condAdd_clean _ o (bits + 1) cb _ _ _ _ ?_ ?_ (by omega) _ ?_)
      (CleanJ.weaken CleanJ.hmx (Know.Le.refl _) ?_))
  all_goals ev_simp [he₁, he₄]
  all_goals first
    | side_tac
    | (intro w hw; simp only [decide_eq_true_eq] at hw; bit_tac hK)

/-- One step of the measured uncomputation of `gidneyCompare n` (the loop's body `b`), from the
state after `k` steps. -/
theorem compare_step (o n cb k : Nat) (envk : VarEnv) (hk : k < n)
    (h₁ : FormalRV.Core.Symbolic.NExpr.eval envk ae (.var "n") = n)
    (h₂ : FormalRV.Core.Symbolic.NExpr.eval envk ae (.var "cb") = cb)
    (h₃ : FormalRV.Core.Symbolic.NExpr.eval envk ae (.var "k") = k)
    (hcb : o + 3 * n + 3 ≤ cb) (K : Know)
    (hK : ZeroOn K (fun w ↦ decide ((o ≤ w ∧ w < o + 3 * n ∧ (w - o) % 3 = 2) ∨
      (cb ≤ w ∧ w < cb + n)))) (b : Circ)
    (hb : b = Circ.seq (.ite (.nonzero (.var "k"))
        (.seq (.CX (((GExpr.lit 3).mul (((GExpr.var "n").sub (.lit 1)).sub (.var "k"))).add
        (.lit 2)) (((GExpr.lit 3).mul ((GExpr.var "n").sub (.var "k"))).add (.lit 1)))
          (.CX (((GExpr.lit 3).mul (((GExpr.var "n").sub (.lit 1)).sub (.var "k"))).add (.lit 2))
          ((GExpr.lit 3).mul ((GExpr.var "n").sub (.var "k"))))) .skip)
      (.seq (.ite (.nonzero (((GExpr.var "n").sub (.lit 1)).sub (.var "k")))
        (.CX (((GExpr.lit 3).mul (((GExpr.var "n").sub (.lit 2)).sub (.var "k"))).add (.lit 2))
          (((GExpr.lit 3).mul (((GExpr.var "n").sub (.lit 1)).sub (.var "k"))).add (.lit 2))) .skip)
      (.seq (.H (((GExpr.lit 3).mul (((GExpr.var "n").sub (.lit 1)).sub (.var "k"))).add (.lit 2)))
      (.seq (.measure (((GExpr.lit 3).mul (((GExpr.var "n").sub (.lit 1)).sub (.var "k"))).add
      (.lit 2)) ((GExpr.var "cb").add (.var "k")))
        (.cif ((GExpr.var "cb").add (.var "k"))
          (.seq (.ctrl ((GExpr.lit 3).mul (((GExpr.var "n").sub (.lit 1)).sub (.var "k")))
              (.Rz (((GExpr.lit 3).mul (((GExpr.var "n").sub (.lit 1)).sub (.var "k"))).add
              (.lit 1)) (.lit 0)))
            (.X (((GExpr.lit 3).mul (((GExpr.var "n").sub (.lit 1)).sub (.var "k"))).add
            (.lit 2)))))))))
    :
    CleanJ abSourceGadgets ae dim envk o
      ((K.forget (fun w ↦ decide ((o ≤ w ∧ w < o + 3 * n + 3) ∨ (cb ≤ w ∧ w < cb + k)))).zeroOn
        (fun w ↦ decide (o ≤ w ∧ w < o + 3 * n ∧ (w - o) % 3 = 2 ∧ o + 3 * (n - k) ≤ w))) b
      ((K.forget (fun w ↦ decide
      ((o ≤ w ∧ w < o + 3 * n + 3) ∨ (cb ≤ w ∧ w < cb + (k + 1))))).zeroOn
        (fun w ↦ decide (o ≤ w ∧ w < o + 3 * n ∧ (w - o) % 3 = 2 ∧ o + 3 * (n - (k + 1)) ≤
        w))) := by
  subst hb
  refine CleanJ.seqK (CleanJ.ite ?_) (CleanJ.seqK (CleanJ.ite ?_) (CleanJ.seqK (CleanJ.H ?_ ?_)
    (CleanJ.mreset (G := fun w ↦ decide (w = o + 3 * (n - 1 - k) + 2 ∨ w = cb + k)) ?_ ?_ ?_ ?_
      (CleanJ.seqK (CleanJ.cRz ?_ (Know.Le.refl _)) (CleanJ.X (K' := (((K.forget
        (fun w ↦ decide ((o ≤ w ∧ w < o + 3 * n + 3) ∨ (cb ≤ w ∧ w < cb + k)))).zeroOn
        (fun w ↦ decide (o ≤ w ∧ w < o + 3 * n ∧ (w - o) % 3 = 2 ∧ o + 3 * (n - k) ≤ w))).forget
        (fun w ↦ decide (w = o + 3 * (n - 1 - k) + 2 ∨ w = cb + k))).setBit
        (o + 3 * (n - 1 - k) + 2) false) ?_ ?_)) ?_ ?_)))
  all_goals (try simp only [nexpr_eval, h₁, h₂, h₃, GPred.eval, bne_iff_ne, ne_eq])
  all_goals first
    | side_tac
    | (bit_tac hK)
    | skip
  all_goals (split <;> first
    | exact CleanJ.skip (Know.Le.refl _)
    | exact CleanJ.CX (by simp only [nexpr_eval, h₁, h₃]; know_tac)
        (by simp only [nexpr_eval, h₁, h₃]; know_tac)
    | exact CleanJ.seqK (CleanJ.CX (by simp only [nexpr_eval, h₁, h₃]; know_tac)
          (by simp only [nexpr_eval, h₁, h₃]; know_tac))
        (CleanJ.CX (by simp only [nexpr_eval, h₁, h₃]; know_tac)
          (by simp only [nexpr_eval, h₁, h₃]; know_tac)))

/-- **`gidneyCompare n`**: with its carries and its `n` records at `0`, every Toffoli is clean; it
ends with the wires `[o, o + 3n + 3)` and the records forgotten and the carries back at `0`. -/
theorem compare_clean (env : VarEnv) (o n cb : Nat) (e₁ e₂ : GExpr) (he₁ : e₁.eval env ae = n)
    (he₂ : e₂.eval env ae = cb) (hn : 1 ≤ n) (hcb : o + 3 * n + 3 ≤ cb) (K : Know)
    (hK : ZeroOn K (fun w ↦ decide ((o ≤ w ∧ w < o + 3 * n ∧ (w - o) % 3 = 2) ∨
      (cb ≤ w ∧ w < cb + n)))) :
    CleanJ abSourceGadgets ae dim env o K (.call "gidneyCompare" [e₁, e₂] MapExpr.idM)
      ((K.forget (fun w ↦ decide ((o ≤ w ∧ w < o + 3 * n + 3) ∨ (cb ≤ w ∧ w < cb + n)))).zeroOn
        (fun w ↦ decide (o ≤ w ∧ w < o + 3 * n ∧ (w - o) % 3 = 2))) := by
  refine CleanJ.call_find ⟨_, rfl⟩ (by decide) ?_
  unfold_gadget
  refine CleanJ.seq (forward_clean _ o n _ ?_ hn K ?_)
    (CleanJ.seq (K₁ := K.forget (fun w ↦ decide (o + 2 ≤ w ∧ w < o + 3 * n + 3))) (CleanJ.CX ?_ ?_)
      (CleanJ.seq (CleanJ.Rz (Know.Le.refl _))
        (CleanJ.seq (CleanJ.CX (K' := K.forget (fun w ↦ decide (o ≤ w ∧ w < o + 3 * n + 3))) ?_ ?_)
          (CleanJ.forRange_le (fun k ↦ (K.forget (fun w ↦ decide ((o ≤ w ∧ w < o + 3 * n + 3) ∨
              (cb ≤ w ∧ w < cb + k)))).zeroOn
              (fun w ↦ decide (o ≤ w ∧ w < o + 3 * n ∧ (w - o) % 3 = 2 ∧ o + 3 * (n - k) ≤ w)))
            (fun k hk ↦ compare_step o n cb k _ (by ev_simp [he₁] at hk; omega) (by ev_simp [he₁])
              (by ev_simp [he₂]) (by ev_simp) hcb K hK _ rfl) ?_ ?_))))
  all_goals ev_simp [he₁, he₂]
  all_goals first
    | side_tac
    | (intro w hw; simp only [decide_eq_true_eq] at hw; bit_tac hK)

#verify_clean addNoCarry_clean
#verify_clean condAdd_clean
#verify_clean addConst_clean
#verify_clean modAddSub_clean
#verify_clean modAddBackRec_clean
#verify_clean compare_clean

end FormalRV.Audit.AliceBob.Semantic.Clean
