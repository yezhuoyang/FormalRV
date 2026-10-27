import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaPLevelRow

/-!
# One generate level of the QCLA tree: the `qclaGLevel` row's facts

This module serves the parsed `qclaGLevel` row, one generate level of the carry-lookahead tree: the `qz`
band goes from `gTreeWord(s-1, n, p, g)` to `gTreeWord(s, …)` (`b = 0`), or the reverse (`b = 1`), while the
`qb` and `qx` bands are read and preserved. It defines the context `GRowCtx` and window `pzxWin`, proves the
level gate's locality (`gLevelGate_local`), and proves one generate level on a basis state of the row's
shape (`gTreeBitB_init`, `gTreeBitB_hit`, `gTreeBitB_miss`, `glevel_value`, `glevel_action`). The `Block`
row on the lowered gate and its converse (§5, §6) are not proved in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FormalRV.Audit.CainXu2026.QclaGLevelRow

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (pBase pBlock_lt_n gLevelGate gLevel_one_value
  gLevel_up_value gLevelGate_off gLevelGate_involutive gLevelGate_wellTyped gLevelGate_gIn
  qclaGLevel_lower_one qclaGLevel_lower_up qcCallGLevel cxGadgets)
open FormalRV.Audit.CainXu2026.QclaTreeWords
open FormalRV.Audit.CainXu2026.QclaPLevelRow

/-! ## §0 The binding and the parse pins -/

/-! ## §1 Layout and context -/

/-- the gadget parameters, as the row's context reads them (the binders come on top) -/
structure GRowCtx (c : Ctx) (dim n st qb qz qx s : Nat) : Prop where
  dim : c.lookupVar "dim" = (dim : ℂ)
  n : c.lookupVar "n" = (n : ℂ)
  st : c.lookupVar "st" = (st : ℂ)
  qb : c.lookupVar "qb" = (qb : ℂ)
  qz : c.lookupVar "qz" = (qz : ℂ)
  qx : c.lookupVar "qx" = (qx : ℂ)
  s : c.lookupVar "s" = (s : ℂ)

theorem GRowCtx.bind {c : Ctx} {dim n st qb qz qx s : Nat} (h : GRowCtx c dim n st qb qz qx s)
    (name : String) (hn : name ∉ ["dim", "n", "st", "qb", "qz", "qx", "s"]) (z : ℂ) :
    GRowCtx (c.withVar name z) dim n st qb qz qx s := by
  have hne : ∀ x ∈ ["dim", "n", "st", "qb", "qz", "qx", "s"], name ≠ x :=
    fun x hx he => hn (he ▸ hx)
  exact ⟨by rw [lookupVar_withVar_ne' _ _ _ _ (hne "dim" (by simp))]; exact h.dim,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "n" (by simp))]; exact h.n,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "st" (by simp))]; exact h.st,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "qb" (by simp))]; exact h.qb,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "qz" (by simp))]; exact h.qz,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "qx" (by simp))]; exact h.qx,
    by rw [lookupVar_withVar_ne' _ _ _ _ (hne "s" (by simp))]; exact h.s⟩

/-! ## §2 The cells of the three bands -/

def pzxWin (n qb st qz qx : Nat) (q : Nat) : Prop :=
  (∃ i, i < n ∧ q = qb + st * i) ∨ (∃ j, j ≤ n ∧ q = qz + j)
    ∨ (∃ w, w < n ∧ q = qx + w)

theorem gLevelGate_local (n qb st qz qx m : Nat) :
    WindowLocal (pzxWin n qb st qz qx) (Gate.applyNat (gLevelGate n qb st qz qx m)) :=
  WindowLocal.ofGIn _ _ (gLevelGate_gIn (pzxWin n qb st qz qx) n qb st qz qx m
    (fun i hi => Or.inl ⟨i, hi, rfl⟩) (fun j hj => Or.inr (Or.inl ⟨j, hj, rfl⟩))
    (fun w hw => Or.inr (Or.inr ⟨w, hw, rfl⟩)))

/-! ## §3 The writers evaluate to those cells (row fuel `F + 2n + s + 4`) -/

/-! ## §4 One generate level on a basis state of the row's shape -/

theorem lowPowN_zero (j : Nat) : lowPowN j 0 = 0 := rfl
theorem lowPowN_succ (j m : Nat) :
    lowPowN j (m + 1) = if j % 2 ^ (m + 1) = 0 then m + 1 else lowPowN j m := rfl
theorem gTreeBitB_wire0 (L p g : Nat) : gTreeBitB L p g 0 = false := if_pos rfl
theorem gTreeBitB_init (p g j : Nat) (hj : j ≠ 0) :
    gTreeBitB 0 p g j = Nat.testBit g (j - 1) := by
  unfold gTreeBitB
  rw [if_neg hj, lowPowN_zero, pow_zero, gSpan_one]
theorem gTreeBitB_hit (m p g j : Nat) (hj : j ≠ 0) (hd : j % 2 ^ (m + 1) = 0) :
    gTreeBitB (m + 1) p g j = gSpan p g (j - 2 ^ (m + 1)) (2 ^ (m + 1)) := by
  unfold gTreeBitB
  rw [if_neg hj, lowPowN_succ, if_pos hd]
theorem gTreeBitB_miss (m p g j : Nat) (hd : ¬ j % 2 ^ (m + 1) = 0) :
    gTreeBitB (m + 1) p g j = gTreeBitB m p g j := by
  have hj : j ≠ 0 := fun h => hd (by rw [h]; exact Nat.zero_mod _)
  unfold gTreeBitB
  rw [if_neg hj, if_neg hj, lowPowN_succ, if_neg hd]

theorem mult_le (n m k : Nat) (hk : k < n / 2 ^ (m + 1)) : 2 ^ (m + 1) * (k + 1) ≤ n :=
  le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hk)) (Nat.mul_div_le n _)

theorem glevel_value (n qb st qz qx pv gv Lv m : Nat) (hst : 0 < st) (hmL : m ≤ Lv) (f : BasisFn)
    (hb : ∀ i, i < n → f (qb + st * i) = Nat.testBit pv i)
    (hz : ∀ j, j ≤ n → f (qz + j) = gTreeBitB m pv gv j)
    (hx : ∀ w, w < n → f (qx + w) = pTreeBitB n pv Lv w)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hzx : ∀ j, j ≤ n → ∀ w, w < n → qz + j ≠ qx + w) :
    (∀ i, i < n →
      Gate.applyNat (gLevelGate n qb st qz qx m) f (qb + st * i) = Nat.testBit pv i)
    ∧ (∀ j, j ≤ n →
      Gate.applyNat (gLevelGate n qb st qz qx m) f (qz + j) = gTreeBitB (m + 1) pv gv j)
    ∧ ∀ w, w < n →
      Gate.applyNat (gLevelGate n qb st qz qx m) f (qx + w) = pTreeBitB n pv Lv w := by
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun w hw => ?_⟩
  · rw [gLevelGate_off n qb st qz qx m f _ (fun k hk => hbz i hi _ (mult_le n m k hk))]
    exact hb i hi
  · by_cases hj0 : j = 0
    · subst hj0
      rw [gLevelGate_off n qb st qz qx m f _ (fun k hk => by
          have := Nat.mul_pos (Nat.two_pow_pos (m + 1)) (show 0 < k + 1 by omega); omega),
        hz 0 (Nat.zero_le _), gTreeBitB_wire0, gTreeBitB_wire0]
    by_cases hd : j % 2 ^ (m + 1) = 0
    · have hdvd : 2 ^ (m + 1) ∣ j := Nat.dvd_of_mod_eq_zero hd
      have hq1 : 1 ≤ j / 2 ^ (m + 1) :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hdvd) (Nat.two_pow_pos _)
      have hjk : j = 2 ^ (m + 1) * (j / 2 ^ (m + 1) - 1 + 1) := by
        rw [Nat.sub_add_cancel hq1, Nat.mul_div_cancel' hdvd]
      have hk : j / 2 ^ (m + 1) - 1 < n / 2 ^ (m + 1) := by
        have := Nat.div_le_div_right (c := 2 ^ (m + 1)) hj
        omega
      rw [gTreeBitB_hit m pv gv j hj0 hd]
      generalize j / 2 ^ (m + 1) - 1 = k at hjk hk
      subst hjk
      cases m with
      | zero =>
          rw [show (2 : Nat) ^ (0 + 1) = 2 from by norm_num] at hk ⊢
          have hv := gLevel_one_value n qb st qz pv gv hst f
            (fun j hj1 hjn => by rw [hz j hjn, gTreeBitB_init pv gv j (by omega)]) hb hbz k hk
          rw [pow_one] at hv
          rw [show gLevelGate n qb st qz qx 0
              = ccxLevel (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (n / 2) from rfl,
            show qz + 2 * (k + 1) = qz + 2 + 2 * k from by ring]
          exact hv
      | succ t =>
          rw [show t + 1 + 1 = t + 2 from rfl] at hk ⊢
          have hv := gLevel_up_value n qx qz pv gv t f
            (fun u hu1 hun => by
              rw [hz _ hun, gTreeBitB_hit t pv gv _
                (Nat.mul_pos (Nat.two_pow_pos _) hu1).ne' (Nat.mul_mod_right _ _)])
            (fun r hr1 hr2 => by
              rw [show qx + pBase n t + r = qx + (pBase n t + r) from by omega,
                hx _ (pBlock_lt_n n t r hr2)]
              exact pTreeBitB_block n pv Lv t r (by omega) hr1 hr2)
            (fun r hr u hu => by
              intro h
              exact hzx _ hu _ (pBlock_lt_n n t r hr) (by rw [← Nat.add_assoc]; exact h.symm))
            k hk
          rw [show gLevelGate n qb st qz qx (t + 1)
              = ccxLevel (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
                  (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (n / 2 ^ (t + 2)) from rfl,
            show qz + 2 ^ (t + 2) * (k + 1) = qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k from by ring]
          exact hv
    · rw [gLevelGate_off n qb st qz qx m f _ (fun k hk h => hd (by
          have : j = 2 ^ (m + 1) * (k + 1) := by omega
          rw [this]; exact Nat.mul_mod_right _ _)),
        hz j hj, gTreeBitB_miss m pv gv j hd]
  · rw [gLevelGate_off n qb st qz qx m f _ (fun k hk => Ne.symm (hzx _ (mult_le n m k hk) w hw))]
    exact hx w hw

/-- the level's action on ANY basis state of the row's `assumes` shape, both directions -/
theorem glevel_action (n qb st qz qx s pv gv Lv b : Nat) (hst : 0 < st) (hs1 : 1 ≤ s)
    (hsL : s ≤ Lv + 1)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hzx : ∀ j, j ≤ n → ∀ w, w < n → qz + j ≠ qx + w) (f : BasisFn)
    (hfb : ∀ i, i < n → f (qb + st * i) = Nat.testBit pv i)
    (hfz : ∀ j, j ≤ n → f (qz + j)
      = Nat.testBit (sel b (gTreeWordN s n pv gv) (gTreeWordN (s - 1) n pv gv)) j)
    (hfx : ∀ w, w < n → f (qx + w) = Nat.testBit (pTreeWordN Lv n pv) w) :
    (∀ i, i < n →
      Gate.applyNat (gLevelGate n qb st qz qx (s - 1)) f (qb + st * i) = Nat.testBit pv i)
    ∧ (∀ j, j ≤ n → Gate.applyNat (gLevelGate n qb st qz qx (s - 1)) f (qz + j)
        = Nat.testBit (sel b (gTreeWordN (s - 1) n pv gv) (gTreeWordN s n pv gv)) j)
    ∧ ∀ w, w < n → Gate.applyNat (gLevelGate n qb st qz qx (s - 1)) f (qx + w)
        = Nat.testBit (pTreeWordN Lv n pv) w := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hfz ⊢
  have hmL : m ≤ Lv := by omega
  have hx : ∀ w, w < n → f (qx + w) = pTreeBitB n pv Lv w := fun w hw => by
    rw [hfx w hw, pTreeWordN, testBit_bitWord _ n w hw]
  by_cases hb : b = 1
  · subst hb
    rw [sel_one] at hfz
    simp only [sel_one]
    let f₀ : BasisFn := fun q =>
      if qz ≤ q ∧ q < qz + n + 1 then gTreeBitB m pv gv (q - qz) else f q
    have hf₀b : ∀ i, i < n → f₀ (qb + st * i) = Nat.testBit pv i := by
      intro i hi
      show (if qz ≤ qb + st * i ∧ qb + st * i < qz + n + 1 then _ else f (qb + st * i)) = _
      rw [if_neg, hfb i hi]
      rintro ⟨h1, h2⟩
      exact hbz i hi (qb + st * i - qz) (by omega) (by omega)
    have hf₀z : ∀ j, j ≤ n → f₀ (qz + j) = gTreeBitB m pv gv j := by
      intro j hj
      show (if qz ≤ qz + j ∧ qz + j < qz + n + 1 then gTreeBitB m pv gv (qz + j - qz) else _)
        = _
      rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    have hf₀x : ∀ w, w < n → f₀ (qx + w) = pTreeBitB n pv Lv w := by
      intro w hw
      show (if qz ≤ qx + w ∧ qx + w < qz + n + 1 then _ else f (qx + w)) = _
      rw [if_neg, hx w hw]
      rintro ⟨h1, h2⟩
      exact hzx (qx + w - qz) (by omega) w hw (by omega)
    obtain ⟨hgb, hgz, hgx⟩ :=
      glevel_value n qb st qz qx pv gv Lv m hst hmL f₀ hf₀b hf₀z hf₀x hbz hzx
    have hgf₀ : Gate.applyNat (gLevelGate n qb st qz qx m) f₀ = f := by
      funext q
      by_cases hq : pzxWin n qb st qz qx q
      · rcases hq with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
        · rw [hgb i hi, hfb i hi]
        · rw [hgz j hj, hfz j hj, gTreeWordN, testBit_bitWord _ (n + 1) j (by omega)]
        · rw [hgx w hw, hx w hw]
      · rw [(gLevelGate_local n qb st qz qx m).2 f₀ q hq]
        show (if qz ≤ q ∧ q < qz + n + 1 then _ else f q) = f q
        rw [if_neg (fun hc => hq (Or.inr (Or.inl ⟨q - qz, by omega, by omega⟩)))]
    rw [← hgf₀, gLevelGate_involutive n qb st qz qx hst hbz
      (fun w hw j hj => Ne.symm (hzx j hj w hw)) m f₀]
    exact ⟨hf₀b,
      fun j hj => by rw [hf₀z j hj, gTreeWordN, testBit_bitWord _ (n + 1) j (by omega)],
      fun w hw => by rw [hf₀x w hw, pTreeWordN, testBit_bitWord _ n w hw]⟩
  · rw [sel_ne hb] at hfz
    simp only [sel_ne hb]
    have hz : ∀ j, j ≤ n → f (qz + j) = gTreeBitB m pv gv j := fun j hj => by
      rw [hfz j hj, gTreeWordN, testBit_bitWord _ (n + 1) j (by omega)]
    obtain ⟨h1, h2, h3⟩ := glevel_value n qb st qz qx pv gv Lv m hst hmL f hfb hz hx hbz hzx
    refine ⟨h1, fun j hj => ?_, fun w hw => ?_⟩
    · rw [h2 j hj, gTreeWordN, testBit_bitWord _ (n + 1) j (by omega)]
    · rw [h3 w hw, pTreeWordN, testBit_bitWord _ n w hw]

/-! ## §5 The row: `Block` on the lowered level gate, then bound to the parsed call -/

/-! ## §6 The converse: a caller that knows the layout discharges the parsed `requires` -/

end FormalRV.Audit.CainXu2026.QclaGLevelRow
