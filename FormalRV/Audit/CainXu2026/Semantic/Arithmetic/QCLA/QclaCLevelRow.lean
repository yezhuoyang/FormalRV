import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaGLevelRow

/-!
# One carry level of the QCLA tree: the `qclaCLevel` row's facts

This module serves the parsed `qclaCLevel` row, one carry level `s` of the carry-lookahead tree: the `qz`
band goes from `cTreeWord(s+1, n, p, g)` to `cTreeWord(s, …)` (`b = 0`), so the wires of 2-adic valuation
exactly `s` go from their generate-tree value to the final carry, or the reverse (`b = 1`). It proves the
level gate's locality (`cLevelGate_local`), the carry word wire by wire (`cTreeBitB_wire0`,
`cTreeBitB_tree`, `cTreeBitB_final`, `carry_reads`) and one carry level on a basis state of the row's shape
(`clevel_value`, `clevel_action`). The binding, the `Block` row on the lowered gate and its converse (§0,
§5, §6) are not proved in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FormalRV.Audit.CainXu2026.QclaCLevelRow

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.Hoare
open FormalRV.Shor.Program.GateLang FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (pBase pBlock_lt_n cLevelGate cLevel_zero_value
  cLevel_up_value cLevelGate_off cLevelGate_involutive cLevelGate_wellTyped cLevelGate_gIn
  qclaCLevel_lower_zero qclaCLevel_lower_up qcCallCLevel cxGadgets)
open FormalRV.Audit.CainXu2026.QclaTreeWords
open FormalRV.Audit.CainXu2026.QclaPLevelRow
open FormalRV.Audit.CainXu2026.QclaGLevelRow (pzxWin GRowCtx lowPowN_zero lowPowN_succ
  gTreeBitB_wire0)

/-! ## §0 The binding and the parse pins -/

/-! ## §1 Layout -/

/-! ## §2 The writers evaluate to the cells (row fuel `F + 3n + 5`) -/

theorem cLevelGate_local (n qb st qz qx m : Nat) :
    WindowLocal (pzxWin n qb st qz qx) (Gate.applyNat (cLevelGate n qb st qz qx m)) :=
  WindowLocal.ofGIn _ _ (cLevelGate_gIn (pzxWin n qb st qz qx) n qb st qz qx m
    (fun i hi => Or.inl ⟨i, hi, rfl⟩) (fun j hj => Or.inr (Or.inl ⟨j, hj, rfl⟩))
    (fun w hw => Or.inr (Or.inr ⟨w, hw, rfl⟩)))

/-! ## §3 The carry word, wire by wire -/

theorem lt_two_pow (e : Nat) : e < 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

theorem pow_le_mul (a r : Nat) (hr : 1 ≤ r) : a ≤ a * r := by
  have := Nat.mul_le_mul_left a hr
  rwa [Nat.mul_one] at this

/-- `lowPowN j e` is the LARGEST `k ≤ e` with `2^k ∣ j` -/
theorem lowPowN_ge (j : Nat) : ∀ e k, k ≤ e → 2 ^ k ∣ j → k ≤ lowPowN j e
  | 0, k, hk, _ => by rw [lowPowN_zero]; omega
  | e + 1, k, hk, hd => by
    rw [lowPowN_succ]
    by_cases hm : j % 2 ^ (e + 1) = 0
    · rw [if_pos hm]; exact hk
    · rw [if_neg hm]
      have hke : k ≤ e := by
        by_contra hlt
        have : k = e + 1 := by omega
        subst this
        exact hm (Nat.mod_eq_zero_of_dvd hd)
      exact lowPowN_ge j e k hke hd

/-- the 2-adic valuation of `2^e · (2r+1)`, as `lowPowN` reads it below `n` -/
theorem lowPowN_odd (n e r : Nat) (hle : 2 ^ e * (2 * r + 1) ≤ n) :
    lowPowN (2 ^ e * (2 * r + 1)) n = e := by
  have hen : e ≤ n := by
    have := lt_two_pow e
    have := pow_le_mul (2 ^ e) (2 * r + 1) (by omega)
    omega
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have hd2 : 2 ^ (e + 1) ∣ 2 ^ e * (2 * r + 1) :=
      dvd_trans (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hlt))
        (two_pow_lowPowN_dvd (2 ^ e * (2 * r + 1)) n)
    rw [pow_succ] at hd2
    have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos e) hd2
    omega
  · exact lowPowN_ge _ n e hen (Nat.dvd_mul_right _ _)

theorem cTreeBitB_wire0 (s n p g : Nat) : cTreeBitB s n p g 0 = false := if_pos rfl
theorem cTreeBitB_tree (s n p g j : Nat) (hj : j ≠ 0) (hv : lowPowN j n + 1 ≤ s) :
    cTreeBitB s n p g j = gTreeBitB n p g j := by
  unfold cTreeBitB; rw [if_neg hj, if_pos hv]
theorem cTreeBitB_final (s n p g j : Nat) (hj : j ≠ 0) (hv : ¬ lowPowN j n + 1 ≤ s) :
    cTreeBitB s n p g j = gSpan p g 0 j := by
  unfold cTreeBitB; rw [if_neg hj, if_neg hv]
theorem gTreeBitB_at (n p g j : Nat) (hj : j ≠ 0) :
    gTreeBitB n p g j = gSpan p g (j - 2 ^ lowPowN j n) (2 ^ lowPowN j n) := by
  unfold gTreeBitB; rw [if_neg hj]

/-- the two reads a carry level makes of the `qz` band it was given -/
theorem carry_reads (n qz pv gv e : Nat) (f : BasisFn)
    (hz : ∀ j, j ≤ n → f (qz + j) = cTreeBitB (e + 1) n pv gv j) :
    (∀ r, 1 ≤ r → 2 ^ e * (2 * r + 1) ≤ n →
      f (qz + 2 ^ e * (2 * r + 1)) = gSpan pv gv (2 ^ (e + 1) * r) (2 ^ e))
    ∧ ∀ r, 1 ≤ r → 2 ^ (e + 1) * r ≤ n →
      f (qz + 2 ^ (e + 1) * r) = gSpan pv gv 0 (2 ^ (e + 1) * r) := by
  refine ⟨fun r hr hle => ?_, fun r hr hle => ?_⟩
  · have hne : 2 ^ e * (2 * r + 1) ≠ 0 := (Nat.mul_pos (Nat.two_pow_pos e) (by omega)).ne'
    rw [hz _ hle, cTreeBitB_tree _ _ _ _ _ hne (by rw [lowPowN_odd n e r hle]),
      gTreeBitB_at _ _ _ _ hne, lowPowN_odd n e r hle,
      show 2 ^ e * (2 * r + 1) - 2 ^ e = 2 ^ (e + 1) * r from by
        rw [Nat.mul_succ, Nat.add_sub_cancel]; ring]
  · have hne : 2 ^ (e + 1) * r ≠ 0 := (Nat.mul_pos (Nat.two_pow_pos _) (by omega)).ne'
    have hge : e + 1 ≤ lowPowN (2 ^ (e + 1) * r) n :=
      lowPowN_ge _ n (e + 1)
        (by have := lt_two_pow (e + 1); have := pow_le_mul (2 ^ (e + 1)) r hr; omega)
        (Nat.dvd_mul_right _ _)
    rw [hz _ hle, cTreeBitB_final _ _ _ _ _ hne (by omega)]

/-! ## §4 One carry level on a basis state of the row's shape -/

theorem clevel_value (n qb st qz qx pv gv Lv e : Nat) (hst : 0 < st) (heL : e ≤ Lv) (f : BasisFn)
    (hb : ∀ i, i < n → f (qb + st * i) = Nat.testBit pv i)
    (hz : ∀ j, j ≤ n → f (qz + j) = cTreeBitB (e + 1) n pv gv j)
    (hx : ∀ w, w < n → f (qx + w) = pTreeBitB n pv Lv w)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hzx : ∀ j, j ≤ n → ∀ w, w < n → qz + j ≠ qx + w) :
    (∀ i, i < n →
      Gate.applyNat (cLevelGate n qb st qz qx e) f (qb + st * i) = Nat.testBit pv i)
    ∧ (∀ j, j ≤ n →
      Gate.applyNat (cLevelGate n qb st qz qx e) f (qz + j) = cTreeBitB e n pv gv j)
    ∧ ∀ w, w < n →
      Gate.applyNat (cLevelGate n qb st qz qx e) f (qx + w) = pTreeBitB n pv Lv w := by
  obtain ⟨hzT, hzD⟩ := carry_reads n qz pv gv e f hz
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun w hw => ?_⟩
  · rw [cLevelGate_off n qb st qz qx e f _ (fun r _ hle => hbz i hi _ hle)]
    exact hb i hi
  · by_cases hj0 : j = 0
    · subst hj0
      rw [cLevelGate_off n qb st qz qx e f _ (fun r _ _ => by
          have := Nat.mul_pos (Nat.two_pow_pos e) (show 0 < 2 * r + 1 by omega); omega),
        hz 0 (Nat.zero_le _), cTreeBitB_wire0, cTreeBitB_wire0]
    obtain ⟨u, hu⟩ := two_pow_lowPowN_dvd j n
    have hu0 : u ≠ 0 := by rintro rfl; rw [Nat.mul_zero] at hu; exact hj0 hu
    have hodd : u % 2 = 1 := by
      by_contra hev
      obtain ⟨u', hu'⟩ : 2 ∣ u := by omega
      have hd' : 2 ^ (lowPowN j n + 1) ∣ j := ⟨u', by
        conv_lhs => rw [hu, hu']
        ring⟩
      have hvn : lowPowN j n + 1 ≤ n := by
        have := lt_two_pow (lowPowN j n + 1)
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd'
        omega
      have := lowPowN_ge j n (lowPowN j n + 1) hvn hd'
      omega
    obtain ⟨r, rfl⟩ : ∃ r, u = 2 * r + 1 := ⟨u / 2, by omega⟩
    by_cases hve : lowPowN j n = e
    · rw [hve] at hu
      subst hu
      have hle : 2 ^ e * (2 * r + 1) ≤ n := hj
      by_cases hr0 : r = 0
      · -- the wire `2^e` itself: untouched, and both words say the full carry into it
        subst hr0
        rw [cLevelGate_off n qb st qz qx e f _ (fun r' hr' _ h => by
            have : 2 * 0 + 1 = 2 * r' + 1 :=
              Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e) (by omega)
            omega),
          hz _ hle, cTreeBitB_tree _ _ _ _ _ hj0 (by rw [lowPowN_odd n e 0 hle]),
          cTreeBitB_final _ _ _ _ _ hj0 (by rw [lowPowN_odd n e 0 hle]; omega),
          gTreeBitB_at _ _ _ _ hj0, lowPowN_odd n e 0 hle]
        simp
      · -- the wire this level writes
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [cTreeBitB_final _ _ _ _ _ hj0 (by rw [lowPowN_odd n e (r' + 1) hle]; omega)]
        cases e with
        | zero =>
            rw [pow_zero, one_mul] at hle
            have hv := cLevel_zero_value n qb st qz pv gv hst f
              (fun r hr hle' => by
                have := hzT r hr (by rw [pow_zero, one_mul]; exact hle')
                simpa only [pow_zero, one_mul, zero_add, pow_one] using this)
              (fun r hr hle' => by
                have := hzD r hr (by rw [zero_add, pow_one]; exact hle')
                simpa only [zero_add, pow_one] using this)
              hb hbz r' (by omega)
            rw [show 2 * (1 + r') + 1 = 2 * (r' + 1) + 1 from by ring] at hv
            rw [show cLevelGate n qb st qz qx 0
                = ccxLevel (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2 ((n + 1) / 2 - 1) from rfl,
              show qz + 2 ^ 0 * (2 * (r' + 1) + 1) = qz + 3 + 2 * r' from by ring]
            exact hv
        | succ t =>
            rw [show t + 1 + 1 = t + 2 from rfl] at hzT hzD
            have hfit : 2 * r' + 3 ≤ n / 2 ^ (t + 1) := by
              rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
              rw [show 2 * (r' + 1) + 1 = 2 * r' + 3 from by ring] at hle
              linarith [hle]
            have hv := cLevel_up_value n qx qz pv gv t f hzT hzD
              (fun r hr1 hr2 => by
                rw [show qx + pBase n t + r = qx + (pBase n t + r) from by omega,
                  hx _ (pBlock_lt_n n t r hr2)]
                exact pTreeBitB_block n pv Lv t r (by omega) hr1 hr2)
              (fun r hr j hj h => hzx j hj _ (pBlock_lt_n n t r hr)
                (by rw [← Nat.add_assoc]; exact h.symm))
              r' (by omega)
            rw [show 2 * (1 + r') + 1 = 2 * (r' + 1) + 1 from by ring] at hv
            rw [show cLevelGate n qb st qz qx (t + 1)
                = ccxLevel (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
                    (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) ((n / 2 ^ (t + 1) + 1) / 2 - 1) from rfl,
              show qz + 2 ^ (t + 1) * (2 * (r' + 1) + 1)
                = qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * r' from by ring]
            exact hv
    · -- a wire of another valuation: untouched, and both words agree on it
      rw [cLevelGate_off n qb st qz qx e f _ (fun r' _ hle' h => by
          apply hve
          have hj' : j = 2 ^ e * (2 * r' + 1) := by omega
          rw [hj']; exact lowPowN_odd n e r' hle'),
        hz j hj]
      by_cases hlt : lowPowN j n + 1 ≤ e
      · rw [cTreeBitB_tree _ _ _ _ _ hj0 hlt, cTreeBitB_tree _ _ _ _ _ hj0 (by omega)]
      · rw [cTreeBitB_final _ _ _ _ _ hj0 hlt, cTreeBitB_final _ _ _ _ _ hj0 (by omega)]
  · rw [cLevelGate_off n qb st qz qx e f _ (fun r _ hle => Ne.symm (hzx _ hle w hw))]
    exact hx w hw

/-- the level's action on ANY basis state of the row's `assumes` shape, both directions -/
theorem clevel_action (n qb st qz qx s pv gv Lv b : Nat) (hst : 0 < st) (hsL : s ≤ Lv)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hzx : ∀ j, j ≤ n → ∀ w, w < n → qz + j ≠ qx + w) (f : BasisFn)
    (hfb : ∀ i, i < n → f (qb + st * i) = Nat.testBit pv i)
    (hfz : ∀ j, j ≤ n → f (qz + j)
      = Nat.testBit (sel b (cTreeWordN s n pv gv) (cTreeWordN (s + 1) n pv gv)) j)
    (hfx : ∀ w, w < n → f (qx + w) = Nat.testBit (pTreeWordN Lv n pv) w) :
    (∀ i, i < n →
      Gate.applyNat (cLevelGate n qb st qz qx s) f (qb + st * i) = Nat.testBit pv i)
    ∧ (∀ j, j ≤ n → Gate.applyNat (cLevelGate n qb st qz qx s) f (qz + j)
        = Nat.testBit (sel b (cTreeWordN (s + 1) n pv gv) (cTreeWordN s n pv gv)) j)
    ∧ ∀ w, w < n → Gate.applyNat (cLevelGate n qb st qz qx s) f (qx + w)
        = Nat.testBit (pTreeWordN Lv n pv) w := by
  have hx : ∀ w, w < n → f (qx + w) = pTreeBitB n pv Lv w := fun w hw => by
    rw [hfx w hw, pTreeWordN, testBit_bitWord _ n w hw]
  by_cases hb : b = 1
  · subst hb
    rw [sel_one] at hfz
    simp only [sel_one]
    let f₀ : BasisFn := fun q =>
      if qz ≤ q ∧ q < qz + n + 1 then cTreeBitB (s + 1) n pv gv (q - qz) else f q
    have hf₀b : ∀ i, i < n → f₀ (qb + st * i) = Nat.testBit pv i := by
      intro i hi
      show (if qz ≤ qb + st * i ∧ qb + st * i < qz + n + 1 then _ else f (qb + st * i)) = _
      rw [if_neg, hfb i hi]
      rintro ⟨h1, h2⟩
      exact hbz i hi (qb + st * i - qz) (by omega) (by omega)
    have hf₀z : ∀ j, j ≤ n → f₀ (qz + j) = cTreeBitB (s + 1) n pv gv j := by
      intro j hj
      show (if qz ≤ qz + j ∧ qz + j < qz + n + 1 then cTreeBitB (s + 1) n pv gv (qz + j - qz)
        else _) = _
      rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    have hf₀x : ∀ w, w < n → f₀ (qx + w) = pTreeBitB n pv Lv w := by
      intro w hw
      show (if qz ≤ qx + w ∧ qx + w < qz + n + 1 then _ else f (qx + w)) = _
      rw [if_neg, hx w hw]
      rintro ⟨h1, h2⟩
      exact hzx (qx + w - qz) (by omega) w hw (by omega)
    obtain ⟨hgb, hgz, hgx⟩ :=
      clevel_value n qb st qz qx pv gv Lv s hst hsL f₀ hf₀b hf₀z hf₀x hbz hzx
    have hgf₀ : Gate.applyNat (cLevelGate n qb st qz qx s) f₀ = f := by
      funext q
      by_cases hq : pzxWin n qb st qz qx q
      · rcases hq with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
        · rw [hgb i hi, hfb i hi]
        · rw [hgz j hj, hfz j hj, cTreeWordN, testBit_bitWord _ (n + 1) j (by omega)]
        · rw [hgx w hw, hx w hw]
      · rw [(cLevelGate_local n qb st qz qx s).2 f₀ q hq]
        show (if qz ≤ q ∧ q < qz + n + 1 then _ else f q) = f q
        rw [if_neg (fun hc => hq (Or.inr (Or.inl ⟨q - qz, by omega, by omega⟩)))]
    rw [← hgf₀, cLevelGate_involutive n qb st qz qx hst hbz
      (fun w hw j hj => Ne.symm (hzx j hj w hw)) s f₀]
    exact ⟨hf₀b,
      fun j hj => by rw [hf₀z j hj, cTreeWordN, testBit_bitWord _ (n + 1) j (by omega)],
      fun w hw => by rw [hf₀x w hw, pTreeWordN, testBit_bitWord _ n w hw]⟩
  · rw [sel_ne hb] at hfz
    simp only [sel_ne hb]
    have hz : ∀ j, j ≤ n → f (qz + j) = cTreeBitB (s + 1) n pv gv j := fun j hj => by
      rw [hfz j hj, cTreeWordN, testBit_bitWord _ (n + 1) j (by omega)]
    obtain ⟨h1, h2, h3⟩ := clevel_value n qb st qz qx pv gv Lv s hst hsL f hfb hz hx hbz hzx
    refine ⟨h1, fun j hj => ?_, fun w hw => ?_⟩
    · rw [h2 j hj, cTreeWordN, testBit_bitWord _ (n + 1) j (by omega)]
    · rw [h3 w hw, pTreeWordN, testBit_bitWord _ n w hw]

/-! ## §5 The row: `Block` on the lowered level gate, then bound to the parsed call -/

/-! ## §6 The converse: a caller that knows the layout discharges the parsed `requires` -/

end FormalRV.Audit.CainXu2026.QclaCLevelRow
