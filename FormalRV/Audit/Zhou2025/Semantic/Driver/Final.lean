import FormalRV.Audit.Zhou2025.Semantic.Driver.Loop

/-!
# The driver's records read GE2021's inverse-QFT distribution

All `nE` exponent bits read, the branch family's amplitude is GE2021's inverse-QFT coefficient on
the actual runway family (`zhAmp_iqft`): per register, the semiclassical stages multiply to the
coherent ladder's entry (`Semiclassical.ladderAmp_eq`).  So for every outcome word `v`, the
probability that the driver's records read `v` (`zh_band_read`) is the probability that GE2021's
exponent band reads `v` after its inverse QFT, on a layout of its own (`ge_band_read`): both are
the same fibre sum over the register pairs (`bandReadsProb_eq_fibre_sum`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Zhou2025.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.CorpusShor (revN)
open FormalRV.QParamSpec.CorpusShor.QftInv (ph)
open FormalRV.Audit.Shared.Semiclassical (stageAmp ladderAmp ladderAmp_eq ladderAmp_mod)
open GEFullStatePilot (hadS topB4 iqftK)
open GERunway (ixSet)
open GEWordContract (word)
open Matrix

/-! ## The kernel -/

/-- ★★★ **All `nE` bits read, the branch amplitude is GE2021's inverse-QFT coefficient**: the
preparations' `hadS(Pcm)²`, the windows' Hadamards' `(√2/2)^nE`, and per register the ladder's
entry. -/
theorem zhAmp_iqft (Pcm nA nE v : Nat) (x : (Nat × Nat) × Nat) (hA : nA ≤ nE)
    (h2 : nE ≤ 2 * nA) :
    zhAmp Pcm nA nE v x = topB4 Pcm nE * iqftK 1 nA nE x.2 v := by
  have hlow : ∏ p ∈ Finset.range nA, zhBit nA p (x.2.testBit p) v =
      (Real.sqrt 2 / 2 : ℂ) ^ nA * ladderAmp nA x.2 v := by
    unfold ladderAmp
    rw [← Finset.card_range nA, ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp ↦ ?_)
    have hp' := Finset.mem_range.mp hp
    unfold zhBit regWord
    rw [Nat.mod_eq_of_lt hp', if_pos hp']
  have hhigh : ∏ i ∈ Finset.range (nE - nA), zhBit nA (nA + i) (x.2.testBit (nA + i)) v =
      (Real.sqrt 2 / 2 : ℂ) ^ (nE - nA) * ladderAmp (nE - nA) (x.2 / 2 ^ nA) (v / 2 ^ nA) := by
    unfold ladderAmp
    rw [← Finset.card_range (nE - nA), ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i hi ↦ ?_)
    have hi' := Finset.mem_range.mp hi
    unfold zhBit regWord
    rw [if_neg (by omega),
      show (nA + i) % nA = i by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)],
      Nat.testBit_div_two_pow, Nat.add_comm i nA]
  have hsplit : ∏ p ∈ Finset.range nE, zhBit nA p (x.2.testBit p) v =
      (∏ p ∈ Finset.range nA, zhBit nA p (x.2.testBit p) v) *
        ∏ i ∈ Finset.range (nE - nA), zhBit nA (nA + i) (x.2.testBit (nA + i)) v := by
    rw [← Finset.prod_range_add, Nat.add_sub_cancel' hA]
  unfold zhAmp
  rw [hsplit, hlow, hhigh, ladderAmp_mod nA, ladderAmp_eq, ladderAmp_eq]
  unfold topB4 iqftK hadS
  have e : (Real.sqrt 2 / 2 : ℂ) ^ (nE * 1) =
      (Real.sqrt 2 / 2 : ℂ) ^ nA * (Real.sqrt 2 / 2 : ℂ) ^ (nE - nA) := by
    rw [← pow_add, Nat.mul_one, Nat.add_sub_cancel' hA]
  have e' : (Real.sqrt 2 / 2 : ℂ) ^ nE =
      (Real.sqrt 2 / 2 : ℂ) ^ nA * (Real.sqrt 2 / 2 : ℂ) ^ (nE - nA) := by
    rw [← pow_add, Nat.add_sub_cancel' hA]
  rw [e, e', Nat.mul_one]
  ring

/-! ## Reading a band of word superpositions -/

/-- A register pair as one number. -/
def regCode (PL : Nat) (regs : Nat × Nat) : Nat := regs.1 + 2 ^ PL * regs.2

theorem regCode_lt {PL : Nat} {regs : Nat × Nat} (h1 : regs.1 < 2 ^ PL) (h2 : regs.2 < 2 ^ PL) :
    regCode PL regs < 2 ^ PL * 2 ^ PL := by
  unfold regCode; nlinarith

theorem regCode_inj {PL : Nat} {a b : Nat × Nat} (ha : a.1 < 2 ^ PL) (hb : b.1 < 2 ^ PL) :
    regCode PL a = regCode PL b ↔ a = b := by
  constructor
  · intro h
    unfold regCode at h
    have h1 := congrArg (· % 2 ^ PL) h
    have h2 := congrArg (· / 2 ^ PL) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha,
      Nat.div_eq_of_lt hb, zero_add] at h2
    exact Prod.ext h1 h2
  · rintro rfl; rfl

/-- Two words below `2^dim` are the same basis label exactly when they are equal. -/
theorem word_label_iff {dim z z' : Nat} (hz : z < 2 ^ dim) (hz' : z' < 2 ^ dim) :
    funbool_to_nat dim z.testBit = funbool_to_nat dim z'.testBit ↔ z = z' := by
  constructor
  · intro h
    have hb := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim _ _ h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < dim
    · exact hb i hi
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num)
        (by omega))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz'
          (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · rintro rfl; rfl

/-- A contiguous band holding the word `r` reads `v` exactly when `r = v`. -/
theorem band_holds_iff (base n r v : Nat) (f : Nat → Bool)
    (hf : ∀ j < n, f (base + j) = r.testBit j) (hr : r < 2 ^ n) (hv : v < 2 ^ n) :
    (∀ p ∈ ((List.range n).map (fun j ↦ base + j)).zipIdx, f p.1 = Nat.testBit v p.2) ↔
      r = v := by
  rw [FormalRV.QParamSpec.BasisReadoutEvent.window_pattern_iff]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · rw [← hf i hi, h i hi]
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num)
        (by omega))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv
          (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · rintro rfl j hj; exact hf j hj

/-- The band reading of a sum of states is the sum of their readings. -/
theorem bandReadsProb_sum {dim : Nat} {ι : Type} (ws : List Nat) (v : Nat) (S : Finset ι)
    (ρ : ι → DensityMat dim) :
    bandReadsProb dim ws v (∑ i ∈ S, ρ i) = ∑ i ∈ S, bandReadsProb dim ws v (ρ i) := by
  unfold bandReadsProb
  rw [Matrix.mul_sum, Matrix.trace_sum]

section Reads

variable {pb wb xw wE ctrl PL R0 nE : Nat}

/-- ★★ **The driver's records read `v`**: the fibre sum, over the register pairs, of the branch
`v`'s amplitudes. -/
theorem zh_band_read {dim : Nat} (regsF : (Nat × Nat) × Nat → Nat × Nat) (Pcm nA v : Nat)
    (hpw : pb + PL ≤ wb) (hwx : wb + PL ≤ xw) (hxc : xw + wE ≤ ctrl) (hcR : ctrl < R0)
    (hfit : R0 + nE ≤ dim) (hregs : ∀ x, (regsF x).1 < 2 ^ PL ∧ (regsF x).2 < 2 ^ PL)
    (hv : v < 2 ^ nE) :
    bandReadsProb dim ((List.range nE).map (fun j ↦ R0 + j)) v
        (∑ r ∈ Finset.range (2 ^ nE), zhPhi dim pb wb xw wE ctrl PL R0 nE regsF Pcm nA nE r *
          (zhPhi dim pb wb xw wE ctrl PL R0 nE regsF Pcm nA nE r)ᴴ) =
      ∑ z : Fin (2 ^ PL * 2 ^ PL), ((Complex.normSq (∑ x ∈ ixSet Pcm nE,
        (if regCode PL (regsF x) = z.val then (1 : ℂ) else 0) * zhAmp Pcm nA nE v x) : ℝ) : ℂ) := by
  classical
  have hws : ∀ w ∈ (List.range nE).map (fun j ↦ R0 + j), w < dim := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hj
    omega
  have hlt : ∀ (regs : Nat × Nat) (r : Nat), zhWord pb wb xw wE ctrl PL R0 nE regs 0 r < 2 ^ dim :=
    fun regs r ↦ zhWord_lt hpw hwx hxc hcR hfit regs 0 r
  have hregs_eq : ∀ (a b : Nat × Nat) (r : Nat), a.1 < 2 ^ PL → a.2 < 2 ^ PL → b.1 < 2 ^ PL →
      b.2 < 2 ^ PL → zhWord pb wb xw wE ctrl PL R0 nE a 0 r =
        zhWord pb wb xw wE ctrl PL R0 nE b 0 r → a = b := by
    intro a b r ha1 ha2 hb1 hb2 h
    have hbit := fun q ↦ congrArg (fun z ↦ Nat.testBit z q) h
    simp only at hbit
    refine Prod.ext (Nat.eq_of_testBit_eq (fun i ↦ ?_)) (Nat.eq_of_testBit_eq (fun i ↦ ?_))
    · by_cases hi : i < PL
      · have := hbit (pb + i)
        rw [zhWord_bit, zhWord_bit] at this
        simp only [if_neg (show ¬ (R0 ≤ pb + i ∧ pb + i < R0 + nE) by omega),
          if_neg (show ¬ (ctrl ≤ pb + i ∧ pb + i < ctrl + 1) by omega),
          if_neg (show ¬ (xw ≤ pb + i ∧ pb + i < xw + wE) by omega),
          if_neg (show ¬ (wb ≤ pb + i ∧ pb + i < wb + PL) by omega),
          if_pos (show pb ≤ pb + i ∧ pb + i < pb + PL by omega), Nat.add_sub_cancel_left]
          at this
        exact this
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by norm_num)
          (by omega))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb1
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    · by_cases hi : i < PL
      · have := hbit (wb + i)
        rw [zhWord_bit, zhWord_bit] at this
        simp only [if_neg (show ¬ (R0 ≤ wb + i ∧ wb + i < R0 + nE) by omega),
          if_neg (show ¬ (ctrl ≤ wb + i ∧ wb + i < ctrl + 1) by omega),
          if_neg (show ¬ (xw ≤ wb + i ∧ wb + i < xw + wE) by omega),
          if_pos (show wb ≤ wb + i ∧ wb + i < wb + PL by omega), Nat.add_sub_cancel_left]
          at this
        exact this
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha2 (Nat.pow_le_pow_right (by norm_num)
          (by omega))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb2
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  rw [bandReadsProb_sum]
  have hterm : ∀ r ∈ Finset.range (2 ^ nE),
      bandReadsProb dim ((List.range nE).map (fun j ↦ R0 + j)) v
        (zhPhi dim pb wb xw wE ctrl PL R0 nE regsF Pcm nA nE r *
          (zhPhi dim pb wb xw wE ctrl PL R0 nE regsF Pcm nA nE r)ᴴ) =
      if r = v then ∑ z : Fin (2 ^ PL * 2 ^ PL), ((Complex.normSq (∑ x ∈ ixSet Pcm nE,
        (if regCode PL (regsF x) = z.val then (1 : ℂ) else 0) * zhAmp Pcm nA nE v x) : ℝ) : ℂ)
      else 0 := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have hsup := (FormalRV.Audit.Shared.Semiclassical.superOf_eq_outer dim (ixSet Pcm nE)
      (fun x ↦ zhAmp Pcm nA nE r x)
      (fun x ↦ (zhWord pb wb xw wE ctrl PL R0 nE (regsF x) 0 r).testBit)).symm
    unfold zhPhi
    rw [show (∑ x ∈ ixSet Pcm nE, zhAmp Pcm nA nE r x •
        word dim (zhWord pb wb xw wE ctrl PL R0 nE (regsF x) 0 r)) =
        ∑ x ∈ ixSet Pcm nE, zhAmp Pcm nA nE r x •
          f_to_vec dim (zhWord pb wb xw wE ctrl PL R0 nE (regsF x) 0 r).testBit from rfl, hsup,
      FormalRV.QParamSpec.BasisBandFibreProbability.bandReadsProb_eq_fibre_sum dim _ v
        (ixSet Pcm nE) _ _ (fun _ ↦ r) (fun x ↦ regCode PL (regsF x)) (2 ^ PL * 2 ^ PL) hws
        (fun x _ ↦ band_holds_iff R0 nE r v _ (fun j hj ↦ by
          rw [zhWord_bit, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]) hr' hv)
        (fun a _ b _ ↦ by
          rw [word_label_iff (hlt _ _) (hlt _ _)]
          constructor
          · intro h
            exact ⟨rfl, show regCode PL (regsF a) = regCode PL (regsF b) by
              rw [hregs_eq _ _ r (hregs a).1 (hregs a).2 (hregs b).1 (hregs b).2 h]⟩
          · rintro ⟨-, h⟩
            rw [(regCode_inj (hregs a).1 (hregs b).1).mp h])
        (fun x _ ↦ regCode_lt (hregs x).1 (hregs x).2)]
    by_cases hrv : r = v
    · subst hrv
      rw [if_pos rfl, Finset.filter_true_of_mem (fun _ _ ↦ rfl)]
    · rw [if_neg hrv, Finset.filter_false_of_mem (fun _ _ ↦ hrv)]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (2 ^ nE)) v,
    if_pos (Finset.mem_range.mpr hv)]

/-- ★★ **GE2021's exponent band reads `v` after its inverse QFT**, on a layout with the band at
`xwV`: the same fibre sum, with the inverse QFT's coefficients. -/
theorem ge_band_read {dimV xwV ctrlV : Nat} (regsF : (Nat × Nat) × Nat → Nat × Nat)
    (Pcm v : Nat) (c : ℂ) (κ : Nat → Nat → ℂ)
    (hpw : pb + PL ≤ wb) (hwx : wb + PL ≤ xwV) (hxc : xwV + nE ≤ ctrlV) (hcd : ctrlV < dimV)
    (hregs : ∀ x, (regsF x).1 < 2 ^ PL ∧ (regsF x).2 < 2 ^ PL) (hv : v < 2 ^ nE) :
    bandReadsProb dimV ((List.range nE).map (fun j ↦ xwV + j)) v
        ((∑ x ∈ ixSet Pcm nE, c • GEWordContract.BandSup dimV xwV nE κ
            (GERunway.rtwN pb wb xwV nE ctrlV PL (x.2, (regsF x).1, (regsF x).2))) *
          (∑ x ∈ ixSet Pcm nE, c • GEWordContract.BandSup dimV xwV nE κ
            (GERunway.rtwN pb wb xwV nE ctrlV PL (x.2, (regsF x).1, (regsF x).2)))ᴴ) =
      ∑ z : Fin (2 ^ PL * 2 ^ PL), ((Complex.normSq (∑ x ∈ ixSet Pcm nE,
        (if regCode PL (regsF x) = z.val then (1 : ℂ) else 0) * (c * κ x.2 v)) : ℝ) : ℂ) := by
  classical
  set u : (Nat × Nat) × Nat → Nat := fun x ↦
    GERunway.rtwN pb wb xwV nE ctrlV PL (x.2, (regsF x).1, (regsF x).2) with hu
  have hws : ∀ w ∈ (List.range nE).map (fun j ↦ xwV + j), w < dimV := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hj
    omega
  have hmem : ∀ x ∈ ixSet Pcm nE, x.2 < 2 ^ nE := by
    intro x hx
    simp only [ixSet, Finset.mem_product, Finset.mem_range] at hx
    exact hx.2
  have hget : ∀ x ∈ ixSet Pcm nE, GEWordContract.getRegN (u x) xwV nE = x.2 := by
    intro x hx
    rw [hu, (GERunway.rtw_get hpw hwx hxc _).2.2, Nat.mod_eq_of_lt (hmem x hx)]
  have hlt : ∀ x y, GEWordContract.setRegN (u x) xwV nE y < 2 ^ dimV := fun x y ↦
    GEWordContract.setRegN_lt (GERunway.rtw_lt (dim := dimV) hpw hwx hxc hcd _) (by omega)
  have hbit : ∀ x y q, (GEWordContract.setRegN (u x) xwV nE y).testBit q =
      if xwV ≤ q ∧ q < xwV + nE then y.testBit (q - xwV)
      else if ctrlV ≤ q ∧ q < ctrlV + 1 then true
      else if wb ≤ q ∧ q < wb + PL then (regsF x).2.testBit (q - wb)
      else if pb ≤ q ∧ q < pb + PL then (regsF x).1.testBit (q - pb) else false := by
    intro x y q
    rw [GEWordContract.testBit_setRegN, hu, GERunway.rtw_bit]
    split_ifs <;> rfl
  have hV : (∑ x ∈ ixSet Pcm nE, c • GEWordContract.BandSup dimV xwV nE κ (u x)) =
      ∑ a ∈ ixSet Pcm nE ×ˢ Finset.range (2 ^ nE), (c * κ a.1.2 a.2) •
        f_to_vec dimV (GEWordContract.setRegN (u a.1) xwV nE a.2).testBit := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    unfold GEWordContract.BandSup
    rw [hget x hx, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [smul_smul]
    rfl
  rw [hV, (FormalRV.Audit.Shared.Semiclassical.superOf_eq_outer dimV _ _ _).symm,
    FormalRV.QParamSpec.BasisBandFibreProbability.bandReadsProb_eq_fibre_sum dimV _ v
      (ixSet Pcm nE ×ˢ Finset.range (2 ^ nE)) _ _ (fun a ↦ a.2) (fun a ↦ regCode PL (regsF a.1))
      (2 ^ PL * 2 ^ PL) hws
      (fun a ha ↦ band_holds_iff xwV nE a.2 v _ (fun j hj ↦ by
        rw [hbit, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left])
        (Finset.mem_range.mp (Finset.mem_product.mp ha).2) hv)
      (fun a _ b _ ↦ by
        rw [word_label_iff (hlt _ _) (hlt _ _)]
        constructor
        · intro h
          have hq := fun q ↦ congrArg (fun z ↦ Nat.testBit z q) h
          simp only at hq
          have e2 : a.2 = b.2 := by
            apply Nat.eq_of_testBit_eq
            intro i
            by_cases hi : i < nE
            · have := hq (xwV + i)
              rw [hbit, hbit, if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩,
                Nat.add_sub_cancel_left] at this
              exact this
            · have ha2 := Finset.mem_range.mp (Finset.mem_product.mp ‹a ∈ _›).2
              have hb2 := Finset.mem_range.mp (Finset.mem_product.mp ‹b ∈ _›).2
              rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha2 (Nat.pow_le_pow_right
                (by norm_num) (by omega))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb2
                  (Nat.pow_le_pow_right (by norm_num) (by omega)))]
          have er : regsF a.1 = regsF b.1 := by
            refine Prod.ext (Nat.eq_of_testBit_eq (fun i ↦ ?_)) (Nat.eq_of_testBit_eq (fun i ↦ ?_))
            · by_cases hi : i < PL
              · have := hq (pb + i)
                rw [hbit, hbit] at this
                simp only [if_neg (show ¬ (xwV ≤ pb + i ∧ pb + i < xwV + nE) by omega),
                  if_neg (show ¬ (ctrlV ≤ pb + i ∧ pb + i < ctrlV + 1) by omega),
                  if_neg (show ¬ (wb ≤ pb + i ∧ pb + i < wb + PL) by omega),
                  if_pos (show pb ≤ pb + i ∧ pb + i < pb + PL by omega),
                  Nat.add_sub_cancel_left] at this
                exact this
              · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hregs a.1).1
                  (Nat.pow_le_pow_right (by norm_num) (by omega))),
                  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hregs b.1).1
                    (Nat.pow_le_pow_right (by norm_num) (by omega)))]
            · by_cases hi : i < PL
              · have := hq (wb + i)
                rw [hbit, hbit] at this
                simp only [if_neg (show ¬ (xwV ≤ wb + i ∧ wb + i < xwV + nE) by omega),
                  if_neg (show ¬ (ctrlV ≤ wb + i ∧ wb + i < ctrlV + 1) by omega),
                  if_pos (show wb ≤ wb + i ∧ wb + i < wb + PL by omega),
                  Nat.add_sub_cancel_left] at this
                exact this
              · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hregs a.1).2
                  (Nat.pow_le_pow_right (by norm_num) (by omega))),
                  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hregs b.1).2
                    (Nat.pow_le_pow_right (by norm_num) (by omega)))]
          exact ⟨e2, show regCode PL (regsF a.1) = regCode PL (regsF b.1) by rw [er]⟩
        · rintro ⟨e2, h⟩
          have er := (regCode_inj (hregs a.1).1 (hregs b.1).1).mp h
          apply Nat.eq_of_testBit_eq
          intro q
          rw [hbit, hbit, show a.2 = b.2 from e2, er])
      (fun a _ ↦ regCode_lt (hregs a.1).1 (hregs a.1).2)]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  congr 2
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Finset.sum_ite_eq' (Finset.range (2 ^ nE)) v, if_pos (Finset.mem_range.mpr hv)]

end Reads

/-! ## The virtual reference -/

open FormalRV.Audit.GidneyEkera2021.SemanticProof (giqftCom giqftMat c_eval_giqftCom giqft_lower)

/-- GE2021's inverse QFT on a layout of its own, with the band at `xwV`: its parsed call's row
acts on words as the band superposition of `iqftK` (as GE2021's top reads it). -/
theorem virtual_iqft (c : Ctx) (dimV xwV nA nE : Nat) (h1 : 0 < nA) (h2 : nA < nE)
    (h3 : nE - nA ≤ nA) (h4 : xwV + nE ≤ dimV) :
    GEWordContract.PairAction (giqftCom dimV 1 xwV nE nA) id
      (GEWordContract.BandSup dimV xwV nE (iqftK 1 nA nE)) := by
  let c6 := GEWordContract.bindCtx c [("dim", dimV), ("expWire", xwV), ("nE", nE), ("nA", nA)]
  have hc6 : GEIQFTBit.IQFTParS c6 xwV nE nA := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [c6, GEWordContract.bindCtx, Ctx.lookupVar]
  have hd6 : c6.lookupVar "dim" = (dimV : ℂ) := by
    simp [c6, GEWordContract.bindCtx, Ctx.lookupVar]
  obtain ⟨C6, hl6, hb6⟩ := GEFullStatePilot.iqft_parsedCall 0 0 dimV xwV nE nA c6 hc6 hd6 [] [] []
  have hC6 : C6 = giqftCom dimV 1 xwV nE nA := Option.some.inj (hl6.symm.trans
    (giqft_lower (aenv := []) dimV xwV nE nA 0 [] [] _ _ _ MapExpr.idM rfl rfl rfl rfl))
  have i6 := GEFullStatePilot.iqft_rowAction 0 dimV xwV nE nA c6 hc6 hd6 h1 h2 h3 h4 C6 hb6
  have h := GEFullStatePilot.iqftState_bandSup dimV xwV 1 nA nE (by omega)
  rw [Nat.mul_one] at h
  rw [← hC6, ← h]
  exact i6

/-- ★★★★ **The driver's records read GE2021's inverse-QFT distribution**: for every outcome word
`v`, the probability that the records read `v` on the final branch family is the probability
that GE2021's exponent band reads `v` after the inverse QFT on the actual runway family, on a
layout with the band at `xwV` (the family `rw_pure_selected_ge_recoverableJ` bounds). -/
theorem records_read_ge {dim dimV : Nat} (T : Nat → Nat) {pb wb xw wE ctrl R0 xwV ctrlV : Nat}
    {P G L cm N wM nW tSize nM nA nE : Nat} (c : Ctx) (hL : L = G + cm)
    (hpw : pb + P * L ≤ wb) (hwx : wb + P * L ≤ xw) (hxc : xw + wE ≤ ctrl) (hcR : ctrl < R0)
    (hfit : R0 + nE ≤ dim) (hwV : wb + P * L ≤ xwV) (hxcV : xwV + nE ≤ ctrlV)
    (hcdV : ctrlV < dimV) (h1 : 0 < nA) (h2 : nA < nE) (h3 : nE - nA ≤ nA) (v : Nat)
    (hv : v < 2 ^ nE) :
    bandReadsProb dim ((List.range nE).map (fun j ↦ R0 + j)) v
        (∑ r ∈ Finset.range (2 ^ nE),
          zhPhi dim pb wb xw wE ctrl (P * L) R0 nE (zhRegs T P G L cm N wE wM nW tSize nM)
              (P * cm) nA nE r *
            (zhPhi dim pb wb xw wE ctrl (P * L) R0 nE (zhRegs T P G L cm N wE wM nW tSize nM)
              (P * cm) nA nE r)ᴴ) =
      bandReadsProb dimV ((List.range nE).map (fun j ↦ xwV + j)) v
        ((giqftMat dimV 1 xwV nE nA * ∑ x ∈ ixSet (P * cm) nE,
            ((1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ nE) •
              word dimV (GERunway.rtwN pb wb xwV nE ctrlV (P * L)
                (GERunway.physT T P G L cm N wE wM nW tSize nM x))) *
          (giqftMat dimV 1 xwV nE nA * ∑ x ∈ ixSet (P * cm) nE,
            ((1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ nE) •
              word dimV (GERunway.rtwN pb wb xwV nE ctrlV (P * L)
                (GERunway.physT T P G L cm N wE wM nW tSize nM x)))ᴴ) := by
  have hregs := fun x ↦ zhRegs_lt T P G L cm N wE wM nW tSize hL nM x
  have hon := (virtual_iqft c dimV xwV nA nE h1 h2 h3 (by omega)).on_sum (ixSet (P * cm) nE)
    (fun _ ↦ topB4 (P * cm) nE)
    (fun x ↦ GERunway.rtwN pb wb xwV nE ctrlV (P * L)
      (GERunway.physT T P G L cm N wE wM nW tSize nM x))
    (fun x _ ↦ ⟨GERunway.rtw_lt (dim := dimV) hpw hwV hxcV hcdV _, rfl⟩)
  rw [c_eval_giqftCom] at hon
  have hc : (1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ nE = topB4 (P * cm) nE :=
    (GEFullStatePilot.topB4_eq _ _).symm
  rw [hc, Matrix.conjTranspose_mul]
  simp only [← Matrix.mul_assoc] at hon ⊢
  rw [hon, zh_band_read _ (P * cm) nA v hpw hwx hxc hcR hfit hregs hv]
  refine Eq.trans ?_ (ge_band_read (pb := pb) (wb := wb) (PL := P * L) (nE := nE) (dimV := dimV)
    (xwV := xwV) (ctrlV := ctrlV) (zhRegs T P G L cm N wE wM nW tSize nM) (P * cm) v
    (topB4 (P * cm) nE) (iqftK 1 nA nE) hpw hwV hxcV hcdV hregs hv).symm
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  congr 2
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [zhAmp_iqft (P * cm) nA nE v x (by omega) (by omega)]

#verify_clean zhAmp_iqft
#verify_clean zh_band_read
#verify_clean ge_band_read
#verify_clean virtual_iqft
#verify_clean records_read_ge

end FormalRV.Audit.Zhou2025.Driver
