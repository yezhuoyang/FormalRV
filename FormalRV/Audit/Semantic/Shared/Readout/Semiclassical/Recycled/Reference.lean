import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Loop
import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwPass
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.Semantic.Shared.FullState.Top.Amplitudes
import FormalRV.Audit.Semantic.Shared.FullState.Top.Generic
import FormalRV.QParamSpec.Basis.Readout.QftPhases
import FormalRV.QParamSpec.Basis.Probability.BandFibreProbability
import Mathlib.Algebra.Order.Star.Int

/-!
# The recycled readout's registers and branch amplitudes

The registers after `m` windows are the runway register states `physT` (`qpeRegs`), window by window
(`qpeRegs_succ`). All `nE` bits read, the branch amplitude is the inverse-QFT coefficient on the
runway family (`semiAmp_iqft`: per register, the semiclassical stages multiply to the coherent
ladder's entry). So the probability that the records read `v` (`qpe_band_read`) is the same fibre
sum over the register pairs as the probability that an exponent band reads `v` after an inverse QFT
(`ge_band_read`). `GidneyEkera2021/Semantic/Readout/Semiclassical/Reference` reads that band against
GE2021's parsed inverse QFT and bounds the recoverable outcome (`qpe_records_read_ge`, `qpe_bound`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Audit.Shared
open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParam.GateLang
open FormalRV.QParamSpec (revN)
open FormalRV.QParamSpec.QftInv (ph)
open FormalRV.Audit.Shared.FullState (hadS topB4 iqftK)
open FormalRV.Audit.Shared.Runway (ixSet rtwN rtw_bit physT rsStateN rsStepN rmPN rmWN rm_bounds
  cosetEnc cosetEnc_lt)
open FormalRV.Audit.Shared.WordContract (word setRegN getRegN testBit_setRegN)
open Matrix

/-! ## The registers, window by window -/

section Regs

variable (T : Nat → Nat) (P G L cm N wE wM nW tSize : Nat)

/-- The work registers after `m` windows, from the prepared cosets `x.1` and exponent `x.2`:
GE2021's `physT`. -/
def qpeRegs (m : Nat) (x : (Nat × Nat) × Nat) : Nat × Nat :=
  ((physT T P G L cm N wE wM nW tSize m x).2.1, (physT T P G L cm N wE wM nW tSize m x).2.2)

/-- The first `m` windows read the exponent's first `m·wE` bits only. -/
theorem rsStateN_low (x y : Nat) :
    ∀ (m e e' : Nat), (∀ j < m * wE, e.testBit j = e'.testBit j) →
      rsStateN T P G L wE wM x y e nW tSize m = rsStateN T P G L wE wM x y e' nW tSize m
  | 0, _, _, _ => rfl
  | m + 1, e, e', h => by
      simp only [rsStateN]
      rw [rsStateN_low x y m e e' (fun j hj ↦ h j (by nlinarith))]
      have hw : (e >>> (m * wE)) % 2 ^ wE = (e' >>> (m * wE)) % 2 ^ wE := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
          Nat.testBit_shiftRight]
        by_cases hi : i < wE
        · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
          exact h _ (by rw [Nat.succ_mul]; omega)
        · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
      simp only [rsStepN, hw]

/-- The register pair stays inside its two registers. -/
theorem rsStateN_lt (x y e : Nat) (hx : x < 2 ^ (P * L)) (hy : y < 2 ^ (P * L)) :
    ∀ m, rsStateN T P G L wE wM x y e nW tSize m < 2 ^ (P * L) * 2 ^ (P * L)
  | 0 => by
      show x + 2 ^ (P * L) * y < _
      nlinarith [Nat.two_pow_pos (P * L)]
  | m + 1 => by
      show rsStepN T P G L wE wM _ e m nW tSize < _
      unfold rsStepN
      obtain ⟨b1, b2⟩ := rm_bounds T P G L wE wM
        (rsStateN T P G L wE wM x y e nW tSize m % 2 ^ (P * L))
        (rsStateN T P G L wE wM x y e nW tSize m / 2 ^ (P * L))
        ((e >>> (m * wE)) % 2 ^ wE) m nW tSize
      nlinarith [Nat.two_pow_pos (P * L)]

theorem qpeRegs_lt (hL : L = G + cm) (m : Nat) (x : (Nat × Nat) × Nat) :
    (qpeRegs T P G L cm N wE wM nW tSize m x).1 < 2 ^ (P * L) ∧
      (qpeRegs T P G L cm N wE wM nW tSize m x).2 < 2 ^ (P * L) := by
  have h1 := cosetEnc_lt G cm P N 1 x.1.1
  have h2 := cosetEnc_lt G cm P N 0 x.1.2
  rw [← hL] at h1 h2
  have hS := rsStateN_lt T P G L wE wM nW tSize _ _ x.2 h1 h2 m
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
  show _ / 2 ^ (P * L) < _
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  rw [mul_comm] at hS
  exact hS

/-- Before any window the registers are the prepared cosets. -/
theorem qpeRegs_zero (hL : L = G + cm) (x : (Nat × Nat) × Nat) :
    qpeRegs T P G L cm N wE wM nW tSize 0 x =
      (cosetEnc G cm P N 1 x.1.1, cosetEnc G cm P N 0 x.1.2) := by
  have h1 := cosetEnc_lt G cm P N 1 x.1.1
  rw [← hL] at h1
  refine Prod.ext ?_ ?_
  · show (cosetEnc G cm P N 1 x.1.1 + 2 ^ (P * L) * cosetEnc G cm P N 0 x.1.2) %
      2 ^ (P * L) = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · show (cosetEnc G cm P N 1 x.1.1 + 2 ^ (P * L) * cosetEnc G cm P N 0 x.1.2) /
      2 ^ (P * L) = _
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h1, zero_add]

/-- **One more window**: on the exponent extended by the window's bits `a`, the registers after
window `m` are GE2021's multiplication `rmPN`/`rmWN` of the registers before it. -/
theorem qpeRegs_succ (m : Nat) (x : (Nat × Nat) × Nat) (a : Nat) (hx : x.2 < 2 ^ (m * wE))
    (ha : a < 2 ^ wE) :
    qpeRegs T P G L cm N wE wM nW tSize (m + 1) (x.1, x.2 + 2 ^ (m * wE) * a) =
      (rmPN T P G L wE wM (qpeRegs T P G L cm N wE wM nW tSize m x).1
          (qpeRegs T P G L cm N wE wM nW tSize m x).2 a m nW tSize,
        rmWN T P G L wE wM (qpeRegs T P G L cm N wE wM nW tSize m x).1
          (qpeRegs T P G L cm N wE wM nW tSize m x).2 a m nW tSize) := by
  have hlow := rsStateN_low T P G L wE wM nW tSize (cosetEnc G cm P N 1 x.1.1)
    (cosetEnc G cm P N 0 x.1.2) m (x.2 + 2 ^ (m * wE) * a) x.2 (fun j hj ↦ by
      rw [FormalRV.QParamSpec.QftInv.tb_band x.2 a (m * wE) j hx, ite_eq_left hj])
  have hwin : ((x.2 + 2 ^ (m * wE) * a) >>> (m * wE)) % 2 ^ wE = a := by
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hx, zero_add, Nat.mod_eq_of_lt ha]
  obtain ⟨b1, b2⟩ := rm_bounds T P G L wE wM (qpeRegs T P G L cm N wE wM nW tSize m x).1
    (qpeRegs T P G L cm N wE wM nW tSize m x).2 a m nW tSize
  simp only [qpeRegs, physT] at b1 b2 ⊢
  simp only [rsStateN, rsStepN, hlow, hwin]
  refine Prod.ext ?_ ?_
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b1]
  · rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt b1, zero_add]

end Regs

/-! ## The kernel -/

/-- **All `nE` bits read, the branch amplitude is GE2021's inverse-QFT coefficient**: the
preparations' `hadS(Pcm)²`, the windows' Hadamards' `(√2/2)^nE`, and per register the ladder's
entry. -/
theorem semiAmp_iqft (Pcm nA nE v : Nat) (x : (Nat × Nat) × Nat) (hA : nA ≤ nE)
    (h2 : nE ≤ 2 * nA) :
    semiAmp Pcm nA nE v x = topB4 Pcm nE * iqftK 1 nA nE x.2 v := by
  have hlow : ∏ p ∈ Finset.range nA, semiBit nA p (x.2.testBit p) v =
      (Real.sqrt 2 / 2 : ℂ) ^ nA * ladderAmp nA x.2 v := by
    unfold ladderAmp
    rw [← Finset.card_range nA, ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp ↦ ?_)
    have hp' := Finset.mem_range.mp hp
    unfold semiBit recWord
    rw [Nat.mod_eq_of_lt hp', ite_eq_left hp']
  have hhigh : ∏ i ∈ Finset.range (nE - nA), semiBit nA (nA + i) (x.2.testBit (nA + i)) v =
      (Real.sqrt 2 / 2 : ℂ) ^ (nE - nA) * ladderAmp (nE - nA) (x.2 / 2 ^ nA) (v / 2 ^ nA) := by
    unfold ladderAmp
    rw [← Finset.card_range (nE - nA), ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i hi ↦ ?_)
    have hi' := Finset.mem_range.mp hi
    unfold semiBit recWord
    rw [ite_eq_right (by omega),
      show (nA + i) % nA = i by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)],
      Nat.testBit_div_two_pow, Nat.add_comm i nA]
  have hsplit : ∏ p ∈ Finset.range nE, semiBit nA p (x.2.testBit p) v =
      (∏ p ∈ Finset.range nA, semiBit nA p (x.2.testBit p) v) *
        ∏ i ∈ Finset.range (nE - nA), semiBit nA (nA + i) (x.2.testBit (nA + i)) v := by
    rw [← Finset.prod_range_add, Nat.add_sub_cancel' hA]
  unfold semiAmp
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
    have hb := funbool_to_nat_agree dim _ _ h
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

variable {K p1 p2 PL xw wE R0 nE : Nat}

/-- **The records read `v`**: the fibre sum, over the register pairs, of the branch `v`'s
amplitudes. -/
theorem qpe_band_read {dim : Nat} (LY : QPELayout p1 p2 PL xw wE R0 nE) (hK : K < 2 ^ dim)
    (h1 : p1 + PL ≤ dim) (h2 : p2 + PL ≤ dim) (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (regsF : (Nat × Nat) × Nat → Nat × Nat) (Pcm nA v : Nat)
    (hregs : ∀ x, (regsF x).1 < 2 ^ PL ∧ (regsF x).2 < 2 ^ PL) (hv : v < 2 ^ nE) :
    bandReadsProb dim ((List.range nE).map (fun j ↦ R0 + j)) v
        (∑ r ∈ Finset.range (2 ^ nE), qpePhi dim K p1 p2 PL xw wE R0 nE regsF Pcm nA nE r *
          (qpePhi dim K p1 p2 PL xw wE R0 nE regsF Pcm nA nE r)ᴴ) =
      ∑ z : Fin (2 ^ PL * 2 ^ PL), ((Complex.normSq (∑ x ∈ ixSet Pcm nE,
        (if regCode PL (regsF x) = z.val then (1 : ℂ) else 0) * semiAmp Pcm nA nE v x) : ℝ) :
        ℂ) := by
  classical
  have hws : ∀ w ∈ (List.range nE).map (fun j ↦ R0 + j), w < dim := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hj
    omega
  have hlt : ∀ (regs : Nat × Nat) (r : Nat), qpeWord K p1 p2 PL xw wE R0 nE regs 0 r < 2 ^ dim :=
    fun regs r ↦ qpeWord_lt hK h1 h2 hx hfit regs 0 r
  rw [bandReadsProb_sum]
  have hterm : ∀ r ∈ Finset.range (2 ^ nE),
      bandReadsProb dim ((List.range nE).map (fun j ↦ R0 + j)) v
        (qpePhi dim K p1 p2 PL xw wE R0 nE regsF Pcm nA nE r *
          (qpePhi dim K p1 p2 PL xw wE R0 nE regsF Pcm nA nE r)ᴴ) =
      if r = v then ∑ z : Fin (2 ^ PL * 2 ^ PL), ((Complex.normSq (∑ x ∈ ixSet Pcm nE,
        (if regCode PL (regsF x) = z.val then (1 : ℂ) else 0) * semiAmp Pcm nA nE v x) : ℝ) : ℂ)
      else 0 := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have hsup := (superOf_eq_outer dim (ixSet Pcm nE) (fun x ↦ semiAmp Pcm nA nE r x)
      (fun x ↦ (qpeWord K p1 p2 PL xw wE R0 nE (regsF x) 0 r).testBit)).symm
    unfold qpePhi
    rw [show (∑ x ∈ ixSet Pcm nE, semiAmp Pcm nA nE r x •
        word dim (qpeWord K p1 p2 PL xw wE R0 nE (regsF x) 0 r)) =
        ∑ x ∈ ixSet Pcm nE, semiAmp Pcm nA nE r x •
          f_to_vec dim (qpeWord K p1 p2 PL xw wE R0 nE (regsF x) 0 r).testBit from rfl, hsup,
      FormalRV.QParamSpec.BasisBandFibreProbability.bandReadsProb_eq_fibre_sum dim _ v
        (ixSet Pcm nE) _ _ (fun _ ↦ r) (fun x ↦ regCode PL (regsF x)) (2 ^ PL * 2 ^ PL) hws
        (fun x _ ↦ band_holds_iff R0 nE r v _ (fun j hj ↦ by
          rw [qpeWord_bit, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]) hr' hv)
        (fun a _ b _ ↦ by
          rw [word_label_iff (hlt _ _) (hlt _ _)]
          constructor
          · intro h
            exact ⟨rfl, show regCode PL (regsF a) = regCode PL (regsF b) by
              rw [qpeWord_inj LY (hregs a).1 (hregs a).2 (hregs b).1 (hregs b).2 0 r h]⟩
          · rintro ⟨-, h⟩
            rw [(regCode_inj (hregs a).1 (hregs b).1).mp h])
        (fun x _ ↦ regCode_lt (hregs x).1 (hregs x).2)]
    by_cases hrv : r = v
    · subst hrv
      rw [ite_eq_left rfl, Finset.filter_true_of_mem (fun _ _ ↦ rfl)]
    · rw [ite_eq_right hrv, Finset.filter_false_of_mem (fun _ _ ↦ hrv)]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (2 ^ nE)) v,
    ite_eq_left (Finset.mem_range.mpr hv)]

end Reads

section GE

variable {pb wb PL nE : Nat}

/-- **GE2021's exponent band reads `v` after its inverse QFT**, on a layout with the band at
`xwV`: the same fibre sum, with the inverse QFT's coefficients. -/
theorem ge_band_read {dimV xwV ctrlV : Nat} (regsF : (Nat × Nat) × Nat → Nat × Nat)
    (Pcm v : Nat) (c : ℂ) (κ : Nat → Nat → ℂ)
    (hpw : pb + PL ≤ wb) (hwx : wb + PL ≤ xwV) (hxc : xwV + nE ≤ ctrlV) (hcd : ctrlV < dimV)
    (hregs : ∀ x, (regsF x).1 < 2 ^ PL ∧ (regsF x).2 < 2 ^ PL) (hv : v < 2 ^ nE) :
    bandReadsProb dimV ((List.range nE).map (fun j ↦ xwV + j)) v
        ((∑ x ∈ ixSet Pcm nE, c • FormalRV.Audit.Shared.WordContract.BandSup dimV xwV nE κ
            (Runway.rtwN pb wb xwV nE ctrlV PL (x.2, (regsF x).1, (regsF x).2))) *
          (∑ x ∈ ixSet Pcm nE, c • FormalRV.Audit.Shared.WordContract.BandSup dimV xwV nE κ
            (Runway.rtwN pb wb xwV nE ctrlV PL (x.2, (regsF x).1, (regsF x).2)))ᴴ) =
      ∑ z : Fin (2 ^ PL * 2 ^ PL), ((Complex.normSq (∑ x ∈ ixSet Pcm nE,
        (if regCode PL (regsF x) = z.val then (1 : ℂ) else 0) * (c * κ x.2 v)) : ℝ) : ℂ) := by
  classical
  set u : (Nat × Nat) × Nat → Nat := fun x ↦
    FormalRV.Audit.Shared.Runway.rtwN pb wb xwV nE ctrlV PL (x.2, (regsF x).1, (regsF x).2) with hu
  have hws : ∀ w ∈ (List.range nE).map (fun j ↦ xwV + j), w < dimV := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hj
    omega
  have hmem : ∀ x ∈ ixSet Pcm nE, x.2 < 2 ^ nE := by
    intro x hx
    simp only [ixSet, Finset.mem_product, Finset.mem_range] at hx
    exact hx.2
  have hget : ∀ x ∈ ixSet Pcm nE, WordContract.getRegN (u x) xwV nE = x.2 := by
    intro x hx
    rw [hu, (FormalRV.Audit.Shared.Runway.rtw_get hpw hwx hxc _).2.2, Nat.mod_eq_of_lt (hmem x hx)]
  have hlt : ∀ x y, WordContract.setRegN (u x) xwV nE y < 2 ^ dimV := fun x y ↦
    WordContract.setRegN_lt (Runway.rtw_lt (dim := dimV) hpw hwx hxc hcd _) (by omega)
  have hbit : ∀ x y q, (FormalRV.Audit.Shared.WordContract.setRegN (u x) xwV nE y).testBit q =
      if xwV ≤ q ∧ q < xwV + nE then y.testBit (q - xwV)
      else if ctrlV ≤ q ∧ q < ctrlV + 1 then true
      else if wb ≤ q ∧ q < wb + PL then (regsF x).2.testBit (q - wb)
      else if pb ≤ q ∧ q < pb + PL then (regsF x).1.testBit (q - pb) else false := by
    intro x y q
    rw [WordContract.testBit_setRegN, hu, FormalRV.Audit.Shared.Runway.rtw_bit]
    split_ifs <;> rfl
  have hV : (∑ x ∈ ixSet Pcm nE, c • WordContract.BandSup dimV xwV nE κ (u x)) =
      ∑ a ∈ ixSet Pcm nE ×ˢ Finset.range (2 ^ nE), (c * κ a.1.2 a.2) •
        f_to_vec dimV (FormalRV.Audit.Shared.WordContract.setRegN (u a.1) xwV nE a.2).testBit := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    unfold FormalRV.Audit.Shared.WordContract.BandSup
    rw [hget x hx, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [smul_smul]
    rfl
  rw [hV, (FormalRV.Audit.Shared.Semiclassical.superOf_eq_outer dimV _ _ _).symm,
    FormalRV.QParamSpec.BasisBandFibreProbability.bandReadsProb_eq_fibre_sum dimV _ v
      (ixSet Pcm nE ×ˢ Finset.range (2 ^ nE)) _ _ (fun a ↦ a.2) (fun a ↦ regCode PL (regsF a.1))
      (2 ^ PL * 2 ^ PL) hws
      (fun a ha ↦ band_holds_iff xwV nE a.2 v _ (fun j hj ↦ by
        rw [hbit, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left])
        (Finset.mem_range.mp (Finset.mem_product.mp ha).2) hv)
      (fun a _ b _ ↦ by
        rw [word_label_iff (hlt _ _) (hlt _ _)]
        constructor
        · intro h
          have hq := fun q ↦ congrArg (fun z ↦ Nat.testBit z q) h
          have e2 : a.2 = b.2 := by
            apply Nat.eq_of_testBit_eq
            intro i
            by_cases hi : i < nE
            · have := hq (xwV + i)
              rw [hbit, hbit, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩,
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
                simp only [ite_eq_right (show ¬ (xwV ≤ pb + i ∧ pb + i < xwV + nE) by omega),
                  ite_eq_right (show ¬ (ctrlV ≤ pb + i ∧ pb + i < ctrlV + 1) by omega),
                  ite_eq_right (show ¬ (wb ≤ pb + i ∧ pb + i < wb + PL) by omega),
                  ite_eq_left (show pb ≤ pb + i ∧ pb + i < pb + PL by omega),
                  Nat.add_sub_cancel_left] at this
                exact this
              · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hregs a.1).1
                  (Nat.pow_le_pow_right (by norm_num) (by omega))),
                  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hregs b.1).1
                    (Nat.pow_le_pow_right (by norm_num) (by omega)))]
            · by_cases hi : i < PL
              · have := hq (wb + i)
                rw [hbit, hbit] at this
                simp only [ite_eq_right (show ¬ (xwV ≤ wb + i ∧ wb + i < xwV + nE) by omega),
                  ite_eq_right (show ¬ (ctrlV ≤ wb + i ∧ wb + i < ctrlV + 1) by omega),
                  ite_eq_left (show wb ≤ wb + i ∧ wb + i < wb + PL by omega),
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
  rw [Finset.sum_ite_eq' (Finset.range (2 ^ nE)) v, ite_eq_left (Finset.mem_range.mpr hv)]

end GE

#verify_clean qpeRegs_lt
#verify_clean qpeRegs_zero
#verify_clean qpeRegs_succ
#verify_clean semiAmp_iqft
#verify_clean qpe_band_read
#verify_clean ge_band_read

end FormalRV.Audit.Shared.Semiclassical
