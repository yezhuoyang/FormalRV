import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Loop
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwFinal

/-!
# The records of a recycled-window phase estimation read GE2021's inverse-QFT distribution

The registers after `m` windows are GE2021's `physT` (`qpeRegs`), window by window
(`qpeRegs_succ`).  All `nE` bits read, the branch amplitude is GE2021's inverse-QFT coefficient
on the actual runway family (`semiAmp_iqft`: per register, the semiclassical stages multiply to
the coherent ladder's entry).  So for every outcome word `v` the probability that the records read
`v` (`qpe_band_read`) is the probability that GE2021's exponent band reads `v` after its inverse
QFT, on a layout of its own (`ge_band_read`, `virtual_iqft`, `qpe_records_read_ge`): both are the
same fibre sum over the register pairs.  `qpe_bound`: GE2021's runway theorem for a coset floor
`J0` (`rw_pure_selected_ge_recoverableJ`) then bounds the recoverable-outcome probability of any
state whose retained part is the final branch family, and its trace is one.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Shared.Semiclassical

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.CorpusShor (revN)
open FormalRV.QParamSpec.CorpusShor.QftInv (ph)
open GEFullStatePilot (hadS topB4 iqftK)
open GERunway (ixSet rtwN rtw_bit physT rsStateN rsStepN rmPN rmWN rm_bounds cosetEnc cosetEnc_lt)
open GEWordContract (word setRegN getRegN testBit_setRegN)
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

/-- ★ **One more window**: on the exponent extended by the window's bits `a`, the registers after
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
      rw [FormalRV.QParamSpec.CorpusShor.QftInv.tb_band x.2 a (m * wE) j hx, if_pos hj])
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

/-- ★★★ **All `nE` bits read, the branch amplitude is GE2021's inverse-QFT coefficient**: the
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
    rw [Nat.mod_eq_of_lt hp', if_pos hp']
  have hhigh : ∏ i ∈ Finset.range (nE - nA), semiBit nA (nA + i) (x.2.testBit (nA + i)) v =
      (Real.sqrt 2 / 2 : ℂ) ^ (nE - nA) * ladderAmp (nE - nA) (x.2 / 2 ^ nA) (v / 2 ^ nA) := by
    unfold ladderAmp
    rw [← Finset.card_range (nE - nA), ← Finset.prod_const, Finset.card_range,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i hi ↦ ?_)
    have hi' := Finset.mem_range.mp hi
    unfold semiBit recWord
    rw [if_neg (by omega),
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

variable {K p1 p2 PL xw wE R0 nE : Nat}

/-- ★★ **The records read `v`**: the fibre sum, over the register pairs, of the branch `v`'s
amplitudes. -/
theorem qpe_band_read {dim : Nat} (LY : QPELayout p1 p2 PL xw wE R0 nE) (hK : K < 2 ^ dim)
    (h1 : p1 + PL ≤ dim) (h2 : p2 + PL ≤ dim) (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (regsF : (Nat × Nat) × Nat → Nat × Nat) (Pcm nA v : Nat)
    (hregs : ∀ x, (regsF x).1 < 2 ^ PL ∧ (regsF x).2 < 2 ^ PL) (hv : v < 2 ^ nE) :
    bandReadsProb dim ((List.range nE).map (fun j ↦ R0 + j)) v
        (∑ r ∈ Finset.range (2 ^ nE), qpePhi dim K p1 p2 PL xw wE R0 nE regsF Pcm nA nE r *
          (qpePhi dim K p1 p2 PL xw wE R0 nE regsF Pcm nA nE r)ᴴ) =
      ∑ z : Fin (2 ^ PL * 2 ^ PL), ((Complex.normSq (∑ x ∈ ixSet Pcm nE,
        (if regCode PL (regsF x) = z.val then (1 : ℂ) else 0) * semiAmp Pcm nA nE v x) : ℝ) : ℂ) := by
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
          rw [qpeWord_bit, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]) hr' hv)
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
      rw [if_pos rfl, Finset.filter_true_of_mem (fun _ _ ↦ rfl)]
    · rw [if_neg hrv, Finset.filter_false_of_mem (fun _ _ ↦ hrv)]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (2 ^ nE)) v,
    if_pos (Finset.mem_range.mpr hv)]

end Reads

section GE

variable {pb wb PL nE : Nat}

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


end GE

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

open FormalRV.Audit.GidneyEkera2021.SemanticProof (giqftCom giqftMat c_eval_giqftCom giqft_lower)

/-- ★★★★ **The records read GE2021's inverse-QFT distribution**: for every outcome word `v`, the
probability that the records read `v` on the final branch family is the probability that
GE2021's exponent band reads `v` after the inverse QFT on the actual runway family, on a layout
with the band at `xwV` (the family `rw_pure_selected_ge_recoverableJ` bounds). -/
theorem qpe_records_read_ge {dim dimV : Nat} (T : Nat → Nat) {K p1 p2 xw wE R0 pbV wbV xwV ctrlV : Nat}
    {P G L cm N wM nW tSize nM nA nE : Nat} (c : Ctx) (hL : L = G + cm)
    (LY : QPELayout p1 p2 (P * L) xw wE R0 nE) (hK : K < 2 ^ dim) (h1 : p1 + P * L ≤ dim)
    (h2 : p2 + P * L ≤ dim) (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (hpwV : pbV + P * L ≤ wbV) (hwV : wbV + P * L ≤ xwV) (hxcV : xwV + nE ≤ ctrlV)
    (hcdV : ctrlV < dimV) (hA1 : 0 < nA) (hA2 : nA < nE) (hA3 : nE - nA ≤ nA) (v : Nat)
    (hv : v < 2 ^ nE) :
    bandReadsProb dim ((List.range nE).map (fun j ↦ R0 + j)) v
        (∑ r ∈ Finset.range (2 ^ nE),
          qpePhi dim K p1 p2 (P * L) xw wE R0 nE (qpeRegs T P G L cm N wE wM nW tSize nM)
              (P * cm) nA nE r *
            (qpePhi dim K p1 p2 (P * L) xw wE R0 nE (qpeRegs T P G L cm N wE wM nW tSize nM)
              (P * cm) nA nE r)ᴴ) =
      bandReadsProb dimV ((List.range nE).map (fun j ↦ xwV + j)) v
        ((giqftMat dimV 1 xwV nE nA * ∑ x ∈ ixSet (P * cm) nE,
            ((1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ nE) •
              word dimV (rtwN pbV wbV xwV nE ctrlV (P * L)
                (physT T P G L cm N wE wM nW tSize nM x))) *
          (giqftMat dimV 1 xwV nE nA * ∑ x ∈ ixSet (P * cm) nE,
            ((1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ nE) •
              word dimV (rtwN pbV wbV xwV nE ctrlV (P * L)
                (physT T P G L cm N wE wM nW tSize nM x)))ᴴ) := by
  have hregs := fun x ↦ qpeRegs_lt T P G L cm N wE wM nW tSize hL nM x
  have hon := (virtual_iqft c dimV xwV nA nE hA1 hA2 hA3 (by omega)).on_sum (ixSet (P * cm) nE)
    (fun _ ↦ topB4 (P * cm) nE)
    (fun x ↦ rtwN pbV wbV xwV nE ctrlV (P * L) (physT T P G L cm N wE wM nW tSize nM x))
    (fun x _ ↦ ⟨GERunway.rtw_lt (dim := dimV) hpwV hwV hxcV hcdV _, rfl⟩)
  rw [c_eval_giqftCom] at hon
  have hc : (1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ nE = topB4 (P * cm) nE :=
    (GEFullStatePilot.topB4_eq _ _).symm
  rw [hc, Matrix.conjTranspose_mul]
  simp only [← Matrix.mul_assoc] at hon ⊢
  rw [hon, qpe_band_read LY hK h1 h2 hx hfit _ (P * cm) nA v hregs hv]
  refine Eq.trans ?_ (ge_band_read (pb := pbV) (wb := wbV) (PL := P * L) (nE := nE)
    (dimV := dimV) (xwV := xwV) (ctrlV := ctrlV) (qpeRegs T P G L cm N wE wM nW tSize nM) (P * cm)
    v (topB4 (P * cm) nE) (iqftK 1 nA nE) hpwV hwV hxcV hcdV hregs hv).symm
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  congr 2
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [semiAmp_iqft (P * cm) nA nE v x (by omega) (by omega)]

/-! ## The bound -/

section Bound

open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.QParamSpec.BasisRail (bitWord)
open FormalRV.QParamSpec.Hoare (bandReadsProb_forgetRest_eq)

/-- ★★★★★ **The final branch family reads a recoverable outcome with probability at least
`1 − ehTail − 2^{−B}`, and has trace one**: any state whose retained part, the records `Bf`
off the readout forgotten, is the branch family after all `nE = (ℓ + m) + ℓ` bits.  The premises
are GE2021's runway theorem's (`rw_pure_selected_ge_recoverableJ`, coset floor `J0`), the layout
and the family. -/
theorem qpe_bound {dim : Nat} (T : Nat → Nat) {K p1 p2 xw wE R0 : Nat}
    {P G L cm N g gInv p q d wM nM nW tSize ℓ m A r₀ B J0 : Nat} (c : Ctx)
    (LY : QPELayout p1 p2 (P * L) xw wE R0 (ℓ + m + ℓ)) (hK : K < 2 ^ dim)
    (h1 : p1 + P * L ≤ dim) (h2 : p2 + P * L ≤ dim) (hx : xw + wE ≤ dim)
    (hfit : R0 + (ℓ + m + ℓ) ≤ dim)
    (hL : L = G + cm) (hP : 0 < P) (hG : 0 < G) (hGL : G < L) (hL2 : L < 2 * G) (hN1 : 1 < N)
    (hpp : p.Prime) (hqq : q.Prime) (hpq : p ≠ q) (hNpq : N = p * q) (hodd : N % 2 = 1)
    (hD : 2 * (d + 2 ^ m + 1) = p + q)
    (hg : g.Coprime N) (hInv : g * gInv % N = 1 % N)
    (hcap : N ≤ 2 ^ (P * G)) (hwrap : P = 1 ∨ 2 ^ ((P - 1) * G + cm + 1) ≤ J0 * N)
    (hcover : GERunway.vwWidthN P G L ≤ nW * wM)
    (hT : ∀ k < nM, ∀ pass < 2, ∀ j < nW, ∀ a < 2 ^ (wE + wM),
      T (((2 * k + pass) * nW + j) * tSize + a) =
        GERunway.tableRwN P N g gInv wE wM G L (ℓ + m) ((ℓ + m) + ℓ) k pass j a)
    (hℓ : 0 < ℓ) (hexp : (ℓ + m) + ℓ ≤ nM * wE) (hsum : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % N ≠ 1)
    (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ m)
    (hbudget : 4 ^ (B + 1) * (2 * nM * (P * nW + J0 + 1)) ≤ 2 ^ cm)
    (ρ : DensityMat dim) (Bf : List Nat) (hBlt : ∀ w ∈ Bf, w < dim)
    (hBf : ∀ w ∈ Bf, w < R0 ∨ R0 + (ℓ + m + ℓ) ≤ w)
    (hfam : forgetRest dim Bf ρ = ∑ r ∈ Finset.range (2 ^ (ℓ + m + ℓ)),
      qpePhi dim K p1 p2 (P * L) xw wE R0 (ℓ + m + ℓ) (qpeRegs T P G L cm N wE wM nW tSize nM)
          (P * cm) (ℓ + m) (ℓ + m + ℓ) r *
        (qpePhi dim K p1 p2 (P * L) xw wE R0 (ℓ + m + ℓ)
          (qpeRegs T P G L cm N wE wM nW tSize nM) (P * cm) (ℓ + m) (ℓ + m + ℓ) r)ᴴ) :
    (1 - ehTail ℓ m A r₀ - 1 / 2 ^ B ≤
      ∑ w ∈ Finset.range (2 ^ (ℓ + m + ℓ)),
        if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit w) (ℓ + m))
            (bitWord (fun j ↦ Nat.testBit w ((ℓ + m) + j)) ℓ)
        then (bandReadsProb dim ((List.range (ℓ + m + ℓ)).map (fun j ↦ R0 + j)) w ρ).re
        else 0) ∧
      Matrix.trace ρ = 1 := by
  -- the virtual layout of the reference
  obtain ⟨xwV, hxwV⟩ : ∃ x, x = 2 * (P * L) := ⟨_, rfl⟩
  obtain ⟨ctrlV, hctrlV⟩ : ∃ x, x = xwV + (ℓ + m + ℓ) := ⟨_, rfl⟩
  obtain ⟨dimV, hdimV⟩ : ∃ x, x = ctrlV + 1 := ⟨_, rfl⟩
  have hJ := GERunway.rw_pure_selected_ge_recoverableJ dimV P G L cm N g gInv p q d wE wM nM nW
    tSize 0 (P * L) xwV ctrlV ℓ m A r₀ B J0 T hL hP hG hGL hL2 hN1 hpp hqq hpq hNpq hodd hD hg
    hInv hcap hwrap hcover hT (by omega) (by omega) (by omega) (by omega) hℓ hexp hsum hguard
    hℓm hA hr0 hr hbudget
  dsimp only at hJ
  have hdis : ∀ w ∈ Bf, ∀ q ∈ (List.range (ℓ + m + ℓ)).map (fun j ↦ R0 + j), q ≠ w := by
    intro w hw q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have := List.mem_range.mp hj
    have := hBf w hw
    omega
  have hread : ∀ w, w < 2 ^ (ℓ + m + ℓ) →
      bandReadsProb dim ((List.range (ℓ + m + ℓ)).map (fun j ↦ R0 + j)) w ρ =
        bandReadsProb dimV ((List.range (ℓ + m + ℓ)).map (fun j ↦ xwV + j)) w
          ((giqftMat dimV 1 xwV (ℓ + m + ℓ) (ℓ + m) * ∑ x ∈ ixSet (P * cm) (ℓ + m + ℓ),
              ((1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ (ℓ + m + ℓ)) •
                word dimV (rtwN 0 (P * L) xwV (ℓ + m + ℓ) ctrlV (P * L)
                  (physT T P G L cm N wE wM nW tSize nM x))) *
            (giqftMat dimV 1 xwV (ℓ + m + ℓ) (ℓ + m) * ∑ x ∈ ixSet (P * cm) (ℓ + m + ℓ),
              ((1 / (2 ^ (P * cm) : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ (ℓ + m + ℓ)) •
                word dimV (rtwN 0 (P * L) xwV (ℓ + m + ℓ) ctrlV (P * L)
                  (physT T P G L cm N wE wM nW tSize nM x)))ᴴ) := by
    intro w hw
    rw [← bandReadsProb_forgetRest_eq _ Bf hBlt hdis w ρ, hfam]
    exact qpe_records_read_ge T (pbV := 0) (wbV := P * L) c hL LY hK h1 h2 hx hfit (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w hw
  refine ⟨le_of_le_of_eq hJ (Finset.sum_congr rfl (fun w hw ↦ ?_)), ?_⟩
  · rw [hread w (Finset.mem_range.mp hw)]
  -- the trace
  have htab : ∀ k < nM, ∀ pass < 2, ∀ j < nW, ∀ a < 2 ^ (wE + wM),
      T (((2 * k + pass) * nW + j) * tSize + a) =
        GERunway.tableRwN P N g gInv wE wM G L (ℓ + m) ((ℓ + m) + ℓ) k pass j a := hT
  have hnorm := (GERunway.rw_vector_errorJ T (nA := ℓ + m) (nE := ℓ + m + ℓ) (n := ℓ + m + ℓ)
    (J0 := J0) (dim := dimV) (nM := nM) (tSize := tSize) (wE := wE) (g := g) (gInv := gInv)
    (pb := 0) (wb := P * L) (xw := xwV) (ctrl := ctrlV) hL hP hG hGL hL2 hN1 hcap hwrap hInv
    hcover htab (by omega) (by omega) (by omega) (by omega) _
    (GERunway.normSq_amp (P * cm) (ℓ + m + ℓ))).2.1
  have hU := FormalRV.Audit.GidneyEkera2021.HoareIQFTIsometry.giqftMat_isometry dimV 1 xwV
    (ℓ + m + ℓ) (ℓ + m) one_pos (by omega) (Nat.mod_one _) (by omega) (by omega) (by omega)
  have hvalid := FormalRV.QParamSpec.BasisRecordStateValidity.pure_validState dimV _
    (by rw [FormalRV.QParamSpec.BasisPureEventDistance.sum_normSq_isometry _ hU]; exact hnorm)
  rw [← FormalRV.QParamSpec.BasisForget.trace_forgetRest dim Bf hBlt ρ,
    ← FormalRV.QParamSpec.Hoare.sum_bandReadsProb_eq_trace (show R0 + (ℓ + m + ℓ) ≤ dim by omega)]
  rw [← hvalid.2, ← FormalRV.QParamSpec.Hoare.sum_bandReadsProb_eq_trace
    (show xwV + (ℓ + m + ℓ) ≤ dimV by omega)]
  refine Finset.sum_congr rfl (fun w hw ↦ ?_)
  rw [FormalRV.QParamSpec.Hoare.strideWires_one_eq, FormalRV.QParamSpec.Hoare.strideWires_one_eq,
    ← hread w (Finset.mem_range.mp hw), bandReadsProb_forgetRest_eq _ Bf hBlt hdis w ρ]

end Bound

#verify_clean qpeRegs_lt
#verify_clean qpeRegs_zero
#verify_clean qpeRegs_succ
#verify_clean semiAmp_iqft
#verify_clean qpe_band_read
#verify_clean ge_band_read
#verify_clean virtual_iqft
#verify_clean qpe_records_read_ge
#verify_clean qpe_bound

end FormalRV.Audit.Shared.Semiclassical
