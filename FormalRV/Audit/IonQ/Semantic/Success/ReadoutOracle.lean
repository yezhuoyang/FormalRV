import FormalRV.Audit.IonQ.Semantic.Success.IdealOracle
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Read

/-!
# The windowed semiclassical readout is the transform of the two scalar registers

`Shared/Readout/Semiclassical/Blocks.blk_readout` gives the distribution of the records of a
recycled-window readout, for any windows, as a transform with amplitudes `semiAmp` of an exponent
word `e`.  With the first `n1` read bits one register and the next `n2 ≤ n1` the other, that
amplitude is the two-register kernel of `IdealOracle`,

`semiAmp 0 n1 (n1 + n2) (y1 + 2^n1·y2) ((0, 0), rev a + 2^n1·rev b) = dlogKernel (a, b) (y1, y2)`,

each scalar being its register's bits reversed (`semiAmp_dlogKernel`): the bit read first has the
highest weight.

`readout_is_oracle`: for any window commands whose Kraus operators act on the exponent values by
linear blocks, the records read the outcome `(y1, y2)` with probability
`prob dlogKernel {(y1, y2)} (workState …)`: the program is the oracle that leaves, for the scalars
`(a, b)`, the work amplitudes of its Kraus branches (`workState`), followed by the transform.
Nothing is assumed of what the windows compute.  What remains, to make the program an approximate
oracle in the sense of `approximate_oracle_good`: that its commands have such blocks, and that the
work state is the ideal one where the arithmetic is exact.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.IonQ.Success

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare (krausList)
open FormalRV.QParamSpec.CorpusShor (revN)
open FormalRV.Audit.Shared.Semiclassical
open GEFullStatePilot (hadS topB4 iqftK)
open Matrix

/-- The exponent word of the scalars `(a, b)`: each register's bits reversed, the first register
in the first `n1` read bits. -/
def expWord (n1 n2 : ℕ) (e : Pair n1 n2) : ℕ := revN n1 e.1.val + 2 ^ n1 * revN n2 e.2.val

/-- The record word of the outcome `(y1, y2)`. -/
def outWord (n1 n2 : ℕ) (v : Pair n1 n2) : ℕ := v.1.val + 2 ^ n1 * v.2.val

theorem outWord_lt (n1 n2 : ℕ) (v : Pair n1 n2) : outWord n1 n2 v < 2 ^ (n1 + n2) := by
  unfold outWord
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  rw [pow_add]
  nlinarith

/-- `hadS n · (√2/2)^n = 1/2^n`. -/
theorem hadS_sq (n : ℕ) : hadS n * (Real.sqrt 2 / 2 : ℂ) ^ n = 1 / (2 : ℂ) ^ n := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hhalf : (Real.sqrt 2 / 2 : ℂ) * (Real.sqrt 2 / 2) = 1 / 2 := by
    calc (Real.sqrt 2 / 2 : ℂ) * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 4 := by ring
      _ = 1 / 2 := by rw [h2]; norm_num
  unfold hadS
  rw [← mul_pow, hhalf, div_pow, one_pow]

/-- The library's phase `ph a m = exp(−2πi·a/2^m)` at a product is the conjugate character. -/
theorem qft_ph_eq (n a y : ℕ) :
    FormalRV.QParamSpec.QftInv.ph (y * a) n = (starRingEnd ℂ) (ph (2 ^ n) a y) := by
  rw [conj_ph, FormalRV.QParamSpec.QftInv.ph]
  congr 1
  push_cast
  ring

/-- **The readout's amplitude is the two-register kernel.** -/
theorem semiAmp_dlogKernel (n1 n2 : ℕ) (hn : n2 ≤ n1) (e v : Pair n1 n2) :
    semiAmp 0 n1 (n1 + n2) (outWord n1 n2 v) ((0, 0), expWord n1 n2 e) = dlogKernel n1 n2 e v := by
  have hp1 : 0 < 2 ^ n1 := Nat.two_pow_pos n1
  have hx1 : expWord n1 n2 e % 2 ^ n1 = revN n1 e.1.val := by
    unfold expWord
    rw [Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (FormalRV.QParamSpec.QftInv.revN_lt n1 _)]
  have hx2 : expWord n1 n2 e / 2 ^ n1 = revN n2 e.2.val := by
    unfold expWord
    rw [Nat.add_mul_div_left _ _ hp1,
      Nat.div_eq_of_lt (FormalRV.QParamSpec.QftInv.revN_lt n1 _), Nat.zero_add]
  have hv1 : outWord n1 n2 v % 2 ^ n1 = v.1.val := by
    unfold outWord
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.1.isLt]
  have hv2 : outWord n1 n2 v / 2 ^ n1 = v.2.val := by
    unfold outWord
    rw [Nat.add_mul_div_left _ _ hp1, Nat.div_eq_of_lt v.1.isLt, Nat.zero_add]
  rw [semiAmp_iqft 0 n1 (n1 + n2) _ _ (by omega) (by omega)]
  unfold topB4 iqftK
  simp only [Nat.mul_one, Nat.add_sub_cancel_left]
  rw [hx1, hx2, hv1, hv2, FormalRV.QParamSpec.QftInv.revN_revN n1 _ e.1.isLt,
    FormalRV.QParamSpec.QftInv.revN_revN n2 _ e.2.isLt, qft_ph_eq, qft_ph_eq]
  have h0 : hadS 0 = 1 := by simp [hadS]
  have hs := hadS_sq (n1 + n2)
  unfold dlogKernel qftKernel
  rw [h0]
  calc 1 * 1 * hadS (n1 + n2) * ((Real.sqrt 2 / 2 : ℂ) ^ (n1 + n2) *
        ((starRingEnd ℂ) (ph (2 ^ n1) e.1.val v.1.val) *
          (starRingEnd ℂ) (ph (2 ^ n2) e.2.val v.2.val))) =
      (hadS (n1 + n2) * (Real.sqrt 2 / 2 : ℂ) ^ (n1 + n2)) *
        ((starRingEnd ℂ) (ph (2 ^ n1) e.1.val v.1.val) *
          (starRingEnd ℂ) (ph (2 ^ n2) e.2.val v.2.val)) := by ring
    _ = _ := by
        rw [hs, pow_add]
        have h1 : ((2 : ℂ) ^ n1) ≠ 0 := pow_ne_zero _ two_ne_zero
        have h2 : ((2 : ℂ) ^ n2) ≠ 0 := pow_ne_zero _ two_ne_zero
        field_simp

/-- A sum over a list is the sum over its positions. -/
theorem list_sum_map_fin {α M : Type} [AddCommMonoid M] (L : List α) (f : α → M) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i.val] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]

/-- **The transform of an exponent word is the transform of the two scalars.** -/
theorem semiAmp_sum_pair (n1 n2 : ℕ) (hn : n2 ≤ n1) (v : Pair n1 n2) (F : ℕ → ℂ) :
    ∑ e ∈ Finset.range (2 ^ (n1 + n2)),
        semiAmp 0 n1 (n1 + n2) (outWord n1 n2 v) ((0, 0), e) * F e =
      ∑ e : Pair n1 n2, dlogKernel n1 n2 e v * F (expWord n1 n2 e) := by
  have hab : ∀ (b : Fin (2 ^ n2)) (a : Fin (2 ^ n1)),
      semiAmp 0 n1 (n1 + n2) (outWord n1 n2 v) ((0, 0), revN n1 a.val + 2 ^ n1 * revN n2 b.val) *
          F (revN n1 a.val + 2 ^ n1 * revN n2 b.val) =
        dlogKernel n1 n2 (a, b) v * F (expWord n1 n2 (a, b)) := by
    intro b a
    have h := semiAmp_dlogKernel n1 n2 hn (a, b) v
    unfold expWord at h ⊢
    rw [h]
  calc ∑ e ∈ Finset.range (2 ^ (n1 + n2)),
        semiAmp 0 n1 (n1 + n2) (outWord n1 n2 v) ((0, 0), e) * F e =
      ∑ e2 ∈ Finset.range (2 ^ n2), ∑ e1 ∈ Finset.range (2 ^ n1),
        semiAmp 0 n1 (n1 + n2) (outWord n1 n2 v) ((0, 0), e1 + 2 ^ n1 * e2) *
          F (e1 + 2 ^ n1 * e2) := by
        rw [pow_add,
          FormalRV.QParamSpec.BasisAdaptiveReadout.sum_range_mul_split (2 ^ n1) _ (2 ^ n2)]
    _ = ∑ b ∈ Finset.range (2 ^ n2), ∑ a ∈ Finset.range (2 ^ n1),
        semiAmp 0 n1 (n1 + n2) (outWord n1 n2 v) ((0, 0), revN n1 a + 2 ^ n1 * revN n2 b) *
          F (revN n1 a + 2 ^ n1 * revN n2 b) := by
        rw [sum_range_rev n2]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [sum_range_rev n1]
    _ = ∑ b : Fin (2 ^ n2), ∑ a : Fin (2 ^ n1),
        dlogKernel n1 n2 (a, b) v * F (expWord n1 n2 (a, b)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun b ↦ ∑ a ∈ Finset.range (2 ^ n1),
          semiAmp 0 n1 (n1 + n2) (outWord n1 n2 v) ((0, 0), revN n1 a + 2 ^ n1 * revN n2 b) *
            F (revN n1 a + 2 ^ n1 * revN n2 b)) (2 ^ n2)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Fin.sum_univ_eq_sum_range (fun a ↦
          semiAmp 0 n1 (n1 + n2) (outWord n1 n2 v) ((0, 0), revN n1 a + 2 ^ n1 * revN n2 b.val) *
            F (revN n1 a + 2 ^ n1 * revN n2 b.val)) (2 ^ n1)]
        exact Finset.sum_congr rfl fun a _ ↦ hab b a
    _ = ∑ e : Pair n1 n2, dlogKernel n1 n2 e v * F (expWord n1 n2 e) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]

section Oracle

variable {dim xw wE R0 : ℕ}

/-- **The work state of the scalars `(a, b)`**: on each Kraus branch of the windows, the work
amplitudes left when the exponent wires hold the bits of `(a, b)`, folded onto the words with
clear exponent wires and records. -/
noncomputable def workState (dim xw wE R0 n1 n2 : ℕ) (M : ℕ → BaseCom dim)
    (Λ : ℕ → Square dim → ℕ → (ℕ → ℂ) → ℕ → ℂ) (wid : ℕ → ℕ) (u0 : ℕ → ℂ) (n : ℕ)
    (e : Pair n1 n2) :
    EuclideanSpace ℂ (Fin (blkBranches M n).length × Fin (2 ^ dim)) :=
  WithLp.toLp 2 fun p ↦
    blkFold dim xw wE R0 (n1 + n2) (blkU Λ wid u0 (blkBranches M n)[p.1.val] (expWord n1 n2 e))
      p.2.val

/-- **The readout is the transform of the oracle's work states.**  For any window commands whose
Kraus operators act on the exponent values by linear blocks, the records read the outcome `v`
with the probability `prob dlogKernel {v} workState`. -/
theorem readout_is_oracle (n1 n2 : ℕ) (hn1 : 0 < n1) (hn : n2 ≤ n1)
    (hx : xw + wE ≤ dim) (hfit : R0 + (n1 + n2) ≤ dim)
    (hdis : xw + wE ≤ R0 ∨ R0 + (n1 + n2) ≤ xw) (M : ℕ → BaseCom dim)
    (Λ : ℕ → Square dim → ℕ → (ℕ → ℂ) → ℕ → ℂ) (wid : ℕ → ℕ) (u0 : ℕ → ℂ) (n : ℕ)
    (hwid : ∀ k < n, wid k ≤ wE) (hpos : blkPos wid n = n1 + n2)
    (hΛ : ∀ k < n, ∀ K ∈ krausList (M k), ∀ a < 2 ^ wid k, ∀ r < 2 ^ blkPos wid k, ∀ u,
      K * blkVec dim xw wE R0 (n1 + n2) a r u = blkVec dim xw wE R0 (n1 + n2) a r (Λ k K a u))
    (hlin : ∀ k K a, BlkLinear (Λ k K a)) (v : Pair n1 n2) :
    bandReadsProb dim ((List.range (n1 + n2)).map (fun j ↦ R0 + j)) (outWord n1 n2 v)
        (c_eval (blkLoop dim xw R0 n1 wid M n)
          (blkVec dim xw wE R0 (n1 + n2) 0 0 u0 * (blkVec dim xw wE R0 (n1 + n2) 0 0 u0)ᴴ)) =
      ((prob (dlogKernel n1 n2) {v} (workState dim xw wE R0 n1 n2 M Λ wid u0 n) : ℝ) : ℂ) := by
  rw [blk_readout hx hfit hdis M Λ n1 wid u0 n hn1 hwid hpos (by omega) hΛ hlin _
    (outWord_lt n1 n2 v), prob_eq_sum, Finset.sum_singleton, Fintype.sum_prod_type,
    list_sum_map_fin]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [semiAmp_sum_pair n1 n2 hn v, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

end Oracle

#verify_clean semiAmp_dlogKernel
#verify_clean semiAmp_sum_pair
#verify_clean readout_is_oracle

end FormalRV.Audit.IonQ.Success
