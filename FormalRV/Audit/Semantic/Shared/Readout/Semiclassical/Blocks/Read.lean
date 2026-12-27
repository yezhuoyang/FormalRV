import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Amplitude
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Reference

/-!
# The readout's distribution, for any measuring windows

`blk_branch_read`: on a pure branch `blkVec 0 r u`, the records read `v` with probability zero
unless `r = v`, and then with the squared norm of the amplitudes folded onto the words with clear
exponent wires and records (`blkFold`).

`blk_readout`: after all `n` windows of `blkLoop`, the `nE = blkPos wid n` records read `v` with
probability

`Σ_J Σ_c ‖Σ_{e < 2^nE} semiAmp 0 nA nE v ((0, 0), e) · blkFold (blkU … J e) c‖²`,

`J` over the Kraus branches, `c` over the words.  This is the outcome distribution of a transform
of the exponent register, with amplitudes `semiAmp`, applied to the oracle that leaves the work
amplitudes `blkFold (blkU … J e)` for the exponent `e`: the recycled, semiclassical readout is that
transform whatever the windows' commands do, provided each acts on the exponent values by linear
blocks (`hΛ`, `hlin`).  No window is assumed exact.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Shared.Semiclassical

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare (krausList)
open FormalRV.QParamSpec.CorpusShor (revN)
open GEWordContract (Vec word)
open Matrix

/-- A sum over the words of `n` bits, read in reversed bit order. -/
theorem sum_range_rev {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ x ∈ Finset.range (2 ^ n), f x = ∑ a ∈ Finset.range (2 ^ n), f (revN n a) := by
  symm
  refine Finset.sum_nbij' (fun a ↦ revN n a) (fun x ↦ revN n x) ?_ ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_range.mpr (FormalRV.QParamSpec.QftInv.revN_lt n a)
  · intro x _
    exact Finset.mem_range.mpr (FormalRV.QParamSpec.QftInv.revN_lt n x)
  · intro a ha
    exact FormalRV.QParamSpec.QftInv.revN_revN n a (Finset.mem_range.mp ha)
  · intro x hx
    exact FormalRV.QParamSpec.QftInv.revN_revN n x (Finset.mem_range.mp hx)
  · intro a _
    rfl

/-- The bits of a branch word. -/
theorem blkWord_bit (xw wE R0 nE a r z q : Nat) :
    (blkWord xw wE R0 nE a r z).testBit q =
      if R0 ≤ q ∧ q < R0 + nE then r.testBit (q - R0)
      else if xw ≤ q ∧ q < xw + wE then a.testBit (q - xw) else z.testBit q := by
  unfold blkWord
  rw [qpeWord_bit]
  have h0 : ¬ (0 ≤ q ∧ q < 0 + 0) := by omega
  simp only [ite_eq_right h0]

/-- The amplitudes folded onto the words with clear exponent wires and records. -/
noncomputable def blkFold (dim xw wE R0 nE : Nat) (u : Nat → ℂ) (c : Nat) : ℂ :=
  ∑ z ∈ Finset.range (2 ^ dim), if blkWord xw wE R0 nE 0 0 z = c then u z else 0

/-- Folding is linear. -/
theorem blkFold_sum (dim xw wE R0 nE : Nat) (s : Finset Nat) (k : Nat → ℂ) (f : Nat → Nat → ℂ)
    (c : Nat) :
    blkFold dim xw wE R0 nE (fun z ↦ ∑ e ∈ s, k e * f e z) c =
      ∑ e ∈ s, k e * blkFold dim xw wE R0 nE (f e) c := by
  unfold blkFold
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs
  · rfl
  · simp

/-- The band reading of a sum over a list. -/
theorem bandReadsProb_list_sum {dim : Nat} {ι : Type} (ws : List Nat) (v : Nat) (L : List ι)
    (ρ : ι → DensityMat dim) :
    bandReadsProb dim ws v ((L.map ρ).sum) = (L.map fun x ↦ bandReadsProb dim ws v (ρ x)).sum := by
  unfold bandReadsProb
  induction L with
  | nil => simp
  | cons x L ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.trace_add, ih]

section Read

variable {dim xw wE R0 nE : Nat}

/-- **The records of a pure branch**: they read the branch's own word, with the squared norm of
the folded amplitudes. -/
theorem blk_branch_read (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim) (r v : Nat)
    (hr : r < 2 ^ nE) (hv : v < 2 ^ nE) (u : Nat → ℂ) :
    bandReadsProb dim ((List.range nE).map (fun j ↦ R0 + j)) v
        (blkVec dim xw wE R0 nE 0 r u * (blkVec dim xw wE R0 nE 0 r u)ᴴ) =
      if r = v then ∑ c : Fin (2 ^ dim),
        ((Complex.normSq (blkFold dim xw wE R0 nE u c.val) : ℝ) : ℂ) else 0 := by
  have hws : ∀ w ∈ (List.range nE).map (fun j ↦ R0 + j), w < dim := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hj
    omega
  have hsup := (superOf_eq_outer dim (Finset.range (2 ^ dim)) u
    (fun z ↦ (blkWord xw wE R0 nE 0 r z).testBit)).symm
  have hlt : ∀ z ∈ Finset.range (2 ^ dim), ∀ r', blkWord xw wE R0 nE 0 r' z < 2 ^ dim :=
    fun z hz r' ↦ blkWord_lt hx hfit 0 r' (Finset.mem_range.mp hz)
  rw [show blkVec dim xw wE R0 nE 0 r u = ∑ z ∈ Finset.range (2 ^ dim),
      u z • f_to_vec dim (blkWord xw wE R0 nE 0 r z).testBit from rfl, hsup,
    FormalRV.QParamSpec.BasisBandFibreProbability.bandReadsProb_eq_fibre_sum dim _ v
      (Finset.range (2 ^ dim)) _ _ (fun _ ↦ r) (fun z ↦ blkWord xw wE R0 nE 0 0 z) (2 ^ dim) hws
      (fun z _ ↦ band_holds_iff R0 nE r v _ (fun j hj ↦ by
        rw [blkWord_bit, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]) hr hv)
      (fun a ha b hb ↦ by
        rw [word_label_iff (hlt a ha r) (hlt b hb r)]
        constructor
        · intro h
          refine ⟨rfl, Nat.eq_of_testBit_eq fun q ↦ ?_⟩
          have hq := congrArg (fun n ↦ n.testBit q) h
          simp only [blkWord_bit] at hq ⊢
          split_ifs at hq ⊢ <;> first | rfl | exact hq
        · rintro ⟨-, h⟩
          refine Nat.eq_of_testBit_eq fun q ↦ ?_
          have hq := congrArg (fun n ↦ n.testBit q) h
          simp only [blkWord_bit] at hq ⊢
          split_ifs at hq ⊢ <;> first | rfl | exact hq)
      (fun z hz ↦ hlt z hz 0)]
  by_cases hrv : r = v
  · have hin : ∀ c : Nat, (∑ z ∈ Finset.range (2 ^ dim),
        (if blkWord xw wE R0 nE 0 0 z = c then (1 : ℂ) else 0) * u z) =
        blkFold dim xw wE R0 nE u c := by
      intro c
      unfold blkFold
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> simp
    rw [ite_eq_left hrv, Finset.filter_true_of_mem (fun _ _ ↦ hrv)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hin c.val]
  · rw [ite_eq_right hrv, Finset.filter_false_of_mem (fun _ _ ↦ hrv)]
    simp

/-- **The records after a sum of record branches** read `v` with the folded amplitudes of the
branches of `v`. -/
theorem blk_read_prob (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim) (v : Nat) (hv : v < 2 ^ nE)
    {ι : Type} (L : List ι) (A : ι → Nat → Nat → ℂ) :
    bandReadsProb dim ((List.range nE).map (fun j ↦ R0 + j)) v
        ((L.map fun J ↦ ∑ r ∈ Finset.range (2 ^ nE),
          blkVec dim xw wE R0 nE 0 r (A J r) * (blkVec dim xw wE R0 nE 0 r (A J r))ᴴ).sum) =
      (L.map fun J ↦ ∑ c : Fin (2 ^ dim),
        ((Complex.normSq (blkFold dim xw wE R0 nE (A J v) c.val) : ℝ) : ℂ)).sum := by
  rw [bandReadsProb_list_sum]
  congr 1
  refine List.map_congr_left fun J _ ↦ ?_
  rw [bandReadsProb_sum,
    Finset.sum_congr rfl (fun r hr ↦
      blk_branch_read hx hfit r v (Finset.mem_range.mp hr) hv (A J r)),
    Finset.sum_ite_eq' (Finset.range (2 ^ nE)) v, ite_eq_left (Finset.mem_range.mpr hv)]

/-- **The readout's distribution.**  After the `n` windows, whatever their commands do on the work
registers, the records read `v` with the probability of the outcome `v` of the transform with
amplitudes `semiAmp`, applied to the oracle whose work amplitudes for the exponent `e` are those
the windows' Kraus operators leave (`blkU`). -/
theorem blk_readout (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (hdis : xw + wE ≤ R0 ∨ R0 + nE ≤ xw) (M : Nat → BaseCom dim)
    (Λ : Nat → Square dim → Nat → (Nat → ℂ) → Nat → ℂ) (nA : Nat) (wid : Nat → Nat)
    (u0 : Nat → ℂ) (n : Nat) (hnA : 0 < nA) (hwid : ∀ k < n, wid k ≤ wE)
    (hpos : blkPos wid n = nE) (h2 : nE ≤ 2 * nA)
    (hΛ : ∀ k < n, ∀ K ∈ krausList (M k), ∀ a < 2 ^ wid k, ∀ r < 2 ^ blkPos wid k, ∀ u,
      K * blkVec dim xw wE R0 nE a r u = blkVec dim xw wE R0 nE a r (Λ k K a u))
    (hlin : ∀ k K a, BlkLinear (Λ k K a)) (v : Nat) (hv : v < 2 ^ nE) :
    bandReadsProb dim ((List.range nE).map (fun j ↦ R0 + j)) v
        (c_eval (blkLoop dim xw R0 nA wid M n)
          (blkVec dim xw wE R0 nE 0 0 u0 * (blkVec dim xw wE R0 nE 0 0 u0)ᴴ)) =
      ((blkBranches M n).map fun J ↦ ∑ c : Fin (2 ^ dim),
        ((Complex.normSq (∑ e ∈ Finset.range (2 ^ nE),
          semiAmp 0 nA nE v ((0, 0), e) *
            blkFold dim xw wE R0 nE (blkU Λ wid u0 J e) c.val) : ℝ) : ℂ)).sum := by
  rw [blk_loop hx hfit hdis M Λ nA wid u0 n hwid (le_of_eq hpos) hΛ n (le_refl n), hpos,
    blk_read_prob hx hfit v hv]
  congr 1
  refine List.map_congr_left fun J hJ ↦ ?_
  have hlen := blkBranches_length M n J hJ
  have hA := blkAmp_eq Λ nA wid u0 hnA hlin J v (by rw [hlen, hpos]; exact h2)
    (by rw [hlen, hpos]; exact hv)
  rw [hlen, hpos] at hA
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hA, blkFold_sum]

end Read

#verify_clean blkWord_bit
#verify_clean blkFold_sum
#verify_clean bandReadsProb_list_sum
#verify_clean blk_branch_read
#verify_clean blk_read_prob
#verify_clean blk_readout

end FormalRV.Audit.Shared.Semiclassical
