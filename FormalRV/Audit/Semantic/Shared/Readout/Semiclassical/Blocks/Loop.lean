import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Step

/-!
# The window loop of a recycled-window phase estimation, for any measuring windows

Window `k` reads `wid k` exponent bits from position `blkPos wid k`: its Hadamards, its command
`M k`, its readout.  The windows may have different widths.  `blkLoop … m` is the command of the
first `m` windows.

A Kraus branch of the first `m` windows is the list of the Kraus operators chosen, the latest
first (`blkBranches`).  On the branch `J` and the records `r`, the amplitudes are `blkAmp … J r`:
window by window, the blocks of the chosen operator on the exponent values, weighted by the
readout's factors (`blkNext`).

`blk_loop`: from a branch with clear exponent wires and records, the first `m` windows leave the
sum, over the Kraus branches `J` and the record words `r < 2^(blkPos wid m)`, of the pure branches
`blkVec 0 r (blkAmp … J r)`.  Nothing is assumed of the windows but their blocks (`hΛ`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare (krausList)
open FormalRV.QParam.Ex1 (hBandCom)
open GEWordContract (Vec word)
open Matrix

/-! ## Sums over lists -/

/-- A sum over a list of lists, list by list. -/
theorem list_sum_map_flatMap {α β M : Type} [AddCommMonoid M] (L : List α) (g : α → List β)
    (f : β → M) :
    ((L.flatMap g).map f).sum = (L.map fun x ↦ ((g x).map f).sum).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- A finite sum of sums over a list is the sum over the list of the finite sums. -/
theorem finset_sum_list_sum {α ι M : Type} [AddCommMonoid M] (s : Finset ι) (L : List α)
    (f : ι → α → M) :
    ∑ i ∈ s, (L.map (f i)).sum = (L.map fun x ↦ ∑ i ∈ s, f i x).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ih]

/-! ## The loop -/

/-- The read position before window `k`. -/
def blkPos (wid : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => blkPos wid m + wid m

/-- The command of the first `m` windows. -/
noncomputable def blkLoop (dim xw R0 nA : Nat) (wid : Nat → Nat) (M : Nat → BaseCom dim) :
    Nat → BaseCom dim
  | 0 => Com.cskip
  | m + 1 => Com.useq (blkLoop dim xw R0 nA wid M m)
      (Com.useq (hBandCom dim xw (wid m))
        (Com.useq (M m) (qpeRead dim xw R0 nA (blkPos wid m) (wid m))))

/-- The Kraus branches of the first `m` windows: the operators chosen, the latest first. -/
noncomputable def blkBranches {dim : Nat} (M : Nat → BaseCom dim) : Nat → List (List (Square dim))
  | 0 => [[]]
  | m + 1 => (blkBranches M m).flatMap fun J ↦ (krausList (M m)).map fun K ↦ K :: J

theorem blkBranches_length {dim : Nat} (M : Nat → BaseCom dim) :
    ∀ m, ∀ J ∈ blkBranches M m, J.length = m
  | 0, J, hJ => by
      simp only [blkBranches, List.mem_singleton] at hJ
      rw [hJ]; rfl
  | m + 1, J, hJ => by
      simp only [blkBranches, List.mem_flatMap, List.mem_map] at hJ
      obtain ⟨J', hJ', K, _, rfl⟩ := hJ
      rw [List.length_cons, blkBranches_length M m J' hJ']

/-- The amplitudes of the Kraus branch `J` on the records `r`. -/
noncomputable def blkAmp {dim : Nat} (Λ : Nat → Square dim → Nat → (Nat → ℂ) → Nat → ℂ)
    (nA : Nat) (wid : Nat → Nat) (u0 : Nat → ℂ) : List (Square dim) → Nat → Nat → ℂ
  | [], _ => u0
  | K :: J, r =>
      blkNext (Λ J.length K) nA (blkPos wid J.length) (wid J.length)
        (r % 2 ^ blkPos wid J.length) (r / 2 ^ blkPos wid J.length)
        (blkAmp Λ nA wid u0 J (r % 2 ^ blkPos wid J.length))

section Loop

variable {dim xw wE R0 nE : Nat}

/-- **The window loop.**  The first `m` windows send a branch with clear exponent wires and
records to the sum, over the Kraus branches and the record words, of the pure branches of the
amplitudes `blkAmp`. -/
theorem blk_loop (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim)
    (hdis : xw + wE ≤ R0 ∨ R0 + nE ≤ xw) (M : Nat → BaseCom dim)
    (Λ : Nat → Square dim → Nat → (Nat → ℂ) → Nat → ℂ) (nA : Nat) (wid : Nat → Nat)
    (u0 : Nat → ℂ) (n : Nat) (hwid : ∀ k < n, wid k ≤ wE) (hpos : blkPos wid n ≤ nE)
    (hΛ : ∀ k < n, ∀ K ∈ krausList (M k), ∀ a < 2 ^ wid k, ∀ r < 2 ^ blkPos wid k, ∀ u,
      K * blkVec dim xw wE R0 nE a r u = blkVec dim xw wE R0 nE a r (Λ k K a u)) :
    ∀ m ≤ n, c_eval (blkLoop dim xw R0 nA wid M m)
        (blkVec dim xw wE R0 nE 0 0 u0 * (blkVec dim xw wE R0 nE 0 0 u0)ᴴ) =
      ((blkBranches M m).map fun J ↦ ∑ r ∈ Finset.range (2 ^ blkPos wid m),
        blkVec dim xw wE R0 nE 0 r (blkAmp Λ nA wid u0 J r) *
          (blkVec dim xw wE R0 nE 0 r (blkAmp Λ nA wid u0 J r))ᴴ).sum := by
  have hmono : ∀ m ≤ n, blkPos wid m ≤ blkPos wid n := by
    intro m hm
    induction n with
    | zero => rw [Nat.le_zero.mp hm]
    | succ n ih =>
        rcases Nat.lt_or_ge m (n + 1) with h | h
        · have := ih (fun k hk ↦ hwid k (by omega)) (by simp only [blkPos] at hpos; omega)
            (fun k hk ↦ hΛ k (by omega)) (by omega)
          simp only [blkPos]
          omega
        · rw [show m = n + 1 by omega]
  intro m
  induction m with
  | zero =>
      intro _
      simp [blkLoop, blkBranches, blkPos, blkAmp]
  | succ m ih =>
      intro hm
      have hp : blkPos wid m + wid m ≤ nE := by
        have := hmono (m + 1) hm
        simp only [blkPos] at this
        omega
      rw [blkLoop, c_eval_useq, c_eval_useq, c_eval_useq, ih (by omega), c_eval_list_sum,
        c_eval_list_sum, c_eval_list_sum]
      simp only [blkBranches]
      rw [list_sum_map_flatMap]
      congr 1
      refine List.map_congr_left fun J hJ ↦ ?_
      have hlen := blkBranches_length M m J hJ
      rw [c_eval_finset_sum, c_eval_finset_sum, c_eval_finset_sum, List.map_map]
      -- one window on each record branch
      have hstep : ∀ r ∈ Finset.range (2 ^ blkPos wid m),
          c_eval (qpeRead dim xw R0 nA (blkPos wid m) (wid m)) (c_eval (M m)
            (c_eval (hBandCom dim xw (wid m))
              (blkVec dim xw wE R0 nE 0 r (blkAmp Λ nA wid u0 J r) *
                (blkVec dim xw wE R0 nE 0 r (blkAmp Λ nA wid u0 J r))ᴴ))) =
          ((krausList (M m)).map fun K ↦ ∑ b ∈ Finset.range (2 ^ wid m),
            blkVec dim xw wE R0 nE 0 (r + 2 ^ blkPos wid m * b)
                (blkNext (Λ m K) nA (blkPos wid m) (wid m) r b (blkAmp Λ nA wid u0 J r)) *
              (blkVec dim xw wE R0 nE 0 (r + 2 ^ blkPos wid m * b)
                (blkNext (Λ m K) nA (blkPos wid m) (wid m) r b (blkAmp Λ nA wid u0 J r)))ᴴ).sum :=
        fun r hr ↦ blk_window_step hx hfit hdis (M m) (Λ m) nA (blkPos wid m) (wid m) r
          (hwid m (by omega)) hp (Finset.mem_range.mp hr) _
          (fun K hK a ha ↦ hΛ m (by omega) K hK a ha r (Finset.mem_range.mp hr) _)
      rw [Finset.sum_congr rfl hstep, finset_sum_list_sum]
      congr 1
      refine List.map_congr_left fun K _ ↦ ?_
      -- the record words of the longer exponent
      show _ = ∑ r ∈ Finset.range (2 ^ blkPos wid (m + 1)),
        blkVec dim xw wE R0 nE 0 r (blkAmp Λ nA wid u0 (K :: J) r) *
          (blkVec dim xw wE R0 nE 0 r (blkAmp Λ nA wid u0 (K :: J) r))ᴴ
      rw [show blkPos wid (m + 1) = blkPos wid m + wid m from rfl, pow_add,
        FormalRV.QParamSpec.BasisAdaptiveReadout.sum_range_mul_split (2 ^ blkPos wid m) _
          (2 ^ wid m), Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' := Finset.mem_range.mp hr
      have hmod : (r + 2 ^ blkPos wid m * b) % 2 ^ blkPos wid m = r := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr']
      have hdiv : (r + 2 ^ blkPos wid m * b) / 2 ^ blkPos wid m = b := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hr', Nat.zero_add]
      simp only [blkAmp, hlen, hmod, hdiv]

end Loop

#verify_clean list_sum_map_flatMap
#verify_clean finset_sum_list_sum
#verify_clean blkBranches_length
#verify_clean blk_loop

end FormalRV.Audit.Shared.Semiclassical
