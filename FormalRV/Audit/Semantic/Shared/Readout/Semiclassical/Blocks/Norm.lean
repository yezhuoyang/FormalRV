import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Blocks.Read
import FormalRV.Shor.ProgramAdapters.BaseComCPTP

/-!
# The work amplitudes of a trace-preserving window keep their mass

The mass of an amplitude function is the squared norm of its branch,
`blkMass u = Σ_c |blkFold u c|²` (`blkVec_trace`: the trace of
`blkVec a r u · (blkVec a r u)ᴴ`, whatever `a` and `r`).

`blk_mass_step`: a window that preserves trace, whose Kraus operators act by blocks, shares the
mass of a branch among its Kraus branches: `Σ_K blkMass (Λ K a u) = blkMass u`.

`blkU_mass`: so the work amplitudes `blkU … J e` of the Kraus branches of the first `m` windows,
for any exponent `e` read so far, have total mass `blkMass u0`.  The work state of an exponent
has the norm of the initial state: it is a state, whatever the windows compute.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Shared.Semiclassical

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare (krausList)
open GEWordContract (Vec word word_inner)
open Matrix

/-! ## Words with clear exponent wires and records -/

/-- Clearing the exponent wires and the records, then setting them, is setting them. -/
theorem blkWord_idem (xw wE R0 nE a r z : Nat) :
    blkWord xw wE R0 nE a r (blkWord xw wE R0 nE 0 0 z) = blkWord xw wE R0 nE a r z := by
  refine Nat.eq_of_testBit_eq fun q ↦ ?_
  simp only [blkWord_bit]
  split_ifs <;> rfl

/-- Two branch words agree exactly when the words agree off the exponent wires and records. -/
theorem blkWord_eq_iff (xw wE R0 nE a r z z' : Nat) :
    blkWord xw wE R0 nE a r z = blkWord xw wE R0 nE a r z' ↔
      blkWord xw wE R0 nE 0 0 z = blkWord xw wE R0 nE 0 0 z' := by
  constructor <;> intro h <;> refine Nat.eq_of_testBit_eq fun q ↦ ?_
  · have hq := congrArg (fun n ↦ n.testBit q) h
    simp only [blkWord_bit] at hq ⊢
    split_ifs at hq ⊢ <;> first | rfl | exact hq
  · have hq := congrArg (fun n ↦ n.testBit q) h
    simp only [blkWord_bit] at hq ⊢
    split_ifs at hq ⊢ <;> first | rfl | exact hq

section Mass

variable {dim xw wE R0 nE : Nat}

/-- A folded amplitude is carried by a word with clear exponent wires and records. -/
theorem blkFold_canon (u : Nat → ℂ) (c : Nat) (h : blkFold dim xw wE R0 nE u c ≠ 0) :
    blkWord xw wE R0 nE 0 0 c = c := by
  unfold blkFold at h
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hzc : blkWord xw wE R0 nE 0 0 z = c := by
    by_contra hne
    exact hz (ite_eq_right hne)
  rw [← hzc, blkWord_idem]

/-- **A branch is the branch of its folded amplitudes.** -/
theorem blkVec_fold (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim) (a r : Nat) (u : Nat → ℂ) :
    blkVec dim xw wE R0 nE a r (blkFold dim xw wE R0 nE u) = blkVec dim xw wE R0 nE a r u := by
  unfold blkVec blkFold
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [Finset.sum_ite_eq (Finset.range (2 ^ dim)) (blkWord xw wE R0 nE 0 0 z)
      (fun c ↦ u z • word dim (blkWord xw wE R0 nE a r c)),
    ite_eq_left (Finset.mem_range.mpr (blkWord_lt hx hfit 0 0 (Finset.mem_range.mp hz))), blkWord_idem]

/-- The mass of an amplitude function: the squared norm of its folded amplitudes. -/
noncomputable def blkMass (dim xw wE R0 nE : Nat) (u : Nat → ℂ) : ℝ :=
  ∑ c ∈ Finset.range (2 ^ dim), Complex.normSq (blkFold dim xw wE R0 nE u c)

theorem blkMass_nonneg (u : Nat → ℂ) : 0 ≤ blkMass dim xw wE R0 nE u :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- The trace of a branch whose amplitudes are carried by words with clear exponent wires and
records. -/
theorem blkVec_trace_canon (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim) (a r : Nat) (g : Nat → ℂ)
    (hg : ∀ c, g c ≠ 0 → blkWord xw wE R0 nE 0 0 c = c) :
    Matrix.trace (blkVec dim xw wE R0 nE a r g * (blkVec dim xw wE R0 nE a r g)ᴴ) =
      ∑ c ∈ Finset.range (2 ^ dim), ((Complex.normSq (g c) : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm]
  unfold blkVec
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc' := Finset.mem_range.mp hc
  by_cases hgc : g c = 0
  · simp [hgc]
  · have hcan := hg c hgc
    rw [Finset.sum_eq_single c]
    · have hn : g c * star (g c) = ((Complex.normSq (g c) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [word_inner dim (blkWord_lt hx hfit a r hc') (blkWord_lt hx hfit a r hc'), ite_eq_left rfl,
        Matrix.trace_one, Fintype.card_fin, Nat.cast_one]
      simp only [smul_eq_mul, mul_one]
      exact hn
    · intro c' hc2 hne
      have hc2' := Finset.mem_range.mp hc2
      by_cases hgc' : g c' = 0
      · simp [hgc']
      · have hcan' := hg c' hgc'
        rw [word_inner dim (blkWord_lt hx hfit a r hc2') (blkWord_lt hx hfit a r hc'),
          ite_eq_right (fun h ↦ hne (by
            have := (blkWord_eq_iff xw wE R0 nE a r c' c).mp h
            rw [hcan', hcan] at this
            exact this))]
        simp
    · intro h
      exact absurd hc h

/-- **The trace of a branch is its mass**, whatever the exponent value and the records. -/
theorem blkVec_trace (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim) (a r : Nat) (u : Nat → ℂ) :
    Matrix.trace (blkVec dim xw wE R0 nE a r u * (blkVec dim xw wE R0 nE a r u)ᴴ) =
      ((blkMass dim xw wE R0 nE u : ℝ) : ℂ) := by
  rw [← blkVec_fold hx hfit a r u, blkVec_trace_canon hx hfit a r _ (blkFold_canon u)]
  unfold blkMass
  push_cast
  rfl

/-- **A trace-preserving window shares the mass among its Kraus branches.** -/
theorem blk_mass_step (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim) (M : BaseCom dim)
    (hM : ∀ ρ, Matrix.trace (c_eval M ρ) = Matrix.trace ρ)
    (Λ : Square dim → Nat → (Nat → ℂ) → Nat → ℂ) (a r : Nat) (u : Nat → ℂ)
    (hΛ : ∀ K ∈ krausList M,
      K * blkVec dim xw wE R0 nE a r u = blkVec dim xw wE R0 nE a r (Λ K a u)) :
    ((krausList M).map fun K ↦ blkMass dim xw wE R0 nE (Λ K a u)).sum =
      blkMass dim xw wE R0 nE u := by
  have htr := hM
    (blkVec dim xw wE R0 nE a r u * (blkVec dim xw wE R0 nE a r u)ᴴ)
  rw [c_eval_kraus_pure, Matrix.trace_list_sum, List.map_map, blkVec_trace hx hfit] at htr
  have hmap : (krausList M).map (Matrix.trace ∘ fun K ↦
        (K * blkVec dim xw wE R0 nE a r u) * (K * blkVec dim xw wE R0 nE a r u)ᴴ) =
      (krausList M).map fun K ↦ ((blkMass dim xw wE R0 nE (Λ K a u) : ℝ) : ℂ) := by
    refine List.map_congr_left fun K hK ↦ ?_
    show Matrix.trace ((K * blkVec dim xw wE R0 nE a r u) *
      (K * blkVec dim xw wE R0 nE a r u)ᴴ) = _
    rw [hΛ K hK, blkVec_trace hx hfit]
  rw [hmap] at htr
  have hcast : (((krausList M).map fun K ↦ blkMass dim xw wE R0 nE (Λ K a u)).sum : ℂ) =
      ((krausList M).map fun K ↦ ((blkMass dim xw wE R0 nE (Λ K a u) : ℝ) : ℂ)).sum := by
    induction krausList M with
    | nil => simp
    | cons K L ih => simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, ih]
  exact_mod_cast hcast.trans htr

/-- **The work amplitudes of the Kraus branches have the mass of the initial amplitudes**, for
every exponent read so far. -/
theorem blkU_mass (hx : xw + wE ≤ dim) (hfit : R0 + nE ≤ dim) (M : Nat → BaseCom dim)
    (Λ : Nat → Square dim → Nat → (Nat → ℂ) → Nat → ℂ) (wid : Nat → Nat) (u0 : Nat → ℂ)
    (n : Nat) (hM : ∀ k < n, ∀ ρ, Matrix.trace (c_eval (M k) ρ) = Matrix.trace ρ)
    (hΛ : ∀ k < n, ∀ K ∈ krausList (M k), ∀ a < 2 ^ wid k, ∀ u,
      K * blkVec dim xw wE R0 nE a 0 u = blkVec dim xw wE R0 nE a 0 (Λ k K a u)) :
    ∀ m ≤ n, ∀ e < 2 ^ blkPos wid m,
      ((blkBranches M m).map fun J ↦ blkMass dim xw wE R0 nE (blkU Λ wid u0 J e)).sum =
        blkMass dim xw wE R0 nE u0
  | 0, _, e, _ => by simp [blkBranches, blkU]
  | m + 1, hm, e, he => by
      simp only [blkBranches]
      rw [list_sum_map_flatMap]
      have hp : 0 < 2 ^ blkPos wid m := Nat.two_pow_pos _
      have ha : e / 2 ^ blkPos wid m < 2 ^ wid m := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add]
        exact he
      have hstep : ∀ J ∈ blkBranches M m,
          (((krausList (M m)).map fun K ↦ K :: J).map fun J' ↦
            blkMass dim xw wE R0 nE (blkU Λ wid u0 J' e)).sum =
          blkMass dim xw wE R0 nE (blkU Λ wid u0 J (e % 2 ^ blkPos wid m)) := by
        intro J hJ
        have hlen := blkBranches_length M m J hJ
        rw [List.map_map]
        have := blk_mass_step hx hfit (M m) (hM m (by omega)) (Λ m) (e / 2 ^ blkPos wid m) 0
          (blkU Λ wid u0 J (e % 2 ^ blkPos wid m))
          (fun K hK ↦ hΛ m (by omega) K hK _ ha _)
        rw [← this]
        congr 1
        refine List.map_congr_left fun K _ ↦ ?_
        simp only [Function.comp, blkU, hlen]
      rw [List.map_congr_left hstep]
      exact blkU_mass hx hfit M Λ wid u0 n hM hΛ m (by omega) (e % 2 ^ blkPos wid m)
        (Nat.mod_lt _ hp)

end Mass

#verify_clean blkWord_eq_iff
#verify_clean blkVec_fold
#verify_clean blkVec_trace
#verify_clean blk_mass_step
#verify_clean blkU_mass

end FormalRV.Audit.Shared.Semiclassical
