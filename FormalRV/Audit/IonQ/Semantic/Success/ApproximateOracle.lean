import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import FormalRV.Verifier.ProofGate

/-!
# An approximate oracle under a transform of the input register

The paper bounds the success probability of Shor's algorithm when the double scalar multiplication
is computed approximately (arXiv:2609.05625v1, "Approximate oracle and success probability" and
Appendix "Proof of the success bound").  This module states and proves that bound for any finite
input set, any work space and any transform of the input register whose columns are orthogonal;
nothing here is specific to elliptic curves or to the paper's program.

Setting.  `E` is the set of inputs (the pairs of scalars), `Z` a basis of the work register, `V`
the set of outcomes.  A family `g : E → EuclideanSpace ℂ Z` gives the work state `g e` left for the
input `e`; the state before the transform is `Σ_e |e⟩ ⊗ g e`.  The transform sends `|e⟩` to
`Σ_v κ e v |v⟩`, and `out κ g` is the state after it.  `prob κ S g` is the probability that the
outcome lies in `S`.  The columns of `κ` are orthogonal with squared norm `c` (`Orthogonal κ c`;
for a Fourier transform of the uniform superposition, `c = 1/|E|`).

* `prob_eq_sum`: `prob κ S g = Σ_{v ∈ S} Σ_z |Σ_e κ e v · g e z|²`.
* `prob_contraction`: a linear map of the work space that does not increase norms does not raise
  the probability of any outcome set; `prob_congr_gram`: the probability depends on the work
  states through their inner products only.
* `norm_out_sq` (Parseval): `‖out κ g‖² = c · Σ_e ‖g e‖²`.
* `sqrt_prob_agree`: for one approximate oracle `h` that agrees with the ideal `g` outside a set
  `B` of inputs, `√(prob S g) − 2·√(c·|B|) ≤ √(prob S h)`.  With `c = 1/|E|` the loss is twice the
  square root of the failing fraction.
* `expected_prob`: for approximate oracles `h ω` drawn with weights `w ω` (the random masks), such
  that every input fails with probability at most `p` over the draw,
  `(max 0 (√(prob S g) − 2·p·√(c·|E|)))² ≤ Σ_ω w ω · prob S (h ω)`.  With `c = 1/|E|` this is the
  paper's `(max{0, √P − 2 p_f})²`.  The loss is `2p` and not `2√p` because the failure bound holds
  for every input separately: the average over the masks of the approximate states is then within
  `2p` of the ideal state.

A failing input may leave any work state of norm at most one: a wrong value, a sign, or anything
else.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Success

open scoped BigOperators
open Finset

variable {E V Z Ω : Type*} [Fintype E] [Fintype V] [Fintype Z] [Fintype Ω]

/-- The state after the transform `κ` of the input register, from the work states `g`: its
amplitude at the outcome `v` and the work value `z` is `Σ_e κ e v · g e z`. -/
noncomputable def out (κ : E → V → ℂ) (g : E → EuclideanSpace ℂ Z) : EuclideanSpace ℂ (V × Z) :=
  WithLp.toLp 2 (fun p : V × Z ↦ ∑ e, κ e p.1 * g e p.2)

/-- Its part on the outcomes of `S`. -/
noncomputable def outOn (κ : E → V → ℂ) (S : Finset V) [DecidablePred (· ∈ S)]
    (g : E → EuclideanSpace ℂ Z) : EuclideanSpace ℂ (V × Z) :=
  WithLp.toLp 2 (fun p : V × Z ↦ if p.1 ∈ S then ∑ e, κ e p.1 * g e p.2 else 0)

/-- The probability that the outcome lies in `S`. -/
noncomputable def prob (κ : E → V → ℂ) (S : Finset V) [DecidablePred (· ∈ S)]
    (g : E → EuclideanSpace ℂ Z) : ℝ :=
  ‖outOn κ S g‖ ^ 2

/-- The columns of the transform are orthogonal, each of squared norm `c`. -/
def Orthogonal [DecidableEq E] (κ : E → V → ℂ) (c : ℝ) : Prop :=
  ∀ e e', ∑ v, κ e v * (starRingEnd ℂ) (κ e' v) = if e = e' then (c : ℂ) else 0

section Linear

variable (κ : E → V → ℂ) (S : Finset V) [DecidablePred (· ∈ S)]

theorem out_sub (g h : E → EuclideanSpace ℂ Z) : out κ (g - h) = out κ g - out κ h := by
  ext p
  simp [out, mul_sub, Finset.sum_sub_distrib]

theorem outOn_sub (g h : E → EuclideanSpace ℂ Z) :
    outOn κ S (g - h) = outOn κ S g - outOn κ S h := by
  ext p
  by_cases hp : p.1 ∈ S <;> simp [outOn, hp, mul_sub, Finset.sum_sub_distrib]

/-- The part on `S` is no longer than the whole. -/
theorem norm_outOn_le (g : E → EuclideanSpace ℂ Z) : ‖outOn κ S g‖ ≤ ‖out κ g‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : p.1 ∈ S <;> simp [outOn, out, hp]

theorem prob_nonneg (g : E → EuclideanSpace ℂ Z) : 0 ≤ prob κ S g := sq_nonneg _

theorem sqrt_prob (g : E → EuclideanSpace ℂ Z) : Real.sqrt (prob κ S g) = ‖outOn κ S g‖ :=
  Real.sqrt_sq (norm_nonneg _)

/-- The probability of an outcome set, outcome by outcome. -/
theorem prob_eq_sum (g : E → EuclideanSpace ℂ Z) :
    prob κ S g = ∑ v ∈ S, ∑ z, ‖∑ e, κ e v * g e z‖ ^ 2 := by
  unfold prob
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have h1 : ∀ v : V, ∑ z : Z, ‖(outOn κ S g) (v, z)‖ ^ 2 =
      if v ∈ S then ∑ z, ‖∑ e, κ e v * g e z‖ ^ 2 else 0 := by
    intro v
    by_cases hv : v ∈ S <;> simp [outOn, hv]
  simp only [h1]
  calc (∑ x : V, if x ∈ S then ∑ z, ‖∑ e, κ e x * g e z‖ ^ 2 else 0) =
        ∑ x ∈ S, if x ∈ S then ∑ z, ‖∑ e, κ e x * g e z‖ ^ 2 else 0 :=
        (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ite_eq_right hx).symm
    _ = ∑ x ∈ S, ∑ z, ‖∑ e, κ e x * g e z‖ ^ 2 := Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx

/-- The probability of an outcome set, as squared norms of combinations of the work states. -/
theorem prob_eq_sum_norm (g : E → EuclideanSpace ℂ Z) :
    prob κ S g = ∑ v ∈ S, ‖∑ e, κ e v • g e‖ ^ 2 := by
  rw [prob_eq_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **A contraction of the work space does not raise the probability.**  Reading the work states
through a linear map that does not increase norms can only lose probability on every outcome
set. -/
theorem prob_contraction {Z' : Type*} [Fintype Z']
    (T : EuclideanSpace ℂ Z →ₗ[ℂ] EuclideanSpace ℂ Z')
    (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (g : E → EuclideanSpace ℂ Z) :
    prob κ S (fun e ↦ T (g e)) ≤ prob κ S g := by
  rw [prob_eq_sum_norm, prob_eq_sum_norm]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have h : ∑ e, κ e v • T (g e) = T (∑ e, κ e v • g e) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun e _ ↦ (map_smul T _ _).symm
  rw [h]
  exact pow_le_pow_left₀ (norm_nonneg _) (hT _) 2

/-- **The probability depends on the work states through their inner products only.** -/
theorem prob_congr_gram {Z' : Type*} [Fintype Z'] (g : E → EuclideanSpace ℂ Z)
    (g' : E → EuclideanSpace ℂ Z')
    (hG : ∀ e e', inner ℂ (g e) (g e') = inner ℂ (g' e) (g' e')) :
    prob κ S g = prob κ S g' := by
  rw [prob_eq_sum_norm, prob_eq_sum_norm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have k1 : inner ℂ (∑ e, κ e v • g e) (∑ e, κ e v • g e) =
      ∑ x, κ x v * ∑ y, (starRingEnd ℂ) (κ y v) * inner ℂ (g y) (g x) := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  have k2 : inner ℂ (∑ e, κ e v • g' e) (∑ e, κ e v • g' e) =
      ∑ x, κ x v * ∑ y, (starRingEnd ℂ) (κ y v) * inner ℂ (g' y) (g' x) := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) (∑ e, κ e v • g e)
  have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (∑ e, κ e v • g' e)
  rw [← h1, ← h2, k1, k2]
  simp only [hG]

/-- The probability of an outcome set is the sum of its outcomes' probabilities. -/
theorem prob_sum_singleton [DecidableEq V] (g : E → EuclideanSpace ℂ Z) :
    prob κ S g = ∑ v ∈ S, prob κ {v} g := by
  rw [prob_eq_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [prob_eq_sum, Finset.sum_singleton]

/-- The state of a weighted family of oracles is the weighted sum of their states. -/
theorem outOn_sum (w : Ω → ℝ) (h : Ω → E → EuclideanSpace ℂ Z) :
    outOn κ S (fun e ↦ ∑ ω, (w ω : ℂ) • h ω e) = ∑ ω, (w ω : ℂ) • outOn κ S (h ω) := by
  ext p
  by_cases hp : p.1 ∈ S
  · simp only [outOn, hp, ite_true, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  · simp [outOn, hp]

end Linear

section Parseval

variable [DecidableEq E]

/-- **Parseval.**  A transform with orthogonal columns of squared norm `c` scales the squared norm
of the state by `c`. -/
theorem norm_out_sq {κ : E → V → ℂ} {c : ℝ} (hκ : Orthogonal κ c) (g : E → EuclideanSpace ℂ Z) :
    ‖out κ g‖ ^ 2 = c * ∑ e, ‖g e‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [EuclideanSpace.norm_sq_eq]
  simp only [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  have hsq : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * (starRingEnd ℂ) w := fun w ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp only [hsq, out, Fintype.sum_prod_type, map_sum, map_mul]
  -- Σ_v Σ_z (Σ_e κ e v g e z)(Σ_e' conj(κ e' v) conj(g e' z))
  calc ∑ v, ∑ z, (∑ e, κ e v * g e z) * ∑ e', (starRingEnd ℂ) (κ e' v) * (starRingEnd ℂ) (g e' z)
      = ∑ z, ∑ a, ∑ b, (∑ v, κ b v * (starRingEnd ℂ) (κ a v)) *
          (g b z * (starRingEnd ℂ) (g a z)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        ring
    _ = ∑ z, ∑ a, (c : ℂ) * (g a z * (starRingEnd ℂ) (g a z)) := by
        refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [hκ _ a, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq']
        simp
    _ = (c : ℂ) * ∑ e, ∑ z, g e z * (starRingEnd ℂ) (g e z) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.mul_sum]

theorem norm_out_le {κ : E → V → ℂ} {c : ℝ} (hκ : Orthogonal κ c) (hc : 0 ≤ c)
    (g : E → EuclideanSpace ℂ Z) (b : ℝ) (hb : ∑ e, ‖g e‖ ^ 2 ≤ b) :
    ‖out κ g‖ ≤ Real.sqrt (c * b) := by
  rw [← Real.sqrt_sq (norm_nonneg (out κ g)), norm_out_sq hκ]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb hc)

end Parseval

section Bounds

variable [DecidableEq E] {κ : E → V → ℂ} {c : ℝ} (S : Finset V) [DecidablePred (· ∈ S)]

omit [DecidableEq E] in
/-- The ideal and an approximate oracle: the part on `S` of the approximate state is at least the
ideal one's less the distance of the two states. -/
theorem norm_outOn_ge (g h : E → EuclideanSpace ℂ Z) :
    ‖outOn κ S g‖ - ‖out κ (g - h)‖ ≤ ‖outOn κ S h‖ := by
  have h1 : outOn κ S g = outOn κ S h + outOn κ S (g - h) := by rw [outOn_sub]; abel
  have h2 : ‖outOn κ S g‖ ≤ ‖outOn κ S h‖ + ‖outOn κ S (g - h)‖ := by
    rw [h1]; exact norm_add_le _ _
  have h3 := norm_outOn_le κ S (g - h)
  linarith

/-- **One approximate oracle.**  If `h` agrees with the ideal `g` outside the inputs of `B`, and
every work state has norm at most one, the outcome lies in `S` with probability whose square root
is at least the ideal one's less `2·√(c·|B|)`. -/
theorem sqrt_prob_agree (hκ : Orthogonal κ c) (hc : 0 ≤ c) (g h : E → EuclideanSpace ℂ Z)
    (B : Finset E) (hagree : ∀ e ∉ B, g e = h e) (hg : ∀ e, ‖g e‖ ≤ 1) (hh : ∀ e, ‖h e‖ ≤ 1) :
    Real.sqrt (prob κ S g) - 2 * Real.sqrt (c * B.card) ≤ Real.sqrt (prob κ S h) := by
  rw [sqrt_prob, sqrt_prob]
  have hdist : ∑ e, ‖(g - h) e‖ ^ 2 ≤ 4 * B.card := by
    calc ∑ e, ‖(g - h) e‖ ^ 2 = ∑ e ∈ B, ‖(g - h) e‖ ^ 2 := by
          symm
          apply Finset.sum_subset (Finset.subset_univ B)
          intro e _ he
          simp [hagree e he]
      _ ≤ ∑ _e ∈ B, (4 : ℝ) := by
          apply Finset.sum_le_sum
          intro e _
          have : ‖(g - h) e‖ ≤ 2 := by
            calc ‖(g - h) e‖ = ‖g e - h e‖ := rfl
              _ ≤ ‖g e‖ + ‖h e‖ := norm_sub_le _ _
              _ ≤ 2 := by linarith [hg e, hh e]
          nlinarith [norm_nonneg ((g - h) e)]
      _ = 4 * B.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hd := norm_out_le hκ hc (g - h) _ hdist
  have h2 : Real.sqrt (c * (4 * B.card)) = 2 * Real.sqrt (c * B.card) := by
    rw [show c * (4 * (B.card : ℝ)) = 2 ^ 2 * (c * B.card) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have := norm_outOn_ge (κ := κ) S g h
  linarith

/-- **Random masks.**  Approximate oracles `h ω` are drawn with weights `w ω`.  Each agrees with
the ideal `g` outside its failing inputs `B ω`, and every input fails with probability at most `p`
over the draw.  Then the expected probability that the outcome lies in `S` is at least
`(max 0 (√P − 2·p·√(c·|E|)))²`, `P` the ideal probability. -/
theorem expected_prob (hκ : Orthogonal κ c) (hc : 0 ≤ c) (g : E → EuclideanSpace ℂ Z)
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (h : Ω → E → EuclideanSpace ℂ Z) (B : Ω → Finset E)
    (hagree : ∀ ω, ∀ e ∉ B ω, g e = h ω e) (hg : ∀ e, ‖g e‖ ≤ 1) (hh : ∀ ω e, ‖h ω e‖ ≤ 1)
    (p : ℝ) (hp : ∀ e, ∑ ω, w ω * (if e ∈ B ω then 1 else 0) ≤ p) :
    (max 0 (Real.sqrt (prob κ S g) - 2 * p * Real.sqrt (c * Fintype.card E))) ^ 2 ≤
      ∑ ω, w ω * prob κ S (h ω) := by
  classical
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · -- no input: the ideal probability is zero
    have hzero : outOn κ S g = 0 := by
      ext q
      by_cases hq : q.1 ∈ S <;> simp [outOn]
    have hcard : (Fintype.card E : ℝ) = 0 := by simp
    rw [sqrt_prob, hzero, hcard]
    simp only [norm_zero, mul_zero, Real.sqrt_zero, sub_zero, max_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hw0 ω) (prob_nonneg κ S (h ω))
  have hp0 : 0 ≤ p :=
    le_trans (Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hw0 ω) (by split_ifs <;> norm_num)) (hp e₀)
  -- the average of the approximate oracles
  set hbar : E → EuclideanSpace ℂ Z := fun e ↦ ∑ ω, (w ω : ℂ) • h ω e with hbar_def
  -- Jensen: the squared norm of the average is at most the average of the squared norms
  have hjensen : ‖outOn κ S hbar‖ ^ 2 ≤ ∑ ω, w ω * prob κ S (h ω) := by
    rw [hbar_def, outOn_sum]
    have hnorm : ‖∑ ω, (w ω : ℂ) • outOn κ S (h ω)‖ ≤ ∑ ω, w ω * ‖outOn κ S (h ω)‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun ω _ ↦ ?_))
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw0 ω)]
    have hconv := (convexOn_pow 2).map_sum_le (t := Finset.univ) (w := w)
      (p := fun ω ↦ ‖outOn κ S (h ω)‖) (fun ω _ ↦ hw0 ω) hw1
      (fun ω _ ↦ Set.mem_Ici.mpr (norm_nonneg _))
    simp only [smul_eq_mul] at hconv
    calc ‖∑ ω, (w ω : ℂ) • outOn κ S (h ω)‖ ^ 2 ≤ (∑ ω, w ω * ‖outOn κ S (h ω)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ ∑ ω, w ω * ‖outOn κ S (h ω)‖ ^ 2 := hconv
      _ = ∑ ω, w ω * prob κ S (h ω) := rfl
  -- every input's averaged work state is within `2p` of the ideal one
  have hclose : ∀ e, ‖(g - hbar) e‖ ≤ 2 * p := by
    intro e
    have hsplit : (g - hbar) e = ∑ ω, (w ω : ℂ) • (g e - h ω e) := by
      simp only [Pi.sub_apply, hbar_def, smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]
    rw [hsplit]
    calc ‖∑ ω, (w ω : ℂ) • (g e - h ω e)‖ ≤ ∑ ω, w ω * ‖g e - h ω e‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun ω _ ↦ ?_))
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw0 ω)]
      _ ≤ ∑ ω, w ω * (2 * (if e ∈ B ω then 1 else 0)) := by
          apply Finset.sum_le_sum
          intro ω _
          apply mul_le_mul_of_nonneg_left _ (hw0 ω)
          by_cases he : e ∈ B ω
          · rw [ite_eq_left he]
            calc ‖g e - h ω e‖ ≤ ‖g e‖ + ‖h ω e‖ := norm_sub_le _ _
              _ ≤ 2 * 1 := by linarith [hg e, hh ω e]
          · rw [ite_eq_right he, hagree ω e he]; simp
      _ = 2 * ∑ ω, w ω * (if e ∈ B ω then 1 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          ring
      _ ≤ 2 * p := by linarith [hp e]
  have hdist : ∑ e, ‖(g - hbar) e‖ ^ 2 ≤ (2 * p) ^ 2 * Fintype.card E := by
    calc ∑ e, ‖(g - hbar) e‖ ^ 2 ≤ ∑ _e : E, (2 * p) ^ 2 := by
          apply Finset.sum_le_sum
          intro e _
          exact pow_le_pow_left₀ (norm_nonneg _) (hclose e) 2
      _ = (2 * p) ^ 2 * Fintype.card E := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hd := norm_out_le hκ hc (g - hbar) _ hdist
  have h2 : Real.sqrt (c * ((2 * p) ^ 2 * Fintype.card E)) =
      2 * p * Real.sqrt (c * Fintype.card E) := by
    rw [show c * ((2 * p) ^ 2 * (Fintype.card E : ℝ)) = (2 * p) ^ 2 * (c * Fintype.card E) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hge := norm_outOn_ge (κ := κ) S g hbar
  rw [sqrt_prob]
  have hmax : max 0 (‖outOn κ S g‖ - 2 * p * Real.sqrt (c * Fintype.card E)) ≤ ‖outOn κ S hbar‖ :=
    max_le (norm_nonneg _) (by linarith)
  calc (max 0 (‖outOn κ S g‖ - 2 * p * Real.sqrt (c * Fintype.card E))) ^ 2
      ≤ ‖outOn κ S hbar‖ ^ 2 := pow_le_pow_left₀ (le_max_left _ _) hmax 2
    _ ≤ ∑ ω, w ω * prob κ S (h ω) := hjensen

end Bounds

#verify_clean prob_eq_sum
#verify_clean prob_contraction
#verify_clean prob_congr_gram
#verify_clean prob_sum_singleton
#verify_clean norm_out_sq
#verify_clean sqrt_prob_agree
#verify_clean expected_prob

end FormalRV.Audit.IonQ.Success
