import FormalRV.QParamSpec.Basis.BandProjBasis
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail
import FormalRV.Verifier.ProofGate

/-!
# Band-readout and Fourier-normalization algebra

This module holds the shared band-readout and Fourier-normalization algebra: band projectors act on outer
products through the left label (`bandProj_mul_outerOf`, `trace_outerOf_indicator`), the band probability
of a coherent sum keeps all interference between equal physical labels (`bandReadsProb_of_sum_outer`), the
Gram sum groups into squared fibre amplitudes (`gram_eq_fibre_normSq`), and `sqrt2_half_pow_mul` combines
the uniform-input and Fourier normalization factors. The readout proof `OutcomesOrbit` keeps its own names
as wrappers around these lemmas. No new state, probability, or Fourier semantics are introduced.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisFourierReadout

open scoped BigOperators
open Matrix
open FormalRV.Framework (funbool_to_nat f_to_vec)
open FormalRV.QParamSpec.QParamSpec.Meaning (bandReadsProb bandProj)
open FormalRV.QParamSpec.BasisBandProj (bandProj_mul_f_to_vec)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircBornRail (trace_pureOf trace_outerOf_of_ne)

/-- A band projector acts on an outer product through its left basis label. -/
theorem bandProj_mul_outerOf (dim : Nat) (ws : List Nat) (bitAt : Nat → Bool) (f g : Nat → Bool)
    (hw : ∀ w ∈ ws, w < dim) :
    bandProj dim ws bitAt * outerOf dim f g
      = if (∀ p ∈ ws.zipIdx, f p.1 = bitAt p.2) then outerOf dim f g else 0 := by
  simp only [outerOf]
  rw [← Matrix.mul_assoc, bandProj_mul_f_to_vec dim ws bitAt f hw]
  split
  · rfl
  · rw [Matrix.zero_mul]

/-- The trace tests physical basis indices, allowing label functions to differ off device. -/
theorem trace_outerOf_indicator (dim : Nat) (f g : Nat → Bool) :
    Matrix.trace (outerOf dim f g)
      = if funbool_to_nat dim f = funbool_to_nat dim g then (1 : ℂ) else 0 := by
  by_cases h : funbool_to_nat dim f = funbool_to_nat dim g
  · rw [if_pos h]
    -- `f_to_vec` is DEFINED through `funbool_to_nat` (see `FormalRV.Framework.f_to_vec_congr`'s own proof), so
    --   equal indices give equal vectors by unfolding — no basis-equiv lemma needed, and in
    --   particular not `f_to_vec_eq_basis_funboolEquiv`, which is OUTSIDE this lane's closure.
    have hv : f_to_vec dim g = f_to_vec dim f := by
      unfold FormalRV.Framework.f_to_vec; rw [h]
    show Matrix.trace (f_to_vec dim f * (f_to_vec dim g)ᴴ) = 1
    rw [hv]
    exact trace_pureOf dim f
  · rw [if_neg h]
    exact trace_outerOf_of_ne dim f g h

/-- The existing band probability of a coherent sum retains all interference between
equal physical labels. -/
theorem bandReadsProb_of_sum_outer {ι : Type*}
    (dim : Nat) (ws : List Nat) (v : Nat) (T : Finset ι)
    (coeff : ι → ℂ) (bas : ι → Nat → Bool)
    (hw : ∀ w ∈ ws, w < dim) :
    bandReadsProb dim ws v
        ((∑ t ∈ T, coeff t • f_to_vec dim (bas t))
          * (∑ t ∈ T, coeff t • f_to_vec dim (bas t))ᴴ)
      = ∑ t ∈ T, ∑ t' ∈ T,
          (if (∀ p ∈ ws.zipIdx, bas t p.1 = Nat.testBit v p.2)
                ∧ funbool_to_nat dim (bas t) = funbool_to_nat dim (bas t')
            then coeff t * (starRingEnd ℂ) (coeff t') else 0) := by
  -- `Matrix.conjTranspose_smul` emits `star c`, the `outcomes` lane (and `Complex.mul_conj`)
  --   speak `starRingEnd ℂ`.  `starRingEnd_apply` is `rfl`, but converting ONCE here beats
  --   relying on `rw`'s closing `rfl` to see through the `DFunLike.coe`.
  --   NO `classical`: it would make `if_pos` below synthesise `Classical.propDecidable` and
  --   then `kabstract` could not match the goal's `List.decidableBAll`.
  simp only [starRingEnd_apply]
  -- (A) `|ψ⟩⟨ψ|` IS a double sum of outer products.
  -- `Matrix.sum_mul` / `Matrix.mul_sum` are `protected`; the qualified names are mandatory.
  have hexp : (∑ t ∈ T, coeff t • f_to_vec dim (bas t))
        * (∑ t ∈ T, coeff t • f_to_vec dim (bas t))ᴴ
      = ∑ t ∈ T, ∑ t' ∈ T,
          (coeff t * star (coeff t')) • outerOf dim (bas t) (bas t') := by
    simp only [outerOf]
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  -- (B) ONE term: the band projector reads the LEFT label, the trace reads BOTH indices.
  have hterm : ∀ t t' : ι,
      Matrix.trace (bandProj dim ws (fun j => Nat.testBit v j)
          * ((coeff t * star (coeff t')) • outerOf dim (bas t) (bas t')))
        = if (∀ p ∈ ws.zipIdx, bas t p.1 = Nat.testBit v p.2)
              ∧ funbool_to_nat dim (bas t) = funbool_to_nat dim (bas t')
          then coeff t * star (coeff t') else 0 := by
    intro t t'
    -- ASCRIBED, not `rw`-ed raw: instantiating `bitAt := fun j => Nat.testBit v j` leaves a
    --   β-redex `(fun j => Nat.testBit v j) p.2` inside the `if`'s condition AND inside its
    --   `Decidable` instance.  The ascription forces the check against the β-reduced form and
    --   pins the instance to the one this file's own statement infers.
    have hproj : bandProj dim ws (fun j => Nat.testBit v j) * outerOf dim (bas t) (bas t')
        = if (∀ p ∈ ws.zipIdx, bas t p.1 = Nat.testBit v p.2)
          then outerOf dim (bas t) (bas t') else 0 :=
      bandProj_mul_outerOf dim ws (fun j => Nat.testBit v j) (bas t) (bas t') hw
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hproj]
    by_cases hA : ∀ p ∈ ws.zipIdx, bas t p.1 = Nat.testBit v p.2
    · rw [if_pos hA, trace_outerOf_indicator]
      by_cases hB : funbool_to_nat dim (bas t) = funbool_to_nat dim (bas t')
      · rw [if_pos hB, if_pos (And.intro hA hB), mul_one]
      · have hnAB : ¬ ((∀ p ∈ ws.zipIdx, bas t p.1 = Nat.testBit v p.2)
              ∧ funbool_to_nat dim (bas t) = funbool_to_nat dim (bas t')) := fun h => hB h.2
        rw [if_neg hB, if_neg hnAB, mul_zero]
    · have hnAB : ¬ ((∀ p ∈ ws.zipIdx, bas t p.1 = Nat.testBit v p.2)
            ∧ funbool_to_nat dim (bas t) = funbool_to_nat dim (bas t')) := fun h => hA h.1
      rw [if_neg hA, Matrix.trace_zero, mul_zero, if_neg hnAB]
  -- (C) assemble: project through the double sum, then take the trace through it.
  unfold bandReadsProb
  rw [hexp, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun t' _ => hterm t t'

/-- The finite Gram sum groups into squared fibre amplitudes over an injective
representative family. -/
theorem gram_eq_fibre_normSq {ι : Type} (S : Finset ι) (cf : ι → ℂ) (val : ι → Nat)
    (r : Nat) (g : Nat → Nat)
    (hrep : ∀ a ∈ S, ∃ w : Fin r, g w.val = val a)
    (hinj : ∀ w w' : Fin r, g w.val = g w'.val → w = w') :
    ∑ a ∈ S, ∑ b ∈ S, (cf a * star (cf b)) * (if val a = val b then (1 : ℂ) else 0)
      = ∑ w : Fin r,
          ((Complex.normSq
              (∑ a ∈ S, (if val a = g w.val then (1 : ℂ) else 0) * cf a) : ℝ) : ℂ) := by
  -- (1)  each `w` term, expanded into a double sum
  have expand : ∀ w : Fin r,
      ((Complex.normSq (∑ a ∈ S, (if val a = g w.val then (1 : ℂ) else 0) * cf a) : ℝ) : ℂ)
      = ∑ a ∈ S, ∑ b ∈ S, (cf a * star (cf b))
          * ((if val a = g w.val then (1 : ℂ) else 0)
              * (if val b = g w.val then (1 : ℂ) else 0)) := by
    intro w
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    have hcj : starRingEnd ℂ ((if val b = g w.val then (1 : ℂ) else 0) * cf b)
        = (if val b = g w.val then (1 : ℂ) else 0) * star (cf b) := by
      rw [map_mul, starRingEnd_apply, starRingEnd_apply]
      by_cases hB : val b = g w.val
      · rw [if_pos hB, star_one]
      · rw [if_neg hB, star_zero]
    rw [hcj]
    ring
  -- (2)  the `w`-sum of the two indicators is the "same value" indicator — EXISTENCE gives the
  --      surviving term, INJECTIVITY kills the rest, and together they give exactly `1`.
  have count : ∀ a ∈ S, ∀ b ∈ S,
      (∑ w : Fin r, (if val a = g w.val then (1 : ℂ) else 0)
          * (if val b = g w.val then (1 : ℂ) else 0))
        = if val a = val b then (1 : ℂ) else 0 := by
    intro a ha b hb
    by_cases hab : val a = val b
    · obtain ⟨w0, hw0⟩ := hrep a ha
      rw [if_pos hab]
      refine (Finset.sum_eq_single_of_mem w0 (Finset.mem_univ w0) ?_).trans ?_
      · intro w _ hw
        have hne : ¬ (val a = g w.val) := fun hc => hw (hinj w w0 (hc.symm.trans hw0.symm))
        rw [if_neg hne, zero_mul]
      · rw [if_pos hw0.symm, if_pos (show val b = g w0.val from by rw [← hab]; exact hw0.symm),
          one_mul]
    · -- the RHS is still an `ite`; `sum_eq_zero` cannot match it until `hab` collapses it,
      --   which is why the instance metavariable was stuck.
      rw [if_neg hab]
      refine Finset.sum_eq_zero (fun w _ => ?_)
      by_cases hA : val a = g w.val
      · have hB : ¬ (val b = g w.val) := fun hc => hab (hA.trans hc.symm)
        rw [if_neg hB, mul_zero]
      · rw [if_neg hA, zero_mul]
  -- (3)  assemble: expand, swap the `w` sum inwards, and count.
  symm
  rw [Finset.sum_congr rfl (fun w (_ : w ∈ (Finset.univ : Finset (Fin r))) => expand w),
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [← Finset.mul_sum, count a ha b hb]

/-- The uniform input and Fourier normalization factors multiply to the reciprocal
register size. -/
theorem sqrt2_half_pow_mul (m : Nat) :
    ((Real.sqrt 2 / 2 : ℂ)) ^ m * ((Real.sqrt 2 / 2 : ℂ)) ^ m = 1 / (2 ^ m : ℂ) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  have h1 : ((Real.sqrt 2 / 2 : ℂ)) * ((Real.sqrt 2 / 2 : ℂ)) = 1 / 2 := by
    rw [div_mul_div_comm, hs]
    norm_num
  rw [← mul_pow, h1, div_pow, one_pow]

#verify_clean bandProj_mul_outerOf
#verify_clean trace_outerOf_indicator
#verify_clean bandReadsProb_of_sum_outer
#verify_clean gram_eq_fibre_normSq
#verify_clean sqrt2_half_pow_mul

end FormalRV.QParamSpec.BasisFourierReadout
