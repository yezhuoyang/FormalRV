import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedSupport
import FormalRV.QParamSpec.Basis.Probability.UniformSupport

/-!
# Normalization of the explicit two-coset family

This module proves that the explicit two-coset family has exactly the uniform coefficients and unit
norm the arithmetic budget uses (`two_coset_amplitude_weight`), and that its basis labels
`twoCosetBasis` are distinct (`two_coset_index_injective`). Source seeds are kept in the
intermediate target residues, and no circuit-output distribution is a premise.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareLoadedNormalization

open scoped BigOperators Classical
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisUniformSupport
open FormalRV.Audit.GidneyEkera2021.HoareLoadedSupport
open FormalRV.Audit.GidneyEkera2021.HoareLoadedArithmetic (loadedAddAction)

/-- The two uniform coset factors and Hadamard factors give exactly one divided
by the full physical support cardinality as their squared amplitude. -/
theorem two_coset_amplitude_weight (cm expBits : Nat) :
    Complex.normSq ((1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ expBits) =
      1 / (((2 ^ expBits * 2 ^ cm) * 2 ^ cm : Nat) : ℝ) := by
  have hhalf : Complex.normSq (Real.sqrt 2 / 2 : ℂ) = 1 / 2 := by
    rw [Complex.normSq_div, Complex.normSq_ofReal]
    norm_num [Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  rw [map_mul, Complex.normSq_div, map_one, map_pow, hhalf, Complex.normSq_natCast]
  push_cast
  rw [div_pow, one_pow]
  field_simp

section Family

variable (dim bits cm N sourceBase targetBase EW expBits : Nat)
  (bg : Nat → Bool) (sourceResidue : Fin (2 ^ expBits) → Nat)
  (targetResidue : (Fin (2 ^ expBits) × Fin (2 ^ cm)) → Nat)
  (hsep : sourceBase + bits ≤ targetBase ∨ targetBase + bits ≤ sourceBase)
  (hSE : sourceBase + bits ≤ EW) (hTE : targetBase + bits ≤ EW)
  (hfit : EW + expBits ≤ dim) (hcap : N * 2 ^ cm ≤ 2 ^ bits)
  (hsource : ∀ e, sourceResidue e < N) (htarget : ∀ a, targetResidue a < N)

/-- Both source and target seed coordinates occur in the existing physical basis
writes. The exponent coordinate is the physical packed word, without a new encoding. -/
def twoCosetBasis (a : (Fin (2 ^ expBits) × Fin (2 ^ cm)) × Fin (2 ^ cm)) : Nat → Bool :=
  writeBits (strideWires targetBase 1 bits) (targetResidue a.1 + a.2.val * N)
    (writeBits (strideWires sourceBase 1 bits) (sourceResidue a.1.1 + a.1.2.val * N)
      (writeBits (strideWires EW 1 expBits) a.1.1.val bg))

include hsep hSE hTE hfit hcap hsource htarget

/-- The concrete two-coset family has distinct on-device basis labels. -/
theorem two_coset_index_injective :
    Function.Injective (fun a ↦ funbool_to_nat dim
      (twoCosetBasis bits cm N sourceBase targetBase EW expBits bg sourceResidue targetResidue
      a)) := by
  intro a b hab
  exact two_coset_family_injective dim bits cm N sourceBase targetBase EW expBits bg
    sourceResidue targetResidue hsep hSE hTE hfit hcap hsource htarget (Fin.ext hab)

end Family

#verify_clean two_coset_amplitude_weight
#verify_clean two_coset_index_injective

end FormalRV.Audit.GidneyEkera2021.HoareLoadedNormalization
