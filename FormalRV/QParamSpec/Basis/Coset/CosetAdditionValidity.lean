import FormalRV.QParamSpec.Basis.EncodingValidity
import FormalRV.QParamSpec.Basis.Arithmetic.RelocAdderBasis

/-!
# Finite coset addition preserves the logical residue

This module proves that a finite coset addition preserves the logical residue away from its final
representative (`coset_add_index_lt`, `coset_add_lt`, `coset_add_residue`, `coset_add_failure_boundary`).
The circuit theorems use the existing relocated Cuccaro adder and its proved sum action
(`relocAdder_coset_residue`, `relocAdder_encReloc`, `relocAdder_coherent_sum`): the adder's coherent
coset error is exactly its two boundary basis vectors (`coset_add_sum_boundary`,
`relocAdder_coset_boundary`), and one normalized coherent coset addition has squared L2 vector error at
most `2/2^cm` (`relocAdder_coset_squared_error`). These are basis-state arithmetic facts, not a
trace-distance or whole-program error bound.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisCosetAdditionValidity

open FormalRV.QParamSpec.BasisEncodingValidity
open FormalRV.QParamSpec.BasisRelocAdder
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Finset Matrix

/-- Adding a reduced residue can advance the finite-coset index by at most one. -/
theorem coset_add_index_lt (cm N offset addend j : Nat)
    (hoff : offset < N) (hadd : addend < N) (hj : j < 2 ^ cm - 1) :
    j + (offset + addend) / N < 2 ^ cm := by
  have hc : (offset + addend) / N < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

/-- A nonboundary representative remains inside the physical word after addition. -/
theorem coset_add_lt (bits cm N offset addend j : Nat)
    (hfit : N * 2 ^ cm ≤ 2 ^ bits) (hoff : offset < N) (hadd : addend < N)
    (hj : j < 2 ^ cm - 1) : offset + j * N + addend < 2 ^ bits := by
  have heq : offset + j * N + addend =
      (offset + addend) % N + (j + (offset + addend) / N) * N := by
    nlinarith [Nat.mod_add_div (offset + addend) N]
  rw [heq]
  exact coset_term_lt bits cm N ((offset + addend) % N)
    (j + (offset + addend) / N) hfit (Nat.mod_lt _ (by omega))
    (coset_add_index_lt cm N offset addend j hoff hadd hj)

/-- Modular word addition has the intended residue for every nonboundary coset term. -/
theorem coset_add_residue (bits cm N offset addend j : Nat)
    (hfit : N * 2 ^ cm ≤ 2 ^ bits) (hoff : offset < N) (hadd : addend < N)
    (hj : j < 2 ^ cm - 1) :
    ((offset + j * N + addend) % 2 ^ bits) % N = (offset + addend) % N := by
  rw [Nat.mod_eq_of_lt (coset_add_lt bits cm N offset addend j hfit hoff hadd hj)]
  simp [Nat.add_mod]

/-- Any representative whose residue is corrupted must be the unique final index. -/
theorem coset_add_failure_boundary (bits cm N offset addend j : Nat)
    (hfit : N * 2 ^ cm ≤ 2 ^ bits) (hoff : offset < N) (hadd : addend < N)
    (hj : j < 2 ^ cm)
    (hbad : ((offset + j * N + addend) % 2 ^ bits) % N ≠ (offset + addend) % N) :
    j = 2 ^ cm - 1 := by
  by_contra h
  exact hbad (coset_add_residue bits cm N offset addend j hfit hoff hadd (by omega))

/-- The existing source adder's actual output satisfies the same nonboundary residue law. -/
theorem relocAdder_coset_residue (bits cm N offset addend j accBase addBase : Nat)
    (f : Nat → Bool) (hv : accBase + bits ≤ addBase)
    (hclean : f (addBase + bits) = false)
    (hacc : FormalRV.Arithmetic.decodeReg (fun i ↦ accBase + i) bits f = offset + j * N)
    (harg : FormalRV.Arithmetic.decodeReg (fun i ↦ addBase + i) bits f = addend)
    (hfit : N * 2 ^ cm ≤ 2 ^ bits) (hoff : offset < N) (hadd : addend < N)
    (hj : j < 2 ^ cm - 1) :
    FormalRV.Arithmetic.decodeReg (fun i ↦ accBase + i) bits
      (FormalRV.Arithmetic.Gate.applyNat
        (FormalRV.Framework.Gate.seq (ascGate (relocMajGt bits accBase addBase) bits)
          (ascGate (relocUmaGt bits accBase addBase) bits)) f) % N =
      (offset + addend) % N := by
  rw [relocAdder_applyNat accBase addBase bits hv f,
    FormalRV.Arithmetic.relocated_sumCorrect bits accBase addBase f hv hclean, hacc, harg]
  exact coset_add_residue bits cm N offset addend j hfit hoff hadd hj

/-! The following equalities retain the phases of the coherent coset sum. -/

/-- The existing relocated adder returns exactly the encoded sum, including its frame. -/
theorem relocAdder_encReloc (bits accBase addBase x y : Nat)
    (hv : accBase + bits ≤ addBase) (hx : x < 2 ^ bits) (hy : y < 2 ^ bits) :
    FormalRV.Arithmetic.Gate.applyNat
        (Gate.seq (ascGate (relocMajGt bits accBase addBase) bits)
          (ascGate (relocUmaGt bits accBase addBase) bits))
        (encReloc bits accBase addBase x y) =
      encReloc bits accBase addBase ((x + y) % 2 ^ bits) y := by
  rw [relocAdder_applyNat accBase addBase bits hv]
  have hclean := encReloc_carry bits accBase addBase x y hv
  have hdec := encReloc_decodes bits accBase addBase x y hv hx hy
  have hsum := FormalRV.Arithmetic.relocated_sumCorrect bits accBase addBase
    (encReloc bits accBase addBase x y) hv hclean
  rw [hdec.1, hdec.2] at hsum
  have hoff (v z w : Nat) (ha : ¬ (accBase ≤ w ∧ w < accBase + bits))
      (hb : ¬ (addBase ≤ w ∧ w < addBase + bits)) :
      encReloc bits accBase addBase v z w = false := by
    unfold encReloc
    rw [writeBits_stride_off addBase 1 z bits _ w (by intro i hi he; omega),
      writeBits_stride_off accBase 1 v bits _ w (by intro i hi he; omega)]
  funext w
  by_cases ha : accBase ≤ w ∧ w < accBase + bits
  · have hi : w - accBase < bits := by omega
    have hw : w = accBase + (w - accBase) := by omega
    rw [hw, encReloc_acc _ _ _ _ _ _ hi hv]
    have ht := FormalRV.Arithmetic.BabbushQROM.decodeReg_testBit
      (fun i ↦ accBase + i) bits
      (FormalRV.Arithmetic.Gate.applyNat
        (FormalRV.Arithmetic.relocatedAdderCircuit accBase addBase bits)
        (encReloc bits accBase addBase x y)) (w - accBase) hi
    rw [hsum] at ht
    exact ht.symm
  by_cases hb : addBase ≤ w ∧ w < addBase + bits
  · have hi : w - addBase < bits := by omega
    have hw : w = addBase + (w - addBase) := by omega
    rw [hw, FormalRV.Arithmetic.relocated_addendRestored _ _ _ _ hv _ hi,
      encReloc_add _ _ _ _ _ _ hi, encReloc_add _ _ _ _ _ _ hi]
  by_cases hc : w = addBase + bits
  · subst w
    rw [FormalRV.Arithmetic.relocated_ancRestored _ _ _ _ hv hclean,
      encReloc_carry _ _ _ _ _ hv]
  have hf : FormalRV.Arithmetic.Gate.applyNat
      (FormalRV.Arithmetic.relocatedAdderCircuit accBase addBase bits)
      (encReloc bits accBase addBase x y) w = encReloc bits accBase addBase x y w := by
    by_cases hg : accBase + bits ≤ w ∧ w < addBase
    · exact FormalRV.Arithmetic.relocated_gap_frame _ _ _ _ _ hv hg.1 hg.2
    · apply FormalRV.Arithmetic.relocated_frame _ _ _ _ _ hv
      unfold FormalRV.Arithmetic.inBlock
      omega
  rw [hf, hoff x y w ha hb, hoff ((x + y) % 2 ^ bits) y w ha hb]

/-- The existing gate acts term by term on an arbitrary coherent sum of register encodings. -/
theorem relocAdder_coherent_sum (dim bits accBase addBase : Nat) (s : Finset Nat)
    (x : Nat → Nat) (y : Nat) (α : Nat → ℂ)
    (hv : accBase + bits ≤ addBase) (hdim : addBase + bits + 1 ≤ dim)
    (hx : ∀ j ∈ s, x j < 2 ^ bits) (hy : y < 2 ^ bits) :
    uc_eval (FormalRV.Arithmetic.Gate.toUCom dim
        (Gate.seq (ascGate (relocMajGt bits accBase addBase) bits)
          (ascGate (relocUmaGt bits accBase addBase) bits))) *
        (∑ j ∈ s, α j • f_to_vec dim (encReloc bits accBase addBase (x j) y)) =
      ∑ j ∈ s, α j •
        f_to_vec dim (encReloc bits accBase addBase ((x j + y) % 2 ^ bits) y) := by
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.mul_smul, FormalRV.Arithmetic.uc_eval_toUCom_acts_on_basis dim _
    (relocAdder_wellTyped dim bits accBase addBase hv hdim),
    relocAdder_encReloc bits accBase addBase (x j) y hv (hx j hj) hy]

/-- Finite coset translation differs from the reduced coset only at its two endpoints. -/
theorem coset_add_sum_boundary {β : Type*} [AddCommGroup β] (f : Nat → β)
    (bits cm N offset addend : Nat) (hfit : N * 2 ^ cm ≤ 2 ^ bits)
    (hoff : offset < N) (hadd : addend < N) :
    (∑ j ∈ range (2 ^ cm), f ((offset + j * N + addend) % 2 ^ bits)) -
        ∑ j ∈ range (2 ^ cm), f ((offset + addend) % N + j * N) =
      if offset + addend < N then 0
      else f ((offset + (2 ^ cm - 1) * N + addend) % 2 ^ bits) -
        f ((offset + addend) % N) := by
  by_cases hc : offset + addend < N
  · rw [if_pos hc]
    suffices he : (∑ j ∈ range (2 ^ cm), f ((offset + j * N + addend) % 2 ^ bits)) =
        ∑ j ∈ range (2 ^ cm), f ((offset + addend) % N + j * N) by
      rw [he, sub_self]
    apply Finset.sum_congr rfl
    intro j hj
    have hterm := coset_term_lt bits cm N (offset + addend) j hfit hc (mem_range.mp hj)
    rw [show offset + j * N + addend = offset + addend + j * N by omega,
      Nat.mod_eq_of_lt hterm, Nat.mod_eq_of_lt hc]
  · rw [if_neg hc]
    have hN : 0 < N := by omega
    have hdiv : (offset + addend) / N = 1 := by
      have hlo := Nat.div_pos (by omega : N ≤ offset + addend) hN
      have hhi : (offset + addend) / N < 2 :=
        (Nat.div_lt_iff_lt_mul hN).mpr (by omega)
      omega
    have hsplit : (offset + addend) % N + N = offset + addend := by
      simpa only [hdiv, Nat.mul_one] using Nat.mod_add_div (offset + addend) N
    have hlast : 2 ^ cm - 1 + 1 = 2 ^ cm := by have := Nat.two_pow_pos cm; omega
    have hleft := Finset.sum_range_succ
      (fun j ↦ f ((offset + j * N + addend) % 2 ^ bits)) (2 ^ cm - 1)
    have hright := Finset.sum_range_succ'
      (fun j ↦ f ((offset + addend) % N + j * N)) (2 ^ cm - 1)
    rw [hlast] at hleft hright
    simp only [Nat.zero_mul, Nat.add_zero] at hright
    rw [hleft, hright]
    have hmiddle :
        (∑ j ∈ range (2 ^ cm - 1), f ((offset + j * N + addend) % 2 ^ bits)) =
          ∑ j ∈ range (2 ^ cm - 1), f ((offset + addend) % N + (j + 1) * N) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hterm := coset_term_lt bits cm N ((offset + addend) % N) (j + 1)
        hfit (Nat.mod_lt _ hN) (by have := mem_range.mp hj; omega)
      have he : offset + j * N + addend = (offset + addend) % N + (j + 1) * N := by
        nlinarith [hsplit]
      rw [he, Nat.mod_eq_of_lt hterm]
    rw [hmiddle]
    abel

/-- The actual adder's coherent coset error is exactly its two boundary basis vectors.
This unnormalized identity retains the implemented final-word wrap and every relative phase. -/
theorem relocAdder_coset_boundary (dim bits cm N offset addend accBase addBase : Nat)
    (hv : accBase + bits ≤ addBase) (hdim : addBase + bits + 1 ≤ dim)
    (hfit : N * 2 ^ cm ≤ 2 ^ bits) (hoff : offset < N) (hadd : addend < N) :
    uc_eval (FormalRV.Arithmetic.Gate.toUCom dim
        (Gate.seq (ascGate (relocMajGt bits accBase addBase) bits)
          (ascGate (relocUmaGt bits accBase addBase) bits))) *
        (∑ j ∈ range (2 ^ cm),
          f_to_vec dim (encReloc bits accBase addBase (offset + j * N) addend)) -
        ∑ j ∈ range (2 ^ cm), f_to_vec dim
          (encReloc bits accBase addBase ((offset + addend) % N + j * N) addend) =
      if offset + addend < N then 0
      else f_to_vec dim (encReloc bits accBase addBase
          ((offset + (2 ^ cm - 1) * N + addend) % 2 ^ bits) addend) -
        f_to_vec dim (encReloc bits accBase addBase ((offset + addend) % N) addend) := by
  have hNq : N ≤ 2 ^ bits := by nlinarith [Nat.two_pow_pos cm]
  have hact := relocAdder_coherent_sum dim bits accBase addBase (range (2 ^ cm))
    (fun j ↦ offset + j * N) addend (fun _ ↦ 1) hv hdim
    (fun j hj ↦ coset_term_lt bits cm N offset j hfit hoff (mem_range.mp hj))
    (lt_of_lt_of_le hadd hNq)
  simp only [one_smul] at hact
  rw [hact]
  exact coset_add_sum_boundary (fun x ↦ f_to_vec dim (encReloc bits accBase addBase x addend))
    bits cm N offset addend hfit hoff hadd

private theorem basis_difference_normSq_le (dim : Nat) (f g : Nat → Bool) :
    (∑ i : Fin (2 ^ dim), Complex.normSq ((f_to_vec dim f - f_to_vec dim g) i 0)) ≤ 2 := by
  have hpoint (i : Fin (2 ^ dim)) :
      Complex.normSq ((f_to_vec dim f - f_to_vec dim g) i 0) ≤
        Complex.normSq (f_to_vec dim f i 0) + Complex.normSq (f_to_vec dim g i 0) := by
    simp only [Matrix.sub_apply, f_to_vec, basis_vector_apply]
    split_ifs <;> norm_num
  calc
    _ ≤ ∑ i : Fin (2 ^ dim),
        (Complex.normSq (f_to_vec dim f i 0) + Complex.normSq (f_to_vec dim g i 0)) :=
      Finset.sum_le_sum (fun i _ ↦ hpoint i)
    _ = 2 := by
      rw [Finset.sum_add_distrib, Pure_State_Vector_f_to_vec dim f,
        Pure_State_Vector_f_to_vec dim g]
      norm_num

/-- One normalized coherent coset addition has squared L2 vector error at most `2/2^cm`.
This is a local error bound, separate from any error accumulation across a program. -/
theorem relocAdder_coset_squared_error (dim bits cm N offset addend accBase addBase : Nat)
    (hv : accBase + bits ≤ addBase) (hdim : addBase + bits + 1 ≤ dim)
    (hfit : N * 2 ^ cm ≤ 2 ^ bits) (hoff : offset < N) (hadd : addend < N) :
    (∑ i : Fin (2 ^ dim), Complex.normSq
      ((uc_eval (FormalRV.Arithmetic.Gate.toUCom dim
          (Gate.seq (ascGate (relocMajGt bits accBase addBase) bits)
            (ascGate (relocUmaGt bits accBase addBase) bits))) *
          (((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ cm) : ℂ)) •
            ∑ j ∈ range (2 ^ cm),
              f_to_vec dim (encReloc bits accBase addBase (offset + j * N) addend)) -
          ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ cm) : ℂ)) •
            ∑ j ∈ range (2 ^ cm), f_to_vec dim
              (encReloc bits accBase addBase ((offset + addend) % N + j * N) addend)) i 0)) ≤
      2 / (2 : ℝ) ^ cm := by
  rw [Matrix.mul_smul, ← smul_sub,
    relocAdder_coset_boundary dim bits cm N offset addend accBase addBase hv hdim hfit hoff hadd]
  split_ifs with hc
  · simp only [smul_zero, Matrix.zero_apply, Complex.normSq_zero, Finset.sum_const_zero]
    positivity
  · simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]
    have hκ : Complex.normSq ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ cm) : ℂ)) =
        1 / (2 : ℝ) ^ cm := by
      rw [Complex.normSq_div, Complex.normSq_one, Complex.normSq_ofReal,
        Real.mul_self_sqrt (by positivity)]
    calc
      _ ≤ Complex.normSq ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ cm) : ℂ)) * 2 :=
        mul_le_mul_of_nonneg_left (basis_difference_normSq_le dim _ _) (Complex.normSq_nonneg _)
      _ = 2 / (2 : ℝ) ^ cm := by rw [hκ]; ring

#verify_clean coset_add_index_lt
#verify_clean coset_add_lt
#verify_clean coset_add_residue
#verify_clean coset_add_failure_boundary
#verify_clean relocAdder_coset_residue
#verify_clean relocAdder_encReloc
#verify_clean relocAdder_coherent_sum
#verify_clean coset_add_sum_boundary
#verify_clean relocAdder_coset_boundary
#verify_clean relocAdder_coset_squared_error

end FormalRV.QParamSpec.BasisCosetAdditionValidity
