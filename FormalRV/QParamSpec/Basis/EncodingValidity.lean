import FormalRV.QParamSpec.Basis.Coset.CosetPrepBasis
import FormalRV.QParamSpec.Basis.Arithmetic.RunwayAddBasis

/-!
# Finite coset encoding validity

The existing coset circuit prepares words modulo `2^bits`. The condition
`N * 2^cm ≤ 2^bits` ensures that every term for every residue offset below `N` fits
without wrapping. Consequently distinct residues have disjoint computational supports.
These lemmas refine the existing circuit action; they introduce no new semantics.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisEncodingValidity

open FormalRV.QParamSpec.BasisCosetPrep
open FormalRV.QParamSpec.BasisMulConst
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisRunwayAdd

/-- Every term in a finite coset fits when the register has room for all residues. -/
theorem coset_term_lt (bits cm N offset j : Nat)
    (hfit : N * 2 ^ cm ≤ 2 ^ bits) (hoff : offset < N) (hj : j < 2 ^ cm) :
    offset + j * N < 2 ^ bits := by
  have hm := Nat.mul_le_mul_left N (show j + 1 ≤ 2 ^ cm by omega)
  nlinarith

/-- The no-wrap encoding retains its ordinary residue modulo `N`. -/
theorem coset_term_residue (bits cm N offset j : Nat)
    (hfit : N * 2 ^ cm ≤ 2 ^ bits) (hoff : offset < N) (hj : j < 2 ^ cm) :
    ((offset + j * N) % 2 ^ bits) % N = offset := by
  rw [Nat.mod_eq_of_lt (coset_term_lt bits cm N offset j hfit hoff hj)]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hoff]

/-- Equal encoded basis words have equal logical residues under the finite-size condition. -/
theorem coset_offsets_eq_of_term_eq (bits cm N offset₁ offset₂ i j : Nat)
    (hfit : N * 2 ^ cm ≤ 2 ^ bits) (h₁ : offset₁ < N) (h₂ : offset₂ < N)
    (hi : i < 2 ^ cm) (hj : j < 2 ^ cm)
    (heq : (offset₁ + i * N) % 2 ^ bits = (offset₂ + j * N) % 2 ^ bits) :
    offset₁ = offset₂ := by
  simpa only [coset_term_residue bits cm N offset₁ i hfit h₁ hi,
    coset_term_residue bits cm N offset₂ j hfit h₂ hj] using!
      congrArg (fun v ↦ v % N) heq

/-- The validity condition rules out full padding for every nontrivial modulus. -/
theorem coset_padding_lt (bits cm N : Nat) (hN : 1 < N)
    (hfit : N * 2 ^ cm ≤ 2 ^ bits) : cm < bits := by
  by_contra h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show bits ≤ cm by omega)
  have hpos : 0 < 2 ^ cm := by positivity
  nlinarith

/-- The actual existing coset circuit has an unwrapped output under the validity condition. -/
theorem cosetGate_term_unwrapped (bits cm N Ninv offset regBase accBase addBase j : Nat)
    (hcmb : cm ≤ bits) (hoff : offset < N) (hN : N < 2 ^ bits)
    (hinv : N * Ninv % 2 ^ bits = 1) (hNi : Ninv < 2 ^ bits)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hj : j < 2 ^ cm) (hfit : N * 2 ^ cm ≤ 2 ^ bits) :
    FormalRV.Arithmetic.Gate.applyNat
        (cosetGate bits cm N Ninv offset regBase accBase addBase)
        (FormalRV.QParam.Ex1.bandAssign regBase cm j) =
      mcEnc bits regBase accBase addBase (offset + j * N) := by
  rw [cosetGate_term bits cm N Ninv offset regBase accBase addBase j hcmb hoff hN
    hinv hNi hsrc hv hj,
    Nat.mod_eq_of_lt (coset_term_lt bits cm N offset j hfit hoff hj)]

/-- Even a nonwrapping contiguous coset term does not directly encode runway pieces.
At `bits=5`, `cm=1`, `N=15`, the actual residue-one term is 16. Reading the existing
four-bit physical pieces with logical radix eight instead gives eight. This is an
explicit sum of existing register decoders, not a newly postulated encoding semantics. -/
theorem contiguous_coset_is_not_runway_encoded :
    15 * 2 ^ 1 ≤ (2 ^ 5 : Nat) ∧
      (let f := FormalRV.Arithmetic.Gate.applyNat (cosetGate 5 1 15 15 1 0 18 23)
        (FormalRV.QParam.Ex1.bandAssign 0 1 1)
       FormalRV.Arithmetic.decodeReg (fun i ↦ raAcc 0 4 0 + i) 4 f +
         2 ^ 3 * FormalRV.Arithmetic.decodeReg (fun i ↦ raAcc 0 4 1 + i) 4 f) = 8 ∧
      (8 : Nat) % 15 ≠ 1 := by
  refine ⟨by decide, ?_, by decide⟩
  dsimp only
  rw [cosetGate_term_unwrapped 5 1 15 15 1 0 18 23 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]
  decide

/-- The existing two-piece adder discards a carry with no runway slack: `3 + 1` becomes
zero in its four accumulator bits. The corresponding sum modulo five is four. -/
theorem runway_no_slack_drops_carry :
    let f := fun w ↦ decide (w = 0 ∨ w = 1 ∨ w = 4)
    FormalRV.Arithmetic.decodeReg (fun i ↦ i) 4 f = 3 ∧
      FormalRV.Arithmetic.decodeReg (fun i ↦ raAdd 0 2 2 0 + i) 2 f = 1 ∧
      f 6 = false ∧ f 9 = false ∧
      FormalRV.Arithmetic.decodeReg (fun i ↦ i) 4
        (FormalRV.Arithmetic.Gate.applyNat (ascGate (raGt 0 2 2) 2) f) = 0 ∧
      (3 + 1) % 5 = (4 : Nat) := by
  decide

#verify_clean coset_term_lt
#verify_clean coset_term_residue
#verify_clean coset_offsets_eq_of_term_eq
#verify_clean coset_padding_lt
#verify_clean cosetGate_term_unwrapped
#verify_clean contiguous_coset_is_not_runway_encoded
#verify_clean runway_no_slack_drops_carry

end FormalRV.QParamSpec.BasisEncodingValidity
