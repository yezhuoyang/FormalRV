import FormalRV.Compile.Execution.Preparation.PreparationExecution
import FormalRV.Compile.Code.ExactCodeEncoder

/-!
# Normalization and code-space properties of preparation states

This module proves normalization and code-space properties of the concrete preparation states. The logical T,
Y and CCZ vectors are normalized (`ket_normalized`), and isometric encoding preserves the normalization
(`encoded_normalized`). An accepted finite encoder certificate then gives the port encoder `portEncoder` and
the block carrier `encodedCarrier`, with normalization and every declared stabilizer equation for the encoded
T/Y carrier (`portEncoder_isometry`, `portEncoder_stabilizer`, `encodedCarrier_normalized`,
`encodedCarrier_respects`).
-/

namespace FormalRV.Compile.PreparationStates

open FormalRV.QParamPPM
open FormalRV.Compile.PreparationExecution
open FormalRV.Compile.CodeInterpretation
open FormalRV.Compile.SignedPauliMatrix
open FormalRV.QParamQEC.Syntax
open Matrix Complex
open scoped BigOperators Kronecker

theorem exp_phase_unit (θ : ℝ) :
    Complex.exp (I * θ) * star (Complex.exp (I * θ)) = 1 := by
  change Complex.exp (I * θ) * (starRingEnd ℂ) (Complex.exp (I * θ)) = 1
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have hz : I * (θ : ℂ) + (starRingEnd ℂ) (I * (θ : ℂ)) = 0 := by simp
  rw [hz, Complex.exp_zero]

theorem normalized_phases (n : Nat) (hn : 0 < n) (phase : Fin n → ℂ)
    (hp : ∀ i, phase i * star (phase i) = 1) :
    ∑ i, (phase i / (Real.sqrt n : ℂ)) * star (phase i / (Real.sqrt n : ℂ)) = 1 := by
  have hsquare : (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) = n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [star_div₀, show star (Real.sqrt n : ℂ) = (Real.sqrt n : ℂ) by simp,
    div_mul_div_comm, hp, hsquare,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simpa only [one_div] using! mul_inv_cancel₀ hn'

/-- All three named resource states have unit norm, including the entangled CCZ state. -/
theorem ket_normalized (species : MagicSpecies) :
    ∑ i, ket species i * star (ket species i) = 1 := by
  cases species with
  | tState =>
      change (∑ i : Fin 2, FormalRV.Framework.MagicStateTeleport.tKet i 0 *
        star (FormalRV.Framework.MagicStateTeleport.tKet i 0)) = 1
      have hphase : ∀ i : Fin 2,
          (![1, FormalRV.Framework.EightTToCCZ.ω] i) *
            star (![1, FormalRV.Framework.EightTToCCZ.ω] i) = 1 := by
        intro i
        fin_cases i
        · simp
        · simpa [FormalRV.Framework.EightTToCCZ.ω] using! exp_phase_unit (Real.pi / 4)
      simpa [ket, arity, FormalRV.Framework.MagicStateTeleport.tKet,
        Fin.sum_univ_two] using! normalized_phases 2 (by decide) _ hphase
  | yState =>
      change (∑ i : Fin 2, FormalRV.QParamPPM.QuarterRotChannel.yKet i 0 *
        star (FormalRV.QParamPPM.QuarterRotChannel.yKet i 0)) = 1
      have hphase : ∀ i : Fin 2, (![1, I] i) * star (![1, I] i) = 1 := by
        intro i
        fin_cases i <;> simp
      simpa [ket, arity, FormalRV.QParamPPM.QuarterRotChannel.yKet,
        Fin.sum_univ_two] using! normalized_phases 2 (by decide) _ hphase
  | cczState =>
      exact normalized_phases 8 (by decide) (fun i ↦ if i.val = 7 then -1 else 1)
        (by intro i; dsimp only; split <;> simp)

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]

/-- Isometric encoding preserves the full ket normalization, with no basis-state restriction. -/
theorem encoded_normalized (E : Matrix p q ℂ) (hE : E.conjTranspose * E = 1)
    (ψ : q → ℂ) (hψ : ∑ i, ψ i * star (ψ i) = 1) :
    ∑ i, (E.mulVec ψ) i * star ((E.mulVec ψ) i) = 1 := by
  change (E *ᵥ ψ) ⬝ᵥ star (E *ᵥ ψ) = 1
  rw [dotProduct_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hE, Matrix.one_mulVec, dotProduct_comm]
  exact hψ

/-- A fixed encoded ket makes every reset Kraus operator's output satisfy the check. -/
theorem resetKraus_fixed {s : Type*} [Fintype s] [DecidableEq s] [DecidableEq p]
    (S : Matrix p p ℂ) (ψ : p → ℂ) (h : S.mulVec ψ = ψ) (old : p) :
    ((1 : Matrix s s ℂ) ⊗ₖ S) * resetKraus ψ old = resetKraus ψ old := by
  ext i j
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, resetKraus, ite_mul, mul_ite, ite_and]
  by_cases hs : i = j
  · subst j
    simp only [↓reduceIte, one_mul, Finset.sum_ite_irrel, mul_zero, Finset.sum_const_zero]
    by_cases ho : b = old
    · simp only [ho, ↓reduceIte]
      simpa [Matrix.mulVec, dotProduct] using! congrFun h a
    · simp [ho]
  · simp [hs]

#verify_clean exp_phase_unit
#verify_clean normalized_phases
#verify_clean ket_normalized
#verify_clean encoded_normalized
#verify_clean resetKraus_fixed

variable {code : CodeBlock}

/-- Select computational logical columns of a checked encoder. For a single T/Y port, the
remaining logical qubits can be fixed to zero by selecting columns 0 and 1. -/
noncomputable def portEncoder (certificate : ExactCodeEncoder.Certificate code)
    (slot : Fin (2 ^ arity species) ↪ Fin (2 ^ code.k)) :
    Matrix (Fin (2 ^ code.n)) (Fin (2 ^ arity species)) ℂ :=
  certificate.matrix.submatrix id slot

theorem portEncoder_isometry (certificate : ExactCodeEncoder.Certificate code)
    (slot : Fin (2 ^ arity species) ↪ Fin (2 ^ code.k)) :
    (portEncoder certificate slot).conjTranspose * portEncoder certificate slot = 1 := by
  change certificate.matrix.conjTranspose.submatrix slot (Equiv.refl _) *
    certificate.matrix.submatrix (Equiv.refl _) slot = 1
  rw [Matrix.submatrix_mul_equiv, certificate.isometry]
  ext i j
  simp [Matrix.one_apply, slot.injective.eq_iff]

theorem portEncoder_stabilizer (certificate : ExactCodeEncoder.Certificate code)
    (slot : Fin (2 ^ arity species) ↪ Fin (2 ^ code.k))
    (op : CodeOper) (hop : op ∈ code.stabs) :
    signedMatrix code.n (denseOper code.n op) * portEncoder certificate slot =
      portEncoder certificate slot := by
  have h := congrArg (fun M ↦ M.submatrix id slot) (certificate.stabilizer op hop)
  simpa only [portEncoder, ← Matrix.submatrix_mul_equiv _ _ id (Equiv.refl _) slot,
    Equiv.refl_apply, Matrix.submatrix_id_id] using! h

/-- A block carrier constructed from the checked encoder and explicit logical subspace.
This is used below for one-port T/Y delivery. Three-block CCZ transport is a distinct layout. -/
noncomputable def encodedCarrier (certificate : ExactCodeEncoder.Certificate code)
    (slot : Fin (2 ^ arity species) ↪ Fin (2 ^ code.k)) (spectators : Nat) :
    Carrier (Fin spectators × Fin (2 ^ code.n)) species :=
  ⟨spectators, 2 ^ code.n, Equiv.refl _, portEncoder certificate slot⟩

theorem encodedCarrier_normalized (certificate : ExactCodeEncoder.Certificate code)
    (slot : Fin (2 ^ arity species) ↪ Fin (2 ^ code.k)) (spectators : Nat) :
    ∑ i, (encodedCarrier certificate slot spectators).prepared i *
      star ((encodedCarrier certificate slot spectators).prepared i) = 1 :=
  encoded_normalized _ (portEncoder_isometry certificate slot) _ (ket_normalized species)

/-- Checked encoder range laws discharge the concrete Kraus obligations for every parent
stabilizer; the result does not ask the caller to prove preparation preserves a code space. -/
theorem encodedCarrier_respects (certificate : ExactCodeEncoder.Certificate code)
    (slot : Fin (2 ^ arity species) ↪ Fin (2 ^ code.k)) (spectators : Nat)
    (op : CodeOper) (hop : op ∈ code.stabs)
    (old : Fin (2 ^ code.n)) :
    Respects ((1 : Matrix (Fin spectators) (Fin spectators) ℂ) ⊗ₖ
      signedMatrix code.n (denseOper code.n op))
      ((encodedCarrier certificate slot spectators).kraus old) := by
  have hfixed : (signedMatrix code.n (denseOper code.n op)).mulVec
      ((encodedCarrier certificate slot spectators).prepared) =
      (encodedCarrier certificate slot spectators).prepared := by
    dsimp only [encodedCarrier, Carrier.prepared]
    rw [Matrix.mulVec_mulVec, portEncoder_stabilizer certificate slot op hop]
  have hleft := resetKraus_fixed (s := Fin spectators) _ _ hfixed old
  have hS := signedMatrix_hermitian code.n (denseOper code.n op) (denseOper_real code.n op)
  have hright := congrArg Matrix.conjTranspose hleft
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, hS] at hright
  exact Or.inl ⟨hleft, hright⟩

#verify_clean portEncoder_isometry
#verify_clean portEncoder_stabilizer
#verify_clean encodedCarrier_normalized
#verify_clean encodedCarrier_respects

end FormalRV.Compile.PreparationStates
