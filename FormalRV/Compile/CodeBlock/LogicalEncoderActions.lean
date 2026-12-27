import FormalRV.Compile.CodeBlock.CanonicalLogicalAction

/-!
# Logical Pauli actions of generated logical-X orbits

This module shows that every generated logical-X orbit has the canonical logical Pauli actions checked by
`CertifiedCodeBlock`: `candidate_x`, `candidate_z` and `candidate_y` give the three actions, and
`candidate_logical_check` shows the existing finite logical checker accepts every generated orbit, with all
three axes. The bit toggle keeps the phase of each declared physical representative (`run_toggle`).
-/

namespace FormalRV.Compile.LogicalEncoderActions

open FormalRV.QParamQEC.Syntax FormalRV.PauliRotation
open CodeInterpretation SignedPauliMatrix ExactCodeEncoder
open FastEncodingCompleteness LogicalEncoderSearch DeclaredLogicalMatrices
open LogicalEncoderCandidate LogicalEncoderOrbit LogicalEncoderGram CanonicalLogicalAction
open scoped Matrix BigOperators

private theorem run_congr {P I : Type*} [Fintype P] (x : I → Matrix P P GI)
    (b c : I → Bool) (is : List I) (h : ∀ i ∈ is, b i = c i) (v : P → GI) :
    run x b is v = run x c is v := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
      simp only [run, h i (by simp)]
      exact ih (fun j hj ↦ h j (by simp [hj])) _

private theorem run_commute {P I : Type*} [Fintype P]
    (A : Matrix P P GI) (x : I → Matrix P P GI) (b : I → Bool)
    (hc : ∀ i, A * x i = x i * A) (is : List I) (v : P → GI) :
    A *ᵥ run x b is v = run x b is (A *ᵥ v) := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
      simp only [run, ih]
      by_cases hb : b i = true
      · simp only [hb, ite_true, Matrix.mulVec_mulVec, hc]
      · simp [hb]

private theorem run_toggle {P I : Type*} [Fintype P] [DecidableEq P] [DecidableEq I]
    (x : I → Matrix P P GI) (i : I) (b c : I → Bool)
    (hx : x i * x i = 1) (hcomm : ∀ j, x i * x j = x j * x i)
    (hc : c i = !b i) (ho : ∀ j, j ≠ i → c j = b j)
    (is : List I) (hn : is.Nodup) (hi : i ∈ is) (v : P → GI) :
    x i *ᵥ run x b is v = run x c is v := by
  induction is generalizing v with
  | nil => simp at hi
  | cons j is ih =>
      by_cases hji : j = i
      · subst j
        have he : ∀ j ∈ is, b j = c j := by
          intro j hj
          exact (ho j (fun he ↦ (List.nodup_cons.mp hn).1 (he ▸ hj))).symm
        simp only [run]
        rw [run_commute _ _ _ hcomm, run_congr x b c is he]
        congr 1
        rw [hc]
        cases hb : b i <;> simp [Matrix.mulVec_mulVec, hx]
      · simp only [run, ho j hji]
        exact ih (List.nodup_cons.mp hn).2 ((List.mem_cons.mp hi).resolve_left (Ne.symm hji)) _

theorem x_involution_exact (code : CodeBlock) (hc : checkCode code = true) (i : Fin code.k) :
    xExact code hc i * xExact code hc i = 1 := by
  apply Matrix.map_injective GaussianInt.toComplex_injective
  dsimp only
  rw [Matrix.map_mul, xExact, exactSigned_correct]
  change X code hc i * X code hc i = _
  rw [x_involution code hc i]
  simp

theorem xx_exact (code : CodeBlock) (hc : checkCode code = true) (i j : Fin code.k) :
    xExact code hc i * xExact code hc j = xExact code hc j * xExact code hc i := by
  apply Matrix.map_injective GaussianInt.toComplex_injective
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, xExact, xExact, exactSigned_correct, exactSigned_correct]
  exact xx_commutes code hc i j

theorem column_x (code : CodeBlock) (hc : checkCode code = true)
    (i : Fin code.k) (seed : Fin (2 ^ code.n)) (j : Fin (2 ^ code.k)) :
    xExact code hc i *ᵥ values (column code seed j) =
      values (column code seed (flipT code.k i.val i.isLt j)) := by
  rw [column_run code hc, column_run code hc]
  apply run_toggle _ i _ _ (x_involution_exact code hc i) (xx_exact code hc i)
    _ _ _ (List.nodup_finRange _) (List.mem_finRange i)
  · exact testBit_xor_self_bit j.val i.val
  · intro l hl
    exact testBit_xor_other (fun he ↦ hl (Fin.ext he)) j.val

theorem candidate_x (code : CodeBlock) (hc : checkCode code = true)
    (seed : Fin (2 ^ code.n)) (i : Fin code.k) :
    xExact code hc i * (candidate code seed).amplitudes =
      (candidate code seed).amplitudes * exactSigned code.k (logicalWord code.k .x i.val) := by
  funext a b
  rw [mul_x, candidate_entry]
  simpa only [Matrix.mul_apply, candidate_entry] using! congrFun (column_x code hc i seed b) a

theorem candidate_z (code : CodeBlock) (hc : checkCode code = true)
    (seed : Fin (2 ^ code.n)) (i : Fin code.k) :
    zExact code hc i * (candidate code seed).amplitudes =
      (candidate code seed).amplitudes * exactSigned code.k (logicalWord code.k .z i.val) := by
  funext a b
  rw [mul_z, candidate_entry]
  simpa only [Matrix.mul_apply, candidate_entry, Pi.smul_apply, smul_eq_mul, mul_comm] using!
    congrFun (column_eigen code hc i seed b) a

theorem exact_logical_y (n : Nat) (p q : FormalRV.Framework.PauliSem.PauliString)
    (hp : p.ops.length = n) (hq : q.ops.length = n) :
    exactSigned n (logicalY p q) =
      (⟨0, 1⟩ : GI) • (exactSigned n p * exactSigned n q) := by
  have hc : signedMatrix n (logicalY p q) =
      Complex.I • (signedMatrix n p * signedMatrix n q) := by
    rw [← PauliWordMatrix.signedMatrix_mul n p q hp hq]
    simp only [logicalY, signedMatrix, pauliAt]
    rw [PauliWordMatrix.phaseScalar_mul, smul_smul]
    rfl
  apply Matrix.map_injective GaussianInt.toComplex_injective
  dsimp only
  have hm (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) GI) :
      ((⟨0, 1⟩ : GI) • A).map GaussianInt.toComplex = Complex.I • A.map GaussianInt.toComplex := by
    ext a b
    change GaussianInt.toComplex ((⟨0, 1⟩ : GI) * A a b) =
      Complex.I * GaussianInt.toComplex (A a b)
    rw [map_mul]
    congr 1
    simp [GaussianInt.toComplex, Zsqrtd.lift]
  rw [hm, Matrix.map_mul, exactSigned_correct, exactSigned_correct, exactSigned_correct]
  exact hc

theorem canonical_y_product (n : Nat) (i : Fin n) :
    exactSigned n (logicalWord n .y i.val) = (⟨0, 1⟩ : GI) •
      (exactSigned n (logicalWord n .x i.val) * exactSigned n (logicalWord n .z i.val)) := by
  funext a b
  rw [Matrix.smul_apply, mul_z, x_entry, y_entry]
  by_cases hab : a = flipT n i.val i.isLt b <;>
    cases hb : b.val.testBit i.val <;> simp [hab, smul_eq_mul]

theorem candidate_y (code : CodeBlock) (hc : checkCode code = true)
    (seed : Fin (2 ^ code.n)) (i : Fin code.k) :
    exactSigned code.n (logicalY (xWord code hc i) (zWord code hc i)) *
      (candidate code seed).amplitudes = (candidate code seed).amplitudes *
        exactSigned code.k (logicalWord code.k .y i.val) := by
  rw [exact_logical_y code.n _ _ (by simp [xWord, denseOper]) (by simp [zWord, denseOper]),
    Matrix.smul_mul]
  change (⟨0, 1⟩ : GI) • ((xExact code hc i * zExact code hc i) *
    (candidate code seed).amplitudes) = _
  rw [Matrix.mul_assoc, candidate_z code hc, ← Matrix.mul_assoc, candidate_x code hc,
    Matrix.mul_assoc, ← Matrix.mul_smul, ← canonical_y_product]

/-- The existing finite logical checker accepts every generated orbit, with all three axes. -/
theorem candidate_logical_check (code : CodeBlock) (hc : checkCode code = true)
    (seed : Fin (2 ^ code.n)) :
    CertifiedCodeBlock.logicalCheck code (candidate code seed) = true := by
  apply List.all_eq_true.mpr
  intro kind _
  apply List.all_eq_true.mpr
  intro i _
  cases kind with
  | x =>
      rw [selected_x code hc i]
      exact decide_eq_true (candidate_x code hc seed i)
  | z =>
      rw [selected_z code hc i]
      exact decide_eq_true (candidate_z code hc seed i)
  | y =>
      have hx := selected_x code hc i
      have hz := selected_z code hc i
      have hxs : basisOper code .x i.val = some (xWord code hc i) := by
        simpa [selectedLogical, i.isLt] using! hx
      have hzs : basisOper code .z i.val = some (zWord code hc i) := by
        simpa [selectedLogical, i.isLt] using! hz
      rw [selectedLogical_y code i.val i.isLt _ _ hxs hzs]
      exact decide_eq_true (candidate_y code hc seed i)

#verify_clean x_involution_exact
#verify_clean xx_exact
#verify_clean column_x
#verify_clean candidate_x
#verify_clean candidate_z
#verify_clean exact_logical_y
#verify_clean canonical_y_product
#verify_clean candidate_y
#verify_clean candidate_logical_check

end FormalRV.Compile.LogicalEncoderActions
