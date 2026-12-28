import FormalRV.Compile.Code.CodeRankCertificate
import FormalRV.Compile.Code.PauliWordMatrix
import FormalRV.Compile.Code.ExactCodeEncoder

/-!
# Dependency-sign consistency from quantum code vectors

This module derives the dependency-sign consistency of a code declaration from actual quantum code
vectors: `signed_consistent_of_nonzero_fixed` from a nonzero vector fixed by every signed check,
`signed_consistent_of_isometry` from an isometry into the codespace, and `encoder_signed_consistent`
from an exact-arithmetic encoder certificate. `rankCertificateOfEncoder` builds a rank certificate
from such an encoder.
-/

namespace FormalRV.Compile.CodeRankQuantum

open FormalRV.QParamQEC.Syntax
open FormalRV.Framework.PauliSem
open CodeInterpretation CodeRankCertificate

private theorem signedMatrix_of_identity_ops (p : PauliString)
    (hp : p.ops = List.replicate n Pauli.I) :
    SignedPauliMatrix.signedMatrix n p = SignedPauliMatrix.phaseScalar p.phase • 1 := by
  have hi := PauliWordMatrix.signedMatrix_identity n
  simp only [SignedPauliMatrix.signedMatrix, PauliString.identity,
    SignedPauliMatrix.phaseScalar, one_smul] at hi
  simp only [SignedPauliMatrix.signedMatrix, SignedPauliMatrix.pauliAt, hp]
  exact congrArg (fun m ↦ SignedPauliMatrix.phaseScalar p.phase • m) hi

private theorem phaseScalar_eq_one (p : Phase) : SignedPauliMatrix.phaseScalar p = 1 ↔
    p = .plus := by
  cases p <;> norm_num [SignedPauliMatrix.phaseScalar, Complex.ext_iff]

/-- A nonzero common fixed vector proves dependency-sign consistency without subset enumeration.
An actual encoder column can provide this witness; matrix multiplication retains every Y phase. -/
theorem signed_consistent_of_nonzero_fixed (code : CodeBlock)
    (v : Fin (2 ^ code.n) → ℂ) (hv : v ≠ 0)
    (hfixed : ∀ i : Fin code.stabs.length,
      (SignedPauliMatrix.signedMatrix code.n (denseOper code.n code.stabs[i])).mulVec v = v) :
    SignedConsistent code := by
  intro selected hops
  let indices := (List.finRange code.stabs.length).filter selected
  have hproduct := PauliWordMatrix.signedMatrix_product code.n
    (indices.map fun i ↦ denseOper code.n code.stabs[i]) (by
      intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      simp [denseOper])
  have hfixprod : ∀ (is : List (Fin code.stabs.length)),
      ((is.map fun i ↦ SignedPauliMatrix.signedMatrix code.n
        (denseOper code.n code.stabs[i])).prod).mulVec v = v := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
        simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih, hfixed]
  have hfix : (SignedPauliMatrix.signedMatrix code.n (selectedProduct code selected)).mulVec v =
    v := by
    have hm : SignedPauliMatrix.signedMatrix code.n (selectedProduct code selected) =
        (indices.map fun i ↦ SignedPauliMatrix.signedMatrix code.n
          (denseOper code.n code.stabs[i])).prod := by
      simpa [selectedProduct, indices, List.foldl_map, List.map_map,
        Function.comp_def] using hproduct
    rw [hm]
    exact hfixprod indices
  rw [signedMatrix_of_identity_ops _ hops] at hfix
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    apply hv
    ext i
    simpa using not_exists.mp h i
  apply (phaseScalar_eq_one _).mp
  apply mul_right_cancel₀ hi
  simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using congrFun hfix i

/-- Any nonempty isometric logical embedding stabilized by the actual checks has consistent
signs. -/
theorem signed_consistent_of_isometry (code : CodeBlock)
    {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]
    (E : Matrix (Fin (2 ^ code.n)) L ℂ) (hE : E.conjTranspose * E = 1)
    (hfixed : ∀ i : Fin code.stabs.length,
      SignedPauliMatrix.signedMatrix code.n (denseOper code.n code.stabs[i]) * E = E) :
    SignedConsistent code := by
  classical
  let j : L := Classical.choice inferInstance
  let v := fun i ↦ E i j
  have hv : v ≠ 0 := by
    intro hz
    have hentry := congrFun (congrFun hE j) j
    have hzero : ∀ i, E i j = 0 := fun i ↦ congrFun hz i
    simp [Matrix.mul_apply, hzero] at hentry
  apply signed_consistent_of_nonzero_fixed code v hv
  intro i
  funext p
  exact congrFun (congrFun (hfixed i) p) j

variable {code : CodeBlock}

/-- The exact-arithmetic encoder checker supplies all quantum premises of sign consistency. -/
theorem encoder_signed_consistent (e : ExactCodeEncoder.Certificate code) :
    SignedConsistent code := by
  have : Nonempty (Fin (2 ^ code.k)) := ⟨⟨0, by positivity⟩⟩
  apply signed_consistent_of_isometry code e.matrix e.isometry
  intro i
  exact e.stabilizer code.stabs[i] (List.getElem_mem i.isLt)

/-- Combine checked binary equations with an exact encoder; no exponential subset check is run. -/
def rankCertificateOfEncoder (e : ExactCodeEncoder.Certificate code) (w : Witness code)
    (hw : w.Valid) (hr : w.rank + code.k = code.n) : Certificate code :=
  Certificate.ofProof w (by
    have h := e.accepted
    simp only [ExactCodeEncoder.Witness.check, Bool.and_eq_true] at h
    exact h.1.1.1) hw hr (encoder_signed_consistent e)

#verify_clean signed_consistent_of_nonzero_fixed
#verify_clean signed_consistent_of_isometry
#verify_clean encoder_signed_consistent
#verify_clean rankCertificateOfEncoder

end FormalRV.Compile.CodeRankQuantum
