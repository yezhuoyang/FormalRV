import FormalRV.Examples.CompilerExport.InjectionJointArenaMatrix
import FormalRV.Compile.System.Protocol.SystemCheckReset

/-!
The actual joint checks' independently resolved ambient primitive products, now with their
preparation, readout and discarded coordinate. All other 56 wires remain in the retained
matrix and may be entangled. Explicit reset uses the existing Kraus replacement channel.

This is a per-check refinement contract. The six seam checks share an earlier batch reset;
this file does not insert a fresh reset into each seam circuit or commute that reset through
the scheduled program. Whole interleaving, records and backend implementation remain separate.
-/

namespace FormalRV.Examples.CompilerExport.InjectionJointCheckBranch

open Matrix FormalRV.PauliRotation FormalRV.Framework.PauliSem
open FormalRV.Compile FormalRV.Compile.SystemSurgery
open SystemSurgeryQuantum SystemSurgeryTensor SystemTensorEmbedding SystemTensorPermutation
open SystemControlled SignedPauliMatrix SystemCheckSpectators SystemCheckReset
open FormalRV.QEC.Semantics.CanonicalSurgery FormalRV.QEC.Semantics.Instr
open scoped BigOperators Kronecker

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

abbrev checks := InjectionJointCertificate.checks
abbrev Retained := Fin (2 ^ 15) × Fin (2 ^ 41)
abbrev Ambient := Fin (2 ^ 57)

/-- The same signed chronological word used by the existing local check certificate. -/
def observable (check : Check) : PauliString :=
  (InjectionJointCertificate.word check).foldl (fun acc next ↦ next.mul acc)
    (PauliString.identity 15)

theorem all_word_widths (check : Check) (member : check ∈ checks) :
    ∀ p ∈ InjectionJointCertificate.word check, p.ops.length = 15 :=
  check_word_width (InjectionJointCertificate.normalizedCheck check) 14
    InjectionJointCertificate.layout true _
    (InjectionJointCertificate.all_primitive_reads check member).2.2

theorem all_real_observables : ∀ check ∈ checks,
    (observable check).phase = .plus ∨ (observable check).phase = .minus := by
  simp only [observable, InjectionJointCertificate.word,
    InjectionJointCertificate.normalizedCheck, checks]
  joint_certificate_decide

/-- Seam checks use their declared batch reset; parent checks retain their own reset token. -/
theorem reset_provenance : ∀ check ∈ checks,
    check.reset = true ∨ check.ancilla ∈ InjectionJointCertificate.rawView.allocatedChecks := by
  simp only [checks]
  joint_certificate_decide

def ambientBasis (check : Check) (member : check ∈ checks) :
    Fin (2 ^ 16) × Fin (2 ^ 41) ≃ Ambient :=
  (paddingIndex 16 41).trans
    (basisPerm (InjectionJointArenaMatrix.checkPermutation check member))

def checkBasis (check : Check) (member : check ∈ checks) : Retained × Fin 2 ≃ Ambient :=
  placement (surgeryIndex 15) (ambientBasis check member)

theorem actual_basis_coordinates (check : Check) (member : check ∈ checks)
    (i : Fin (2 ^ 15)) (s : Fin (2 ^ 41)) (c : Fin 2) :
    checkBasis check member ((i, s), c) =
      basisPerm (InjectionJointArenaMatrix.checkPermutation check member)
        (paddingIndex 16 41 (surgeryIndex 15 (i, c), s)) := rfl

noncomputable def localProduct (check : Check) : Matrix (Fin (2 ^ 16)) (Fin (2 ^ 16)) ℂ :=
  chronologicalProduct ((InjectionJointCertificate.atoms check).map
    (SystemCheckPhase.Resolved.matrix 16))

/-- This product is independently read from the original physical operands. -/
noncomputable def actualProduct (check : Check) : Matrix Ambient Ambient ℂ :=
  chronologicalProduct ((InjectionJointArena.atoms check).map
    (SystemCheckPhase.Resolved.matrix 57))

theorem actual_local_operator (check : Check) (member : check ∈ checks) :
    Matrix.reindex (surgeryIndex 15).symm (surgeryIndex 15).symm (localProduct check) =
      (match check.basis with | .x => controlledCheck | .z => targetParity)
        (signedMatrix 15 (observable check)) := by
  exact (InjectionJointCertificate.actual_word_matrix check member).trans
    (wordUnitary_eq 15 check.basis _ (all_word_widths check member))

theorem actual_padded_operator (check : Check) (member : check ∈ checks) :
    Matrix.reindex (ambientBasis check member) (ambientBasis check member)
        (localProduct check ⊗ₖ (1 : Matrix (Fin (2 ^ 41)) (Fin (2 ^ 41)) ℂ)) =
      actualProduct check := by
  unfold ambientBasis
  rw [← Matrix.reindex_trans, Equiv.trans_apply]
  exact InjectionJointArenaMatrix.actual_chronological_product check member

/-- Preparation is an explicit premise on the check alone; the retained matrix is arbitrary. -/
theorem actual_prepared_branch (check : Check) (member : check ∈ checks)
    (ρ : Matrix Retained Retained ℂ) (b : Bool) :
    let e := checkBasis check member
    let M := Matrix.reindex e e ((1 : Matrix Retained Retained ℂ) ⊗ₖ readout check.basis b)
    let prepared := Matrix.reindex e e (ρ ⊗ₖ preparation check.basis)
    let P := signedMatrix 15 (observable check) ⊗ₖ
      (1 : Matrix (Fin (2 ^ 41)) (Fin (2 ^ 41)) ℂ)
    discardAncilla (Matrix.reindex e.symm e.symm
      (M * (actualProduct check * prepared * (actualProduct check)ᴴ) * M)) =
        projHalf P b * ρ * projHalf P b := by
  have result := placed_branch (surgeryIndex 15) (ambientBasis check member) check.basis
    (localProduct check) (signedMatrix 15 (observable check))
    (actual_local_operator check member)
    (signedMatrix_hermitian 15 (observable check) (all_real_observables check member)) ρ b
  dsimp only at result ⊢
  rw [actual_padded_operator check member] at result
  exact result

/-- The existing reset Kraus sum followed by the declared optional H prepares this same slot. -/
theorem actual_reset_preparation (check : Check) (member : check ∈ checks)
    (ρ : Matrix Ambient Ambient ℂ) :
    let e := checkBasis check member
    let H := Matrix.reindex e e ((1 : Matrix Retained Retained ℂ) ⊗ₖ
      preparationUnitary check.basis)
    H * (∑ old : Fin 2, Matrix.reindex e e (PreparationExecution.resetKraus zero old) * ρ *
      (Matrix.reindex e e (PreparationExecution.resetKraus zero old))ᴴ) * Hᴴ =
        Matrix.reindex e e
          (discardAncilla (Matrix.reindex e.symm e.symm ρ) ⊗ₖ preparation check.basis) :=
  placed_reset_preparation (checkBasis check member) check.basis ρ

/-- A complete local reset/check/readout contract acts on the retained marginal of any input.
For seam checks this remains a contract to connect to their earlier shared batch reset. -/
theorem actual_reset_branch (check : Check) (member : check ∈ checks)
    (ρ : Matrix Ambient Ambient ℂ) (b : Bool) :
    let e := checkBasis check member
    let H := Matrix.reindex e e ((1 : Matrix Retained Retained ℂ) ⊗ₖ
      preparationUnitary check.basis)
    let resetState := H *
      (∑ old : Fin 2, Matrix.reindex e e (PreparationExecution.resetKraus zero old) * ρ *
        (Matrix.reindex e e (PreparationExecution.resetKraus zero old))ᴴ) * Hᴴ
    let M := Matrix.reindex e e ((1 : Matrix Retained Retained ℂ) ⊗ₖ readout check.basis b)
    let P := signedMatrix 15 (observable check) ⊗ₖ
      (1 : Matrix (Fin (2 ^ 41)) (Fin (2 ^ 41)) ℂ)
    discardAncilla (Matrix.reindex e.symm e.symm
      (M * (actualProduct check * resetState * (actualProduct check)ᴴ) * M)) =
        projHalf P b * discardAncilla (Matrix.reindex e.symm e.symm ρ) * projHalf P b := by
  dsimp only
  rw [actual_reset_preparation check member ρ]
  exact actual_prepared_branch check member _ b

#verify_clean all_word_widths
#verify_clean all_real_observables
#verify_clean reset_provenance
#verify_clean actual_basis_coordinates
#verify_clean actual_local_operator
#verify_clean actual_padded_operator
#verify_clean actual_prepared_branch
#verify_clean actual_reset_preparation
#verify_clean actual_reset_branch

end FormalRV.Examples.CompilerExport.InjectionJointCheckBranch
