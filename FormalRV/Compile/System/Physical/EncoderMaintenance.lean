import FormalRV.Compile.System.Physical.SystemEncoder
import FormalRV.Compile.Extraction.MaintenanceQuantum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Compose a checked encoder with the existing complete maintenance instrument. The bridge
derives both-sided density invariants from actual vector eigenstates; it does not assume a
codespace input. Trace one and positivity exclude the zero-operator loophole. Address binding,
fresh check storage, scheduling and decoder service admission remain separate trace obligations.
-/
namespace FormalRV.Compile.EncoderMaintenance

open Matrix FormalRV.QParamQEC.Syntax SignedPauliMatrix CodeInterpretation
open FormalRV.Framework.PauliSem
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def pure (v : ι → ℂ) : Matrix ι ι ℂ := vecMulVec v (star v)

theorem pure_hermitian (v : ι → ℂ) : (pure v)ᴴ = pure v := by
  simp [pure, Matrix.conjTranspose_vecMulVec]

theorem pure_fixed (A : Matrix ι ι ℂ) (v : ι → ℂ) (hh : Aᴴ = A)
    (hv : A *ᵥ v = v) : A * pure v = pure v ∧ pure v * A = pure v := by
  have hl : A * pure v = pure v := by rw [pure, Matrix.mul_vecMulVec, hv]
  refine ⟨hl, ?_⟩
  have hr := congrArg Matrix.conjTranspose hl
  simpa only [Matrix.conjTranspose_mul, pure_hermitian, hh] using hr

theorem pure_trace (v : ι → ℂ) (hv : star v ⬝ᵥ v = 1) : trace (pure v) = 1 := by
  rw [pure, Matrix.trace_vecMulVec, dotProduct_comm]
  exact hv

theorem pure_positive (v : ι → ℂ) : (pure v).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem requested_width {n : Nat} (code : CodeBlock) (ps : List PauliString)
    (h : EncoderCodeContract.requested n code = some ps) : code.n = n + 2 := by
  unfold EncoderCodeContract.requested at h
  split at h
  · cases h
  · rename_i allowed
    by_contra different
    simp [different] at allowed

theorem ambient_identity (width : Nat) (p : PauliString) :
    signedMatrix width (AddressedPauliMatrix.ambient width width id p) =
      signedMatrix width p := by
  unfold signedMatrix
  congr 1
  apply SystemSurgeryTensor.opsMat_congr
  intro i hi
  exact congrArg pauliBQ (AddressedPauliMatrix.ambient_at width width id p i hi hi
    (fun _ _ equal ↦ equal))

noncomputable def vector {n : Nat} (ts : List (SystemEncoder.Token n)) :=
  SystemControlled.chronologicalProduct (ts.map SystemEncoder.Token.operator) *ᵥ
    EncoderZeroState.state (n + 2)

noncomputable def density {n : Nat} (ts : List (SystemEncoder.Token n)) := pure (vector ts)

/-- All declared stabilizers, including their signs, hold on both sides of the output density. -/
theorem in_code {n : Nat} (code : CodeBlock) (ts : List (SystemEncoder.Token n))
    (h : EncoderCodeContract.check code (ts.flatMap SystemEncoder.Token.instructions) = true) :
    MaintenanceQuantum.InCode code (n + 2) 0 (density ts) := by
  obtain ⟨_, ps, hr, rows⟩ := SystemEncoder.check_sound code ts h
  have hw := requested_width code ps hr
  obtain ⟨y, _, hp⟩ := EncoderCodeContract.requested_layout code ps hr
  intro row member
  have eigen := rows (denseOper code.n row) (by
    rw [hp]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨row, member, rfl⟩)))
  have fixed := pure_fixed (signedMatrix (n + 2) (denseOper code.n row)) (vector ts)
    (signedMatrix_hermitian _ _ (denseOper_real code.n row)) eigen
  simpa only [MaintenanceQuantum.placed, hw, Nat.zero_add,
    show (fun x : Nat ↦ x) = id from rfl, ambient_identity] using fixed

theorem normalized {n : Nat} (code : CodeBlock) (ts : List (SystemEncoder.Token n))
    (h : EncoderCodeContract.check code (ts.flatMap SystemEncoder.Token.instructions) = true) :
    trace (density ts) = 1 ∧ (density ts).PosSemidef := by
  exact ⟨pure_trace _ (SystemEncoder.check_sound code ts h).1, pure_positive _⟩

/-- Every outcome branch is determined: any nonzero syndrome has zero weight, and the
zero-syndrome branch retains the actual normalized encoder output. -/
theorem maintained {n : Nat} (code : CodeBlock) (ts : List (SystemEncoder.Token n))
    (encoder : EncoderCodeContract.check code
      (ts.flatMap SystemEncoder.Token.instructions) = true)
    (rounds : Nat) (env : String → Nat) (ops : List FormalRV.System.SysProg.SysOp)
    (maintenance : MaintenanceQuantum.check code (n + 2) 0 rounds env ops = true)
    (outcomes : List Bool) (hlen : outcomes.length = rounds * code.stabs.length) :
    trace (density ts) = 1 ∧ (density ts).PosSemidef ∧
      MaintenanceQuantum.run (n + 2) (rounds * code.stabs.length) env ops outcomes (density ts) =
        some (if outcomes.any id then 0 else density ts) := by
  exact ⟨(normalized code ts encoder).1, (normalized code ts encoder).2,
    MaintenanceQuantum.checked_preserves code (n + 2) 0 rounds env ops maintenance outcomes
      hlen (density ts) (in_code code ts encoder)⟩

#verify_clean pure_hermitian
#verify_clean pure_fixed
#verify_clean pure_trace
#verify_clean pure_positive
#verify_clean requested_width
#verify_clean ambient_identity
#verify_clean in_code
#verify_clean normalized
#verify_clean maintained

end FormalRV.Compile.EncoderMaintenance
