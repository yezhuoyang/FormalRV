import FormalRV.Compile.System.Physical.SystemPhysicalInstrument

/-! Physical reset, retirement and successful branch conservation for the strict leaf adapter.
Retirement's inactive zero coordinate is explicitly proved to represent a partial trace.
These ideal quantum laws do not supply decoder correctness or machine admission. -/
namespace FormalRV.Compile.SystemPhysicalChannels

open Matrix SystemPhysicalInstrument FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrumentTransport SystemInstrumentQuantum SystemInstrumentConservation
open scoped ComplexOrder Kronecker

theorem reset_partition {width : Nat} (q : Fin width)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    let partition := CanonicalPreparation.partition width q.val 1 (by omega)
    resetAt q ρ =
      (PreparationExecution.deliver (EncoderZeroState.state 1)
        (ρ.submatrix partition.symm partition.symm)).submatrix partition partition := by
  dsimp only
  unfold PreparationExecution.deliver
  have pair (f : Fin (2 ^ 1) → Matrix
      (Fin (2 ^ (width - q.val - 1) * 2 ^ q.val) × Fin (2 ^ 1))
      (Fin (2 ^ (width - q.val - 1) * 2 ^ q.val) × Fin (2 ^ 1)) ℂ) :
      (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f
  rw [pair]
  simp only [resetAt, resetTerms, List.map_cons, List.map_nil,
    krausApply_cons, krausApply_nil, add_zero, PreparationExecution.deliver,
    Matrix.submatrix_add, Pi.add_apply, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_submatrix, Function.comp_def,
    Equiv.symm_apply_apply, Matrix.submatrix_id_id, CanonicalPaddedOperator.reset_operator]
  let p := CanonicalPreparation.partition width q.val 1 (by omega)
  have mul (A B : Matrix
      (Fin (2 ^ (width - q.val - 1) * 2 ^ q.val) × Fin (2 ^ 1))
      (Fin (2 ^ (width - q.val - 1) * 2 ^ q.val) × Fin (2 ^ 1)) ℂ) :
      (A * B).submatrix p p = A.submatrix p p * B.submatrix p p :=
    (Matrix.submatrix_mul_equiv A B p p p).symm
  dsimp only [p] at mul
  simp only [mul,
    ← Matrix.conjTranspose_submatrix, Matrix.submatrix_submatrix, Function.comp_def,
    Equiv.symm_apply_apply]
  rw [CanonicalPaddedOperator.reset_operator width q.val (by omega) (EncoderZeroState.state 1) 0,
    CanonicalPaddedOperator.reset_operator width q.val (by omega) (EncoderZeroState.state 1) 1]
  rfl

/-- Discard correlations with the retired port, then insert a zero in its inactive coordinate. -/
theorem retirement_partial_trace {width : Nat} (q : Fin width)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    let partition := CanonicalPreparation.partition width q.val 1 (by omega)
    resetAt q ρ =
      (PreparationExecution.partialTrace (ρ.submatrix partition.symm partition.symm) ⊗ₖ
        PreparationExecution.pureDensity (EncoderZeroState.state 1)).submatrix
          partition partition := by
  rw [reset_partition, PreparationExecution.deliver_eq_replace]
  rfl

theorem reset_trace {width : Nat} (q : Fin width)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Matrix.trace (resetAt q ρ) = Matrix.trace ρ := by
  rw [reset_partition, PreparationTrace.trace_submatrix_equiv,
    PreparationExecution.deliver_trace, PreparationTrace.trace_submatrix_equiv]
  simp [EncoderZeroState.state]

theorem resets_trace {width : Nat} (qs : List (Fin width))
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Matrix.trace (resetWires qs ρ) = Matrix.trace ρ := by
  induction qs generalizing ρ with
  | nil => rfl
  | cons q qs ih => exact (ih (resetAt q ρ)).trans (reset_trace q ρ)

theorem resets_positive {width : Nat} (qs : List (Fin width))
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) (positive : ρ.PosSemidef) :
    (resetWires qs ρ).PosSemidef := by
  induction qs generalizing ρ with
  | nil => exact positive
  | cons q qs ih => exact ih _ (krausApply_posSemidef _ positive)

theorem resets_conserve {width : Nat} (qs : List (Fin width)) :
    Conserves Positive weight (channel (resetWires qs)) := by
  intro state positive
  refine ⟨_, rfl, ?_, ?_⟩
  · intro next member
    simp only [List.mem_singleton] at member
    subst next
    exact resets_positive qs _ positive
  · change Matrix.trace (resetWires qs state.quantum) + 0 = Matrix.trace state.quantum
    rw [add_zero, resets_trace]

theorem action_conserves {n : Nat} (action : Action n) :
    Conserves Positive weight action.step := by
  cases action with
  | gate instruction =>
    apply unitary_conserves
    rw [← EncoderExecution.primitive]
    exact EncoderBackwards.matrix_isometry instruction
  | prepare qs | retire qs => exact resets_conserve qs
  | measure q reg index =>
    apply measurement_conserves
    · exact SignedPauliMatrix.opsMat_hermitian _ _
    · exact FormalRV.PauliRotation.axisMat_mul_self _ _
  | service => exact pure_conserves _ _

/-- Recognition plus a local physical law gives successful execution, positivity and trace.
An unsupported operation cannot satisfy this premise. -/
theorem read_conserves {n : Nat} (block : SystemEncoder.Block n) (env : String → Nat)
    (offset : Nat) (op : FormalRV.System.SysProg.SysOp) (accepted : (read env block op).isSome) :
    Conserves Positive weight (leaf block env offset op) := by
  unfold leaf
  split
  next h => simp [h] at accepted
  next action h => exact action_conserves action

#verify_clean reset_partition
#verify_clean retirement_partial_trace
#verify_clean reset_trace
#verify_clean resets_trace
#verify_clean resets_positive
#verify_clean resets_conserve
#verify_clean action_conserves
#verify_clean read_conserves

end FormalRV.Compile.SystemPhysicalChannels
