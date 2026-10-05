import FormalRV.Compile.System.Physical.SystemPreparationPlan
import FormalRV.Compile.System.Physical.EncoderMaintenance
import FormalRV.Compile.System.Physical.SystemResetCoverage

/-! Local quantum contracts for automatically reconstructed preparation plans. Complete reset
is proved by the gadget's allocation layout; the existing signed checker supplies its requested
code rows. Callers reuse the resulting instrument equation without reopening the gate word.
Physical resource/SSA admission remains a separate required certificate. -/
namespace FormalRV.Compile.SystemPreparationContract

set_option autoImplicit false

open Matrix FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open FormalRV.Framework.PauliSem SystemPreparationPlan SystemPhysicalInstrument
open SystemInstrument SystemInstrumentQuantum SystemInstrumentSequence PreparationExecution
open scoped ComplexOrder

variable {n : Nat} {env : String → Nat} {block : SystemEncoder.Block n} {ops : List SysOp}

noncomputable def vector (plan : Plan env block ops) :=
  plan.operator *ᵥ EncoderZeroState.state (n + 2)

noncomputable def density (plan : Plan env block ops) := pureDensity (vector plan)

def Initializes (plan : Plan env block ops) : Prop :=
  ∀ ρ, resetWires plan.prepared ρ =
    Matrix.trace ρ • pureDensity (EncoderZeroState.state (n + 2))

/-- Finite coverage discharges initialization without a caller-supplied tensor chart. -/
theorem initializes_checked (plan : Plan env block ops)
    (accepted : SystemResetCoverage.covers plan.prepared = true) : Initializes plan :=
  SystemResetCoverage.checked plan.prepared accepted

/-- The shared final step for any proved reset/word reconstruction. -/
theorem unitary_initialized {width : Nat} (qs : List (Fin width))
    (U : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (initializes : ∀ ρ, resetWires qs ρ =
      Matrix.trace ρ • pureDensity (EncoderZeroState.state width))
    (state : DensityState (Fin (2 ^ width))) :
    unitary U ⟨resetWires qs state.quantum, state.records⟩ =
      .ok [{quantum := Matrix.trace state.quantum •
        pureDensity (U *ᵥ EncoderZeroState.state width), records := state.records}] := by
  simp only [SystemInstrumentQuantum.unitary, initializes, Matrix.mul_smul, Matrix.smul_mul,
    ← PreparationObservation.pureDensity_mulVec]

theorem live_initialized (plan : Plan env block ops) (initializes : Initializes plan)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (offset : Nat) (state : DensityState (Fin (2 ^ (n + 2)))) :
    run (leaf block) calls env offset (Materialize.asProgram plan.live) state =
      .ok [{quantum := Matrix.trace state.quantum • density plan, records := state.records}] := by
  rw [plan.live_run]
  exact unitary_initialized plan.prepared plan.operator initializes state

theorem run_initialized (plan : Plan env block ops) (initializes : Initializes plan)
    (calls : Calls (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ))
    (offset : Nat) (state : DensityState (Fin (2 ^ (n + 2)))) :
    run (leaf block) calls env offset (Materialize.asProgram ops) state =
      run (leaf block) calls env offset (Materialize.asProgram plan.continuation)
        ⟨Matrix.trace state.quantum • density plan, state.records⟩ := by
  have split : ops = plan.live ++ plan.continuation := plan.exactSplit
  conv_lhs => rw [split]
  rw [program_append _ _ _ _ _ _ (plan.live_leaves offset),
    live_initialized plan initializes]
  simp only [follow, collect]
  obtain ⟨outputs, h⟩ := program_succeeds (leaf block) calls env offset plan.continuation
    (fun op member ↦ plan.leaves offset op (by rw [split]; exact List.mem_append_right _ member))
      ⟨Matrix.trace state.quantum • density plan, state.records⟩
  simp only [h, List.append_nil]

theorem normalized (plan : Plan env block ops) :
    Matrix.trace (density plan) = 1 ∧ (density plan).PosSemidef := by
  have h := EncoderCodeContract.normalized plan.gates
  rw [EncoderExecution.word] at h
  exact ⟨EncoderMaintenance.pure_trace _ h, EncoderMaintenance.pure_positive _⟩

theorem requested_rows (plan : Plan env block ops) (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (rows : List PauliString) (requested : EncoderCodeContract.requested n code = some rows)
    (checked : EncoderCodeContract.check code plan.gates = true) :
    ∀ p ∈ rows, SignedPauliMatrix.signedMatrix (n + 2) p *ᵥ vector plan = vector plan := by
  have h := EncoderCodeContract.accepted_rows code plan.gates rows requested checked
  simpa only [EncoderExecution.word] using h

#verify_clean unitary_initialized
#verify_clean initializes_checked
#verify_clean live_initialized
#verify_clean run_initialized
#verify_clean normalized
#verify_clean requested_rows

end FormalRV.Compile.SystemPreparationContract
