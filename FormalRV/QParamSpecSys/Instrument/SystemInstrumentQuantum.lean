import FormalRV.QParamSpecSys.Instrument.SystemInstrumentConservation
import FormalRV.Compile.Preparation.PreparationPositivity

/-! Physical projective instruments instantiate the non-vacuous control contract with quantum
trace and positive semidefiniteness. The matrix laws are reused from the preparation framework.
Resource admission and source-to-physical observable correctness remain separate obligations. -/

namespace FormalRV.QParamSpecSys.SystemInstrumentQuantum

open FormalRV.QParamPPM.Instrument SystemInstrumentConservation
open FormalRV.PauliRotation (projHalf)
open FormalRV.Compile
open scoped ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

abbrev DensityState (d : Type*) := State (Matrix d d ℂ)

def Positive (state : DensityState d) : Prop := state.quantum.PosSemidef

noncomputable def weight (state : DensityState d) : ℂ := Matrix.trace state.quantum

/-- Each reached measurement creates exactly its two physical, unnormalized branches. -/
noncomputable def measure (observable : Matrix d d ℂ) (reg : FormalRV.QParamPPM.CReg)
    (index : Nat) : Step (Matrix d d ℂ) := fun state ↦
  .ok ([false, true].map fun bit ↦ measuredState state reg index bit
    (projHalf observable bit * state.quantum * projHalf observable bit))

noncomputable def unitary (operator : Matrix d d ℂ) : Step (Matrix d d ℂ) := fun state ↦
  .ok [{ state with quantum := operator * state.quantum * operator.conjTranspose }]

theorem unitary_conserves (operator : Matrix d d ℂ)
    (isometry : operator.conjTranspose * operator = 1) :
    Conserves Positive weight (unitary operator) := by
  intro state positive
  refine ⟨_, rfl, ?_, ?_⟩
  · intro next member
    simp only [List.mem_singleton] at member
    subst next
    exact positive.mul_mul_conjTranspose_same operator
  · change Matrix.trace (operator * state.quantum * operator.conjTranspose) + 0 = _
    rw [add_zero, Matrix.trace_mul_comm, ← Matrix.mul_assoc, isometry, Matrix.one_mul]
    rfl

theorem measurement_conserves (observable : Matrix d d ℂ)
    (hermitian : observable.conjTranspose = observable) (involution : observable * observable = 1)
    (reg : FormalRV.QParamPPM.CReg) (index : Nat) :
    Conserves Positive weight (measure observable reg index) := by
  intro state positive
  refine ⟨_, rfl, ?_, ?_⟩
  · intro next member
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp member
    have result := positive.mul_mul_conjTranspose_same (projHalf observable bit)
    rwa [PreparationPositivity.projector_hermitian observable hermitian bit] at result
  · change Matrix.trace (projHalf observable false * state.quantum * projHalf observable false) +
      (Matrix.trace (projHalf observable true * state.quantum * projHalf observable true) + 0) = _
    rw [add_zero]
    exact PreparationMass.projective_trace observable state.quantum involution

/-- A skipped measurement has the input trace once, even though its body has two outcomes. -/
theorem skipped_measurement_weight (state : DensityState d) :
    ([state].map weight).sum = weight state := by simp

/-- Duplicating an unexecuted branch breaks normalization for every trace-one input. -/
theorem duplicated_skip_not_normalized (state : DensityState d) (normalized : weight state = 1) :
    ([state, state].map weight).sum ≠ (1 : ℂ) := by
  simp [normalized]

/-- Local physical contracts lift to all control constructors without enumerating loop bodies
or inspecting a callee. Callee contracts must establish successful normalized instruments. -/
theorem program_conserves (leaf : SystemInstrument.Leaf (Matrix d d ℂ))
    (calls : SystemInstrument.Calls (Matrix d d ℂ))
    (leaves : ∀ env offset op, Conserves Positive weight (leaf env offset op))
    (callees : ∀ name args offset, Conserves Positive weight (calls name args offset))
    (env : SystemInstrument.Environment) (offset : Nat)
    (program : FormalRV.System.SysProg.SysProg) :
    Conserves Positive weight (SystemInstrument.run leaf calls env offset program) :=
  run_conserves Positive weight leaf calls leaves callees env offset program

#verify_clean measurement_conserves
#verify_clean unitary_conserves
#verify_clean skipped_measurement_weight
#verify_clean duplicated_skip_not_normalized
#verify_clean program_conserves

end FormalRV.QParamSpecSys.SystemInstrumentQuantum
