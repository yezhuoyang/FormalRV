import FormalRV.Examples.EncoderPhase.PhysicalInitialization
import FormalRV.Examples.EncoderPhase.SourceAutomatic
import FormalRV.Compile.System.Physical.SystemPhysicalWord

/-! Source-linked preparation at the actual live output boundary, after the scheduled
maintenance CNOTs and before retirement. A strict reader supplies the complete physical gate
word; the existing signed checker proves logical Y+, the code stabilizer and clean syndrome. -/
namespace FormalRV.Examples.EncoderPhase.LivePreparation

open Matrix FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentQuantum
open SystemPhysicalInstrument SystemInstrumentTransport PhysicalExecution
open SystemControlled PreparationExecution SignedPauliMatrix
open FormalRV.Framework.PauliSem
open scoped ComplexOrder

def gates := (SystemPhysicalWord.read Automatic.env block ((Baseline.ops.take 9).drop 2)).get
  (by decide +kernel)

def ambientCode : FormalRV.QParamQEC.Syntax.CodeBlock :=
  {code with name := "PhasePairWithCheck", n := 3, stabs := code.stabs ++ [.uniform .z [2]]}

def rows : List PauliString :=
  [⟨.plus, [.Z, .Z, .I]⟩, ⟨.plus, [.I, .I, .Z]⟩, ⟨.plus, [.Y, .X, .I]⟩]

theorem requested_rows : EncoderCodeContract.requested 1 ambientCode = some rows := by
  decide +kernel

theorem actual_word_checked : EncoderCodeContract.check ambientCode gates = true := by
  decide +kernel

noncomputable def operator := chronologicalProduct (gates.map EncoderExecution.operator)
noncomputable def vector := operator *ᵥ EncoderZeroState.state 3
noncomputable def density := pureDensity vector

theorem vector_rows : ∀ p ∈ rows, signedMatrix 3 p *ᵥ vector = vector := by
  have h := EncoderCodeContract.accepted_rows ambientCode gates rows requested_rows
    actual_word_checked
  simpa only [EncoderExecution.word] using h

theorem density_rows : ∀ p ∈ rows,
    signedMatrix 3 p * density = density ∧ density * signedMatrix 3 p = density := by
  intro p member
  have hp : p.phase = .plus := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> rfl
  exact EncoderMaintenance.pure_fixed _ vector
    (signedMatrix_hermitian 3 p (Or.inl hp))
    (vector_rows p member)

theorem normalized : Matrix.trace density = 1 ∧ density.PosSemidef := by
  have h := EncoderCodeContract.normalized gates
  rw [EncoderExecution.word] at h
  exact ⟨EncoderMaintenance.pure_trace vector h, EncoderMaintenance.pure_positive vector⟩

theorem prefix_run (first second : SysOp) (tail : List SysOp)
    (hfirst : SystemPhysicalInstrument.read Automatic.env block first = some (.prepare [0, 1]))
    (hsecond : SystemPhysicalInstrument.read Automatic.env block second = some (.prepare [2]))
    (hword : SystemPhysicalWord.read Automatic.env block tail = some gates)
    (state : DensityState (Fin 8)) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) Automatic.env 0
        (Materialize.asProgram (first :: second :: tail)) state =
      .ok [{quantum := Matrix.trace state.quantum • density, records := state.records}] := by
  have wordRun := SystemPhysicalWord.execute_word Automatic.env block tail gates hword
    (fun _ _ _ _ ↦ .error .unsupportedLeaf) 0
  change follow (leaf block Automatic.env 0 first state)
    (fun next ↦ follow (leaf block Automatic.env 0 second next)
      (run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) Automatic.env 0
        (Materialize.asProgram tail))) = _
  simp only [leaf, hfirst, hsecond, Action.step, channel, follow, collect]
  rw [wordRun]
  simp only [SystemInstrumentQuantum.unitary, List.append_nil]
  rw [PhysicalInitialization.arena_reset, Matrix.mul_smul, Matrix.smul_mul,
    ← PreparationObservation.pureDensity_mulVec]
  rfl

/-- Each differently scheduled actual listing produces the same requested state while live. -/
theorem live_all_profiles (ops : List SysOp)
    (member : ops ∈ [Baseline.ops, SlowRoute.ops, SlowDecode.ops, SlowPrepare.ops])
    (state : DensityState (Fin 8)) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) Automatic.env 0
        (Materialize.asProgram (ops.take 9)) state =
      .ok [{quantum := Matrix.trace state.quantum • density, records := state.records}] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals exact prefix_run _ _ _ (by rfl) (by rfl) (by rfl) state

/-- These are the original QEC code's stabilizers, placed in the actual three-wire arena. -/
theorem original_code_space : MaintenanceQuantum.InCode code 3 0 density := by
  intro row member
  have same : row = .uniform .z [0, 1] := by simpa only [code, List.mem_singleton] using member
  subst row
  change signedMatrix 3 ⟨.plus, [.Z, .Z, .I]⟩ * density = density ∧
    density * signedMatrix 3 ⟨.plus, [.Z, .Z, .I]⟩ = density
  exact density_rows _ (by simp [rows])

/-- The logical Y observable comes from the original source code declaration. -/
theorem original_logical_y (p : PauliString)
    (selected : CodeInterpretation.selectedLogical code .y 0 = some p) :
    signedMatrix 3 (AddressedPauliMatrix.ambient 3 code.n id p) * density = density ∧
      density * signedMatrix 3 (AddressedPauliMatrix.ambient 3 code.n id p) = density := by
  have same : p = ⟨.plus, [.Y, .X]⟩ := Option.some.inj (selected.symm.trans declared_output_rows.1)
  subst p
  change signedMatrix 3 ⟨.plus, [.Y, .X, .I]⟩ * density = density ∧
    density * signedMatrix 3 ⟨.plus, [.Y, .X, .I]⟩ = density
  exact density_rows _ (by simp [rows])

theorem source_link :
    PreparationSourceRegion.read source code Baseline.timing Automatic.env Baseline.ops =
      some SourceAutomatic.receipt := SourceAutomatic.source_read

/-- A trace-one input produces a nonzero state satisfying the actual source preparation. -/
theorem live_source_correct (state : DensityState (Fin 8)) (input_trace : weight state = 1) :
    run (leaf block) (fun _ _ _ _ ↦ .error .unsupportedLeaf) Automatic.env 0
        (Materialize.asProgram (Baseline.ops.take 9)) state =
      .ok [{quantum := density, records := state.records}] ∧
    density.PosSemidef ∧ Matrix.trace density = 1 ∧
    MaintenanceQuantum.InCode code 3 0 density ∧
    ∀ p, CodeInterpretation.selectedLogical code .y 0 = some p →
      signedMatrix 3 (AddressedPauliMatrix.ambient 3 code.n id p) * density = density := by
  refine ⟨?_, normalized.2, normalized.1, original_code_space,
    fun p selected ↦ (original_logical_y p selected).1⟩
  have h := live_all_profiles Baseline.ops (by simp) state
  change Matrix.trace state.quantum = 1 at input_trace
  simpa only [input_trace, one_smul] using h

#verify_clean requested_rows
#verify_clean actual_word_checked
#verify_clean vector_rows
#verify_clean density_rows
#verify_clean normalized
#verify_clean prefix_run
#verify_clean live_all_profiles
#verify_clean original_code_space
#verify_clean original_logical_y
#verify_clean source_link
#verify_clean live_source_correct

end FormalRV.Examples.EncoderPhase.LivePreparation
