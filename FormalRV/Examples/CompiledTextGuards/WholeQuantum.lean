import FormalRV.Examples.CompiledTextGuards.Quantum
import FormalRV.Compile.System.Physical.QecReadoutControl
import FormalRV.Compile.System.Physical.QecControlEffects

/-! Complete source-to-system quantum execution for the text-linked example, on both machines
and for every natural loop count. The prefix includes both measurements and the explicit
decoder; the suffix reuses its existing guarded-loop proof. All unnormalized measurement
branches and their records are retained. Resource admission is a separate certificate. -/
namespace FormalRV.Examples.CompiledTextGuards.WholeQuantum
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument Quantum

noncomputable def sourceLeaf :=
  QecReadoutControl.leaf code "LogicData" (QecFrameControl.leaf code)

noncomputable def readout := SystemBlockReadout.leaf
  (⟨.data, 0⟩ : SystemEncoder.Block code.n) (fun _ _ _ _ ↦ .error .unsupportedLeaf)

noncomputable def physical := SystemFrameExecution.leaf code.n 0 readout

def measurement (slowMachine second : Bool) : SysOp :=
  {kind := .measure 1, qubits := [⟨.data, .lit 0, none, none⟩],
    startAt := ns (if second then (if slowMachine then 1100 else 500) else 0),
    writes := [band (if second then 1 else 0) (if second then 1 else 0)]}

def decoder (slowMachine : Bool) : SysOp :=
  {kind := .decodeSyndrome (.lit 1), qubits := [],
    startAt := ns (if slowMachine then 2200 else 1000),
    reads := [band 0 1]}

theorem whole_output (slowMachine : Bool) : (inputFile slowMachine).body =
    .seq (.op (measurement slowMachine false))
      (.seq (.op (measurement slowMachine true))
        (.seq (.op (decoder slowMachine)) (target slowMachine))) := by
  cases slowMachine <;> decide +kernel

theorem observable : SignedPauliMatrix.signedMatrix code.n ⟨.plus, [.Z]⟩ =
    FormalRV.PauliRotation.axisMat code.n [⟨0, .z⟩] := by
  simp only [SignedPauliMatrix.signedMatrix, SignedPauliMatrix.phaseScalar, one_smul]
  rfl

theorem physical_measurement (slowMachine second : Bool) (scope : Environment) (offset : Nat) :
    physical scope offset (measurement slowMachine second) =
      SystemInstrumentQuantum.measure (FormalRV.PauliRotation.axisMat code.n [⟨0, .z⟩])
        .c (if second then 1 else 0) := by
  cases second <;> rfl

theorem source_measurement (second : Bool) (scope : Environment) :
    sourceLeaf scope (.measLogical (factor .z)
      ⟨.lit (if second then 1 else 0), .lit (if second then 2 else 1)⟩) =
      SystemInstrumentQuantum.measure (FormalRV.PauliRotation.axisMat code.n [⟨0, .z⟩])
        .c (if second then 1 else 0) := by
  unfold sourceLeaf
  rw [QecReadoutControl.selected_measurement code "LogicData" _ scope _ _
    ⟨.plus, [.Z]⟩ (by decide +kernel) rfl rfl rfl (by cases second <;> rfl) rfl,
    observable]
  rfl

theorem physical_decoder (slowMachine : Bool) (scope : Environment) (offset : Nat) :
    physical scope offset (decoder slowMachine) = pureStep := by rfl

theorem source_decoder (scope : Environment) :
    sourceLeaf scope (.decode (.lit 1) (some (.cRec, ⟨.lit 0, .lit 2⟩))) = pureStep := rfl

theorem suffix_agrees (sourceCalls : QecSystemControl.SourceCalls
    (AddressedPauliMatrix.Density code.n)) (scope : Environment) :
    QecSystemControl.run sourceLeaf sourceCalls none scope sourceSuffix =
      QecSystemControl.run (QecFrameControl.leaf code) sourceCalls none scope sourceSuffix := by
  apply QecControlEffects.run_agree
  intro inside instruction member
  simp only [sourceSuffix, QecControlEffects.statements, List.singleton_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> rfl

theorem full_run (slowMachine : Bool) (scope : Environment) (offset : Nat)
    (sourceCalls : QecSystemControl.SourceCalls (AddressedPauliMatrix.Density code.n))
    (calls : Calls (AddressedPauliMatrix.Density code.n)) :
    run physical calls scope offset (inputFile slowMachine).body =
      QecSystemControl.run sourceLeaf sourceCalls none scope source.body := by
  have rest := (refinement slowMachine scope offset readout sourceCalls calls).sound
    (SystemFrameGuard.service_identity code.n 0 readout)
  have sm0 := source_measurement false scope
  have sm1 := source_measurement true scope
  simp only [Bool.false_eq_true, ↓reduceIte] at sm0 sm1
  rw [whole_output]
  funext state
  change follow (physical scope offset (measurement slowMachine false) state)
    (fun s ↦ follow (physical scope offset (measurement slowMachine true) s)
      (fun t ↦ follow (physical scope offset (decoder slowMachine) t)
        (run physical calls scope offset (target slowMachine)))) =
    follow (sourceLeaf scope (.measLogical (factor .z) ⟨.lit 0, .lit 1⟩) state)
      (fun s ↦ follow (sourceLeaf scope (.measLogical (factor .z) ⟨.lit 1, .lit 2⟩) s)
        (fun t ↦ follow (sourceLeaf scope
          (.decode (.lit 1) (some (.cRec, ⟨.lit 0, .lit 2⟩))) t)
          (QecSystemControl.run sourceLeaf sourceCalls none scope sourceSuffix)))
  rw [physical_measurement, physical_measurement, physical_decoder,
    sm0, sm1, source_decoder, suffix_agrees]
  rw [rest]
  simp only [Bool.false_eq_true, ↓reduceIte, physical]

theorem execution (slowMachine : Bool) (scope : Environment) (offset : Nat)
    (sourceCalls : QecSystemControl.SourceCalls (AddressedPauliMatrix.Density code.n))
    (gadgets : List SysGadget) (globals : Materialize.Bindings) (fuel : Nat) :
    execute physical gadgets globals fuel scope offset (inputFile slowMachine).body =
      QecSystemControl.run sourceLeaf sourceCalls none scope source.body := by
  rw [SystemInstrumentConservation.execute_eq_run_dispatch]
  exact full_run slowMachine scope offset sourceCalls _

noncomputable def outcome (index : Nat) (bit : Bool)
    (state : State (AddressedPauliMatrix.Density code.n)) :=
  let projector := FormalRV.PauliRotation.projHalf
    (FormalRV.PauliRotation.axisMat code.n [⟨0, .z⟩]) bit
  measuredState state .c index bit
    (projector * state.quantum * projector)

noncomputable def finished (n : Nat) (state : State (AddressedPauliMatrix.Density code.n)) :=
  iterateState afterTrip n (afterFirst state)

noncomputable def outputs (n : Nat) (state : State (AddressedPauliMatrix.Density code.n)) :=
  [finished n (outcome 1 false (outcome 0 false state)),
   finished n (outcome 1 true (outcome 0 false state)),
   finished n (outcome 1 false (outcome 0 true state)),
   finished n (outcome 1 true (outcome 0 true state))]

theorem source_success (scope : Environment)
    (sourceCalls : QecSystemControl.SourceCalls (AddressedPauliMatrix.Density code.n))
    (state : State (AddressedPauliMatrix.Density code.n)) :
    QecSystemControl.run sourceLeaf sourceCalls none scope source.body state =
      .ok (outputs (scope "n") state) := by
  have sm0 := source_measurement false scope
  have sm1 := source_measurement true scope
  simp only [Bool.false_eq_true, ↓reduceIte] at sm0 sm1
  change follow (sourceLeaf scope (.measLogical (factor .z) ⟨.lit 0, .lit 1⟩) state)
    (fun s ↦ follow (sourceLeaf scope (.measLogical (factor .z) ⟨.lit 1, .lit 2⟩) s)
      (fun t ↦ follow (sourceLeaf scope
        (.decode (.lit 1) (some (.cRec, ⟨.lit 0, .lit 2⟩))) t)
        (QecSystemControl.run sourceLeaf sourceCalls none scope sourceSuffix))) = _
  rw [sm0, sm1, source_decoder, suffix_agrees]
  simp only [SystemInstrumentQuantum.measure, List.map_cons, List.map_nil,
    follow, collect, pureStep, source_summary, List.append_nil, List.cons_append]
  rfl

/-- Successful output is explicit and nonempty for the entire compiled program, with no
assumed success of its measurements, decoder, guarded frames or loop. -/
theorem successful_execution (slowMachine : Bool) (scope : Environment) (offset : Nat)
    (gadgets : List SysGadget) (globals : Materialize.Bindings) (fuel : Nat)
    (state : State (AddressedPauliMatrix.Density code.n)) :
    execute physical gadgets globals fuel scope offset (inputFile slowMachine).body state =
      .ok (outputs (scope "n") state) ∧ (outputs (scope "n") state).length = 4 := by
  constructor
  · rw [execution slowMachine scope offset (fun _ _ _ ↦ pureStep), source_success]
  · rfl

#verify_clean whole_output
#verify_clean observable
#verify_clean physical_measurement
#verify_clean source_measurement
#verify_clean physical_decoder
#verify_clean source_decoder
#verify_clean suffix_agrees
#verify_clean full_run
#verify_clean execution
#verify_clean source_success
#verify_clean successful_execution
end FormalRV.Examples.CompiledTextGuards.WholeQuantum
