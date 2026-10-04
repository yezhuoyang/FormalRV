import FormalRV.Compile.System.Physical.DirectFrame
import FormalRV.Compile.System.Protocol.SystemSelectors
import FormalRV.Compile.System.Physical.SystemPhysicalInstrument
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSummary
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentFlatten

/-! Connect the existing source-linked Pauli-frame receipt to actual SystemInstrument execution.
This modular reader extension handles annotated data frames, with the original grouped record
predicate. Every other opcode retains the supplied physical reader, including its failures.
The matrices and phase-cancellation proof are reused from DirectFrame. Resource, decoded-record
readiness and full-window ownership remain obligations of the canonical system certificate. -/
namespace FormalRV.Compile.SystemFrameExecution

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open FormalRV.Framework.PauliSem SystemInstrument SystemInstrumentQuantum SignedPauliMatrix
set_option autoImplicit false

def read (width base : Nat) (env : Environment) (op : SysOp) : Option PauliString :=
  if DirectFrame.clean {op with reads := []} && Protocol.bandsValid env op.reads then
    SystemConsumer.frameWord width base env op
  else none

noncomputable def step (width : Nat) (env : Environment) (op : SysOp) (word : PauliString) :
    Step (AddressedPauliMatrix.Density width) := fun state ↦
  if selected env op.reads state.records then unitary (signedMatrix width word) state
  else pureStep state

/-- Only frame instructions select the extension. An invalid frame is an explicit error,
never a successful no-op or a retry through a more permissive fallback reader. -/
noncomputable def leaf (width base : Nat) (fallback : Leaf (AddressedPauliMatrix.Density width)) :
    Leaf (AddressedPauliMatrix.Density width) := fun env offset op ↦
  if op.kind = .pauliFrameUpdate then
    match read width base env op with
    | none => fun _ ↦ .error .unsupportedLeaf
    | some word => step width env op word
  else fallback env offset op

theorem other_opcode (width base : Nat) (fallback) (env : Environment) (offset : Nat)
    (op : SysOp) (other : op.kind ≠ .pauliFrameUpdate) :
    leaf width base fallback env offset op = fallback env offset op := by
  simp only [leaf, if_neg other]

theorem checked_step (width base : Nat) (fallback) (env : Environment) (offset : Nat)
    (op : SysOp) (word : PauliString) (frame : op.kind = .pauliFrameUpdate)
    (accepted : read width base env op = some word) :
    leaf width base fallback env offset op = step width env op word := by
  simp only [leaf, if_pos frame, accepted]

theorem invalid_frame (width base : Nat) (fallback) (env : Environment) (offset : Nat)
    (op : SysOp) (frame : op.kind = .pauliFrameUpdate)
    (rejected : read width base env op = none) (state) :
    leaf width base fallback env offset op state = .error .unsupportedLeaf := by
  simp only [leaf, if_pos frame, rejected]

/-- Conditional frames retain each XOR band and their conjunction; empty reads mean true. -/
theorem conditional (width : Nat) (env : Environment) (op : SysOp) (word : PauliString)
    (state : State (AddressedPauliMatrix.Density width)) :
    step width env op word state = if selected env op.reads state.records then
      .ok [{state with quantum := DirectFrame.action width word state.quantum}]
    else .ok [state] := rfl

theorem read_phase (width base : Nat) (env : Environment) (op : SysOp) (word : PauliString)
    (accepted : read width base env op = some word) : word.phase = .plus := by
  unfold read at accepted
  split at accepted
  · unfold SystemConsumer.frameWord at accepted
    obtain ⟨groups, _, found⟩ := Option.bind_eq_some_iff.mp accepted
    dsimp only at found
    split at found
    · cases Option.some.inj found
      rfl
    · contradiction
  · contradiction

/-- Accepted conditional frames preserve positivity and total quantum weight, including
the skipped branch. This discharges the standard local conservation interface. -/
theorem checked_conserves (width base : Nat) (fallback) (env : Environment) (offset : Nat)
    (op : SysOp) (word : PauliString) (frame : op.kind = .pauliFrameUpdate)
    (accepted : read width base env op = some word) :
    SystemInstrumentConservation.Conserves Positive weight
      (leaf width base fallback env offset op) := by
  rw [checked_step width base fallback env offset op word frame accepted]
  have real : word.phase = .plus ∨ word.phase = .minus :=
    Or.inl (read_phase width base env op word accepted)
  have conserved := unitary_conserves (signedMatrix width word) (by
    rw [signedMatrix_hermitian width word real]
    exact signedMatrix_involution width word real)
  intro state positive
  dsimp only [step]
  split
  · exact conserved state positive
  · exact SystemInstrumentConservation.pure_conserves Positive weight state positive

theorem receipt_read {code : FormalRV.QParamQEC.Syntax.CodeBlock} {env : Environment}
    {source : FormalRV.QParamQEC.Syntax.Prog} {ops : List SysOp}
    (receipt : DirectFrame.Receipt code env source ops) :
    read code.n (receipt.factor.patch.eval env * code.n) env receipt.operation =
      some receipt.actual := by
  have clean := receipt.metadata
  simp only [DirectFrame.clean, Bool.and_eq_true] at clean
  have reads : receipt.operation.reads = [] := List.isEmpty_iff.mp clean.1.1.1.2
  simp only [read, reads, Protocol.bandsValid, List.all_nil, Bool.and_true]
  have restored : {receipt.operation with reads := []} = receipt.operation := by
    rw [← reads]
  rw [restored, receipt.metadata]
  exact receipt.physical

/-- The original QEC receipt now proves a successful quantum execution, for every input density
matrix and every classical record state. No assumed physical-frame action is a premise. -/
theorem receipt_execution {code : FormalRV.QParamQEC.Syntax.CodeBlock} {env : Environment}
    {source : FormalRV.QParamQEC.Syntax.Prog} {ops : List SysOp}
    (receipt : DirectFrame.Receipt code env source ops)
    (fallback : Leaf (AddressedPauliMatrix.Density code.n)) (offset : Nat)
    (state : State (AddressedPauliMatrix.Density code.n)) :
    leaf code.n (receipt.factor.patch.eval env * code.n) fallback env offset receipt.operation
      state = .ok [{state with quantum := DirectFrame.action code.n receipt.expected state.quantum}]
      := by
  have clean := receipt.metadata
  simp only [DirectFrame.clean, Bool.and_eq_true, beq_iff_eq] at clean
  have frame := clean.1.1.1.1.1
  have reads : receipt.operation.reads = [] := List.isEmpty_iff.mp clean.1.1.1.2
  rw [checked_step _ _ fallback env offset _ _ frame (receipt_read receipt), conditional]
  simp only [reads, selected, List.all_nil, if_true, receipt.correct]

/-- Adding checked read bands does not alter the independently decoded physical Pauli word. -/
theorem receipt_reads {code : FormalRV.QParamQEC.Syntax.CodeBlock} {env : Environment}
    {source : FormalRV.QParamQEC.Syntax.Prog} {ops : List SysOp}
    (receipt : DirectFrame.Receipt code env source ops) (bands : List RecordBand)
    (valid : Protocol.bandsValid env bands = true) :
    read code.n (receipt.factor.patch.eval env * code.n) env
      {receipt.operation with reads := bands} = some receipt.actual := by
  have clean := receipt.metadata
  simp only [DirectFrame.clean, Bool.and_eq_true] at clean
  have empty : receipt.operation.reads = [] := List.isEmpty_iff.mp clean.1.1.1.2
  have restored : {receipt.operation with reads := []} = receipt.operation := by rw [← empty]
  change (if DirectFrame.clean {receipt.operation with reads := []} &&
    Protocol.bandsValid env bands then
      SystemConsumer.frameWord code.n (receipt.factor.patch.eval env * code.n) env receipt.operation
    else none) = some receipt.actual
  rw [valid, Bool.and_true, restored, receipt.metadata]
  exact receipt.physical

/-- Conditional QEC selectors reuse the same code-row receipt and exact grouped-parity bridge.
Decoded readiness is still checked by the resource/protocol certificate for this operation. -/
theorem receipt_conditional {code : FormalRV.QParamQEC.Syntax.CodeBlock} {env : Environment}
    {source : FormalRV.QParamQEC.Syntax.Prog} {ops : List SysOp}
    (receipt : DirectFrame.Receipt code env source ops) (bands : List RecordBand)
    (valid : Protocol.bandsValid env bands = true) (seam : Option RecordBand)
    (selectors : List SystemSelectors.Selector) (groups : List (List Protocol.RecordKey))
    (accepted : SystemSelectors.check env seam selectors bands = true)
    (resolved : SystemSelectors.expectedGroups env seam selectors = some groups)
    (fallback : Leaf (AddressedPauliMatrix.Density code.n)) (offset : Nat)
    (state : State (AddressedPauliMatrix.Density code.n)) :
    leaf code.n (receipt.factor.patch.eval env * code.n) fallback env offset
      {receipt.operation with reads := bands} state =
      if SystemSelectors.observed state.records groups then
        .ok [{state with quantum := DirectFrame.action code.n receipt.expected state.quantum}]
      else .ok [state] := by
  have clean := receipt.metadata
  simp only [DirectFrame.clean, Bool.and_eq_true, beq_iff_eq] at clean
  rw [checked_step _ _ fallback env offset {receipt.operation with reads := bands} _
      clean.1.1.1.1.1
      (receipt_reads receipt bands valid), conditional]
  rw [SystemSelectors.checked_predicate env seam selectors bands groups accepted resolved]
  simp only [receipt.correct]

/-- The local body proof is independent of the caller dispatcher, so it composes under guards. -/
theorem receipt_run {code : FormalRV.QParamQEC.Syntax.CodeBlock} {env : Environment}
    {source : FormalRV.QParamQEC.Syntax.Prog} {ops : List SysOp}
    (receipt : DirectFrame.Receipt code env source ops)
    (fallback : Leaf (AddressedPauliMatrix.Density code.n)) (offset : Nat)
    (calls : Calls (AddressedPauliMatrix.Density code.n))
    (target : SysProg) (flat : Lifetimes.flatten target = some ops)
    (state : State (AddressedPauliMatrix.Density code.n)) :
    run (leaf code.n (receipt.factor.patch.eval env * code.n) fallback)
      calls env offset target state =
      .ok [{state with quantum := DirectFrame.action code.n receipt.expected state.quantum}] := by
  have succeeds : ∀ op ∈ ops, SystemInstrumentSequence.Succeeds
      (leaf code.n (receipt.factor.patch.eval env * code.n) fallback env offset op) := by
    intro op member state
    rw [receipt.systemShape] at member
    have same : op = receipt.operation := by simpa using member
    subst op
    exact ⟨_, receipt_execution receipt fallback offset state⟩
  rw [SystemInstrumentFlatten.run_flatten _ _ env offset target ops flat succeeds]
  simp only [receipt.systemShape, Materialize.asProgram, List.foldr_cons, List.foldr_nil, run,
    receipt_execution, follow, SystemInstrumentSequence.collect_pure]

/-- A complete straight-line target is executed by the existing dispatcher. The source receipt
and strict flattening forbid dropping other instructions while assembling this local contract. -/
theorem receipt_program {code : FormalRV.QParamQEC.Syntax.CodeBlock} {env : Environment}
    {source : FormalRV.QParamQEC.Syntax.Prog} {ops : List SysOp}
    (receipt : DirectFrame.Receipt code env source ops)
    (fallback : Leaf (AddressedPauliMatrix.Density code.n)) (offset : Nat)
    (gadgets : List SysGadget) (globals : Materialize.Bindings) (fuel : Nat)
    (target : SysProg) (flat : Lifetimes.flatten target = some ops)
    (state : State (AddressedPauliMatrix.Density code.n)) :
    execute (leaf code.n (receipt.factor.patch.eval env * code.n) fallback)
      gadgets globals fuel env offset target state =
      .ok [{state with quantum := DirectFrame.action code.n receipt.expected state.quantum}] := by
  rw [SystemInstrumentConservation.execute_eq_run_dispatch]
  exact receipt_run receipt fallback offset _ target flat state

#verify_clean other_opcode
#verify_clean checked_step
#verify_clean invalid_frame
#verify_clean conditional
#verify_clean read_phase
#verify_clean checked_conserves
#verify_clean receipt_read
#verify_clean receipt_execution
#verify_clean receipt_reads
#verify_clean receipt_conditional
#verify_clean receipt_run
#verify_clean receipt_program

end FormalRV.Compile.SystemFrameExecution
