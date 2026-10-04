import FormalRV.Examples.FrameExecution.Controls
import FormalRV.Compile.System.Physical.SystemFrameGuard

/-! Complete quantum execution of both conditional-frame harnesses, at all three audited
payloads. The source-linked guard and frame receipts compose with the actual two physical
measurements and decoder. All four measurement outcomes retain their unnormalized matrices
and records. The resource/path certificates remain those in Controls. -/
namespace FormalRV.Examples.FrameExecution.QuantumControls

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def target (faster : Bool) : SysProg := if faster then Controls.fast.body else Controls.slow.body
def timing (faster : Bool) :=
  if faster then Controls.FastTaken.timing else Controls.SlowTaken.timing
def env (n : Fin 3) : Environment := Controls.env n.val
def boundary (faster : Bool) := Controls.boundary (target faster)

theorem inferred (faster : Bool) (n : Fin 3) :
    (SystemGuardAssembly.assemble (timing faster) (env n) 0 none Controls.selectors
      (boundary faster)).isSome = true := by
  fin_cases n <;> cases faster <;> decide +kernel

def plan (faster : Bool) (n : Fin 3) :=
  (SystemGuardAssembly.assemble (timing faster) (env n) 0 none Controls.selectors
    (boundary faster)).get (inferred faster n)

def sourceFrame : FormalRV.QParamQEC.Syntax.Prog := match conditional_slow.source with
  | .stmt (.condFrame _ factors) => .stmt (.frame factors)
  | _ => .skip

def bodyOps (faster : Bool) (n : Fin 3) :=
  (Lifetimes.flatten (plan faster n).view.body).getD []

theorem body_checked (faster : Bool) (n : Fin 3) :
    (DirectFrame.certify steane_x.code (env n) sourceFrame (bodyOps faster n)).isSome = true := by
  fin_cases n <;> cases faster <;> decide +kernel

def receipt (faster : Bool) (n : Fin 3) :=
  (DirectFrame.certify steane_x.code (env n) sourceFrame (bodyOps faster n)).get
    (body_checked faster n)

def groups (n : Fin 3) : List (List Protocol.RecordKey) :=
  [(List.range n.val).map (fun i ↦ (.c, i)), [(.c, 1)]]

theorem original_groups (n : Fin 3) :
    SystemSelectors.expectedGroups (env n) none Controls.selectors = some (groups n) := by
  fin_cases n <;> decide +kernel

noncomputable def backend := SystemFrameExecution.leaf 7 0 steane_x.fallback

noncomputable def update (n : Fin 3) (state : State (AddressedPauliMatrix.Density 7)) :=
  if SystemSelectors.observed state.records (groups n) then
    {state with quantum := DirectFrame.action 7 steane_x.receipt.expected state.quantum}
  else state

theorem boundary_execution (faster : Bool) (n : Fin 3)
    (calls : Calls (AddressedPauliMatrix.Density 7))
    (state : State (AddressedPauliMatrix.Density 7)) :
    run backend calls (env n) 0 (boundary faster) state = .ok [update n state] := by
  unfold backend
  rw [SystemFrameGuard.execution 7 0 steane_x.fallback (plan faster n) (groups n)
    (original_groups n)]
  have body := SystemFrameExecution.receipt_run (receipt faster n) steane_x.fallback 0 calls
    (plan faster n).view.body (by fin_cases n <;> cases faster <;> decide +kernel) state
  have base : (receipt faster n).factor.patch.eval (env n) * steane_x.code.n = 0 := by
    fin_cases n <;> cases faster <;> decide +kernel
  have word : (receipt faster n).expected = steane_x.receipt.expected := by
    fin_cases n <;> cases faster <;> decide +kernel
  rw [base, word] at body
  change run (SystemFrameExecution.leaf 7 0 steane_x.fallback) calls (env n) 0
    (plan faster n).view.body state =
      .ok [{state with quantum := DirectFrame.action 7 steane_x.receipt.expected state.quantum}]
    at body
  rw [body]
  simp only [update]
  split <;> rfl

def prelude : List SysOp := match target false with
  | .seq (.op a) (.seq (.op b) (.seq (.op c) _)) => [a, b, c]
  | _ => []
def first := prelude[0]'(by decide +kernel)
def second := prelude[1]'(by decide +kernel)
def decoder := prelude[2]'(by decide +kernel)

theorem target_shape (faster : Bool) : target faster =
    .seq (.op first) (.seq (.op second) (.seq (.op decoder) (boundary faster))) := by
  cases faster <;> rfl

theorem prelude_execution (n : Fin 3) :
    backend (env n) 0 first = SystemInstrumentQuantum.measure
      (FormalRV.PauliRotation.axisMat 7 [⟨0, .z⟩]) .c 0 ∧
    backend (env n) 0 second = SystemInstrumentQuantum.measure
      (FormalRV.PauliRotation.axisMat 7 [⟨1, .z⟩]) .c 1 ∧
    backend (env n) 0 decoder = pureStep := by
  exact ⟨rfl, rfl, rfl⟩

noncomputable def project (wire : Nat) (bit : Bool)
    (state : State (AddressedPauliMatrix.Density 7)) :=
  let projector := FormalRV.PauliRotation.projHalf
    (FormalRV.PauliRotation.axisMat 7 [⟨wire, .z⟩]) bit
  measuredState state .c wire bit (projector * state.quantum * projector)

noncomputable def branch (n : Fin 3) (b0 b1 : Bool)
    (state : State (AddressedPauliMatrix.Density 7)) :=
  update n (project 1 b1 (project 0 b0 state))

/-- Successful full-file execution on every input matrix, with all four classical outcomes.
No success premise, basis-state restriction, or erased branch sum is used. -/
theorem full_execution (faster : Bool) (n : Fin 3)
    (state : State (AddressedPauliMatrix.Density 7)) :
    execute backend [] [] 0 (env n) 0 (target faster) state =
      .ok [branch n false false state, branch n false true state,
        branch n true false state, branch n true true state] := by
  rw [execute, target_shape]
  simp only [run, (prelude_execution n).1, (prelude_execution n).2.1,
    (prelude_execution n).2.2, SystemInstrumentQuantum.measure, List.map_cons, List.map_nil,
    follow, collect, pureStep, boundary_execution, List.append_nil, List.cons_append,
    List.nil_append]
  rfl

theorem machine_controls :
    MachineContract.check Controls.SlowTaken.timing Controls.SlowTaken.program.env
      {Controls.SlowTaken.supply with decoders := 0} 7 Controls.SlowTaken.ops = false ∧
    MachineContract.check Controls.SlowTaken.timing Controls.SlowTaken.program.env
      {Controls.SlowTaken.supply with classicalBitsPerUs := 1} 7 Controls.SlowTaken.ops = false ∧
    (Protocol.run {Controls.SlowTaken.timing with decoderLatencyNs := 1501}
      Controls.SlowTaken.program.env Controls.SlowTaken.ops (Protocol.initial [])).isNone ∧
    (Protocol.run {Controls.FastTaken.timing with decoderLatencyNs := 1501}
      Controls.FastTaken.program.env Controls.FastTaken.ops (Protocol.initial [])).isNone ∧
    (Protocol.run Controls.FastTaken.timing Controls.FastTaken.program.env
      (Controls.FastTaken.ops.filter (fun op ↦ op.kind != .decodeSyndrome (.lit 1)))
      (Protocol.initial [])).isNone := by decide +kernel

#verify_clean inferred
#verify_clean body_checked
#verify_clean original_groups
#verify_clean boundary_execution
#verify_clean target_shape
#verify_clean prelude_execution
#verify_clean full_execution
#verify_clean machine_controls

end FormalRV.Examples.FrameExecution.QuantumControls
