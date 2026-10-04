import FormalRV.Compile.System.Physical.SystemFrameExecution
import FormalRV.Compile.System.Physical.SystemGuardAssembly
import FormalRV.Compile.Code.PauliWordMatrix

/-! Reuse the inferred guard boundary with the executable data-frame reader. Read-only
services have identity quantum action for every width and record state, but their recorded
events, duration, payload and readiness obligations remain in the canonical plan/certificate.
Only the guarded body's local proof is required for composition. -/
namespace FormalRV.Compile.SystemFrameGuard

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open FormalRV.Framework.PauliSem SystemInstrument SystemInstrumentQuantum SignedPauliMatrix
set_option autoImplicit false

def identityWord (width : Nat) : PauliString :=
  ⟨.plus, (List.range width).map (fun _ ↦ .I)⟩

theorem identity_matrix (width : Nat) : signedMatrix width (identityWord width) = 1 := by
  simpa [identityWord, PauliString.identity] using PauliWordMatrix.signedMatrix_identity width

theorem service_read (width base : Nat) (env : Environment) (bands : List RecordBand)
    (start : Time) (valid : Protocol.bandsValid env bands = true) :
    SystemFrameExecution.read width base env (SystemGuardRead.operation bands start) =
      some (identityWord width) := by
  simp [SystemFrameExecution.read, DirectFrame.clean, SystemGuardRead.operation, valid,
    SystemConsumer.frameWord, Lifetimes.validSites, Lifetimes.unique, identityWord]

theorem service_identity (width base : Nat)
    (fallback : Leaf (AddressedPauliMatrix.Density width)) (env : Environment) (offset : Nat)
    (op : SysOp) (accepted : SystemGuardValidation.serviceCheck env op.reads op = true)
    (state : State (AddressedPauliMatrix.Density width)) :
    SystemFrameExecution.leaf width base fallback env offset op state = .ok [state] := by
  have shape := SystemGuardValidation.service_shape env op.reads op accepted
  have valid := SystemGuardValidation.service_valid env op.reads op accepted
  have read := service_read width base env op.reads op.startAt valid
  rw [← shape] at read
  rw [SystemFrameExecution.checked_step width base fallback env offset op _
    (congrArg SysOp.kind shape) read]
  simp [SystemFrameExecution.step, identity_matrix, SystemInstrumentQuantum.unitary, pureStep]

/-- The target retains every control and body error; source selection is checked at entry. -/
theorem execution (width base : Nat) (fallback : Leaf (AddressedPauliMatrix.Density width))
    {timing : SysParams} {env : Environment} {offset : Nat} {seam : Option RecordBand}
    {source : List SystemSelectors.Selector} {target : SysProg}
    (plan : SystemGuardAssembly.Plan timing env offset seam source target)
    (groups : List (List Protocol.RecordKey))
    (resolved : SystemSelectors.expectedGroups env seam source = some groups)
    (calls : Calls (AddressedPauliMatrix.Density width))
    (state : State (AddressedPauliMatrix.Density width)) :
    run (SystemFrameExecution.leaf width base fallback) calls env offset target state =
      if SystemSelectors.observed state.records groups then
        run (SystemFrameExecution.leaf width base fallback) calls env offset plan.view.body state
      else .ok [state] := by
  rw [SystemGuardAssembly.read_execution_of _ (service_identity width base fallback)
    env offset target plan.view plan.assembled calls state]
  have accepted := plan.accepted
  simp only [SystemGuardAssembly.check, Bool.and_eq_true] at accepted
  exact SystemSelectors.checked_guard env seam source plan.view.bands groups accepted.1.1.1.1
    resolved _ calls offset plan.view.body state

theorem body_contract (width base : Nat)
    (fallback : Leaf (AddressedPauliMatrix.Density width))
    {timing : SysParams} {env : Environment} {offset : Nat} {seam : Option RecordBand}
    {source : List SystemSelectors.Selector} {target : SysProg}
    (plan : SystemGuardAssembly.Plan timing env offset seam source target)
    (groups : List (List Protocol.RecordKey))
    (resolved : SystemSelectors.expectedGroups env seam source = some groups)
    (calls : Calls (AddressedPauliMatrix.Density width))
    (inv : State (AddressedPauliMatrix.Density width) → Prop)
    (sourceBody : Step (AddressedPauliMatrix.Density width))
    (proved : StepContract inv sourceBody
      (run (SystemFrameExecution.leaf width base fallback) calls env offset plan.view.body)) :
    StepContract inv (fun state ↦ if SystemSelectors.observed state.records groups then
      sourceBody state else pureStep state)
      (run (SystemFrameExecution.leaf width base fallback) calls env offset target) := by
  intro state valid
  rw [execution width base fallback plan groups resolved]
  dsimp only
  split
  · exact proved state valid
  · exact pureStep_contract inv state valid

#verify_clean identity_matrix
#verify_clean service_read
#verify_clean service_identity
#verify_clean execution
#verify_clean body_contract

end FormalRV.Compile.SystemFrameGuard
