import FormalRV.QParamSpecSys.Public.PublicGadgetContract
import FormalRV.QParamSpecSys.CallContracts.CallContractCoordinates

/-! Reuse a public certificate at a source call with different argument expressions or local
bindings. The evaluated formal bindings and entry time must agree exactly. The source layout,
all resource proofs and every public effect are retained; no callee checker is rerun.
-/
namespace FormalRV.QParamSpecSys.PublicGadgetArguments
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices GadgetServices
set_option autoImplicit false

variable {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
  {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
  {oldLocals newLocals : Bindings} {active : List String} {oldOffset newOffset : Nat}
  {name : String} {oldArgs newArgs : List IdxExpr} {oldTime newTime : Time}
  {gadget : SysGadget}
  (arguments : SourceCompletion.arguments globals newLocals gadget newArgs =
    SourceCompletion.arguments globals oldLocals gadget oldArgs)
  (entry : SourceCompletion.start globals newLocals newOffset newTime =
    SourceCompletion.start globals oldLocals oldOffset oldTime)
  (saved : Block timing gadgets globals fields extra
    (SourceCompletion.arguments globals oldLocals gadget oldArgs) (name :: active)
    (SourceCompletion.start globals oldLocals oldOffset oldTime) gadget.body)

include arguments in
theorem span : SourceCompletion.span globals newLocals gadget newArgs =
    SourceCompletion.span globals oldLocals gadget oldArgs := by
  unfold SourceCompletion.span
  rw [arguments]

def child : Block timing gadgets globals fields extra
    (SourceCompletion.arguments globals newLocals gadget newArgs) (name :: active)
    (SourceCompletion.start globals newLocals newOffset newTime) gadget.body where
  groups := saved.groups
  actions := saved.actions
  layout := by rw [arguments, entry]; exact saved.layout
  registry := saved.registry

/-- The instruction list is unchanged, so existing scheduling-independent lower theorems
can be reused through this equality as well as the public upper certificate. -/
theorem operations : (child arguments entry saved).groups.flatMap CertifiedGroup.ops =
    saved.groups.flatMap CertifiedGroup.ops := rfl

def resources (contract : SymbolicCallContract.Contract saved) :
    SymbolicCallContract.Contract (child arguments entry saved) where
  proof := {
    storage := CallContractCoordinates.interval contract.proof.storage _ _ entry
      (congrArg₂ Nat.add entry (span arguments))
    memory := contract.proof.memory
    memoryBound := contract.proof.memoryBound
    physicalBound := contract.proof.physicalBound
    returns := contract.proof.returns }
  profile := contract.profile
  named := contract.named
  admitted := by
    change ReservationAdmission.parentFits saved.groups _ = true
    rw [entry, span arguments]
    exact contract.admitted

theorem summary (contract : SymbolicCallContract.Contract saved) :
    memorySummary (resources arguments entry saved contract).proof.storage
      (resources arguments entry saved contract).proof.memory =
      memorySummary contract.proof.storage contract.proof.memory := by
  simp only [resources, child, memorySummary, CallContractCoordinates.interval, entry, span arguments]

def certificate {publicSpecs : List (String × GadgetInterfaceSpec.Declaration)}
    (contract : PublicGadgetContract.Certificate publicSpecs saved) :
    PublicGadgetContract.Certificate publicSpecs (child arguments entry saved) where
  authored := contract.authored
  named := contract.named
  resources := resources arguments entry saved contract.resources
  memory := by
    rw [summary]
    simpa only [PublicGadgetContract.atCall, arguments] using contract.memory
  routing := contract.routing
  protocol := by
    change PublicProtocolContract.Certificate
      (PublicGadgetContract.atCall contract.authored globals newLocals gadget newArgs)
      timing (envOf globals) (SourceCompletion.start globals newLocals newOffset newTime)
      (SourceCompletion.start globals newLocals newOffset newTime +
        SourceCompletion.span globals newLocals gadget newArgs)
      (saved.groups.flatMap CertifiedGroup.ops)
    simpa only [PublicGadgetContract.atCall, arguments, entry, span arguments] using contract.protocol

#verify_clean span
#verify_clean child
#verify_clean operations
#verify_clean resources
#verify_clean summary
#verify_clean certificate
end FormalRV.QParamSpecSys.PublicGadgetArguments
