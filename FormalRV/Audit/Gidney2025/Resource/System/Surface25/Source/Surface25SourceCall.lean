import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Certificates.Surface25LocalContract
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25LocalServices
import FormalRV.QParamSpecSys.PrimitiveCallAssembly

/-! The actual extraction call now carries the canonical source, local storage, primitive memory
and all six local service obligations. The enclosing caller's service/memory admission and its
separate physical protocol/SSA certificate are still required. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25SourceCall
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25LocalMemory Surface25LocalSource
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

theorem primitive_body : PrimitiveSourceAssembly.noCalls gadget.body = true := by rfl

def call : SourceServices.Block timing program.gadgets program.witness fields
    Surface25LocalServices.extra [] [] 0 (.call "surfaceRound" args callTime) :=
  PrimitiveCallAssembly.close (gadget := gadget) (profile := Surface25LocalServices.profile)
    (by decide +kernel) found (by decide +kernel) (by decide +kernel)
    source primitive_body Surface25LocalServices.named Surface25LocalContract.localProof
    Surface25LocalServices.accepted

theorem exact_ops : call.groups.flatMap GadgetServices.CertifiedGroup.ops = bodyOps := by
  simp only [call, PrimitiveCallAssembly.close, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem exact_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "surfaceRound" args callTime) bodyOps := by
  rw [← exact_ops]
  exact call.layout.expands

theorem one_reservation : call.groups.map GadgetServices.CertifiedGroup.reservation =
    [Surface25LocalServices.parent] := by rfl

theorem full_window_load (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load call.groups axis time = Surface25LocalServices.parent.load axis time := by
  change (_ + 0) = _
  exact Nat.add_zero _

#verify_clean primitive_body
#verify_clean call
#verify_clean exact_ops
#verify_clean exact_source
#verify_clean one_reservation
#verify_clean full_window_load
end FormalRV.Audit.SystemPaperInputs.Surface25SourceCall
