import FormalRV.Examples.ScalableResourceBounds.PermutedPorts
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveCallAssembly

/-! Full VM admission through source reuse on the parsed permuted-port gadget. The new rule
retains the same opaque interval, memory, source and services, and refuses to flatten a call. -/
namespace FormalRV.Examples.ScalableResourceBounds.PrimitiveCallAssembly
open FormalRV.System.SysProg FormalRV.QParamSpecSys PermutedPorts
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

def gadget := program.gadgets[0]'(by decide +kernel)
def args : List FormalRV.QEC.Parametric.IdxExpr := [.lit 1, .lit 0, .lit 0, .lit 0]
def callTime : Time := ⟨.lit 0, .ns⟩
def profile : GadgetServices.Profile := ⟨2, 0, 1, 2, 0, 1⟩
def extra := VerifiedResources.factoryDemand factories

theorem root_shape : program.body = .call "prepareSense" args callTime := by rfl

theorem source : Materialize.Expands program.gadgets program.witness
    (SourceCompletion.arguments program.witness [] gadget args) ["prepareSense"] 0
    gadget.body raw := Materialize.expand_sound (fuel := 8) (by decide +kernel)

def call : SourceServices.Block timing program.gadgets program.witness specFields extra
    [] [] 0 (.call "prepareSense" args callTime) :=
  QParamSpecSys.PrimitiveCallAssembly.close (gadget := gadget) (profile := profile)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    source (by decide +kernel) (by decide +kernel) localProof (by decide +kernel)

def caller : SourceServices.Block timing program.gadgets program.witness specFields extra
    [] [] 0 program.body := root_shape.symm ▸ call

def admission := (SourceServices.certifyBlock timing extra specFields supply program caller).get
  (by decide +kernel)

def complete : VMResources.ScheduledCertificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, admission, source_completion⟩⟩

theorem exact_ops : caller.groups.flatMap GadgetServices.CertifiedGroup.ops = raw := by
  decide +kernel

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load caller.groups axis time ≤ MachineContract.capacity supply axis :=
  admission.services_fit axis time

theorem peak_and_lock : admission.memory.final.peak = 3 ∧
    admission.memory.final.outside.live.map Lifetimes.Lease.busyUntil = [2587, 2587] := by
  decide +kernel

theorem nested_call_refused : PrimitiveSourceAssembly.noCalls
    (.seq gadget.body (.call "prepareSense" args callTime)) = false := by decide +kernel

#verify_clean root_shape
#verify_clean source
#verify_clean call
#verify_clean admission
#verify_clean complete
#verify_clean exact_ops
#verify_clean all_services
#verify_clean peak_and_lock
#verify_clean nested_call_refused
end FormalRV.Examples.ScalableResourceBounds.PrimitiveCallAssembly
