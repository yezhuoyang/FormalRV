import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveCallAssembly
import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds

/-! Three primitive loop iterations use fresh ancilla identities and release each one. The
machine uses different preparation/gate latencies and a tight 2 qubits/us preparation capacity.
The caller locks all three data inputs through the full 3300 ns gadget interval. -/
namespace FormalRV.Examples.ScalableResourceBounds.LoopedPrivatePorts
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_service_bounded_resources from
  "FormalRV/Examples/ScalableResourceBounds/looped_private_ports.sysprog"

def gadget := program.gadgets[0]'(by decide +kernel)
def args : List FormalRV.QEC.Parametric.IdxExpr := [.lit 0]
def callTime : Time := ⟨.lit 0, .ns⟩
def profile : GadgetServices.Profile := ⟨1, 0, 0, 0, 0, 2⟩
def extra := VerifiedResources.factoryDemand factories

theorem root_shape : program.body = .call "prepareEach" args callTime := by rfl

theorem source : Materialize.Expands program.gadgets program.witness
    (SourceCompletion.arguments program.witness [] gadget args) ["prepareEach"] 0
    gadget.body raw := Materialize.expand_sound (fuel := 16) (by decide +kernel)

def storage := (CallLifetimeContract.certify timing program.env specFields "prepareEach"
  0 3300 raw).get (by decide +kernel)

def call : SourceServices.Block timing program.gadgets program.witness specFields extra
    [] [] 0 (.call "prepareEach" args callTime) :=
  PrimitiveCallAssembly.close (gadget := gadget) (profile := profile)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    source (by decide +kernel) (by decide +kernel)
    (CallContractAssembly.LocalProof.ofStorage storage) (by decide +kernel)

def caller : SourceServices.Block timing program.gadgets program.witness specFields extra
    [] [] 0 program.body := root_shape.symm ▸ call

def admission := (SourceServices.certifyBlock timing extra specFields supply program caller).get
  (by decide +kernel)

def complete : VMResources.ScheduledCertificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, admission, source_completion⟩⟩

theorem physical_result : TextResourceAudit.ScheduledMatches certificate 4 3260 := by
  decide +kernel

theorem opaque_result : admission.memory.final.peak = 4 ∧
    admission.memory.final.outside.live.map Lifetimes.Lease.busyUntil = [3300, 3300, 3300] := by
  decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 3 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    3 ≤ candidate.ledger.peak ∧
      2100 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

theorem low_ancilla_refused : MachineContract.check timing program.env
    {supply with ancillaQubitsPerUs := 1} 4 raw extra = false := by decide +kernel

#verify_clean source
#verify_clean call
#verify_clean admission
#verify_clean complete
#verify_clean physical_result
#verify_clean opaque_result
#verify_clean every_schedule
#verify_clean low_ancilla_refused
end FormalRV.Examples.ScalableResourceBounds.LoopedPrivatePorts
