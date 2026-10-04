import FormalRV.Examples.PublicGadgetInterface.Checks
import FormalRV.QParamSpecSys.Public.PublicGadgetContract
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveServiceGroups

/-! A source-bound public call certificate. The public memory, complete six-axis service
profile, and protocol theorem are all mandatory. Caller assembly invokes no local checker. -/
namespace FormalRV.Examples.PublicGadgetInterface.Boundary
open FormalRV.System.SysProg QParamSpecSys Materialize GadgetInterfaceSpec
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

sys_public_resource_expressions expressions from
  "FormalRV/Examples/PublicGadgetInterface/parallel_returns.sysprog"
def fullFields := ParametricResourceSpec.evaluate env expressions
def gadget := program.gadgets.get ⟨0, by decide⟩
def arguments : List FormalRV.QEC.Parametric.IdxExpr := [.lit 0]
def startTime : Time := ⟨.lit 0, .ns⟩
def interface := PublicGadgetContract.atCall declaration [] [] gadget arguments
def noExtra : MachineContract.Axis → SysOp → Nat := fun _ _ ↦ 0

def child : SourceServices.Block timing program.gadgets [] fullFields noExtra
    (SourceCompletion.arguments [] [] gadget arguments) ["prepareReturn"] 0 gadget.body :=
  ⟨[PrimitiveServiceGroups.group timing env noExtra operation], [.primitive operation],
    .op (by decide) (by rfl), .cons (.primitive _ operation rfl) .nil⟩

def resourceContract : SymbolicCallContract.Contract
    (locals := []) (active := []) (offset := 0) (name := "prepareReturn")
    (args := arguments) (time := startTime) (gadget := gadget) child where
  proof := localProof.withFields fullFields (by rfl) (by rfl)
  profile := ⟨0, 0, 0, 0, 0, 1⟩
  named := by rfl
  admitted := by decide

def wellFormed : PublicProtocolContract.WellFormed interface env := by
  constructor <;> simp [PublicProtocolContract.inputs, PublicProtocolContract.outputs,
    PublicProtocolContract.footprint, Protocol.recordKeys, interface,
    PublicGadgetContract.atCall, Declaration.instantiate, declaration, declarations]

def after : Protocol.State := ⟨[], [], 0⟩
def post : PublicProtocolContract.Return interface env 1000 ⟨[], [], 0⟩ after := by
  constructor <;> simp [after, PublicProtocolContract.inputs, PublicProtocolContract.outputs,
    PublicProtocolContract.footprint, Protocol.recordKeys, interface,
    PublicGadgetContract.atCall, Declaration.instantiate, declaration, declarations]

def protocol : PublicProtocolContract.Certificate interface timing env 0 1000 [operation] :=
  PublicProtocolContract.ofClosedRun wellFormed rfl
    (by simp [ProtocolFraming.traffic, operation, Protocol.recordKeys])
    (by decide) (by simp) (by decide) post

def certificate : PublicGadgetContract.Certificate
    (locals := []) (active := []) (offset := 0) (name := "prepareReturn")
    (args := arguments) (time := startTime) (gadget := gadget) declarations child where
  authored := declaration
  named := by rfl
  resources := resourceContract
  memory := ⟨by decide, by decide, by decide, by decide⟩
  routing := ⟨[], .primitive (by decide) (.nil _)⟩
  protocol := protocol

def closedCall := PublicGadgetContract.close
  (locals := []) (active := []) (offset := 0) (name := "prepareReturn")
  (args := arguments) (time := startTime) (gadget := gadget)
  (by decide) (by rfl) (by decide) (by decide)
  child certificate

theorem one_opaque_action : closedCall.actions.length = 1 := by rfl

#verify_clean protocol
#verify_clean certificate
#verify_clean closedCall
#verify_clean one_opaque_action
end FormalRV.Examples.PublicGadgetInterface.Boundary
