import FormalRV.Examples.GE2021Readout.MaintenanceSource
import FormalRV.QParamSpecSys.Materialize.PrimitiveInstantiation
import FormalRV.QParamSpecSys.Materialize.ScopeBindings

/-! The surgery primitive block is taken directly from the compiled paper readout.
The enclosing 27-trip loop remains syntax. Only its fixed primitive body is cached. -/
namespace FormalRV.Examples.GE2021Readout.SurgerySource
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000
set_option Elab.async false

def loop := (MaintenanceSource.findLoop "rv_s" Input.readout.body).get (by rfl)
def body := match loop with | .forRange _ _ _ _ body => body | _ => .skip
sys_trace templates := Lifetimes.flatten body

theorem loop_structure :
    loop = .forRange "rv_s" (.lit 0) (.lit 27) ⟨.lit 9800, .ns⟩ body := by rfl

theorem flat : Lifetimes.flatten body = some templates := by rfl

def scope : List String :=
  ["rv_pabase", "i", "dataBlocks", "rv_s", "rv_database", "pBase", "numMults",
    "wBase", "rv_recbase"]

theorem scope_checked : templates.all (opClosed (ParameterScope.names scope)) = true := by
  decide +kernel

def operations (locals globals : Bindings) (epoch : Nat) :=
  templates.map (instantiateOp (locals ++ globals) epoch)

theorem source (gadgets : List SysGadget) (locals globals : Bindings) (epoch : Nat)
    (active : List String) (supplied : ParameterScope.Supplies scope (locals ++ globals)) :
    Expands gadgets globals locals active epoch body (operations locals globals epoch) := by
  apply PrimitiveInstantiation.source flat
  apply List.all_eq_true.mpr
  intro op member
  exact ParameterScope.every_operation_payload
    (List.all_eq_true.mp scope_checked op member) supplied

def bindings (round : Nat) : Bindings := scope.map (fun name ↦
  (name, if name == "rv_s" then round else 0))

def env : String → Nat := fun _ ↦ 0

/-- Remove the fixed prefix epoch once; the local call interval starts at zero. -/
def localOps (round : Nat) := (operations (bindings round) [] 0).map (fun op ↦
  {op with startAt := ⟨.lit (op.startAt.toNs env - 3240), .ns⟩})

theorem count (round : Nat) : (localOps round).length = 37 := by rfl

#verify_clean loop_structure
#verify_clean flat
#verify_clean scope_checked
#verify_clean source
#verify_clean count
end FormalRV.Examples.GE2021Readout.SurgerySource
