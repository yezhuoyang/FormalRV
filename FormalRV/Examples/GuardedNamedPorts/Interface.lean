import FormalRV.QParamSpecSys.Guarded.GuardedNamedInterface
import FormalRV.QParamSpecSys.Commands.DeclaredOperationLowerBounds
import FormalRV.Compile.System.Physical.SystemGuardRead

/-! Read both authored machines and infer fixed guarded interfaces from the actual gadget
table and lexical scopes. Potential inventory supplies identities and historical SSA only;
the independent VM audits each actual resource path separately.
-/
namespace FormalRV.Examples.GuardedNamedPorts
open List
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric FormalRV.Compile
open Materialize SystemInstrumentPaths SystemInstrumentTrace
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

sys_def fastFile from "FormalRV/Examples/GuardedNamedPorts/fast.sysprog"
sys_def slowFile from "FormalRV/Examples/GuardedNamedPorts/slow.sysprog"
sys_contract_fields fastMachine "machine" from "FormalRV/Examples/GuardedNamedPorts/fast.sysprog"
sys_contract_fields slowMachine "machine" from "FormalRV/Examples/GuardedNamedPorts/slow.sysprog"
sys_resource_expressions fastFields from "FormalRV/Examples/GuardedNamedPorts/fast.sysprog"
sys_resource_expressions slowFields from "FormalRV/Examples/GuardedNamedPorts/slow.sysprog"

def file (slow : Bool) := if slow then slowFile else fastFile
def fields (slow : Bool) := if slow then slowFields else fastFields
def specs (slow : Bool) := ParametricCallAssembly.namedExpressions (fields slow)
def env (slow : Bool) := envOf (file slow).witness
def startNs (slow : Bool) : Nat := if slow then 8100 else 2300
def period (slow : Bool) : Nat := if slow then 1600 else 1000
def upperNs (slow : Bool) : Nat := startNs slow + 2 * period slow
def timing (slow : Bool) : SysParams :=
  ⟨if slow then 275 else 125, if slow then 550 else 250, if slow then 1100 else 300,
    1100, 900, if slow then 7000 else 2000, 7900, if slow then 800 else 250⟩
def supply (slow : Bool) : MachineContract.Supply :=
  ⟨4, 2, 2, 1, if slow then 2 else 4, 5, 3⟩
def quantities (slow : Bool) := ParametricResourceSpec.evaluate (env slow) (fields slow)

theorem machine_and_program (slow : Bool) :
    AuthoredResourceSpec.machineBinds (if slow then slowMachine else fastMachine)
      (file slow) (timing slow) (supply slow) = true ∧
    AuthoredResourceSpec.readBudget (quantities slow) = some ⟨4, upperNs slow⟩ ∧
    DeclaredLowerBounds.readLower (quantities slow) = some ⟨4, (timing slow).decoderLatencyNs⟩ :=
  by cases slow <;> decide +kernel

def parent (slow : Bool) := (GuardedNamedInterface.infer (file slow).gadgets
  (file slow).witness [] (specs slow) 1 0 "batch" [.lit 1, .lit 0, .lit 2]
  ⟨.lit (startNs slow), .ns⟩).get (by cases slow <;> decide +kernel)

def child (slow : Bool) := (GuardedNamedInterface.infer (file slow).gadgets
  (file slow).witness [] (specs slow) 0 0 "optional" [.lit 1, .lit 0]
  ⟨.lit (startNs slow), .ns⟩).get (by cases slow <;> decide +kernel)

theorem whole_call_interfaces (slow : Bool) :
    (parent slow).inferred.interface.borrowed = [(.data, 1), (.data, 2)] ∧
    (parent slow).inferred.interface.privateSlots = 0 ∧
    (parent slow).inferred.interface.reservation.startNs = startNs slow ∧
    (parent slow).inferred.interface.reservation.finishNs = upperNs slow ∧
    (parent slow).potential.ops.length = 4 ∧
    (child slow).inferred.interface.borrowed = [(.data, 1)] := by
  cases slow <;> decide +kernel

theorem named_budget (slow : Bool) :
    (parent slow).budget = ⟨2, 2 * period slow⟩ ∧
    (child slow).budget = ⟨1, period slow⟩ ∧
    (parent slow).profile.classicalBitsPerUs = (supply slow).classicalBitsPerUs := by
  cases slow <;> decide +kernel

def potential (slow : Bool) := (PotentialInventoryAssembly.build (file slow).gadgets
  (file slow).witness 2 (file slow).witness 0 (file slow).body).get (by
    cases slow <;> decide +kernel)

theorem inventory_ssa (slow : Bool) :
    (potential slow).ops.length = 7 ∧
    WholeTraceSSA.check (env slow) (potential slow).ops = true := by
  cases slow <;> decide +kernel

/-- One source inventory proves historical uniqueness on every branch, without choosing
or enumerating guard outcomes. Physical lifetime and decoding checks remain separate. -/
theorem all_source_paths_ssa (slow : Bool) (events : List Event)
    (allowed : SystemExecutionPaths.language (file slow).gadgets (file slow).witness 2
      (env slow) 0 (file slow).body events) :
    ∃ ops, Reifies events ops ∧ ops <+ (potential slow).ops ∧
      WholeTraceSSA.check (env slow) ops = true :=
  SystemExecutionPaths.reified_path _ _ _ _ _ _ _ _ (potential slow).exact
    (inventory_ssa slow).2 events allowed

theorem undersized_parent_refused (slow : Bool) :
    (GuardedInterfaceInference.infer (env slow) (parent slow).potential.ops
      (parent slow).inferred.interface.reservation 1).isNone = true := by
  cases slow <;> decide +kernel

#verify_clean machine_and_program
#verify_clean parent
#verify_clean child
#verify_clean whole_call_interfaces
#verify_clean named_budget
#verify_clean potential
#verify_clean inventory_ssa
#verify_clean all_source_paths_ssa
#verify_clean undersized_parent_refused
end FormalRV.Examples.GuardedNamedPorts
