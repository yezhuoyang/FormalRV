import FormalRV.Examples.CompiledTextGuards.ResourcePaths
import FormalRV.QParamSpecSys.Commands.DeclaredOperationLowerBounds
import FormalRV.QParamSpecSys.SSA.WholeTraceSSA

/-! Complete canonical admission for every path of the actual compiled program at its authored
witness. Both upper and lower bounds are read from the SysProg resource clauses. The lower
bound applies to every independently admitted reordering/retiming of each path's payloads.
No simulator result is a proof premise, and no branch union is used as a protocol execution. -/
namespace FormalRV.Examples.CompiledTextGuards.Resources
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open SystemInstrumentPaths SystemInstrumentTrace Quantum WholeQuantum ResourcePaths

sys_contract_fields fastMachine "machine" from "FormalRV/Examples/CompiledTextGuards/fast.sysprog"
sys_contract_fields slowMachine "machine" from "FormalRV/Examples/CompiledTextGuards/slow.sysprog"
sys_contract_fields fastSpec "spec" from "FormalRV/Examples/CompiledTextGuards/fast.sysprog"
sys_contract_fields slowSpec "spec" from "FormalRV/Examples/CompiledTextGuards/slow.sysprog"

def machineFields (slower : Bool) := if slower then slowMachine else fastMachine
def specFields (slower : Bool) := if slower then slowSpec else fastSpec
def supply (slower : Bool) : MachineContract.Supply :=
  ⟨1, 1, 1, 1, if slower then 3 else 10, if slower then 2 else 5, if slower then 2 else 4⟩
def upper (slower : Bool) : AuthoredResourceSpec.Budget :=
  ⟨1, if slower then 11900 else 4600⟩
def lower (slower : Bool) : AuthoredResourceSpec.Budget :=
  ⟨1, if slower then 2500 else 1200⟩
def totals : Totals := ⟨.lit 1, .lit 0, .lit 2, .lit 2⟩

theorem authored (slower : Bool) :
    AuthoredResourceSpec.machineBinds (machineFields slower) (inputFile slower)
      (timing slower) (supply slower) = true ∧
    AuthoredResourceSpec.readBudget (specFields slower) = some (upper slower) ∧
    DeclaredLowerBounds.readLower (specFields slower) = some (lower slower) ∧
    (inputFile slower).totals = some totals ∧
    VerifiedResources.parametersDeclared scope (inputFile slower) totals = true := by
  cases slower <;> decide +kernel

def certificate (slower a b c : Bool) :=
  (VerifiedResources.certify (timing slower) scope (supply slower) [] 1
    (Materialize.asProgram (raw slower a b c))).get (by
      cases slower <;> cases a <;> cases b <;> cases c <;> decide +kernel)

theorem exact_operations (slower a b c : Bool) :
    (certificate slower a b c).ops = raw slower a b c := by
  cases slower <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem bounds (slower a b c : Bool) :
    (certificate slower a b c).ledger.peak = 1 ∧
      TextResourceAudit.completionNs (timing slower) scope (raw slower a b c) ≤
        (upper slower).runtimeNs := by
  cases slower <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem declarations_and_ssa (slower a b c : Bool) :
    (raw slower a b c).all (VerifiedResources.withinDeclarations scope totals) = true ∧
      WholeTraceSSA.check scope (raw slower a b c) = true := by
  constructor
  · cases slower <;> cases a <;> cases b <;> cases c <;> decide +kernel
  · apply WholeTraceSSA.complete
    cases slower <;> cases a <;> cases b <;> cases c <;> decide +kernel

def lowerEvidence (slower a b c : Bool) :
    DeclaredLowerBounds.OperationCertificate (specFields slower) (timing slower) scope
      (raw slower a b c) 1 where
  lower := lower slower
  declared := (authored slower).2.2.1
  initialQubits := by rfl
  latency := by cases slower <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem all_schedules (slower a b c : Bool) {body : SysProg}
    (candidate : VerifiedResources.Certificate (timing slower) scope (supply slower) [] 1 body)
    (same : ProgramResourceBounds.SameInstructions (raw slower a b c) candidate.ops) :
    (lower slower).qubits ≤ candidate.ledger.peak ∧
      (lower slower).runtimeNs ≤ TextResourceAudit.completionNs (timing slower) scope
        candidate.ops := (lowerEvidence slower a b c).every_schedule candidate same

/-- Includes the declared qubit/register bounds, historical SSA and all six machine services. -/
theorem every_path (slower : Bool) (chosen : List Event)
    (permitted : paths noCalls scope 0 (inputFile slower).body chosen) :
    ∃ ops, Reifies chosen ops ∧
      ∃ cert : VerifiedResources.Certificate (timing slower) scope (supply slower) [] 1
          (Materialize.asProgram ops), cert.ops = ops ∧ cert.ledger.peak = 1 ∧
        TextResourceAudit.completionNs (timing slower) scope ops ≤ (upper slower).runtimeNs ∧
        ops.all (VerifiedResources.withinDeclarations scope totals) = true ∧
        WholeTraceSSA.check scope ops = true := by
  obtain ⟨a, b, c, rfl⟩ := (paths_iff slower chosen).mp permitted
  exact ⟨_, reified slower a b c, certificate slower a b c, exact_operations slower a b c,
    (bounds slower a b c).1, (bounds slower a b c).2,
    (declarations_and_ssa slower a b c).1, (declarations_and_ssa slower a b c).2⟩

theorem resource_family (slower : Bool) :
    ResourceFamily (timing slower) scope (supply slower) [] 1
      (paths noCalls scope 0 (inputFile slower).body) := by
  intro chosen permitted
  obtain ⟨ops, image, cert, _⟩ := every_path slower chosen permitted
  exact ⟨ops, image, ⟨cert⟩⟩

theorem lower_domain_nonempty (slower : Bool) :
    ∃ cert : VerifiedResources.Certificate (timing slower) scope (supply slower) [] 1
        (Materialize.asProgram (raw slower false false false)),
      paths noCalls scope 0 (inputFile slower).body (events slower false false false) ∧
      ProgramResourceBounds.SameInstructions (raw slower false false false) cert.ops := by
  refine ⟨certificate slower false false false,
    (paths_iff _ _).mpr ⟨false, false, false, rfl⟩, ?_⟩
  rw [exact_operations]
  exact List.Perm.refl _

theorem decoder_capacity_rejected (slower a b c : Bool) :
    (VerifiedResources.certify (timing slower) scope {(supply slower) with decoders := 0} [] 1
      (Materialize.asProgram (raw slower a b c))).isNone = true := by
  cases slower <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem selector_bandwidth_rejected (slower a b c : Bool) :
    (VerifiedResources.certify (timing slower) scope
      {(supply slower) with classicalBitsPerUs := if slower then 2 else 7} [] 1
      (Materialize.asProgram (raw slower a b c))).isNone = true := by
  cases slower <;> cases a <;> cases b <;> cases c <;> decide +kernel

#verify_clean authored
#verify_clean certificate
#verify_clean exact_operations
#verify_clean bounds
#verify_clean declarations_and_ssa
#verify_clean lowerEvidence
#verify_clean all_schedules
#verify_clean every_path
#verify_clean resource_family
#verify_clean lower_domain_nonempty
#verify_clean decoder_capacity_rejected
#verify_clean selector_bandwidth_rejected
end FormalRV.Examples.CompiledTextGuards.Resources
