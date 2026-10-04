import FormalRV.Examples.CompiledTextGuards.ParametricCertificate
import FormalRV.QParamSpecSys.Certificate.ParametricResourceSpec

/-! These are fresh direct-compiler outputs with symbolic named resource clauses. Their
machine and instruction bodies agree with the previously verified source family. The actual
printed upper/lower expressions are evaluated at arbitrary n and proved against canonical
path certificates, including independent candidate schedules for the lower bound. -/
namespace FormalRV.Examples.CompiledTextGuards.SymbolicSpecification
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamSys FormalRV.QParamSys.Parser FormalRV.QParamPPM.Instrument
open Quantum WholeQuantum ParametricPaths SystemInstrumentPaths SystemInstrumentTrace

sys_def fastOutput from "FormalRV/Examples/CompiledTextGuards/fast.symbolic.sysprog"
sys_def slowOutput from "FormalRV/Examples/CompiledTextGuards/slow.symbolic.sysprog"
sys_contract_fields fastMachine "machine" from "FormalRV/Examples/CompiledTextGuards/fast.symbolic.sysprog"
sys_contract_fields slowMachine "machine" from "FormalRV/Examples/CompiledTextGuards/slow.symbolic.sysprog"
sys_resource_expressions fastExpressions from "FormalRV/Examples/CompiledTextGuards/fast.symbolic.sysprog"
sys_resource_expressions slowExpressions from "FormalRV/Examples/CompiledTextGuards/slow.symbolic.sysprog"

def output (slower : Bool) : SysFile := if slower then slowOutput else fastOutput
def expressions (slower : Bool) := if slower then slowExpressions else fastExpressions
def machineFields (slower : Bool) := if slower then slowMachine else fastMachine
def fields (slower : Bool) (n : Nat) :=
  ParametricResourceSpec.evaluate (environment n) (expressions slower)
def upper (slower : Bool) (n : Nat) : AuthoredResourceSpec.Budget := ⟨1, boundary slower n⟩
def lowerTime (slower : Bool) (n : Nat) := if slower then
  2500 + ((1000 * (7 + n) + 2) / 3 - 2500) else 1200 + (100 * (7 + n) - 1200)
def lower (slower : Bool) (n : Nat) : AuthoredResourceSpec.Budget := ⟨1, lowerTime slower n⟩

theorem same_program (slower : Bool) :
    (output slower).body = (inputFile slower).body ∧
    (output slower).header = (inputFile slower).header ∧
    (output slower).params = (inputFile slower).params ∧
    (output slower).totals = (inputFile slower).totals := by
  cases slower <;> decide +kernel

theorem written_bounds (slower : Bool) (n : Nat) :
    AuthoredResourceSpec.readBudget (fields slower n) = some (upper slower n) ∧
    DeclaredLowerBounds.readLower (fields slower n) = some (lower slower n) := by
  cases slower <;> dsimp only [fields, expressions, fastExpressions, slowExpressions]
  all_goals
    simp [ParametricResourceSpec.evaluate,
      nexpr_eval, environment, global, Materialize.envOf,
      AuthoredResourceSpec.readBudget, AuthoredResourceSpec.required, DeclaredLowerBounds.readLower,
      upper, lower, lowerTime, boundary, epoch, period, start, stepNs, Nat.mul_comm]

theorem written_machine (slower : Bool) :
    AuthoredResourceSpec.machineBinds (machineFields slower) (output slower)
      (timing slower) (Resources.supply slower) = true := by
  cases slower <;> decide +kernel

theorem lower_of_work (slower : Bool) (n finish : Nat)
    (decoder : (timing slower).decoderLatencyNs ≤ finish)
    (traffic : (7 + n) * 1000 ≤ (Resources.supply slower).classicalBitsPerUs * finish) :
    lowerTime slower n ≤ finish := by
  cases slower <;> simp [lowerTime, Resources.supply, ParametricState.timing_table] at * <;> omega

theorem every_path (slower : Bool) (n : Nat) (events : List Event)
    (permitted : paths ResourcePaths.noCalls (environment n) 0 (output slower).body events) :
    ∃ ops, Reifies events ops ∧
      ∃ cert : VerifiedResources.Certificate (timing slower) fixedEnv (Resources.supply slower)
          [] 1 (Materialize.asProgram ops), cert.ops = ops ∧
        AuthoredResourceSpec.Budget.check (upper slower n) cert = true ∧
        WholeTraceSSA.check fixedEnv ops = true ∧
        ∀ (body : SysProg)
          (candidate : VerifiedResources.Certificate (timing slower) fixedEnv
            (Resources.supply slower) [] 1 body),
          ProgramResourceBounds.SameInstructions ops candidate.ops →
          (lower slower n).qubits ≤ candidate.ledger.peak ∧
          (lower slower n).runtimeNs ≤
            TextResourceAudit.completionNs (timing slower) fixedEnv candidate.ops := by
  rw [(same_program slower).1, actual_paths] at permitted
  obtain ⟨ops, image, cert, same, peak, complete, facts⟩ :=
    ParametricResources.certified_path slower n events permitted
  refine ⟨ops, image, cert, same, ?_, ParametricResources.ssa slower n ops facts, ?_⟩
  · simp only [AuthoredResourceSpec.Budget.check, upper, peak, Nat.le_refl, decide_true,
      Bool.true_and, List.all_eq_true, decide_eq_true_eq]
    rw [same]
    exact (TextResourceAudit.completion_le_iff _ _ _ _).mp complete
  · intro body candidate identical
    obtain ⟨qubits, decoder, traffic⟩ :=
      ParametricResources.every_schedule slower n ops facts candidate identical
    exact ⟨qubits, lower_of_work slower n _ decoder traffic⟩

theorem quantum_outputs (slower : Bool) (n : Nat)
    (state : State (AddressedPauliMatrix.Density code.n)) :
    SystemInstrument.execute physical [] (global n) 0 (environment n) 0
      (output slower).body state = .ok (outputs n state) := by
  rw [(same_program slower).1]
  exact (WholeQuantum.successful_execution slower (environment n) 0 [] (global n) 0 state).1

#verify_clean same_program
#verify_clean written_bounds
#verify_clean written_machine
#verify_clean lower_of_work
#verify_clean every_path
#verify_clean quantum_outputs
end FormalRV.Examples.CompiledTextGuards.SymbolicSpecification
