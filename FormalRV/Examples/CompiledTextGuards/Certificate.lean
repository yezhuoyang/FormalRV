import FormalRV.Examples.CompiledTextGuards.Resources

/-! One non-vacuous theorem joins complete physical quantum execution to the corresponding
source paths and canonical resource certificates. No execution-success assumption is supplied.
All four instrument outputs are retained; some can have zero quantum weight. Resource and
lower-bound obligations refer to each output's exact instruction history, never a branch union.
-/
namespace FormalRV.Examples.CompiledTextGuards.Certificate
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentPaths SystemInstrumentTrace
open SystemInstrumentTransport Quantum WholeQuantum ResourcePaths Resources

theorem end_to_end (slower : Bool) (state : State (AddressedPauliMatrix.Density code.n)) :
    ∃ traced, execute (SystemInstrumentTrace.leaf physical) [] bindings 0 scope 0
        (inputFile slower).body (attach [] state) = .ok traced ∧
      traced.map (stateMap Prod.fst) = outputs 2 state ∧ traced.length = 4 ∧
      ∀ next ∈ traced, ∃ ops, Reifies next.quantum.2 ops ∧
        ∃ cert : VerifiedResources.Certificate (timing slower) scope (supply slower) [] 1
            (Materialize.asProgram ops), cert.ops = ops ∧ cert.ledger.peak = 1 ∧
          TextResourceAudit.completionNs (timing slower) scope ops ≤ (upper slower).runtimeNs ∧
          ops.all (VerifiedResources.withinDeclarations scope totals) = true ∧
          WholeTraceSSA.check scope ops = true ∧
          ∀ (body : SysProg)
            (candidate : VerifiedResources.Certificate (timing slower) scope (supply slower)
              [] 1 body), ProgramResourceBounds.SameInstructions ops candidate.ops →
            (lower slower).qubits ≤ candidate.ledger.peak ∧
            (lower slower).runtimeNs ≤
              TextResourceAudit.completionNs (timing slower) scope candidate.ops := by
  have success := (WholeQuantum.successful_execution slower scope 0 [] bindings 0 state).1
  obtain ⟨traced, actual, projected⟩ := SystemInstrumentTrace.execution_success physical []
    bindings 0 scope 0 (inputFile slower).body (attach [] state) (outputs 2 state) success
  have count : traced.length = 4 := by
    have mapped := congrArg List.length projected
    simpa only [List.length_map] using mapped
  refine ⟨traced, actual, projected, count, ?_⟩
  have callContracts : ∀ name args start, Produces (noCalls name args start)
      (SystemInstrumentConservation.dispatch (SystemInstrumentTrace.leaf physical)
        [] bindings 0 name args start) := by
    intro name args start input result impossible
    cases impossible
  have produces := execute_produces physical [] bindings 0 noCalls callContracts scope 0
    (inputFile slower).body
  intro next member
  obtain ⟨delta, permitted, same⟩ := produces _ _ actual next member
  have path : paths noCalls scope 0 (inputFile slower).body next.quantum.2 := by
    simpa only [attach, List.nil_append] using same ▸ permitted
  obtain ⟨a, b, c, image⟩ := (paths_iff slower _).mp path
  refine ⟨raw slower a b c, image ▸ reified slower a b c, certificate slower a b c,
    exact_operations slower a b c, (bounds slower a b c).1, (bounds slower a b c).2,
    (declarations_and_ssa slower a b c).1, (declarations_and_ssa slower a b c).2, ?_⟩
  intro body candidate sameOps
  exact all_schedules slower a b c candidate sameOps

#verify_clean end_to_end
end FormalRV.Examples.CompiledTextGuards.Certificate
