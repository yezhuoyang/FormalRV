import FormalRV.Examples.CompiledTextGuards.ParametricResources

/-! Complete quantum execution and resource admission for every natural loop count on both
authored machines. Each actual output receives the canonical certificate for its own history.
The proof composes local contracts; it does not enumerate the exponentially many guard paths.
The lower bounds concern every independently admitted same-payload reordering and retiming.
-/
namespace FormalRV.Examples.CompiledTextGuards.ParametricCertificate
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentPaths SystemInstrumentTrace
open SystemInstrumentTransport Quantum WholeQuantum ParametricPaths

theorem end_to_end (slower : Bool) (n : Nat)
    (state : State (AddressedPauliMatrix.Density code.n)) :
    ∃ traced, execute (SystemInstrumentTrace.leaf physical) [] (global n) 0 (environment n) 0
        (inputFile slower).body (attach [] state) = .ok traced ∧
      traced.map (stateMap Prod.fst) = outputs n state ∧ traced.length = 4 ∧
      ∀ next ∈ traced, ∃ ops, Reifies next.quantum.2 ops ∧
        ∃ cert : VerifiedResources.Certificate (timing slower) fixedEnv (Resources.supply slower)
            [] 1 (Materialize.asProgram ops), cert.ops = ops ∧ cert.ledger.peak = 1 ∧
          TextResourceAudit.completionNs (timing slower) fixedEnv ops ≤ boundary slower n ∧
          ops.all (VerifiedResources.withinDeclarations fixedEnv Resources.totals) = true ∧
          WholeTraceSSA.check fixedEnv ops = true ∧
          ∀ (body : SysProg)
            (candidate : VerifiedResources.Certificate (timing slower) fixedEnv
              (Resources.supply slower) [] 1 body),
            ProgramResourceBounds.SameInstructions ops candidate.ops →
            1 ≤ candidate.ledger.peak ∧
            (timing slower).decoderLatencyNs ≤
              TextResourceAudit.completionNs (timing slower) fixedEnv candidate.ops ∧
            (7 + n) * 1000 ≤ (Resources.supply slower).classicalBitsPerUs *
              TextResourceAudit.completionNs (timing slower) fixedEnv candidate.ops := by
  have success := (WholeQuantum.successful_execution slower (environment n) 0
    [] (global n) 0 state).1
  obtain ⟨traced, actual, projected⟩ := SystemInstrumentTrace.execution_success physical []
    (global n) 0 (environment n) 0 (inputFile slower).body (attach [] state)
    (outputs n state) success
  have count : traced.length = 4 := by
    have mapped := congrArg List.length projected
    simpa only [List.length_map] using mapped
  refine ⟨traced, actual, projected, count, ?_⟩
  have callContracts : ∀ name args start, Produces (ResourcePaths.noCalls name args start)
      (SystemInstrumentConservation.dispatch (SystemInstrumentTrace.leaf physical)
        [] (global n) 0 name args start) := by
    intro name args start input result impossible
    cases impossible
  have produces := execute_produces physical [] (global n) 0 ResourcePaths.noCalls
    callContracts (environment n) 0 (inputFile slower).body
  intro next member
  obtain ⟨delta, permitted, same⟩ := produces _ _ actual next member
  have path : paths ResourcePaths.noCalls (environment n) 0
      (inputFile slower).body next.quantum.2 := by
    simpa only [attach, List.nil_append] using same ▸ permitted
  rw [actual_paths] at path
  obtain ⟨ops, image, cert, exactOps, peak, upper, facts⟩ :=
    ParametricResources.certified_path slower n _ path
  refine ⟨ops, image, cert, exactOps, peak, upper, facts.2.2.2.2,
    ParametricResources.ssa slower n ops facts, ?_⟩
  exact fun _ candidate sameOps ↦
    ParametricResources.every_schedule slower n ops facts candidate sameOps

#verify_clean end_to_end
end FormalRV.Examples.CompiledTextGuards.ParametricCertificate
