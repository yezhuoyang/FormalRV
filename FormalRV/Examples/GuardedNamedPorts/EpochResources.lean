import FormalRV.Examples.GuardedNamedPorts.EpochSource
import FormalRV.QParamSpecSys.Normalization.RegisterBoundsTransport

/-! Complete upper/lower resource results for both actual delayed source files and every
conservative guarded path. The stored original physical/protocol execution and recursive
gadget contracts are reused. No delayed physical interpreter is executed inside this proof.
-/
namespace FormalRV.Examples.GuardedNamedPorts.EpochResources

open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SystemInstrumentPaths SystemInstrumentTrace GuardedBoundaryAssembly Opaque
open EpochSource
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def totals : Totals := ⟨.lit 4, .lit 0, .lit 1, .lit 0⟩

theorem declarations (slow : Bool) :
    (Clock.epochFile slow).totals = some totals ∧
    StructuredResources.witnessDeclared (Clock.epochFile slow) = true ∧
    StructuredResources.totalsClosed (Clock.epochFile slow) totals = true := by
  cases slow <;> decide +kernel

theorem written_gadget_specs (slow : Bool) (name : String) :
    ParametricCallAssembly.namedExpressions (Clock.epochFields slow) name = specs slow name := by
  have omitted :
      ["peak_qubits_max", "runtime_ns_max", "peak_qubits_min", "runtime_ns_min",
        "returned_ancilla_qubits", "pending_syndrome_bits", "reserved_gates",
        "reserved_factories", "reserved_decoders", "reserved_classical_data_bandwidth",
        "reserved_qubit_routing_bandwidth", "reserved_ancilla_bandwidth"].any
        (fun suffix ↦ "runtime_ns_max" == name ++ "_" ++ suffix) = false := by
    apply Bool.eq_false_iff.mpr
    intro selected
    obtain ⟨suffix, member, equal⟩ := List.any_eq_true.mp selected
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    have minimum : 14 ≤ suffix.length := by
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel
    have short : "runtime_ns_max".length = 14 := by decide +kernel
    have separator : "_".length = 1 := by decide +kernel
    have lengths := congrArg String.length (beq_iff_eq.mp equal)
    simp only [String.length_append, short, separator] at lengths
    omega
  cases slow with
  | false =>
      change ParametricCallAssembly.namedExpressions Clock.epochFastFields name =
        ParametricCallAssembly.namedExpressions fastFields name
      simp only [Clock.epochFastFields, fastFields, ParametricCallAssembly.namedExpressions,
        List.filter_cons, List.filter_nil, omitted, Bool.false_eq_true, ↓reduceIte]
  | true =>
      change ParametricCallAssembly.namedExpressions Clock.epochSlowFields name =
        ParametricCallAssembly.namedExpressions slowFields name
      simp only [Clock.epochSlowFields, slowFields, ParametricCallAssembly.namedExpressions,
        List.filter_cons, List.filter_nil, omitted, Bool.false_eq_true, ↓reduceIte]

theorem actual_reified (slow a b : Bool) : Reifies (actualEvents slow a b)
    (GuardedBoundaryClock.block (block slow a b) (Clock.epoch slow)).ops := by
  simpa only [Block.ops, Block.groups, List.flatMap_map]
    using (source_hierarchy slow a b).reifies

noncomputable def boundary (slow a b : Bool) := GuardedEpochResources.reindex
  (GuardedBoundaryClock.block (block slow a b) (Clock.epoch slow)) (actual_reified slow a b)

theorem exact_operations (slow a b : Bool) :
    (boundary slow a b).ops = (ops slow a b).map
      (ClockTranslation.operation (env slow) (Clock.epoch slow)) := by
  change (GuardedBoundaryClock.block (block slow a b) (Clock.epoch slow)).ops = _
  rw [GuardedEpochResources.operations,
    SystemPathReification.unique (block slow a b).exact (reified slow a b)]

theorem register_bounds (slow a b : Bool) : (boundary slow a b).ops.all
    (VerifiedResources.withinDeclarations (env slow) totals) = true := by
  rw [exact_operations]
  simp only [List.all_map, Function.comp_def, RegisterBoundsTransport.clock]
  cases slow <;> cases a <;> cases b <;> decide +kernel

noncomputable def admission (slow a b : Bool) :
    Admission (boundary slow a b) (VerifiedResources.dataInputs 4) (supply slow) 4
      (upperNs slow + Clock.epoch slow) :=
  GuardedEpochResources.admission_reindex
    (Epoch.every_epoch_admission slow a b (Clock.epoch slow)) (actual_reified slow a b)

theorem physical_certificate (slow a b : Bool) :
    ∃ checked : VerifiedResources.Certificate (timing slow) (env slow) (supply slow) [] 4
        (asProgram (boundary slow a b).ops), checked.ops = (boundary slow a b).ops ∧
      AuthoredResourceSpec.Budget.check ⟨4, upperNs slow + Clock.epoch slow⟩ checked = true :=
  GuardedEpochResources.certified (admitted slow a b) (state slow a b)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel)
    (by cases slow <;> cases a <;> cases b <;> decide +kernel) (Clock.epoch slow)

theorem every_path_resources (slow : Bool) (trace : List Event)
    (allowed : SystemExecutionPaths.language (Clock.epochFile slow).gadgets
      (Clock.epochFile slow).witness 2 (envOf (Clock.epochFile slow).witness) 0
      (Clock.epochFile slow).body trace) :
    ∃ whole : Block (timing slow) (env slow) (VerifiedResources.factoryDemand []) trace,
      GuardedBoundaryHierarchy.Layout (timing slow) (file slow).gadgets
        (file slow).witness (ParametricCallAssembly.namedExpressions (Clock.epochFields slow))
        (VerifiedResources.factoryDemand [])
        2 [] 0 (Clock.epochFile slow).body trace whole.entries ∧
      Nonempty (Admission whole (VerifiedResources.dataInputs 4) (supply slow) 4
        (upperNs slow + Clock.epoch slow)) ∧
      WholeTraceSSA.check (env slow) whole.ops = true ∧
      whole.ops.all (VerifiedResources.withinDeclarations (env slow) totals) = true ∧
      ∃ checked : VerifiedResources.Certificate (timing slow) (env slow) (supply slow) [] 4
          (asProgram whole.ops), checked.ops = whole.ops ∧
        AuthoredResourceSpec.Budget.check ⟨4, upperNs slow + Clock.epoch slow⟩ checked = true ∧
        ∀ (body : SysProg) (candidate : VerifiedResources.Certificate (timing slow) (env slow)
            (supply slow) [] 4 body),
          ProgramResourceBounds.SameInstructions whole.ops candidate.ops →
          4 ≤ candidate.ledger.peak ∧ (timing slow).decoderLatencyNs ≤
            TextResourceAudit.completionNs (timing slow) (env slow) candidate.ops := by
  obtain ⟨a, b, rfl⟩ := EpochSource.source_choices slow trace allowed
  obtain ⟨checked, exactOps, upper⟩ := physical_certificate slow a b
  refine ⟨boundary slow a b, ?_, ⟨admission slow a b⟩, ?_, register_bounds slow a b,
    checked, exactOps, upper, ?_⟩
  · rw [show ParametricCallAssembly.namedExpressions (Clock.epochFields slow) = specs slow from
      funext (written_gadget_specs slow)]
    exact source_hierarchy slow a b
  · rw [exact_operations, ClockInstructionInvariants.ssa]
    cases slow <;> cases a <;> cases b <;> decide +kernel
  · intro body candidate same
    rw [exact_operations] at same
    exact Clock.lower_bound_unchanged slow a b (Clock.epoch slow) body candidate same

theorem source_inhabited (slow a b : Bool) :
    SystemExecutionPaths.language (Clock.epochFile slow).gadgets (Clock.epochFile slow).witness
      2 (envOf (Clock.epochFile slow).witness) 0 (Clock.epochFile slow).body
      (actualEvents slow a b) := by
  rw [(Clock.written_inputs slow).1, (Clock.written_inputs slow).2.1]
  exact (source_hierarchy slow a b).permitted

#verify_clean declarations
#verify_clean written_gadget_specs
#verify_clean actual_reified
#verify_clean exact_operations
#verify_clean register_bounds
#verify_clean admission
#verify_clean physical_certificate
#verify_clean every_path_resources
#verify_clean source_inhabited

end FormalRV.Examples.GuardedNamedPorts.EpochResources
