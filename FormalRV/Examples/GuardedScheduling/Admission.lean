import FormalRV.Examples.GuardedScheduling.Resources
import FormalRV.QParamSpecSys.Instrument.SystemGuardRegistry

/-! Whole-source selector dependency admission for the actual scheduler outputs. Guarded
prefix assembly keeps the original scope/clock at every occurrence and uses saved call
contracts. This layer is joined to the previous physical path certificates below.
-/
namespace FormalRV.Examples.GuardedScheduling.Admission
open FormalRV.System.SysProg FormalRV.QParamSys.Parser FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentTrace SystemInstrumentPaths
open Resources
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

sys_def privateSource from "FormalRV/Examples/GuardedScheduling/closed_private.sysprog"
sys_def nestedSource from "FormalRV/Examples/GuardedScheduling/nested.sysprog"
sys_def opaqueSource from "FormalRV/Examples/GuardedScheduling/opaque.sysprog"

def guards (variant : Variant) :=
  (SystemGuardRegistry.file timing (Resources.file variant) 1).get
    (by cases variant <;> decide +kernel)

theorem additional_guards :
    (SystemGuardRegistry.file timing privateSource 1).isSome = true ∧
    (SystemGuardRegistry.file timing nestedSource 1).isSome = true ∧
    (SystemGuardRegistry.file timing opaqueSource 1).isSome = true := by
  decide +kernel

theorem no_assumed_callees (variant : Variant) : (Resources.file variant).gadgets = [] := by
  cases variant <;> rfl

def noCalls : SystemGuardProgram.Callees := fun _ _ _ ↦ False
def infer (source : SysProg) :=
  SystemGuardProgram.build timing noCalls (fun _ _ _ ↦ none) env 0 [] source

def selector (index ns : Nat) : SysProg :=
  .op (FormalRV.Compile.SystemGuardRead.operation [⟨.lit index, .lit index, .c⟩] ⟨.lit ns, .ns⟩)

def guarded (index ns : Nat) : SysProg :=
  .guard [⟨.lit index, .lit index, .c⟩]
    (.op { kind := .gate1q 1, qubits := [⟨.data, .lit 2, none, none⟩], startAt := ⟨.lit ns, .ns⟩ })

theorem missing_selector_refused : (infer (guarded 0 500)).isNone = true := by decide +kernel

theorem early_body_refused :
    (infer (.seq (selector 0 0) (guarded 0 499))).isNone = true := by decide +kernel

theorem selector_latency_refused :
    (SystemGuardProgram.build {timing with frameUpdateNs := 501} noCalls (fun _ _ _ ↦ none)
      env 0 [] (.seq (selector 0 0) (guarded 0 500))).isNone = true := by decide +kernel

theorem speculative_transfer_refused :
    (infer (.seq (selector 0 0) (.seq
      (.guard [⟨.lit 0, .lit 0, .c⟩] (selector 1 500)) (guarded 1 1000)))).isNone = true := by
  decide +kernel

theorem repeated_traffic_refused :
    (infer (.seq (selector 0 0) (.guard
      [⟨.lit 0, .lit 0, .c⟩, ⟨.lit 0, .lit 0, .c⟩] .skip))).isNone = true := by decide +kernel

theorem repeated_traffic_admitted :
    (infer (.seq (selector 0 0) (.seq (selector 0 0) (.guard
      [⟨.lit 0, .lit 0, .c⟩, ⟨.lit 0, .lit 0, .c⟩] .skip)))).isSome = true := by decide +kernel

theorem unknown_or_wrong_call_refused :
    (SystemGuardRegistry.infer timing opaqueSource.gadgets [] 1 "missing" [2, 0] 1000).isNone =
      true ∧
    (SystemGuardRegistry.infer timing opaqueSource.gadgets [] 1 "optional" [2] 1000).isNone =
      true ∧
    (SystemGuardRegistry.file timing opaqueSource 0).isNone = true := by decide +kernel

def selectorLoop (finish : Nat) : SysProg :=
  .seq (.forRange "i" (.lit 0) (.lit 2) ⟨.lit 500, .ns⟩
    (.op (FormalRV.Compile.SystemGuardRead.operation
      [⟨.var "i", .var "i", .c⟩] ⟨.lit 1000, .ns⟩)))
    (.guard [⟨.lit 0, .lit 0, .c⟩, ⟨.lit 1, .lit 1, .c⟩]
      (.op { kind := .gate1q 1, qubits := [⟨.data, .lit 2, none, none⟩],
             startAt := ⟨.lit finish, .ns⟩ }))

theorem loop_scopes_and_fence : (infer (selectorLoop 2000)).isSome = true ∧
    (infer (selectorLoop 1999)).isNone = true := by decide +kernel

def iteration : SysProg := .seq (selector 0 0) (guarded 0 500)

def iteration_plan (scope : Environment) (offset : Nat) :
    SystemGuardProgram.Plan timing noCalls scope offset [] iteration [] := by
  refine .sequence (.primitive _) (.guarded ?_ (.primitive _))
  refine ⟨0, Nat.zero_lt_succ 0, by decide +kernel, List.Perm.refl _, rfl, ?_⟩
  change decide (max (offset + 500) 0 ≤ offset + 500) = true
  simp

def repeated (n : Nat) : SysProg :=
  .forRange "i" (.lit 0) (.lit n) ⟨.lit 1500, .ns⟩ iteration

/-- One saved local boundary proof admits every count and scope, without building any of
the exponentially many guard-choice paths. This is the dependency layer, not a resource bound.
-/
def repeated_plan (n : Nat) : SystemGuardProgram.Plan timing noCalls env 0 [] (repeated n) [] :=
  .loop (fun _ ↦ []) rfl rfl (fun _ _ ↦ iteration_plan _ _)

theorem physical_ordering (variant : Variant) (a b : Bool) :
    run (FormalRV.Compile.SystemPhysicalInstrument.leaf
        (⟨.data, 0⟩ : FormalRV.Compile.SystemEncoder.Block 2))
      (fun name _ _ _ ↦ .error (.callFuel name)) env 0
      (Materialize.asProgram (selected variant a b)) =
    run (FormalRV.Compile.SystemPhysicalInstrument.leaf
        (⟨.data, 0⟩ : FormalRV.Compile.SystemEncoder.Block 2))
      (fun name _ _ _ ↦ .error (.callFuel name)) env 0
      (Materialize.asProgram (ops variant a b)) := by
  cases variant <;> cases a <;> cases b <;> rfl

/-- The root has no external success premise: its actual physical executor succeeds, and
every resulting history has an indexed resource certificate plus a universal lower bound.
Whole-source guard receipts are supplied alongside the machine and program declarations.
-/
theorem end_to_end (variant : Variant) (state : State (Matrix (Fin 16) (Fin 16) ℂ)) :
    AuthoredResourceSpec.machineBinds (machine variant) (Resources.file variant) timing
      (supply variant) = true ∧
    AuthoredResourceSpec.readBudget (fields variant) = some ⟨6, upper variant⟩ ∧
    DeclaredLowerBounds.readLower (fields variant) = some ⟨4, 700⟩ ∧
    (Resources.file variant).totals = some Resources.totals ∧
    VerifiedResources.parametersDeclared env (Resources.file variant) Resources.totals = true ∧
    Nonempty (Σ after, SystemGuardProgram.Plan timing
      (SystemGuardRegistry.Admitted timing (Resources.file variant).gadgets
        (Resources.file variant).witness 1) env 0 [] (Resources.file variant).body after) ∧
    ∃ traced, execute (SystemInstrumentTrace.leaf
        (FormalRV.Compile.SystemPhysicalInstrument.leaf
          (⟨.data, 0⟩ : FormalRV.Compile.SystemEncoder.Block 2))) [] [] 0 env 0
        (Resources.file variant).body (attach [] state) = .ok traced ∧
      ∀ next ∈ traced, ∃ raw, Reifies next.quantum.2 raw ∧ WholeTraceSSA.check env raw = true ∧
        raw.all (VerifiedResources.withinDeclarations env Resources.totals) = true ∧
        ∃ ordered : IndexedSchedule.Witness env raw,
          ScheduledResources.preservesNamedOrder env raw ordered = true ∧
          ∃ checked : VerifiedResources.Certificate timing env (supply variant) [] 4
            (Materialize.asProgram (IndexedSchedule.select raw ordered.order)),
            checked.ops = IndexedSchedule.select raw ordered.order ∧
            AuthoredResourceSpec.Budget.check ⟨6, upper variant⟩ checked = true ∧
            ∀ (body : SysProg) (candidate : VerifiedResources.Certificate timing env
              (supply variant) [] 4 body),
              ProgramResourceBounds.SameInstructions raw candidate.ops →
              4 ≤ candidate.ledger.peak ∧
                700 ≤ TextResourceAudit.completionNs timing env candidate.ops := by
  have guardProof : Nonempty (Σ after, SystemGuardProgram.Plan timing
      (SystemGuardRegistry.Admitted timing (Resources.file variant).gadgets
        (Resources.file variant).witness 1) env 0 [] (Resources.file variant).body after) := by
    cases variant <;> exact ⟨guards _⟩
  obtain ⟨outputs, success⟩ := Resources.physical_success variant state
  obtain ⟨traced, actual, _⟩ := SystemInstrumentTrace.execution_success
    (FormalRV.Compile.SystemPhysicalInstrument.leaf
      (⟨.data, 0⟩ : FormalRV.Compile.SystemEncoder.Block 2)) [] [] 0 env 0
    (Resources.file variant).body (attach [] state) outputs success
  refine ⟨(written_inputs variant).1, (written_inputs variant).2.1,
    (written_inputs variant).2.2, (declarations variant false false).1,
    (declarations variant false false).2.1, guardProof, traced, actual, ?_⟩
  intro next member
  obtain ⟨a, b, image⟩ := Resources.actual_source_choices variant _ state traced actual next member
  refine ⟨ops variant a b, image ▸ reified variant a b, ssa variant a b,
    (declarations variant a b).2.2, schedule variant a b, preserves_streams variant a b,
    physical variant a b, (physical_bounds variant a b).1, (physical_bounds variant a b).2.2, ?_⟩
  exact fun _ candidate same ↦ (lowerEvidence variant a b).every_schedule candidate same

#verify_clean guards
#verify_clean additional_guards
#verify_clean no_assumed_callees
#verify_clean missing_selector_refused
#verify_clean early_body_refused
#verify_clean selector_latency_refused
#verify_clean speculative_transfer_refused
#verify_clean repeated_traffic_refused
#verify_clean repeated_traffic_admitted
#verify_clean unknown_or_wrong_call_refused
#verify_clean loop_scopes_and_fence
#verify_clean iteration_plan
#verify_clean repeated_plan
#verify_clean physical_ordering
#verify_clean end_to_end
end FormalRV.Examples.GuardedScheduling.Admission
