import FormalRV.QParamSpecSys.Parametric.ParametricCallResources
import FormalRV.QParamSpecSys.Parametric.ParametricCallCompletion
import FormalRV.QParamSpecSys.Commands.DeclaredOperationLowerBounds
import FormalRV.QParamSpecSys.SSA.WholeTraceSSA

/-! Actual files with n=0 globally, n=1 and n=3 at the two outer calls, and n=i+1
inside each outer loop. Per-call times and gate reservations vary. Mixed caller readout and
decode overlap the second outer gadget. The complete machine is bound from each same file.
-/
namespace FormalRV.Examples.ParametricCallScopes
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamSys.Parser
open ParametricCallAssembly Materialize GadgetServices CallPlanAssembly
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

sys_def fastFile from "FormalRV/Examples/ParametricCallScopes/fast.sysprog"
sys_def slowFile from "FormalRV/Examples/ParametricCallScopes/slow.sysprog"
sys_contract_fields fastMachine "machine" from "FormalRV/Examples/ParametricCallScopes/fast.sysprog"
sys_contract_fields slowMachine "machine" from "FormalRV/Examples/ParametricCallScopes/slow.sysprog"
sys_resource_expressions fastFields from "FormalRV/Examples/ParametricCallScopes/fast.sysprog"
sys_resource_expressions slowFields from "FormalRV/Examples/ParametricCallScopes/slow.sysprog"

def file (slow : Bool) := if slow then slowFile else fastFile
def machineFields (slow : Bool) := if slow then slowMachine else fastMachine
def expressions (slow : Bool) := if slow then slowFields else fastFields
def specs (slow : Bool) := namedExpressions (expressions slow)
def env (slow : Bool) := envOf (file slow).witness
def programFields (slow : Bool) := ParametricResourceSpec.evaluate (env slow) (expressions slow)
def timing (slow : Bool) : SysParams :=
  ⟨if slow then 250 else 100, if slow then 500 else 200, if slow then 800 else 300,
    1000, 1000, if slow then 7000 else 2000, 5000, 50⟩
def supply (slow : Bool) : MachineContract.Supply :=
  ⟨2, 2, 4, 1, if slow then 2 else 32, if slow then 2 else 4, if slow then 3 else 10⟩
def upper (slow : Bool) : AuthoredResourceSpec.Budget := ⟨2, if slow then 8050 else 2400⟩
def lower (slow : Bool) : AuthoredResourceSpec.Budget := ⟨2, if slow then 7000 else 2000⟩
def totals : Totals := ⟨.lit 2, .lit 0, .lit 1, .lit 0⟩

theorem authored (slow : Bool) :
    AuthoredResourceSpec.machineBinds (machineFields slow) (file slow) (timing slow)
      (supply slow) = true ∧
    AuthoredResourceSpec.readBudget (programFields slow) = some (upper slow) ∧
    DeclaredLowerBounds.readLower (programFields slow) = some (lower slow) ∧
    (file slow).totals = some totals := by cases slow <;> decide +kernel

def build (slow : Bool) := assemble (timing := timing slow) (gadgets := (file slow).gadgets)
  (globals := (file slow).witness) (specs := specs slow)
  (extra := VerifiedResources.factoryDemand []) (fun _ _ _ _ ↦ none) checkedLocal

def caller (slow : Bool) := (build slow 16 [] [] 0 (file slow).body).get (by
  cases slow <;> decide +kernel)

def plan (slow : Bool) := (CallPlanAssembly.build (timing slow) (env slow) 2
  (caller slow).events [] (CallMemory.initial (VerifiedResources.dataInputs 2)) 0).get (by
    cases slow <;> decide +kernel)

def ops (slow : Bool) := (caller slow).events.flatMap Event.ops

theorem opaque_boundaries (slow : Bool) :
    (caller slow).items.length = 4 ∧ (caller slow).groups.length = 4 ∧
    ((caller slow).groups.map (fun g ↦ g.reservation.profile.gates)) = [1, 3, 0, 0] ∧
    (ops slow).length = 9 := by cases slow <;> decide +kernel

theorem machine_services (slow : Bool) :
    ReservationAdmission.fits (caller slow).groups (MachineContract.capacity (supply slow)) = true :=
  by cases slow <;> decide +kernel

theorem source_exact (slow : Bool) :
    Expands (file slow).gadgets (file slow).witness [] [] 0 (file slow).body
      ((caller slow).groups.flatMap CertifiedGroup.ops) ∧
    (ops slow).Perm ((caller slow).groups.flatMap CertifiedGroup.ops) :=
  ⟨(caller slow).layout.expands, (caller slow).schedule_exact⟩

theorem resources (slow : Bool) :
    ∃ cert : VerifiedResources.Certificate (timing slow) (env slow) (supply slow) [] 2
        (asProgram (ops slow)),
      cert.ops = ops slow ∧ cert.ledger.peak ≤ 2 := by
  apply (caller slow).verified_from_plan (supply slow) 2 2 (plan slow)
  · cases slow <;> decide +kernel
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · cases slow <;> decide +kernel
  · exact machine_services slow
  · cases slow <;> decide +kernel
  · cases slow <;> decide +kernel
  · cases slow <;> decide +kernel
  · cases slow <;> decide +kernel

theorem upper_ssa (slow : Bool) :
    TextResourceAudit.completionNs (timing slow) (env slow) (ops slow) = (upper slow).runtimeNs ∧
    (ops slow).all (VerifiedResources.withinDeclarations (env slow) totals) = true ∧
    WholeTraceSSA.check (env slow) (ops slow) = true := by cases slow <;> decide +kernel

def lowerEvidence (slow : Bool) :
    DeclaredLowerBounds.OperationCertificate (programFields slow) (timing slow) (env slow)
      (ops slow) 2 where
  lower := lower slow
  declared := (authored slow).2.2.1
  initialQubits := Nat.le_refl _
  latency := by cases slow <;> decide +kernel

theorem every_schedule (slow : Bool) {body : SysProg}
    (candidate : VerifiedResources.Certificate (timing slow) (env slow) (supply slow) [] 2 body)
    (same : ProgramResourceBounds.SameInstructions (ops slow) candidate.ops) :
    (lower slow).qubits ≤ candidate.ledger.peak ∧
      (lower slow).runtimeNs ≤ TextResourceAudit.completionNs (timing slow) (env slow) candidate.ops :=
  (lowerEvidence slow).every_schedule candidate same

theorem reserved_gate_capacity_refused (slow : Bool) :
    ReservationAdmission.fits (caller slow).groups
      (MachineContract.capacity {supply slow with gates := 3}) = false :=
  by cases slow <;> decide +kernel

theorem decoder_capacity_refused (slow : Bool) :
    ReservationAdmission.fits (caller slow).groups
      (MachineContract.capacity {supply slow with decoders := 0}) = false :=
  by cases slow <;> decide +kernel

theorem classical_capacity_refused (slow : Bool) :
    ReservationAdmission.fits (caller slow).groups
      (MachineContract.capacity {supply slow with classicalBitsPerUs := 1}) = false :=
  by cases slow <;> decide +kernel

theorem all_source_deadlines (slow : Bool) (finish : Nat)
    (event : SourceCompletion.Event (timing slow) (file slow).gadgets (file slow).witness
      [] 0 (file slow).body finish) : finish ≤ (upper slow).runtimeNs := by
  apply (caller slow).layout.completion_bound (upper slow).runtimeNs _ finish event
  have checked : (caller slow).groups.all
      (fun group ↦ decide (group.reservation.finishNs ≤ (upper slow).runtimeNs)) = true := by
    cases slow <;> decide +kernel
  exact fun group member ↦ of_decide_eq_true (List.all_eq_true.mp checked group member)

theorem written_certificate (slow : Bool) :
    ∃ cert : VerifiedResources.Certificate (timing slow) (env slow) (supply slow) [] 2
        (asProgram (ops slow)),
      cert.ops = ops slow ∧ AuthoredResourceSpec.Budget.check (upper slow) cert = true := by
  obtain ⟨cert, same, bound⟩ := resources slow
  refine ⟨cert, same, ?_⟩
  simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact bound
  · rw [same]
    exact List.all_eq_true.mpr (fun window member ↦ decide_eq_true
      ((TextResourceAudit.completion_le_iff _ _ _ _).mp (upper_ssa slow).1.le window member))

def gapOp (slow : Bool) : SysOp :=
  { kind := .gate1q 0, qubits := [⟨.data, .lit 1, none, none⟩],
    startAt := ⟨.lit (if slow then 500 else 200), .ns⟩ }

def withGap (slow : Bool) := (caller slow).seq
  (show Block (timing slow) (file slow).gadgets (file slow).witness (specs slow)
    (VerifiedResources.factoryDemand []) [] [] 0 (.op (gapOp slow)) from
    ⟨_, _, .op (by cases slow <;> decide +kernel)⟩)

/-- Physical idle holes inside an outer call are not available to its caller. -/
theorem gap_encapsulation (slow : Bool) :
    (VerifiedResources.certify (timing slow) (env slow) (supply slow) [] 2
      (asProgram ((withGap slow).events.flatMap Event.ops))).isSome = true ∧
    (CallPlanAssembly.build (timing slow) (env slow) 2 (withGap slow).events []
      (CallMemory.initial (VerifiedResources.dataInputs 2)) 0).isNone = true := by
  cases slow <;> decide +kernel

def badSpecs (slow : Bool) (leak : Bool) : Specifications := fun name ↦
  (specs slow name).map (fun (key, value) ↦
    (key, if leak && key == "pulse_runtime_ns_max" then .var "i"
      else if !leak && key == "outer_reserved_gates" then .lit 0 else value))

theorem bad_scope_or_parent_refused (slow leak : Bool) :
    (assemble (timing := timing slow) (gadgets := (file slow).gadgets)
      (globals := (file slow).witness) (specs := badSpecs slow leak)
      (extra := VerifiedResources.factoryDemand []) (fun _ _ _ _ ↦ none) checkedLocal
      16 [] [] 0 (file slow).body).isNone = true := by
  cases slow <;> cases leak <;> decide +kernel

#verify_clean authored
#verify_clean caller
#verify_clean plan
#verify_clean opaque_boundaries
#verify_clean machine_services
#verify_clean source_exact
#verify_clean resources
#verify_clean upper_ssa
#verify_clean every_schedule
#verify_clean reserved_gate_capacity_refused
#verify_clean decoder_capacity_refused
#verify_clean classical_capacity_refused
#verify_clean all_source_deadlines
#verify_clean written_certificate
#verify_clean gap_encapsulation
#verify_clean bad_scope_or_parent_refused
end FormalRV.Examples.ParametricCallScopes
