import FormalRV.QParamSpecSys.Instrument.SystemPotentialSSA
import FormalRV.Examples.GuardedInstrument.GuardRead
import FormalRV.Compile.System.Physical.SystemPhysicalSuccess

/-! Arbitrarily many nested batch/sense calls with independent runtime guards. The potential
history has 8*n operations and 2*n writes; it covers 2^(2*n) syntactic guard choices. SSA is
proved from one local two-record frame, not by evaluating those choices or rerunning a whole
trace checker for every parameter. Machine resource admission is tested separately by ftq_vm. -/
namespace FormalRV.Examples.GuardedInstrument.PotentialSSA

open List FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.Compile
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentTrace SystemInstrumentPaths
open SystemPotentialSSA
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

sys_def source from "FormalRV/Examples/GuardedInstrument/nested_ssa.sysprog"

def scope (n : Nat) := Materialize.envOf [("n", n)]
def localScope (n base : Nat) := Materialize.envOf [("base", base), ("n", n)]
def record : RecordBand := ⟨.var "base", .var "base", .c⟩
def measured : SysOp :=
  { kind := .measure 1, qubits := [Site.dataAt (.lit 0)],
    startAt := ⟨.lit 0, .ns⟩, writes := [record] }
def decoded : SysOp :=
  { kind := .decodeSyndrome (.lit 1), qubits := [],
    startAt := ⟨.lit 500, .ns⟩, reads := [record] }
def selectedRead := SystemGuardRead.operation [record] ⟨.lit 1500, .ns⟩
def pulse : SysOp :=
  { kind := .gate1q 0, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit 1750, .ns⟩ }
def leaves := [measured, decoded, selectedRead, pulse]

def senseEvents (n base start : Nat) : List Event :=
  leaves.map (fun op ↦ ⟨localScope n base, start, op⟩)
def senseOps (n base start : Nat) : List SysOp :=
  leaves.map (Materialize.instantiateOp [("base", base), ("n", n)] start)
def batchEvents (n i : Nat) : List Event :=
  (List.range 2).flatMap (fun j ↦ senseEvents n (2 * i + j) (4000 * i + 2000 * j))
def batchOps (n i : Nat) : List SysOp :=
  (List.range 2).flatMap (fun j ↦ senseOps n (2 * i + j) (4000 * i + 2000 * j))
def potentialEvents (n : Nat) := (List.range n).flatMap (batchEvents n)
def potentialOps (n : Nat) := (List.range n).flatMap (batchOps n)

theorem source_inventory (n : Nat) :
    executionInventory source.gadgets [("n", n)] 2 (scope n) 0 source.body = potentialEvents n := by
  change (List.range n).flatMap (fun i ↦ (List.range 2).flatMap (fun j ↦
    senseEvents n (2 * (0 + i) + (0 + j)) ((0 + i * 4000 + 0) + j * 2000 + 0))) = _
  apply congrArg (fun f : Nat → List Event ↦ (List.range n).flatMap f)
  funext i
  simp only [batchEvents, Nat.zero_add, Nat.add_zero, Nat.mul_comm]

theorem potential_reifies (n : Nat) : Reifies (potentialEvents n) (potentialOps n) := by
  apply reifies_flatMap
  intro i _
  apply reifies_flatMap
  intro j _
  exact reifies_map [("base", 2 * i + j), ("n", n)] _ leaves (by rfl)

theorem sense_histories (n base start : Nat) :
    WholeTraceSSA.identities (scope 0) (senseOps n base start) =
      [WholeTraceSSA.classical (.c, base)] := by
  simp [WholeTraceSSA.identities, WholeTraceSSA.allocations, ProtocolSSA.writes, senseOps,
    leaves, measured, decoded, selectedRead, pulse, record, SystemGuardRead.operation,
    Materialize.instantiateOp, Materialize.literalBindings, substOp, substIdx,
    Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.keysOf,
    Protocol.recordKeys, Protocol.bandKeys,
    RecordBand.lenOf, nexpr_eval]

theorem batch_histories (n i : Nat) :
    WholeTraceSSA.identities (scope 0) (batchOps n i) =
      [WholeTraceSSA.classical (.c, 2 * i), WholeTraceSSA.classical (.c, 2 * i + 1)] := by
  change WholeTraceSSA.identities (scope 0)
    (senseOps n (2 * i) (4000 * i) ++ senseOps n (2 * i + 1) (4000 * i + 2000)) = _
  simp [WholeTraceSSA.identities, WholeTraceSSA.allocations, ProtocolSSA.writes,
    senseOps, leaves, measured, decoded, selectedRead, pulse, record, SystemGuardRead.operation,
    Materialize.instantiateOp, Materialize.literalBindings, substOp, substIdx,
    Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.keysOf,
    Protocol.recordKeys, Protocol.bandKeys,
    RecordBand.lenOf, nexpr_eval]

def baseFrame (i : Nat) : Fin 6 → Nat := fun space ↦ if space = 4 then 2 * i else 0
def widthFrame : Fin 6 → Nat := fun space ↦ if space = 4 then 2 else 0

theorem local_ssa (n i : Nat) : WholeTraceSSA.check (scope 0) (batchOps n i) = true := by
  apply WholeTraceSSA.complete
  rw [batch_histories]
  simp [WholeTraceSSA.classical, WholeTraceSSA.Identity.mk.injEq]

theorem local_bound (n i : Nat) :
    WholeTraceSSA.Bounded (scope 0) (batchOps n i) (baseFrame i) widthFrame := by
  intro key member
  rw [batch_histories] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;>
    simp [WholeTraceSSA.Inside, baseFrame, widthFrame, WholeTraceSSA.classical]

/-- A single quantified batch proof establishes the checker result for every natural n. -/
theorem universal_ssa (n : Nat) : WholeTraceSSA.check (scope 0) (potentialOps n) = true := by
  apply WholeTraceSSA.loop_checked (scope 0) n (batchOps n) 0 widthFrame
  · exact fun i _ ↦ local_ssa n i
  · intro i _
    have same : (fun space ↦ (0 : Fin 6 → Nat) space + i * widthFrame space) = baseFrame i := by
      funext space
      simp [widthFrame, baseFrame, Nat.mul_comm]
    rw [same]
    exact local_bound n i

def senseBody : SysProg := .seq (.op measured) (.seq (.op decoded)
  (.seq (.op selectedRead) (.guard [record] (.op pulse))))

theorem physical_leaf_supported (env : Environment) (op : SysOp) (member : op ∈ leaves) :
    (SystemPhysicalInstrument.read env GuardRead.arena op).isSome = true := by
  simp only [leaves, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals simp [SystemPhysicalInstrument.read, measured, decoded, selectedRead, pulse, record,
    SystemGuardRead.operation, SystemSurgery.annotationsValid, Lifetimes.validSites,
    Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, Site.dataAt,
    Protocol.bandsValid, Protocol.recordKeys, Protocol.bandKeys, RecordBand.lenOf,
    nexpr_eval, GuardRead.arena]
  all_goals rfl

theorem sense_succeeds (env : Environment) (start : Nat) :
    SystemInstrumentSequence.Succeeds (run (SystemPhysicalInstrument.leaf GuardRead.arena)
      (fun name _ _ _ ↦ .error (.callFuel name)) env start senseBody) := by
  apply SystemInstrumentSuccess.checked _ _
    (fun _ _ op ↦ decide (op ∈ leaves)) (fun _ _ _ ↦ false)
  · intro scope time op good
    exact SystemPhysicalSuccess.leaf_succeeds GuardRead.arena scope time op
      (physical_leaf_supported scope op (of_decide_eq_true good))
  · intro _ _ _ impossible
    cases impossible
  · rfl

/-- Every input quantum state and record valuation has a successful physical execution. -/
theorem physical_success (n : Nat) : SystemInstrumentSequence.Succeeds
    (execute (SystemPhysicalInstrument.leaf GuardRead.arena) source.gadgets [("n", n)] 2
      (scope n) 0 source.body) := by
  change SystemInstrumentSequence.Succeeds (runIndices (fun i ↦ runIndices (fun j ↦
    run (SystemPhysicalInstrument.leaf GuardRead.arena)
      (fun name _ _ _ ↦ .error (.callFuel name))
      (localScope n (2 * (0 + i) + (0 + j))) ((0 + i * 4000 + 0) + j * 2000 + 0)
      senseBody) (List.range 2)) (List.range n))
  apply SystemInstrumentSuccess.indices
  intro i _
  apply SystemInstrumentSuccess.indices
  intro j _
  exact sense_succeeds _ _

/-- The actual parser tree, automatic call inventory, local SSA frame and successful physical
execution compose for every n. All outcomes are covered by the same potential-history proof. -/
theorem complete_ssa (n : Nat) (state : State (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ outputs : List (State (Matrix (Fin 4) (Fin 4) ℂ × List Event)),
      execute (leaf (SystemPhysicalInstrument.leaf GuardRead.arena)) source.gadgets [("n", n)] 2
        (scope n) 0 source.body (attach [] state) = .ok outputs ∧
      ∀ next ∈ outputs, ∃ ops, Reifies next.quantum.2 ops ∧ ops <+ potentialOps n ∧
        WholeTraceSSA.check (scope 0) ops = true ∧
        (WholeTraceSSA.allocations (scope 0) ops).Nodup ∧
        (ProtocolSSA.writes (scope 0) ops).Nodup := by
  obtain ⟨physical, success⟩ := physical_success n state
  obtain ⟨outputs, traced, _⟩ := SystemInstrumentTrace.execution_success
    (SystemPhysicalInstrument.leaf GuardRead.arena) source.gadgets [("n", n)] 2 (scope n) 0
    source.body (attach [] state) physical success
  refine ⟨outputs, traced, ?_⟩
  intro next member
  have reified : Reifies (executionInventory source.gadgets [("n", n)] 2 (scope n) 0 source.body)
      (potentialOps n) := by rw [source_inventory]; exact potential_reifies n
  obtain ⟨events, ops, history, image, sub, ssa, allocation, records⟩ :=
    execution_checked (SystemPhysicalInstrument.leaf GuardRead.arena) source.gadgets [("n", n)] 2
      (scope n) (scope 0) 0 source.body (potentialOps n) reified (universal_ssa n)
      (attach [] state) outputs traced next member
  have same : next.quantum.2 = events := by
    simpa only [SystemInstrumentTrace.attach, List.nil_append] using history
  exact ⟨ops, same ▸ image, sub, ssa, allocation, records⟩

theorem operation_count (n : Nat) : (potentialOps n).length = 8 * n := by
  simp [potentialOps, batchOps, senseOps, leaves, List.length_flatMap, Nat.mul_comm]

#verify_clean source_inventory
#verify_clean potential_reifies
#verify_clean sense_histories
#verify_clean batch_histories
#verify_clean local_ssa
#verify_clean local_bound
#verify_clean universal_ssa
#verify_clean physical_leaf_supported
#verify_clean sense_succeeds
#verify_clean physical_success
#verify_clean complete_ssa
#verify_clean operation_count

end FormalRV.Examples.GuardedInstrument.PotentialSSA
