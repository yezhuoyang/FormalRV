import FormalRV.Compile.System.Protocol.SystemSelectors
import FormalRV.Compile.System.Physical.SystemPhysicalInstrument
import FormalRV.QParamSpecSys.Machine.DecodeBatching

/-! Local validation for an atomic source decode. Read order, register namespace and round
count come from the QEC statement. The existing strict physical reader excludes hidden quantum
effects. Protocol readiness and machine admission are separate, explicit obligations. -/
namespace FormalRV.Compile.SystemDecode

set_option autoImplicit false
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open FormalRV.QParamPPM.Instrument SystemSelectors

def check {n : Nat} (arena : SystemEncoder.Block n) (env : String → Nat)
    (rounds : IdxExpr) (reg : SourceReg) (band : SourceBand) (op : SysOp) : Bool :=
  (match op.kind with
    | .decodeSyndrome actual => actual.eval env == rounds.eval env
    | _ => false) &&
  decide (Protocol.recordKeys env op.reads = sourceKeys env reg band) &&
  (match SystemPhysicalInstrument.read env arena op with
    | some .service => true | _ => false)

def checkStatement {n : Nat} (arena : SystemEncoder.Block n) (env : String → Nat)
    (source : FormalRV.QParamQEC.Syntax.Stmt) (op : SysOp) : Bool :=
  match source with
  | .decode rounds (some (reg, band)) => check arena env rounds reg band op
  | _ => false

/-- The nonempty atomic operation, before the compiler's arithmetic simplification. -/
def operation (rounds : IdxExpr) (reg : SourceReg) (band : SourceBand) (start : Time) : SysOp :=
  { kind := .decodeSyndrome rounds, qubits := [], startAt := start,
    reads := [lowerBits reg band] }

theorem source_keys_unique (env : String → Nat) (reg : SourceReg) (band : SourceBand) :
    (sourceKeys env reg band).Nodup := by
  apply List.Nodup.map _ List.nodup_range
  intro i j equal
  have same := congrArg Prod.snd equal
  exact Nat.add_left_cancel same

/-- The canonical operation passes for arbitrary source indices and round expressions.
Nonempty input and a positive round count are needed only at a reached operation. -/
theorem operation_checked {n : Nat} (arena : SystemEncoder.Block n) (env : String → Nat)
    (rounds : IdxExpr) (reg : SourceReg) (band : SourceBand) (start : Time)
    (physical : arena.reg ≠ .patch) (positive : 0 < rounds.eval env)
    (nonempty : band.lo.eval env < band.hi.eval env) :
    check arena env rounds reg band (operation rounds reg band start) = true := by
  have unique := source_keys_unique env reg band
  have present : (sourceKeys env reg band).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    intro empty
    have count := congrArg List.length empty
    simp only [sourceKeys, rangeKeys, List.length_map, List.length_range,
      List.length_nil] at count
    omega
  simp [check, operation, SystemPhysicalInstrument.read, SystemSurgery.annotationsValid,
    Lifetimes.validSites, Lifetimes.keysOf, Protocol.bandsValid, Protocol.recordKeys,
    lowerBits_keys, unique, present, physical, Nat.ne_of_gt positive]

theorem checked_kind {n : Nat} (arena : SystemEncoder.Block n) (env : String → Nat)
    (rounds : IdxExpr) (reg : SourceReg) (band : SourceBand) (op : SysOp)
    (accepted : check arena env rounds reg band op = true) :
    ∃ actual, op.kind = .decodeSyndrome actual ∧ actual.eval env = rounds.eval env := by
  simp only [check, Bool.and_eq_true] at accepted
  have kind := accepted.1.1
  cases shape : op.kind <;> simp only [shape] at kind
  all_goals try contradiction
  exact ⟨_, rfl, beq_iff_eq.mp kind⟩

theorem checked_reads {n : Nat} (arena : SystemEncoder.Block n) (env : String → Nat)
    (rounds : IdxExpr) (reg : SourceReg) (band : SourceBand) (op : SysOp)
    (accepted : check arena env rounds reg band op = true) :
    Protocol.recordKeys env op.reads = sourceKeys env reg band := by
  simp only [check, Bool.and_eq_true] at accepted
  exact of_decide_eq_true accepted.1.2

theorem checked_read_count {n : Nat} (arena : SystemEncoder.Block n) (env : String → Nat)
    (rounds : IdxExpr) (reg : SourceReg) (band : SourceBand) (op : SysOp)
    (accepted : check arena env rounds reg band op = true) :
    (Protocol.recordKeys env op.reads).length = band.hi.eval env - band.lo.eval env := by
  rw [checked_reads arena env rounds reg band op accepted]
  simp only [sourceKeys, rangeKeys, List.length_map, List.length_range]

theorem checked_service {n : Nat} (arena : SystemEncoder.Block n) (env : String → Nat)
    (rounds : IdxExpr) (reg : SourceReg) (band : SourceBand) (op : SysOp)
    (accepted : check arena env rounds reg band op = true) :
    SystemPhysicalInstrument.read env arena op = some .service := by
  simp only [check, Bool.and_eq_true] at accepted
  have service := accepted.2
  cases found : SystemPhysicalInstrument.read env arena op with
  | none => simp [found] at service
  | some action => cases action <;> simp_all

/-- The actual executable leaf preserves the entire quantum state and every record value. -/
theorem checked_execution {n : Nat} (arena : SystemEncoder.Block n) (env : String → Nat)
    (rounds : IdxExpr) (reg : SourceReg) (band : SourceBand) (op : SysOp)
    (accepted : check arena env rounds reg band op = true) (offset : Nat)
    (state : State (Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ)) :
    SystemPhysicalInstrument.leaf arena env offset op state = .ok [state] := by
  unfold SystemPhysicalInstrument.leaf
  rw [checked_service arena env rounds reg band op accepted]
  rfl

/-- Every source-requested input must be produced before the actual decoder starts. -/
theorem checked_ready {n : Nat} (arena : SystemEncoder.Block n) (env : String → Nat)
    (rounds : IdxExpr) (reg : SourceReg) (band : SourceBand) (op : SysOp)
    (accepted : check arena env rounds reg band op = true) (timing : SysParams)
    (before after : Protocol.State) (executed : Protocol.step timing env before op = some after)
    (key : Protocol.RecordKey) (requested : key ∈ sourceKeys env reg band) :
    ∃ record ∈ before.records, record.key = key ∧ record.readyAt ≤ op.startAt.toNs env := by
  obtain ⟨actual, kind, _⟩ := checked_kind arena env rounds reg band op accepted
  apply Protocol.decode_has_ready_inputs executed kind
  rwa [checked_reads arena env rounds reg band op accepted]

/-- Bandwidth depends on the source input size, not on an assumed code distance or round size. -/
theorem source_bandwidth_iff {n : Nat} (arena : SystemEncoder.Block n) (env : String → Nat)
    (rounds : IdxExpr) (reg : SourceReg) (band : SourceBand) (op : SysOp)
    (accepted : check arena env rounds reg band op = true) (latency bandwidth : Nat)
    (positive : 0 < latency) :
    MachineContract.ratePerUs (Protocol.recordKeys env op.reads).length latency ≤ bandwidth ↔
      (band.hi.eval env - band.lo.eval env) * 1000 ≤ bandwidth * latency := by
  rw [checked_read_count arena env rounds reg band op accepted]
  exact ⟨DecodeBatching.rate_work positive, DecodeBatching.rate_fits positive⟩

theorem start_independent {n : Nat} (arena : SystemEncoder.Block n) (env : String → Nat)
    (rounds : IdxExpr) (reg : SourceReg) (band : SourceBand) (op : SysOp) (start : Time) :
    check arena env rounds reg band { op with startAt := start } =
      check arena env rounds reg band op := rfl

#verify_clean checked_kind
#verify_clean source_keys_unique
#verify_clean operation_checked
#verify_clean checked_reads
#verify_clean checked_read_count
#verify_clean checked_service
#verify_clean checked_execution
#verify_clean checked_ready
#verify_clean source_bandwidth_iff
#verify_clean start_independent

end FormalRV.Compile.SystemDecode
