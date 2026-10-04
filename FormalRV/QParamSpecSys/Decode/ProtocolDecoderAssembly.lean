import FormalRV.QParamSpecSys.Decode.ProtocolAssembly
import Mathlib.Data.List.Perm.Subperm

/-! Close a syndrome-producing component with a decoder reading its exact retained record
set. Readiness is proved once per record; the original quadratic membership scans need not
be replayed by each caller. Latency, positive rounds and the exact record bands are retained. -/
namespace FormalRV.QParamSpecSys.ProtocolDecoderAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Protocol
set_option autoImplicit false

def decoded (timing : SysParams) (env : String → Nat) (before : State) (op : SysOp) : State :=
  { before with
    records := before.records.map fun record ↦
      { record with decodedAt := some (op.startAt.toNs env + opHoldNsAt timing env op.kind) }
    lastStart := op.startAt.toNs env }

theorem all_raw_ready (before : State) (time : Nat)
    (ready : ∀ record ∈ before.records, record.readyAt ≤ time) :
    (before.records.map Record.key).all (rawReady before time) = true := by
  apply List.all_eq_true.mpr
  intro key member
  obtain ⟨record, present, rfl⟩ := List.mem_map.mp member
  apply List.any_eq_true.mpr
  exact ⟨record, present, by simp [ready record present]⟩

/-- Unique records filling a declared band form exactly that band, regardless of producer order. -/
theorem record_range (records : List Record) (reg : CReg) (base width : Nat)
    (unique : (records.map Record.key).Nodup) (count : records.length = width)
    (bounds : ∀ record ∈ records,
      record.key.1 = reg ∧ base ≤ record.key.2 ∧ record.key.2 < base + width) :
    (records.map Record.key).Perm ((List.range width).map (fun i ↦ (reg, base + i))) := by
  have included : records.map Record.key ⊆
      (List.range width).map (fun i ↦ (reg, base + i)) := by
    intro key member
    obtain ⟨record, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨tag, low, high⟩ := bounds record present
    refine List.mem_map.mpr ⟨record.key.2 - base, List.mem_range.mpr (by omega), ?_⟩
    apply Prod.ext
    · exact tag.symm
    · omega
  exact (unique.subperm included).perm_of_length_le
    (by simp only [List.length_map, List.length_range, count, Nat.le_refl])

theorem step (timing : SysParams) (env : String → Nat) (before : State) (op : SysOp)
    (rounds : IdxExpr) (kind : op.kind = .decodeSyndrome rounds)
    (positive : 0 < rounds.eval env) (bands : bandsValid env op.reads = true)
    (reads : (recordKeys env op.reads).Perm (before.records.map Record.key))
    (nonempty : before.records ≠ []) (writes : op.writes = []) (work : op.work = [])
    (ready : ∀ record ∈ before.records, record.readyAt ≤ op.startAt.toNs env)
    (clock : before.lastStart ≤ op.startAt.toNs env) :
    Protocol.step timing env before op = some (decoded timing env before op) := by
  have rawKeys := all_raw_ready before (op.startAt.toNs env) ready
  have raw : (recordKeys env op.reads).all (rawReady before (op.startAt.toNs env)) = true :=
    List.all_eq_true.mpr (fun key member ↦
      List.all_eq_true.mp rawKeys key (reads.mem_iff.mp member))
  have notEmpty : (recordKeys env op.reads).isEmpty = false := by
    cases h : recordKeys env op.reads with
    | nil =>
        have lengths := reads.length_eq
        simp only [h, List.length_nil, List.length_map] at lengths
        exact False.elim (nonempty (by simpa using lengths.symm))
    | cons key keys => rfl
  have valid : validStep env before op = true := by
    have emptyBands : bandsValid env [] = true := rfl
    have emptyKeys : recordKeys env [] = [] := rfl
    simp [validStep, routeOK, recordsOK, kind, bands, writes, emptyBands, emptyKeys,
      positive, clock, notEmpty, raw]
  simp only [Protocol.step, valid, ↓reduceIte]
  congr 1
  unfold advance decoded
  simp only [kind, work, Lifetimes.releasedKeys, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.keysOf, List.flatMap_nil, List.nil_append]
  congr 1
  · apply List.map_congr_left
    intro record member
    have found : (recordKeys env op.reads).contains record.key = true := by
      exact List.contains_iff_mem.mpr
        (reads.mem_iff.mpr (List.mem_map.mpr ⟨record, member, rfl⟩))
    simp only [found, ↓reduceIte]
  · apply List.filter_eq_self.mpr
    intro route _
    have empty : route.keys.any ([] : List Lifetimes.Key).contains = false :=
      List.any_eq_false.mpr (fun _ _ ↦ by simp)
    simp only [empty, Bool.not_false]

theorem complete (timing : SysParams) (env : String → Nat) (before : State) (op : SysOp) :
    Protocol.complete (decoded timing env before op) = true := by
  simp [Protocol.complete, decoded, List.all_map]

#verify_clean all_raw_ready
#verify_clean record_range
#verify_clean step
#verify_clean complete
end FormalRV.QParamSpecSys.ProtocolDecoderAssembly
