import FormalRV.QParamSpecSys.Public.PublicProtocolContract
import FormalRV.QParamSpecSys.Decode.ProtocolDecoderInputAssembly
import FormalRV.QParamSpecSys.Decode.ProtocolRecordBoundary

/-! A public decoder contract for any nonempty input size and either decoder timing form.
The local proof is independent of producer ordering and of the caller's unrelated history.
Decoder count, latency and classical bandwidth remain mandatory service-profile obligations. -/
namespace FormalRV.QParamSpecSys.PublicDecoderContract
open FormalRV.System.SysProg Protocol PublicProtocolContract GadgetInterfaceSpec
open ProtocolDecoderAssembly
set_option autoImplicit false

def declaration (reads : List RecordBand) : Declaration :=
  ⟨[], [], [], .lit 0, reads, [], [], [], reads⟩

private theorem eraseDups_of_nodup (keys : List RecordKey) (unique : keys.Nodup) :
    keys.eraseDups = keys := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    have parts := List.nodup_cons.mp unique
    have filtered : keys.filter (fun other ↦ !other == key) = keys := by
      apply List.filter_eq_self.mpr
      intro other member
      have different : other ≠ key := by
        intro same
        exact parts.1 (same ▸ member)
      simpa using different
    rw [List.eraseDups_cons, filtered, ih parts.2]

def certificate (timing : SysParams) (env : String → Nat) (op : SysOp)
    (decoder : ProtocolRecordBoundary.Decoder env op)
    (bands : bandsValid env op.reads = true)
    (nonempty : recordKeys env op.reads ≠ []) (writes : op.writes = []) (work : op.work = []) :
    Certificate (declaration op.reads) timing env (op.startAt.toNs env)
      (op.startAt.toNs env + opHoldNsAt timing env op.kind) [op] where
  wellFormed := by
    have unique : (recordKeys env op.reads).Nodup := by
      have parts := bands
      simp only [bandsValid, Bool.and_eq_true, decide_eq_true_eq] at parts
      exact parts.2
    refine ⟨unique, by simp [outputs, declaration, recordKeys], ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [declaration, inputs, outputs, footprint, recordKeys]
  coverage := by
    intro actual member
    have same : actual = op := List.mem_singleton.mp member
    subst actual
    simp [ProtocolFraming.traffic, declaration, footprint, inputs, outputs, writes, recordKeys]
  decodesExact := by
    have unique : (recordKeys env op.reads).Nodup := by
      have parts := bands
      simp only [bandsValid, Bool.and_eq_true, decide_eq_true_eq] at parts
      exact parts.2
    cases kind : op.kind <;>
      simp only [ProtocolRecordBoundary.Decoder, kind] at decoder <;> try contradiction
    all_goals
      simpa [decodedBy, kind, declaration, eraseDups_of_nodup _ unique]
  localRule := by
    intro before entry
    have reads : (recordKeys env op.reads).Perm (before.records.map Record.key) := entry.keys.symm
    have present : before.records ≠ [] := by
      intro empty
      have keys := reads
      simp only [empty, List.map_nil] at keys
      exact nonempty (List.perm_nil.mp keys)
    have stepped : Protocol.step timing env before op = some (decoded timing env before op) := by
      cases kind : op.kind <;>
        simp only [ProtocolRecordBoundary.Decoder, kind] at decoder <;> try contradiction
      · exact ProtocolDecoderAssembly.step timing env before op _ kind decoder bands reads
          present writes work entry.ready entry.clock
      · exact ProtocolDecoderInputAssembly.step timing env before op _ _ kind decoder.1 decoder.2
          bands reads present writes work entry.ready entry.clock
    refine ⟨decoded timing env before op, ?_, ?_⟩
    · simp only [Protocol.run, stepped, Option.bind_some]
    · refine ⟨?_, ?_, ?_, ?_, ?_, Nat.le_add_right _ _⟩
      · simpa [decoded, footprint, inputs, outputs, declaration, recordKeys,
          List.map_map, Function.comp_def] using entry.keys
      · intro record member
        obtain ⟨old, inBefore, rfl⟩ := List.mem_map.mp member
        exact (entry.ready old inBefore).trans (Nat.le_add_right _ _)
      · intro key member
        have found : key ∈ before.records.map Record.key := reads.mem_iff.mp member
        obtain ⟨old, inBefore, same⟩ := List.mem_map.mp found
        apply List.any_eq_true.mpr
        refine ⟨{old with decodedAt := some (op.startAt.toNs env + opHoldNsAt timing env op.kind)},
          List.mem_map.mpr ⟨old, inBefore, rfl⟩, ?_⟩
        simp [same, (entry.ready old inBefore).trans (Nat.le_add_right _ _)]
      · intro record member absent
        exact False.elim (absent (reads.mem_iff.mpr (List.mem_map.mpr ⟨record, member, rfl⟩)))
      · simp [outputs, declaration, recordKeys]

#verify_clean certificate
end FormalRV.QParamSpecSys.PublicDecoderContract
