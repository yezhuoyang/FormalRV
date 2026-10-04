import FormalRV.QParamSpecSys.Decode.ProtocolDecoderAssembly

/-! Close an exact retained record set with a size-dependent decoder input interval. Input
duration remains an instruction parameter; classical bandwidth and decoder slots are checked
separately by the canonical service rules. No maximum record count is imposed. -/
namespace FormalRV.QParamSpecSys.ProtocolDecoderInputAssembly
open FormalRV.System.SysProg FormalRV.QEC.Parametric Protocol ProtocolDecoderAssembly
set_option autoImplicit false

theorem step (timing : SysParams) (env : String → Nat) (before : State) (op : SysOp)
    (rounds input : IdxExpr) (kind : op.kind = .decodeSyndromeInput rounds input)
    (positiveRounds : 0 < rounds.eval env) (positiveInput : 0 < input.eval env)
    (bands : bandsValid env op.reads = true)
    (reads : (recordKeys env op.reads).Perm (before.records.map Record.key))
    (nonempty : before.records ≠ []) (writes : op.writes = []) (work : op.work = [])
    (ready : ∀ record ∈ before.records, record.readyAt ≤ op.startAt.toNs env)
    (clock : before.lastStart ≤ op.startAt.toNs env) :
    Protocol.step timing env before op = some (decoded timing env before op) := by
  let ordinary : SysOp := { op with kind := .decodeSyndrome rounds }
  have ordinaryRun := ProtocolDecoderAssembly.step timing env before ordinary rounds rfl
    positiveRounds bands reads nonempty writes work ready clock
  have ordinaryValid := Protocol.step_valid ordinaryRun
  have valid : validStep env before op = true := by
    simpa [validStep, routeOK, recordsOK, ordinary, kind, positiveInput] using ordinaryValid
  simp only [Protocol.step, valid, ↓reduceIte]
  congr 1
  unfold advance decoded
  simp only [kind, work, Lifetimes.releasedKeys, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.keysOf, List.flatMap_nil, List.nil_append]
  congr 1
  · apply List.map_congr_left
    intro record member
    have found : (recordKeys env op.reads).contains record.key = true :=
      List.contains_iff_mem.mpr (reads.mem_iff.mpr (List.mem_map.mpr ⟨record, member, rfl⟩))
    simp only [found, ↓reduceIte]
  · apply List.filter_eq_self.mpr
    intro route _
    have empty : route.keys.any ([] : List Lifetimes.Key).contains = false :=
      List.any_eq_false.mpr (fun _ _ ↦ by simp)
    simp only [empty, Bool.not_false]

#verify_clean step
end FormalRV.QParamSpecSys.ProtocolDecoderInputAssembly
