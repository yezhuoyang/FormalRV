import FormalRV.Compile.System.Physical.SystemScalarSubstitution
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentExpansion

/-! The strict physical reader commutes with canonical closed scalar substitution.
This discharges the primitive premise of structured execution expansion without adding
an alternative evaluator or assuming correctness of an entire gadget call. -/
namespace FormalRV.Compile.SystemNativeSubstitution

set_option autoImplicit false

open FormalRV.System.SysProg FormalRV.QParamSpecSys Materialize
open SystemScalarSubstitution

theorem annotations (bindings : Bindings) (offset : Nat) (op : SysOp) :
    SystemSurgery.annotationsValid (instantiateOp bindings offset op) =
      SystemSurgery.annotationsValid op := by
  cases kind : op.kind <;>
    simp only [instantiateOp, substOp, kind, SystemSurgery.annotationsValid, List.all_map] <;>
    try rfl
  cases shape : op.qubits with
  | nil => rfl
  | cons q qs =>
    cases qs with
    | nil => rfl
    | cons p qs => cases qs <;> rfl

theorem token {n : Nat} (bindings : Bindings) (later : String → Nat) (offset : Nat)
    (arena : SystemEncoder.Block n) (op : SysOp) (closed : opClosed bindings op = true) :
    SystemEncoder.tokenOf later arena (instantiateOp bindings offset op) =
      SystemEncoder.tokenOf (envOf bindings) arena op := by
  have qc := fun q (member : q ∈ op.qubits) ↦
    sites_closed closed (by simp [member] : q ∈ op.qubits ++ op.work ++ op.consumes)
  have keys : Lifetimes.keysOf later 1 (instantiateOp bindings offset op).qubits =
      Lifetimes.keysOf (envOf bindings) 1 op.qubits := sites_keys bindings later 1 _ qc
  have valid : Lifetimes.validSites later 1 (instantiateOp bindings offset op).qubits =
      Lifetimes.validSites (envOf bindings) 1 op.qubits := sites_valid bindings later 1 _ qc
  unfold SystemEncoder.tokenOf
  rw [annotations, keys, valid]
  simp only [instantiateOp, substOp, List.isEmpty_map]
  cases kind : op.kind <;> rfl

theorem read {n : Nat} (bindings : Bindings) (later : String → Nat) (offset : Nat)
    (arena : SystemEncoder.Block n) (op : SysOp) (closed : opClosed bindings op = true) :
    SystemPhysicalInstrument.read later arena (instantiateOp bindings offset op) =
      SystemPhysicalInstrument.read (envOf bindings) arena op := by
  have qc := fun q (member : q ∈ op.qubits) ↦
    sites_closed closed (by simp [member] : q ∈ op.qubits ++ op.work ++ op.consumes)
  have rc := fun r (member : r ∈ op.reads) ↦
    bands_closed closed (by simp [member] : r ∈ op.writes ++ op.reads)
  have wc := fun r (member : r ∈ op.writes) ↦
    bands_closed closed (by simp [member] : r ∈ op.writes ++ op.reads)
  have keys (count : Nat) :
      Lifetimes.keysOf later count (instantiateOp bindings offset op).qubits =
        Lifetimes.keysOf (envOf bindings) count op.qubits := sites_keys bindings later _ _ qc
  have valid (count : Nat) :
      Lifetimes.validSites later count (instantiateOp bindings offset op).qubits =
        Lifetimes.validSites (envOf bindings) count op.qubits :=
    sites_valid bindings later _ _ qc
  have rv : Protocol.bandsValid later (instantiateOp bindings offset op).reads =
      Protocol.bandsValid (envOf bindings) op.reads := bands_valid bindings later _ rc
  have wv : Protocol.bandsValid later (instantiateOp bindings offset op).writes =
      Protocol.bandsValid (envOf bindings) op.writes := bands_valid bindings later _ wc
  have wk : Protocol.recordKeys later (instantiateOp bindings offset op).writes =
      Protocol.recordKeys (envOf bindings) op.writes := bands_keys bindings later _ wc
  have evals := fun e (member : e ∈ kindExprs op.kind) ↦
    substIdx_closed_eval (kind_closed closed member) later
  unfold SystemPhysicalInstrument.read
  rw [annotations, rv, wv, wk, token bindings later offset arena op closed]
  cases kind : op.kind <;>
    simp only [instantiateOp, substOp, kind] at * <;>
    simp only [kindExprs, List.mem_cons, List.not_mem_nil, or_false] at evals <;>
    simp only [keys, valid, List.isEmpty_map]
  all_goals try simp only [evals _ rfl]
  case measure basis =>
    cases basis with
    | zero => rfl
    | succ basis => cases basis <;> rfl

theorem compatible {n : Nat} {space : SystemPhysicalArena.Space}
    {arena : SystemEncoder.Block n} (c : SystemPhysicalArena.Certificate space arena)
    (later : String → Nat) :
    SystemInstrumentExpansion.Compatible (SystemNativeInstrument.leaf c) later := by
  intro bindings offset op closed
  unfold SystemNativeInstrument.leaf
  rw [read bindings later offset arena op closed]

#verify_clean annotations
#verify_clean token
#verify_clean read
#verify_clean compatible

end FormalRV.Compile.SystemNativeSubstitution
