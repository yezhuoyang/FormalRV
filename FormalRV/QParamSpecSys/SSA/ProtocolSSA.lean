import FormalRV.QParamSpecSys.Certificate.VerifiedResources
import FormalRV.QParamSpecSys.Materialize.Materialize

/-!
# SSA soundness of protocol execution

This module proves SSA soundness of the canonical protocol execution for arbitrary instruction lists.
Decoding updates readiness but preserves record identity, and every write is kept in the history, so an
accepted suffix cannot hide an earlier write. The results are `fresh_writes`, `run_keys`, `run_unique`,
`all_writes_unique`, `certificate_ssa` and `materialized_ssa`, over the record list `writes`. No new
protocol checker is used.
-/
namespace FormalRV.QParamSpecSys.ProtocolSSA
open FormalRV.System.SysProg FormalRV.QEC.Parametric Protocol
set_option autoImplicit false

def writes (env : String → Nat) (ops : List SysOp) : List RecordKey :=
  ops.flatMap fun op ↦ recordKeys env op.writes

theorem fresh_writes {env : String → Nat} {s : State} {op : SysOp}
    (valid : recordsOK env s op = true) :
    (recordKeys env op.writes).Nodup ∧
      List.Disjoint (s.records.map Record.key) (recordKeys env op.writes) := by
  simp only [recordsOK, Bool.and_eq_true] at valid
  have distinct := valid.1.1.1.2
  simp only [bandsValid, Bool.and_eq_true, decide_eq_true_eq] at distinct
  refine ⟨distinct.2, ?_⟩
  intro key old new
  obtain ⟨record, member, equal⟩ := List.mem_map.mp old
  have fresh := List.all_eq_true.mp valid.1.2 key new
  have present : s.records.any (fun r ↦ r.key == key) = true :=
    List.any_eq_true.mpr ⟨record, member, by simp [equal]⟩
  simp [present] at fresh

theorem advance_keys (P : SysParams) (env : String → Nat) (s : State) (op : SysOp)
    (valid : recordsOK env s op = true) :
    ((advance P env s op).records.map Record.key) =
      s.records.map Record.key ++ recordKeys env op.writes := by
  cases kind : op.kind <;>
    simp only [advance, kind, List.map_append, List.map_map, Function.comp_def, List.map_id']
  all_goals
    have noWrites : recordKeys env op.writes = [] := by
      simp only [recordsOK, kind, Bool.and_eq_true] at valid
      simpa using! valid.2.1.2
    rw [noWrites, List.append_nil]
    apply List.map_congr_left
    intro record _
    split <;> rfl

/-- Every accepted instruction preserves an exact, append-only list of record identities. -/
theorem run_keys {P : SysParams} {env : String → Nat} {ops : List SysOp} {s final : State}
    (accepted : run P env ops s = some final) :
    final.records.map Record.key = s.records.map Record.key ++ writes env ops := by
  induction ops generalizing s with
  | nil => cases Option.some.inj accepted; simp [writes]
  | cons op ops ih =>
    obtain ⟨next, stepped, rest⟩ := Option.bind_eq_some_iff.mp accepted
    have valid := (step_valid stepped)
    simp only [validStep, Bool.and_eq_true] at valid
    rw [ih rest, step_eq_advance stepped, advance_keys P env s op valid.1.2]
    simp [writes, List.append_assoc]

theorem run_unique {P : SysParams} {env : String → Nat} {ops : List SysOp} {s final : State}
    (accepted : run P env ops s = some final) (initial : (s.records.map Record.key).Nodup) :
    (final.records.map Record.key).Nodup := by
  induction ops generalizing s with
  | nil => cases Option.some.inj accepted; exact initial
  | cons op ops ih =>
    obtain ⟨next, stepped, rest⟩ := Option.bind_eq_some_iff.mp accepted
    have valid := step_valid stepped
    simp only [validStep, Bool.and_eq_true] at valid
    apply ih rest
    rw [step_eq_advance stepped, advance_keys P env s op valid.1.2]
    refine List.nodup_append.mpr ⟨initial, (fresh_writes valid.1.2).1, ?_⟩
    intro a ha b hb equal
    subst b
    exact (fresh_writes valid.1.2).2 ha hb

/-- This covers every write in an admitted trace, not a sampled parameter point or selected leaf. -/
theorem all_writes_unique {P : SysParams} {env : String → Nat} {ops : List SysOp}
    {s final : State} (accepted : run P env ops s = some final)
    (initial : (s.records.map Record.key).Nodup) : (writes env ops).Nodup := by
  have unique := run_unique accepted initial
  rw [run_keys accepted] at unique
  exact (List.nodup_append.mp unique).2.1

theorem certificate_ssa {P : SysParams} {env : String → Nat} {supply : MachineContract.Supply}
    {factories : List VerifiedResources.FactoryFootprint} {dataWidth : Nat} {body : SysProg}
    (certificate : VerifiedResources.Certificate P env supply factories dataWidth body) :
    (writes env certificate.ops).Nodup := by
  obtain ⟨final, checked⟩ := Option.isSome_iff_exists.mp certificate.protocol
  unfold Protocol.check at checked
  simp only [List.nodup_nil, decide_true, List.all_nil, Bool.true_and, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, certificate.exactTrace] at checked
  obtain ⟨ops, same, checked⟩ := Option.bind_eq_some_iff.mp checked
  cases Option.some.inj same
  obtain ⟨output, ran, _⟩ := Option.bind_eq_some_iff.mp checked
  exact all_writes_unique ran (by simp [Protocol.initial])

/-- Link the same SSA theorem to the complete source expansion, including calls and loops. -/
theorem materialized_ssa {P : SysParams} {globals : Materialize.Bindings}
    {gadgets : List SysGadget} {source : SysProg} {fuel : Nat} {ops : List SysOp}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {dataWidth : Nat}
    (expanded : Materialize.materialize fuel globals gadgets source = some ops)
    (certificate : VerifiedResources.Certificate P (Materialize.envOf globals) supply factories
      dataWidth (Materialize.asProgram ops)) :
    Materialize.Expands gadgets globals [] [] 0 source ops ∧
      (writes (Materialize.envOf globals) ops).Nodup := by
  refine ⟨(Materialize.materialize_sound expanded).2, ?_⟩
  have trace := certificate.exactTrace
  rw [Materialize.flatten_asProgram] at trace
  rw [Option.some.inj trace]
  exact certificate_ssa certificate

#verify_clean fresh_writes
#verify_clean advance_keys
#verify_clean run_keys
#verify_clean run_unique
#verify_clean all_writes_unique
#verify_clean certificate_ssa
#verify_clean materialized_ssa
end FormalRV.QParamSpecSys.ProtocolSSA
