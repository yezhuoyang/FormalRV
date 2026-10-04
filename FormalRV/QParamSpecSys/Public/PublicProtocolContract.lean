import FormalRV.QParamSpecSys.Commands.GadgetInterfaceSpec
import FormalRV.QParamSpecSys.Execution.ProtocolInterfaces

/-! Public record effects and a call rule over the existing protocol interpreter.
The caller checks declared record sets only. The gadget supplies its local execution theorem
once, uniformly over ready input records and arbitrary incoming routes. In particular, no
incoming routing capability is a precondition. Frame rules retain the caller's actual history.
-/
namespace FormalRV.QParamSpecSys.PublicProtocolContract
open FormalRV.System.SysProg Protocol GadgetInterfaceSpec ProtocolFraming
open MixedProtocolExecution ProtocolInterfaces
set_option autoImplicit false

def inputs (declaration : Declaration) (env : String → Nat) := recordKeys env declaration.reads
def outputs (declaration : Declaration) (env : String → Nat) := recordKeys env declaration.writes
def footprint (declaration : Declaration) (env : String → Nat) :=
  inputs declaration env ++ outputs declaration env

def decodedBy (env : String → Nat) (op : SysOp) : List RecordKey :=
  match op.kind with
  | .decodeSyndrome _ | .decodeSyndromeInput _ _ => recordKeys env op.reads
  | _ => []

structure WellFormed (declaration : Declaration) (env : String → Nat) : Prop where
  inputUnique : (inputs declaration env).Nodup
  outputUnique : (outputs declaration env).Nodup
  freshOutputs : List.Disjoint (inputs declaration env) (outputs declaration env)
  controls : recordKeys env declaration.controls ⊆ inputs declaration env
  decodes : recordKeys env declaration.decodes ⊆ footprint declaration env
  pending : recordKeys env declaration.pending ⊆ outputs declaration env
  pendingSyndromes : ∀ key ∈ recordKeys env declaration.pending, key.1 = .syndrome
  pendingNotDecoded : List.Disjoint (recordKeys env declaration.pending)
    (recordKeys env declaration.decodes)

/-- Every input is ready at entry. `controls` additionally require completed decoding.
There is deliberately no premise about `before.routes`. -/
structure Entry (declaration : Declaration) (env : String → Nat) (start : Nat)
    (before : State) : Prop where
  keys : (before.records.map Record.key).Perm (inputs declaration env)
  ready : ∀ record ∈ before.records, record.readyAt ≤ start
  controls : ∀ key ∈ recordKeys env declaration.controls, frameReady before start key = true
  clock : before.lastStart ≤ start

/-- A well-formed public precondition is inhabited; the call theorem cannot hide behind an
impossible input interface. Raw inputs may be decoded too; no route token is supplied. -/
theorem WellFormed.entry_exists {declaration : Declaration} {env : String → Nat}
    (wellFormed : WellFormed declaration env) (start : Nat) :
    ∃ before, Entry declaration env start before ∧ before.routes = [] := by
  let before : State := ⟨(inputs declaration env).map (fun key ↦ ⟨key, start, some start⟩),
    [], start⟩
  refine ⟨before, ⟨?_, ?_, ?_, Nat.le_refl _⟩, rfl⟩
  · simp [before, List.map_map, Function.comp_def]
  · intro record member
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
    exact Nat.le_refl _
  · intro key member
    apply List.any_eq_true.mpr
    exact ⟨⟨key, start, some start⟩,
      List.mem_map.mpr ⟨key, wellFormed.controls member, rfl⟩, by simp⟩

/-- Record identities, decoding effects, pending outputs, and readiness are public postconditions.
Read-only inputs retain their exact timestamps/status. Route outputs are not promised to callers.
-/
structure Return (declaration : Declaration) (env : String → Nat) (finish : Nat)
    (before after : State) : Prop where
  keys : (after.records.map Record.key).Perm (footprint declaration env)
  ready : ∀ record ∈ after.records, record.readyAt ≤ finish
  decoded : ∀ key ∈ recordKeys env declaration.decodes, frameReady after finish key = true
  unchanged : ∀ record ∈ before.records,
    record.key ∉ recordKeys env declaration.decodes → record ∈ after.records
  pending : ∀ record ∈ after.records, record.key ∈ outputs declaration env →
    (record.key.1 = .syndrome ∧ record.decodedAt = none ↔
      record.key ∈ recordKeys env declaration.pending)
  clock : after.lastStart ≤ finish

structure Certificate (declaration : Declaration) (timing : SysParams) (env : String → Nat)
    (start finish : Nat) (ops : List SysOp) where
  wellFormed : WellFormed declaration env
  coverage : ∀ op ∈ ops, traffic env op ⊆ footprint declaration env
  decodesExact : ((ops.flatMap (decodedBy env)).eraseDups).Perm
    (recordKeys env declaration.decodes)
  localRule : ∀ before, Entry declaration env start before →
    ∃ after, run timing env ops before = some after ∧ Return declaration env finish before after

/-- Human-visible disjointness suffices; callers never inspect the gadget operations. -/
def Apart (declaration : Declaration) (env : String → Nat) (foreign : State) : Prop :=
  ∀ record ∈ foreign.records, record.key ∉ footprint declaration env

theorem Certificate.separate {declaration : Declaration} {timing : SysParams}
    {env : String → Nat} {start finish : Nat} {ops : List SysOp}
    (certificate : Certificate declaration timing env start finish ops) {foreign : State}
    (apart : Apart declaration env foreign) :
    ∀ op ∈ ops, ProtocolHistory.RecordsSeparate env foreign op := by
  intro op member record present touched
  exact apart record present (certificate.coverage op member touched)

/-- Reuse a local theorem with arbitrary caller history. Its records are preserved exactly;
the canonical interpreter retains precisely the old routes that were not invalidated. -/
theorem Certificate.framed {declaration : Declaration} {timing : SysParams}
    {env : String → Nat} {start finish : Nat} {ops : List SysOp}
    (certificate : Certificate declaration timing env start finish ops)
    (foreign before : State) (entry : Entry declaration env start before)
    (apart : Apart declaration env foreign) :
    ∃ after, run timing env ops (ProtocolFraming.framed foreign before) =
        some (ProtocolFraming.framed (ProtocolHistory.retained env ops foreign) after) ∧
      Return declaration env finish before after := by
  obtain ⟨after, ran, post⟩ := certificate.localRule before entry
  exact ⟨after, ProtocolHistory.run_history ran (certificate.separate apart), post⟩

/-- An already checked local run becomes a source-plan cursor without interpreting it again. -/
def Certificate.cursor {declaration : Declaration} {timing : SysParams}
    {env : String → Nat} {start finish : Nat} {ops : List SysOp}
    (certificate : Certificate declaration timing env start finish ops)
    (before : State) (entry : Entry declaration env start before) :
    ∃ cursor : Cursor timing env, cursor.state = before ∧ cursor.pending = ops ∧
      Return declaration env finish before cursor.target := by
  obtain ⟨after, ran, post⟩ := certificate.localRule before entry
  exact ⟨⟨before, ops, after, ran⟩, rfl, rfl, post⟩

theorem Return.transport {declaration : Declaration} {env : String → Nat} {finish : Nat}
    {before after actualBefore actualAfter : State}
    (saved : Return declaration env finish before after)
    (input : actualBefore.records = before.records)
    (output : actualAfter.records = after.records)
    (clock : actualAfter.lastStart = after.lastStart) :
    Return declaration env finish actualBefore actualAfter := by
  refine ⟨?_, ?_, ?_, ?_, ?_, clock.trans_le saved.clock⟩
  · simpa only [output] using saved.keys
  · simpa only [output] using saved.ready
  · simpa only [frameReady, output] using saved.decoded
  · simpa only [input, output] using saved.unchanged
  · simpa only [output] using saved.pending

/-- The common no-input gadget reuses its saved local protocol run. Only public traffic
coverage and its public return effect are checked once; every caller history is framed. -/
def ofClosedRun {declaration : Declaration} {timing : SysParams} {env : String → Nat}
    {start finish : Nat} {ops : List SysOp} {after : State}
    (wellFormed : WellFormed declaration env) (noInputs : declaration.reads = [])
    (coverage : ∀ op ∈ ops, traffic env op ⊆ footprint declaration env)
    (decodesExact : ((ops.flatMap (decodedBy env)).eraseDups).Perm
      (recordKeys env declaration.decodes))
    (nonempty : ops ≠ [])
    (saved : run timing env ops ⟨[], [], start⟩ = some after)
    (post : Return declaration env finish ⟨[], [], start⟩ after) :
    Certificate declaration timing env start finish ops where
  wellFormed := wellFormed
  coverage := coverage
  decodesExact := decodesExact
  localRule := by
    intro before entry
    have empty : before.records = [] := by
      have keys := entry.keys
      simp only [inputs, noInputs, recordKeys, List.flatMap_nil] at keys
      have length := keys.length_eq
      simpa using length
    have ran := ProtocolHistory.run_empty_entry saved
      (foreign := before) (by simp [ProtocolHistory.RecordsSeparate, empty]) nonempty entry.clock
    refine ⟨_, ran, post.transport empty ?_ rfl⟩
    simp [ProtocolFraming.framed, ProtocolHistory.retained, empty]

/-- Effects compose by their boundary states; the proof terms do not compute either trace. -/
theorem sequence {timing : SysParams} {env : String → Nat} {a b : List SysOp}
    {before middle after : State}
    (first : run timing env a before = some middle)
    (second : run timing env b middle = some after) :
    run timing env (a ++ b) before = some after := by
  rw [Protocol.run_append, first]
  exact second

#verify_clean Certificate.separate
#verify_clean Certificate.framed
#verify_clean Certificate.cursor
#verify_clean sequence
#verify_clean Return.transport
#verify_clean ofClosedRun
#verify_clean WellFormed.entry_exists
end FormalRV.QParamSpecSys.PublicProtocolContract
