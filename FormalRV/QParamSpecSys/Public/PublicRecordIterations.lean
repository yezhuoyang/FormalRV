import FormalRV.QParamSpecSys.Public.PublicProtocolContract
import FormalRV.QParamSpecSys.Public.PublicProtocolFromExecution

/-! Sequential calls compose through their public record contracts. The induction is over
the symbolic trip count; it never inspects a callee trace. Historical route capabilities are
retained or invalidated by the existing protocol interpreter, not assumed to survive a call.
This is the record/protocol part of composition; memory and service admission remain required.
-/
namespace FormalRV.QParamSpecSys.PublicRecordIterations
open FormalRV.System.SysProg Protocol PublicProtocolContract GadgetInterfaceSpec
set_option autoImplicit false

structure Ready (keys : List RecordKey) (time : Nat) (state : State) : Prop where
  keys : (state.records.map Record.key).Perm keys
  ready : ∀ record ∈ state.records, record.readyAt ≤ time
  clock : state.lastStart ≤ time

theorem extend {declaration : Declaration} {timing : SysParams} {env : String → Nat}
    {start finish : Nat} {ops : List SysOp} {keys : List RecordKey} {before : State}
    (certificate : Certificate declaration timing env start finish ops)
    (noInputs : inputs declaration env = []) (nonempty : ops ≠ [])
    (span : start ≤ finish) (entry : Ready keys start before)
    (fresh : List.Disjoint keys (outputs declaration env)) :
    ∃ after, run timing env ops before = some after ∧
      Ready (keys ++ outputs declaration env) finish after := by
  have localEntry : Entry declaration env start ⟨[], [], start⟩ := by
    refine ⟨?_, by simp, ?_, Nat.le_refl _⟩
    · simp only [List.map_nil, noInputs]; exact List.Perm.refl []
    · intro key member
      have impossible := certificate.wellFormed.controls member
      rw [noInputs] at impossible
      exact False.elim (List.not_mem_nil impossible)
  obtain ⟨localAfter, ran, post⟩ := certificate.localRule _ localEntry
  have apart : Apart declaration env before := by
    intro record member touched
    have old := entry.keys.mem_iff.mp (List.mem_map.mpr ⟨record, member, rfl⟩)
    have new : record.key ∈ outputs declaration env := by
      simpa only [footprint, noInputs, List.nil_append] using touched
    exact fresh old new
  refine ⟨_, ProtocolHistory.run_empty_entry ran (certificate.separate apart) nonempty entry.clock,
    ?_⟩
  refine ⟨?_, ?_, post.clock⟩
  · have localKeys : (localAfter.records.map Record.key).Perm (outputs declaration env) := by
      simpa only [footprint, noInputs, List.nil_append] using post.keys
    simpa only [ProtocolFraming.framed, ProtocolHistory.retained, List.map_append]
      using entry.keys.append localKeys
  · intro record member
    change record ∈ before.records ++ localAfter.records at member
    rcases List.mem_append.mp member with old | new
    · exact (entry.ready record old).trans span
    · exact post.ready record new

def operations (family : Nat → List SysOp) (count : Nat) :=
  (List.range count).flatMap family

def records (declarations : Nat → Declaration) (env : String → Nat) (count : Nat) :=
  (List.range count).flatMap (fun i ↦ outputs (declarations i) env)

/-- A bounded family is quantified over its indices, not materialized by the proof.
The same rule handles one call, nested-loop batches, and arbitrarily large trip counts. -/
theorem iterations (timing : SysParams) (env : String → Nat) (count : Nat)
    (declarations : Nat → Declaration) (family : Nat → List SysOp) (time : Nat → Nat)
    (certificates : ∀ i < count, Certificate (declarations i) timing env (time i) (time (i+1)) (family i))
    (noInputs : ∀ i < count, inputs (declarations i) env = [])
    (nonempty : ∀ i < count, family i ≠ [])
    (span : ∀ i < count, time i ≤ time (i+1))
    (fresh : ∀ i j, i < j → j < count →
      List.Disjoint (outputs (declarations i) env) (outputs (declarations j) env)) :
    ∃ after, run timing env (operations family count) ⟨[], [], time 0⟩ = some after ∧
      Ready (records declarations env count) (time count) after := by
  have inductionRule : ∀ n, n ≤ count →
      ∃ after, run timing env (operations family n) ⟨[], [], time 0⟩ = some after ∧
        Ready (records declarations env n) (time n) after := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨⟨[], [], time 0⟩, rfl, List.Perm.refl [], by simp, Nat.le_refl _⟩
    | succ n ih =>
      intro legal
      have lt : n < count := by omega
      obtain ⟨before, ran, ready⟩ := ih (by omega)
      have apart : List.Disjoint (records declarations env n) (outputs (declarations n) env) := by
        intro key old new
        obtain ⟨i, member, present⟩ := List.mem_flatMap.mp old
        exact fresh i n (List.mem_range.mp member) lt present new
      obtain ⟨after, next, post⟩ := extend (certificates n lt) (noInputs n lt)
        (nonempty n lt) (span n lt) ready apart
      refine ⟨after, ?_, ?_⟩
      · simpa only [operations, List.range_succ, List.flatMap_append,
          List.flatMap_singleton] using sequence ran next
      · simpa only [records, List.range_succ, List.flatMap_append,
          List.flatMap_singleton] using post
  exact inductionRule count (Nat.le_refl _)

/-- Contiguous record bands concatenate arithmetically, independently of producer order. -/
theorem ranges (reg : CReg) (base width count : Nat) :
    (List.range count).flatMap (fun i ↦
      (List.range width).map (fun j ↦ (reg, base + width * i + j))) =
      (List.range (width * count)).map (fun j ↦ (reg, base + j)) := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      Nat.mul_succ, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def, Nat.add_assoc]

/-- Compose closed batches (for example, several extraction calls followed by their decoder).
Local protocol execution supplies traffic coverage, so no instruction traversal is repeated.
Fresh output identities and the clock boundary are the only record obligations at each join. -/
theorem closed_iterations (timing : SysParams) (env : String → Nat) (count : Nat)
    (keys : Nat → List RecordKey) (family : Nat → List SysOp) (time : Nat → Nat)
    (localRuns : ∀ i < count, ∃ after,
      run timing env (family i) ⟨[], [], time i⟩ = some after ∧
      Ready (keys i) (time (i+1)) after ∧ complete after = true)
    (nonempty : ∀ i < count, family i ≠ [])
    (span : ∀ i < count, time i ≤ time (i+1))
    (fresh : ∀ i j, i < j → j < count → List.Disjoint (keys i) (keys j)) :
    ∃ after, run timing env (operations family count) ⟨[], [], time 0⟩ = some after ∧
      Ready ((List.range count).flatMap keys) (time count) after ∧ complete after = true := by
  have inductionRule : ∀ n, n ≤ count →
      ∃ after, run timing env (operations family n) ⟨[], [], time 0⟩ = some after ∧
        Ready ((List.range n).flatMap keys) (time n) after ∧ complete after = true := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨⟨[], [], time 0⟩, rfl, ⟨List.Perm.refl [], by simp, Nat.le_refl _⟩, rfl⟩
    | succ n ih =>
      intro legal
      have lt : n < count := by omega
      obtain ⟨before, ran, entry, oldClosed⟩ := ih (by omega)
      obtain ⟨localAfter, localRun, post, localClosed⟩ := localRuns n lt
      have separate : ∀ op ∈ family n, ProtocolHistory.RecordsSeparate env before op := by
        intro op member record old touched
        have new := post.keys.mem_iff.mp
          (PublicProtocolFromExecution.traffic_retained localRun op member touched)
        have previous := entry.keys.mem_iff.mp (List.mem_map.mpr ⟨record, old, rfl⟩)
        obtain ⟨i, index, present⟩ := List.mem_flatMap.mp previous
        exact fresh i n (List.mem_range.mp index) lt present new
      have next := ProtocolHistory.run_empty_entry localRun separate (nonempty n lt) entry.clock
      refine ⟨ProtocolFraming.framed (ProtocolHistory.retained env (family n) before) localAfter,
        ?_, ?_, ?_⟩
      · simpa only [operations, List.range_succ, List.flatMap_append,
          List.flatMap_singleton] using sequence ran next
      · refine ⟨?_, ?_, post.clock⟩
        · simpa only [ProtocolFraming.framed, ProtocolHistory.retained, List.map_append,
            List.range_succ, List.flatMap_append, List.flatMap_singleton]
            using entry.keys.append post.keys
        · intro record member
          change record ∈ before.records ++ localAfter.records at member
          rcases List.mem_append.mp member with old | new
          · exact (entry.ready record old).trans (span n lt)
          · exact post.ready record new
      · rw [ProtocolHistory.complete_history, oldClosed, localClosed]
        rfl
  exact inductionRule count (Nat.le_refl _)

#verify_clean extend
#verify_clean iterations
#verify_clean ranges
#verify_clean closed_iterations
end FormalRV.QParamSpecSys.PublicRecordIterations
