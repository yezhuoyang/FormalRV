import FormalRV.QParamSpecSys.LowerBounds.CausalLowerBounds

/-!
Schedule-independent paths over immutable occurrences in the fully expanded source CFG. Retiming
may change every start and reorder independent operations. Required quantum ordering comes from
the source's named streams, and finish-before-use follows from the canonical lifetime checker.
Neither printed loop periods nor emitted timestamps occur in a path's cost.
-/
namespace FormalRV.QParamSpecSys.SourceScheduleBounds

open FormalRV.System.SysProg
open CausalLowerBounds

def retime (op : SysOp) (start : Nat) : SysOp := {op with startAt := ⟨.lit start, .ns⟩}

structure Retiming (env : String → Nat) (raw : List SysOp) where
  order : List (Fin raw.length)
  complete : order.Perm (List.finRange raw.length)
  starts : Fin raw.length → Nat
  quantumOrder : ∀ key, order.filter (ScheduledResources.quantumStream env raw key) =
    (List.finRange raw.length).filter (ScheduledResources.quantumStream env raw key)
  recordOrder : ∀ key, order.filter (ScheduledResources.recordStream env raw key) =
    (List.finRange raw.length).filter (ScheduledResources.recordStream env raw key)

def Retiming.operation {env : String → Nat} {raw : List SysOp}
    (schedule : Retiming env raw) (i : Fin raw.length) : SysOp :=
  retime (raw.get i) (schedule.starts i)

def Retiming.ops {env : String → Nat} {raw : List SysOp}
    (schedule : Retiming env raw) : List SysOp := schedule.order.map schedule.operation

theorem Retiming.sameInstructions {env : String → Nat} {raw : List SysOp}
    (schedule : Retiming env raw) : ProgramResourceBounds.SameInstructions raw schedule.ops := by
  have h : (schedule.order.map raw.get).Perm raw := by
    simpa only [List.map_get_finRange] using schedule.complete.map raw.get
  have h := h.map ProgramResourceBounds.withoutStart
  simpa [ProgramResourceBounds.SameInstructions, Retiming.ops, Retiming.operation, retime,
    ProgramResourceBounds.withoutStart, List.map_map] using h

/-- Both occurrences are actually present, in source order, and share an occupied quantum key. -/
def Edge (env : String → Nat) (raw : List SysOp) (a b : Fin raw.length) : Prop :=
  [a,b].Sublist (List.finRange raw.length) ∧ ∃ key,
    key ∈ occupied env (raw.get a) ∧ key ∈ LifetimeFrame.touched env (raw.get b)

theorem edge_deadline {timing : SysParams} {env : String → Nat} {raw : List SysOp}
    (schedule : Retiming env raw) {before after : Lifetimes.Ledger}
    (legal : Lifetimes.run timing env schedule.ops before = some after)
    {a b : Fin raw.length} (edge : Edge env raw a b) :
    schedule.starts a + opHoldNsAt timing env (raw.get a).kind ≤ schedule.starts b := by
  obtain ⟨sourceOrder, key, active, touch⟩ := edge
  have touchA : key ∈ LifetimeFrame.touched env (raw.get a) := by
    simpa [occupied, LifetimeFrame.touched, LifetimeFrame.opened, List.mem_append, or_assoc]
      using Or.inl active
  have filtered := sourceOrder.filter (ScheduledResources.quantumStream env raw key)
  have keepA : ScheduledResources.quantumStream env raw key a = true := by
    exact List.contains_iff_mem.mpr touchA
  have keepB : ScheduledResources.quantumStream env raw key b = true := by
    exact List.contains_iff_mem.mpr touch
  have pair : [a,b].Sublist schedule.order := by
    have kept : [a,b].Sublist
        ((List.finRange raw.length).filter (ScheduledResources.quantumStream env raw key)) := by
      simpa only [List.filter_cons, keepA, keepB, List.filter_nil, Bool.true_eq,
        ↓reduceIte] using filtered
    rw [← schedule.quantumOrder key] at kept
    exact kept.trans List.filter_sublist
  have mapped := pair.map schedule.operation
  have deadline := causal_pair legal mapped
    (key := key) (by simpa [Retiming.operation, retime, occupied, Lifetimes.allocationKeys,
      Lifetimes.workspaceKeys, Lifetimes.usedKeys] using active)
    (by simpa [Retiming.operation, retime, LifetimeFrame.touched, LifetimeFrame.opened,
      Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.usedKeys,
      Lifetimes.releasedKeys] using touch)
  simpa [Retiming.operation, retime, Time.toNs] using deadline

inductive Path (env : String → Nat) (raw : List SysOp) : List (Fin raw.length) → Prop
  | nil : Path env raw []
  | single (a) : Path env raw [a]
  | cons {a b tail} : Edge env raw a b → Path env raw (b :: tail) →
      Path env raw (a :: b :: tail)

def cost (timing : SysParams) (env : String → Nat) (raw : List SysOp)
    (ids : List (Fin raw.length)) : Nat :=
  (ids.map (fun i ↦ opHoldNsAt timing env (raw.get i).kind)).sum

theorem completion_member (timing : SysParams) (env : String → Nat)
    {op : SysOp} {ops : List SysOp} (member : op ∈ ops) :
    op.startAt.toNs env + opHoldNsAt timing env op.kind ≤
      TextResourceAudit.completionNs timing env ops := by
  induction ops with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with equal | member
    · subst first; exact Nat.le_max_left _ _
    · exact (ih member).trans (Nat.le_max_right _ _)

theorem path_deadline {timing : SysParams} {env : String → Nat} {raw : List SysOp}
    (schedule : Retiming env raw) {before after : Lifetimes.Ledger}
    (legal : Lifetimes.run timing env schedule.ops before = some after)
    {ids : List (Fin raw.length)} (path : Path env raw ids) :
    ∀ a tail, ids = a :: tail → schedule.starts a + cost timing env raw ids ≤
      TextResourceAudit.completionNs timing env schedule.ops := by
  induction path with
  | nil => simp
  | single a =>
    intro first tail equal
    cases equal
    have member : schedule.operation a ∈ schedule.ops := List.mem_map.mpr
      ⟨a, schedule.complete.mem_iff.mpr (List.mem_finRange a), rfl⟩
    simpa [Retiming.operation, retime, Time.toNs, cost] using
      completion_member timing env member
  | @cons a b tail edge path ih =>
    intro first rest equal
    cases equal
    have next := ih b tail rfl
    have before := edge_deadline schedule legal edge
    simp only [cost, List.map_cons, List.sum_cons] at next ⊢
    omega

/-- Universal over starts, independent reorderings, and all machine-admitted executions. -/
theorem path_lower {timing : SysParams} {env : String → Nat} {raw : List SysOp}
    (schedule : Retiming env raw) {before after : Lifetimes.Ledger}
    (legal : Lifetimes.run timing env schedule.ops before = some after)
    {ids : List (Fin raw.length)} (path : Path env raw ids) :
    cost timing env raw ids ≤ TextResourceAudit.completionNs timing env schedule.ops := by
  cases ids with
  | nil => simp [cost]
  | cons a tail => have h := path_deadline schedule legal path a tail rfl; omega

/-- Arbitrarily many repeated uses of one borrowed qubit form a source path. -/
theorem same_key_path {env : String → Nat} {raw : List SysOp} {key : Lifetimes.Key}
    {ids : List (Fin raw.length)} (source : ids.Sublist (List.finRange raw.length))
    (uses : ∀ i ∈ ids, key ∈ occupied env (raw.get i)) : Path env raw ids := by
  induction ids with
  | nil => exact .nil
  | cons a rest ih =>
    cases rest with
    | nil => exact .single a
    | cons b tail =>
      apply Path.cons
      · refine ⟨?_, key, uses a (by simp), ?_⟩
        · exact (List.Sublist.cons_cons a (List.Sublist.cons_cons b
            (List.nil_sublist tail))).trans source
        · have active := uses b (by simp)
          simp only [occupied, List.mem_append] at active
          simp only [LifetimeFrame.touched, LifetimeFrame.opened, List.mem_append]
          tauto
      · exact ih ((List.sublist_cons_self _ _).trans source)
          (fun i member ↦ uses i (by simp [member]))

/-- Repeated physical work on one key cannot be accelerated by changing a loop's period. -/
theorem same_key_work_lower {timing : SysParams} {env : String → Nat} {raw : List SysOp}
    (schedule : Retiming env raw) {before after : Lifetimes.Ledger}
    (legal : Lifetimes.run timing env schedule.ops before = some after)
    (key : Lifetimes.Key) (uses : ∀ op ∈ raw, key ∈ occupied env op) :
    (raw.map (fun op ↦ opHoldNsAt timing env op.kind)).sum ≤
      TextResourceAudit.completionNs timing env schedule.ops := by
  have path := same_key_path (List.Sublist.refl (List.finRange raw.length))
    (fun i _ ↦ uses (raw.get i) (List.get_mem raw i))
  have lower := path_lower schedule legal path
  change ((List.finRange raw.length).map
    ((fun op ↦ opHoldNsAt timing env op.kind) ∘ raw.get)).sum ≤ _ at lower
  rw [← List.map_map, List.map_get_finRange] at lower
  exact lower

/-- A parametric count, not a fixed unrolling: n mandatory uses of duration d cost at least n*d. -/
theorem uniform_same_key_lower {timing : SysParams} {env : String → Nat} {raw : List SysOp}
    (schedule : Retiming env raw) {before after : Lifetimes.Ledger}
    (legal : Lifetimes.run timing env schedule.ops before = some after)
    (key : Lifetimes.Key) (uses : ∀ op ∈ raw, key ∈ occupied env op)
    (duration : Nat) (holds : ∀ op ∈ raw, opHoldNsAt timing env op.kind = duration) :
    raw.length * duration ≤ TextResourceAudit.completionNs timing env schedule.ops := by
  have lower := same_key_work_lower schedule legal key uses
  have total : (raw.map (fun op ↦ opHoldNsAt timing env op.kind)).sum =
      raw.length * duration := by
    clear schedule legal uses lower
    induction raw with
    | nil => simp
    | cons op ops ih =>
      have head := holds op (by simp)
      have tail := ih (fun o h ↦ holds o (by simp [h]))
      simp [head, tail, Nat.add_mul, Nat.add_comm]
  omega

#verify_clean Retiming.sameInstructions
#verify_clean edge_deadline
#verify_clean completion_member
#verify_clean path_deadline
#verify_clean path_lower
#verify_clean same_key_path
#verify_clean same_key_work_lower
#verify_clean uniform_same_key_lower

end FormalRV.QParamSpecSys.SourceScheduleBounds
