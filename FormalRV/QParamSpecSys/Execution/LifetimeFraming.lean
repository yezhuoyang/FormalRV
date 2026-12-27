import FormalRV.QParamSpecSys.Execution.LifetimeFrame

/-!
# Framing a local lifetime derivation into a caller

This module lifts an entire local lifetime derivation into a caller that keeps an unrelated allocation:
`framed` and `apart` describe the frame, and `run_framed`, `framed_unique` and `peak_bound` are the
framing results, with `remembering`, `run_framed_with_history`, `peak_bound_with_history` and
`prefix_capacity_with_history` for prior peak history. The caller's leases keep their readiness times and
their ownership, and the peak includes them. This is a rule for `Lifetimes.run` itself, not another
allocation interpreter.
-/
namespace FormalRV.QParamSpecSys.LifetimeFraming
open FormalRV.System.SysProg Lifetimes LifetimeFrame

def framed (foreign : List Lease) (localState : Ledger) : Ledger :=
  ⟨foreign ++ localState.live, foreign.length + localState.peak, localState.lastStart⟩

def apart (env : String → Nat) (foreign : List Lease) (ops : List SysOp) : Prop :=
  ∀ op ∈ ops, ∀ key ∈ touched env op, key ∉ foreign.map Lease.key

private theorem foreign_any_false (foreign : List Lease) (key : Key)
    (absent : key ∉ foreign.map Lease.key) (test : Lease → Bool)
    (identifies : ∀ lease, test lease = true → lease.key = key) :
    foreign.any test = false := by
  apply Bool.eq_false_iff.mpr
  intro present
  obtain ⟨lease, member, matched⟩ := List.any_eq_true.mp present
  exact absent (List.mem_map.mpr ⟨lease, member, identifies lease matched⟩)

theorem validStep_framed {timing : SysParams} {env : String → Nat}
    {foreign : List Lease} {before : Ledger} {op : SysOp}
    (accepted : validStep timing env before op = true)
    (disjoint : ∀ key ∈ touched env op, key ∉ foreign.map Lease.key) :
    validStep timing env (framed foreign before) op = true := by
  apply validStep_of_local_agreement accepted
  · have clock := accepted
    simp only [validStep, Bool.and_eq_true, decide_eq_true_eq] at clock
    exact clock.1.1.1.1.2
  · intro key member
    have absent := disjoint key (by simp [touched, member])
    have empty := foreign_any_false foreign key absent (fun lease ↦ lease.key == key)
      (fun lease matching ↦ by simpa only [beq_iff_eq] using! matching)
    simp [framed, List.any_append, empty]
  · intro key member
    have absent := disjoint key (by simp [touched, List.mem_append] at member ⊢; aesop)
    have empty := foreign_any_false foreign key absent
      (fun lease ↦ lease.key == key && lease.busyUntil ≤ op.startAt.toNs env) (by
        intro lease matching
        simp only [Bool.and_eq_true, beq_iff_eq] at matching
        exact matching.1)
    simp [available, framed, List.any_append, empty]

private theorem foreign_update (foreign : List Lease) (frees uses : List Key) (finish : Nat)
    (freeAbsent : ∀ key ∈ frees, key ∉ foreign.map Lease.key)
    (useAbsent : ∀ key ∈ uses, key ∉ foreign.map Lease.key) :
    ((foreign.filter (fun lease ↦ !frees.contains lease.key)).map (fun lease ↦
      if uses.contains lease.key then {lease with busyUntil := finish} else lease)) = foreign := by
  have noFree : ∀ lease ∈ foreign, lease.key ∉ frees := by
    intro lease member freed
    exact freeAbsent lease.key freed (List.mem_map.mpr ⟨lease, member, rfl⟩)
  have noUse : ∀ lease ∈ foreign, lease.key ∉ uses := by
    intro lease member used
    exact useAbsent lease.key used (List.mem_map.mpr ⟨lease, member, rfl⟩)
  have keep : foreign.filter (fun lease ↦ !frees.contains lease.key) = foreign := by
    apply List.filter_eq_self.mpr
    intro lease member
    simp [noFree lease member]
  rw [keep]
  calc
    _ = foreign.map (fun lease ↦ lease) := by
      apply List.map_congr_left
      intro lease member
      simp [noUse lease member]
    _ = foreign := List.map_id' foreign

theorem advance_framed (timing : SysParams) (env : String → Nat) (foreign : List Lease)
    (before : Ledger) (op : SysOp)
    (disjoint : ∀ key ∈ touched env op, key ∉ foreign.map Lease.key) :
    advance timing env (framed foreign before) op =
      framed foreign (advance timing env before op) := by
  have frees : ∀ key ∈ releasedKeys env op, key ∉ foreign.map Lease.key := by
    intro key member
    exact disjoint key (by simp [touched, member])
  have uses : ∀ key ∈ usedKeys env op, key ∉ foreign.map Lease.key := by
    intro key member
    exact disjoint key (by simp [touched, member])
  have same := foreign_update foreign (releasedKeys env op) (usedKeys env op)
    (op.startAt.toNs env + opHoldNsAt timing env op.kind) frees uses
  simp only [advance, framed, List.filter_append, List.map_append, same]
  simp [List.append_assoc, Nat.add_max_add_left]

theorem step_framed {timing : SysParams} {env : String → Nat} {foreign : List Lease}
    {before after : Ledger} {op : SysOp} (accepted : step timing env before op = some after)
    (disjoint : ∀ key ∈ touched env op, key ∉ foreign.map Lease.key) :
    step timing env (framed foreign before) op = some (framed foreign after) := by
  have valid := validStep_framed (step_valid accepted) disjoint
  simp only [step, valid, ↓reduceIte]
  rw [advance_framed timing env foreign before op disjoint, ← step_eq_advance accepted]

/-- A separately proved gadget run remains valid with a disjoint caller allocation retained. -/
theorem run_framed {timing : SysParams} {env : String → Nat} {foreign : List Lease}
    {before after : Ledger} {ops : List SysOp} (accepted : run timing env ops before = some after)
    (disjoint : apart env foreign ops) :
    run timing env ops (framed foreign before) = some (framed foreign after) := by
  induction ops generalizing before with
  | nil => cases Option.some.inj accepted; rfl
  | cons op ops ih =>
      simp only [run] at accepted ⊢
      obtain ⟨next, stepOK, tailOK⟩ := Option.bind_eq_some_iff.mp accepted
      rw [step_framed stepOK (disjoint op (by simp)), Option.bind_some]
      exact ih tailOK (fun other member ↦ disjoint other (by simp [member]))

theorem framed_unique (foreign : List Lease) (localState : Ledger)
    (foreignUnique : (foreign.map Lease.key).Nodup)
    (localUnique : (localState.live.map Lease.key).Nodup)
    (disjoint : List.Disjoint (foreign.map Lease.key) (localState.live.map Lease.key)) :
    ((framed foreign localState).live.map Lease.key).Nodup := by
  simp only [framed, List.map_append, List.nodup_append]
  refine ⟨foreignUnique, localUnique, ?_⟩
  intro a ha b hb same
  subst b
  exact List.disjoint_left.mp disjoint ha hb

theorem peak_bound {timing : SysParams} {env : String → Nat} {foreign : List Lease}
    {before after : Ledger} {ops : List SysOp} {bound : Nat}
    (accepted : run timing env ops before = some after) (disjoint : apart env foreign ops)
    (localBound : after.peak ≤ bound) :
    ∃ result, run timing env ops (framed foreign before) = some result ∧
      result.live = foreign ++ after.live ∧ result.peak ≤ foreign.length + bound := by
  exact ⟨framed foreign after, run_framed accepted disjoint, rfl,
    Nat.add_le_add_left localBound foreign.length⟩

/-- Prior caller history is retained even when the corresponding allocations have been released. -/
def remembering (priorPeak : Nat) (state : Ledger) : Ledger :=
  {state with peak := max priorPeak state.peak}

theorem step_remembering {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {op : SysOp} (accepted : step timing env before op = some after)
    (priorPeak : Nat) :
    step timing env (remembering priorPeak before) op =
      some (remembering priorPeak after) := by
  have valid := step_valid accepted
  have same : validStep timing env (remembering priorPeak before) op =
      validStep timing env before op := rfl
  simp only [step, same, valid, ↓reduceIte]
  rw [step_eq_advance accepted]
  simp [advance, remembering, max_assoc]

theorem run_remembering {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {ops : List SysOp} (accepted : run timing env ops before = some after)
    (priorPeak : Nat) :
    run timing env ops (remembering priorPeak before) =
      some (remembering priorPeak after) := by
  induction ops generalizing before with
  | nil => cases Option.some.inj accepted; rfl
  | cons op ops ih =>
      simp only [run] at accepted ⊢
      obtain ⟨next, stepOK, tailOK⟩ := Option.bind_eq_some_iff.mp accepted
      rw [step_remembering stepOK priorPeak, Option.bind_some]
      exact ih tailOK

/-- Caller composition preserves foreign leases and the maximum from earlier caller work. -/
theorem run_framed_with_history {timing : SysParams} {env : String → Nat}
    {foreign : List Lease} {before after : Ledger} {ops : List SysOp}
    (accepted : run timing env ops before = some after) (disjoint : apart env foreign ops)
    (priorPeak : Nat) :
    run timing env ops (remembering priorPeak (framed foreign before)) =
      some (remembering priorPeak (framed foreign after)) :=
  run_remembering (run_framed accepted disjoint) priorPeak

theorem peak_bound_with_history {timing : SysParams} {env : String → Nat}
    {foreign : List Lease} {before after : Ledger} {ops : List SysOp} {bound : Nat}
    (accepted : run timing env ops before = some after) (disjoint : apart env foreign ops)
    (localBound : after.peak ≤ bound) (priorPeak : Nat) :
    ∃ result, run timing env ops (remembering priorPeak (framed foreign before)) = some result ∧
      result.live = foreign ++ after.live ∧
      result.peak ≤ max priorPeak (foreign.length + bound) := by
  exact ⟨remembering priorPeak (framed foreign after),
    run_framed_with_history accepted disjoint priorPeak, rfl,
    max_le_max (Nat.le_refl _) (Nat.add_le_add_left localBound foreign.length)⟩

/-- The composed budget bounds live physical allocations at every execution prefix. -/
theorem prefix_capacity_with_history {timing : SysParams} {env : String → Nat}
    {foreign : List Lease} {before after middle : Ledger} {front rest : List SysOp}
    {bound : Nat} (accepted : run timing env (front ++ rest) before = some after)
    (disjoint : apart env foreign (front ++ rest)) (incoming : before.live.length ≤ before.peak)
    (localBound : after.peak ≤ bound) (priorPeak : Nat)
    (prefixRun : run timing env front (remembering priorPeak (framed foreign before)) =
      some middle) :
    middle.live.length ≤ max priorPeak (foreign.length + bound) := by
  have initialBound : (remembering priorPeak (framed foreign before)).live.length ≤
      (remembering priorPeak (framed foreign before)).peak := by
    simp only [remembering, framed, List.length_append]
    exact (Nat.add_le_add_left incoming foreign.length).trans (Nat.le_max_right _ _)
  have completed := run_framed_with_history accepted disjoint priorPeak
  have prefixBound := prefix_live_le_final_peak initialBound prefixRun completed
  exact prefixBound.trans (max_le_max (Nat.le_refl _)
    (Nat.add_le_add_left localBound foreign.length))

#verify_clean validStep_framed
#verify_clean advance_framed
#verify_clean step_framed
#verify_clean run_framed
#verify_clean framed_unique
#verify_clean peak_bound
#verify_clean run_remembering
#verify_clean run_framed_with_history
#verify_clean peak_bound_with_history
#verify_clean prefix_capacity_with_history
end FormalRV.QParamSpecSys.LifetimeFraming
