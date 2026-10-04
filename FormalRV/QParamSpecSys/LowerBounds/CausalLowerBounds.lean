import FormalRV.QParamSpecSys.Certificate.TextResourceAudit
import FormalRV.QParamSpecSys.Execution.LifetimeFrame

/-!
Mandatory causal inequalities derived from the canonical allocation interpreter. A deadline barrier
survives intervening operations, including explicit release and later reallocation. No printed
scheduling period or assumed dependency graph supplies the lower bound.
-/

namespace FormalRV.QParamSpecSys.CausalLowerBounds

open FormalRV.System.SysProg Lifetimes

def leasesFor (ledger : Ledger) (key : Key) : List Lease :=
  ledger.live.filter (fun lease ↦ lease.key == key)

/-- Either the global clock has passed a deadline, or every owned copy remains busy until it. -/
def Barrier (ledger : Ledger) (key : Key) (deadline : Nat) : Prop :=
  deadline ≤ ledger.lastStart ∨
    leasesFor ledger key ≠ [] ∧ ∀ lease ∈ leasesFor ledger key, deadline ≤ lease.busyUntil

theorem barrier_access {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {op : SysOp} {key : Key} {deadline : Nat}
    (barrier : Barrier before key deadline)
    (step : Lifetimes.step timing env before op = some after)
    (touch : key ∈ LifetimeFrame.touched env op) :
    deadline ≤ op.startAt.toNs env := by
  have valid := step_valid step
  simp only [validStep, Bool.and_eq_true] at valid
  rcases barrier with clock | ⟨present, busy⟩
  · have hc : before.lastStart ≤ op.startAt.toNs env := of_decide_eq_true valid.1.1.1.1.2
    omega
  · have member : key ∈ allocationKeys env op ++ workspaceKeys env op ∨
        key ∈ usedKeys env op ++ releasedKeys env op := by
      simpa [LifetimeFrame.touched, LifetimeFrame.opened, List.mem_append, or_assoc] using touch
    rcases member with opening | usingKey
    · obtain ⟨lease, member⟩ := List.exists_mem_of_ne_nil _ present
      have owned := List.mem_filter.mp member
      have equal : lease.key = key := beq_iff_eq.mp owned.2
      have fresh := List.all_eq_true.mp valid.1.1.2 key opening
      have found : before.live.any (fun l ↦ l.key == key) = true :=
        List.any_eq_true.mpr ⟨lease, owned.1, by simp [equal]⟩
      simp [found] at fresh
    · obtain ⟨lease, member, equal, ready⟩ := step_owned_ready step usingKey
      have lower := busy lease (List.mem_filter.mpr ⟨member, by simp [equal]⟩)
      omega

theorem barrier_step {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {op : SysOp} {key : Key} {deadline : Nat}
    (barrier : Barrier before key deadline)
    (step : Lifetimes.step timing env before op = some after) :
    Barrier after key deadline := by
  by_cases passed : deadline ≤ op.startAt.toNs env
  · left
    simpa [step_eq_advance step, advance] using passed
  · have untouched : ∀ other ∈ LifetimeFrame.touched env op, other ∉ [key] := by
      intro other member same
      have equal : other = key := by simpa using same
      subst other
      exact passed (barrier_access barrier step member)
    have kept := LifetimeFrame.advance_preserves_disjoint_live timing env before op [key] untouched
    have equal : leasesFor after key = leasesFor before key := by
      have predicates : (fun lease : Lease ↦ [key].contains lease.key) =
          (fun lease : Lease ↦ lease.key == key) := by
        funext lease
        apply Bool.eq_iff_iff.mpr
        simp
      simpa only [predicates, leasesFor, step_eq_advance step] using kept
    rcases barrier with clock | owned
    · have valid := step_valid step
      simp only [validStep, Bool.and_eq_true] at valid
      have hc : before.lastStart ≤ op.startAt.toNs env := of_decide_eq_true valid.1.1.1.1.2
      omega
    · right
      simpa [equal] using owned

theorem barrier_run {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {ops : List SysOp} {key : Key} {deadline : Nat}
    (barrier : Barrier before key deadline)
    (run : Lifetimes.run timing env ops before = some after) :
    Barrier after key deadline := by
  induction ops generalizing before with
  | nil => cases Option.some.inj run; exact barrier
  | cons op ops ih =>
    simp only [Lifetimes.run] at run
    cases hs : Lifetimes.step timing env before op with
    | none => simp [hs] at run
    | some next =>
      simp only [hs, Option.bind_some] at run
      exact ih (barrier_step barrier hs) run

/-- Occupying a qubit means using it or acquiring it, including factory workspace. -/
def occupied (env : String → Nat) (op : SysOp) : List Key :=
  allocationKeys env op ++ workspaceKeys env op ++ usedKeys env op

private theorem used_not_released (env : String → Nat) (op : SysOp) (key : Key)
    (used : key ∈ usedKeys env op) : key ∉ releasedKeys env op := by
  cases kind : op.kind <;> simp [usedKeys, releasedKeys, kind] at used ⊢

theorem step_barrier {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {op : SysOp} {key : Key}
    (step : Lifetimes.step timing env before op = some after)
    (active : key ∈ occupied env op) :
    Barrier after key (op.startAt.toNs env + opHoldNsAt timing env op.kind) := by
  have valid := step_valid step
  simp only [validStep, Bool.and_eq_true] at valid
  let finish := op.startAt.toNs env + opHoldNsAt timing env op.kind
  have active' : key ∈ allocationKeys env op ++ workspaceKeys env op ∨
      key ∈ usedKeys env op := by simpa [occupied, List.mem_append, or_assoc] using active
  have fresh (opening : key ∈ allocationKeys env op ++ workspaceKeys env op)
      (lease : Lease) (member : lease ∈ before.live) : lease.key ≠ key := by
    intro equal
    have hf := List.all_eq_true.mp valid.1.1.2 key opening
    have found : before.live.any (fun l ↦ l.key == key) = true :=
      List.any_eq_true.mpr ⟨lease, member, by simp [equal]⟩
    simp [found] at hf
  have allBusy : ∀ lease ∈ after.live, lease.key = key → lease.busyUntil = finish := by
    intro lease member equal
    rw [step_eq_advance step] at member
    simp only [advance, List.mem_append, List.mem_map] at member
    rcases member with ⟨old, held, updated⟩ | ⟨opened, openedMem, newLease⟩
    · by_cases used : old.key ∈ usedKeys env op
      · rw [← updated]
        simp [used, finish]
      · have same : old = lease := by simpa [used] using updated
        subst old
        rcases active' with opening | usingKey
        · exact False.elim (fresh opening lease (List.mem_filter.mp held).1 equal)
        · simp [equal, usingKey] at used
    · subst lease
      rfl
  have existsLive : ∃ lease ∈ after.live, lease.key = key := by
    rw [step_eq_advance step]
    rcases active' with opening | usingKey
    · refine ⟨⟨key, finish⟩, ?_, rfl⟩
      simp only [advance, List.mem_append, List.mem_map]
      exact Or.inr ⟨key, List.mem_append.mp opening, rfl⟩
    · obtain ⟨old, member, equal, ready⟩ :=
        step_owned_ready step (List.mem_append_left _ usingKey)
      have notFree := used_not_released env op key usingKey
      refine ⟨{ old with busyUntil := finish }, ?_, equal⟩
      simp only [advance, List.mem_append, List.mem_map]
      left
      refine ⟨old, List.mem_filter.mpr ⟨member, by simp [equal, notFree]⟩, ?_⟩
      simp [equal, usingKey, finish]
  right
  constructor
  · obtain ⟨lease, member, equal⟩ := existsLive
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨member, by simp [equal]⟩)
  · intro lease member
    have both := List.mem_filter.mp member
    exact (allBusy lease both.1 (beq_iff_eq.mp both.2)).ge

/-- A later access to an occupied identity must follow its completion, however many unrelated
instructions, releases, or reallocations intervene. This follows from actual execution legality. -/
theorem causal_edge {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {a b : SysOp} {middle tail : List SysOp} {key : Key}
    (run : Lifetimes.run timing env (a :: middle ++ b :: tail) before = some after)
    (active : key ∈ occupied env a) (touch : key ∈ LifetimeFrame.touched env b) :
    a.startAt.toNs env + opHoldNsAt timing env a.kind ≤ b.startAt.toNs env := by
  change (Lifetimes.step timing env before a).bind
    (Lifetimes.run timing env (middle ++ b :: tail)) = some after at run
  cases first : Lifetimes.step timing env before a with
  | none => simp [first] at run
  | some next =>
    simp only [first, Option.bind_some, Lifetimes.run_append] at run
    cases mid : Lifetimes.run timing env middle next with
    | none => simp [mid] at run
    | some prior =>
      have barrier := barrier_run (step_barrier first active) mid
      cases last : Lifetimes.step timing env prior b with
      | none => simp [mid, Lifetimes.run, last] at run
      | some later => exact barrier_access barrier last touch

#verify_clean barrier_access
#verify_clean barrier_step
#verify_clean barrier_run
#verify_clean step_barrier
#verify_clean causal_edge

/-- An arbitrary prefix and unrelated interleaving do not weaken a mandatory dependency. -/
theorem causal_pair {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {a b : SysOp} {ops : List SysOp} {key : Key}
    (run : Lifetimes.run timing env ops before = some after)
    (pair : [a, b].Sublist ops)
    (active : key ∈ occupied env a) (touch : key ∈ LifetimeFrame.touched env b) :
    a.startAt.toNs env + opHoldNsAt timing env a.kind ≤ b.startAt.toNs env := by
  induction ops generalizing before with
  | nil => simp at pair
  | cons first rest ih =>
    rcases List.cons_sublist_cons'.mp pair with skipped | ⟨equal, tail⟩
    · cases hs : Lifetimes.step timing env before first with
      | none => simp [Lifetimes.run, hs] at run
      | some next =>
        exact ih (by simpa [Lifetimes.run, hs] using run) skipped
    · subst first
      have member : b ∈ rest := List.singleton_sublist.mp tail
      obtain ⟨middle, suffix, rfl⟩ := List.mem_iff_append.mp member
      exact causal_edge run active touch

#verify_clean causal_pair

end FormalRV.QParamSpecSys.CausalLowerBounds
