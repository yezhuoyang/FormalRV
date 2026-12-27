import FormalRV.QParamSpecSys.CallLeases.LifetimeInputOrder
import FormalRV.QParamSpecSys.CallMemory.WholeAllocationRelease

/-!
# Local ownership selection for the lifetime interpreter

This module gives local ownership replacement for the canonical lifetime interpreter. A `Selection`
accounts for every incoming and outgoing lease. Omitted leases keep their complete readiness information
and must be disjoint from every touched identity, including fresh factory workspace; only the selected
leases enter the local transition. Joining selections (`join`) permits a balanced, shared representation
without replaying unchanged allocations at each instruction. A `Derivation` is built with `nil`,
`single`, `block`, `append`, `transport` and `rebase`, and its conclusion is execution of
`Lifetimes.run` with exact peak and chronological clock (`exists_run`, `closed_run`).
-/
namespace FormalRV.QParamSpecSys.LifetimeSelection
open FormalRV.System.SysProg Lifetimes LifetimeFrame LifetimeLeaseRefinement
set_option autoImplicit false

/-- The same foreign allocation is retained on both sides of a local replacement. -/
structure Selection (keys : List Key) (before after selectedBefore selectedAfter : List Lease) :
    Prop where
  partition : ∃ foreign, before.Perm (foreign ++ selectedBefore) ∧
    after.Perm (foreign ++ selectedAfter) ∧
    ∀ key ∈ keys, key ∉ foreign.map Lease.key

theorem direct (keys : List Key) (before after selectedBefore selectedAfter foreign : List Lease)
    (incoming : before.Perm (foreign ++ selectedBefore))
    (outgoing : after.Perm (foreign ++ selectedAfter))
    (separate : ∀ key ∈ keys, key ∉ foreign.map Lease.key) :
    Selection keys before after selectedBefore selectedAfter :=
  ⟨foreign, incoming, outgoing, separate⟩

theorem skip (keys : List Key) (leases : List Lease)
    (separate : ∀ key ∈ keys, key ∉ leases.map Lease.key) :
    Selection keys leases leases [] [] := by
  exact ⟨leases, by simp, by simp, separate⟩

theorem join {keys : List Key} {a a' b b' x x' y y' : List Lease}
    (left : Selection keys a a' x x') (right : Selection keys b b' y y') :
    Selection keys (a ++ b) (a' ++ b') (x ++ y) (x' ++ y') := by
  obtain ⟨lf, li, lo, ld⟩ := left.partition
  obtain ⟨rf, ri, ro, rd⟩ := right.partition
  refine ⟨lf ++ rf, ?_, ?_, ?_⟩
  · exact (li.append ri).trans (by
      simpa only [List.append_assoc] using!
        (List.Perm.append_left lf (List.perm_append_comm (l₁ := x) (l₂ := rf))).append_right y)
  · exact (lo.append ro).trans (by
      simpa only [List.append_assoc] using!
        (List.Perm.append_left lf (List.perm_append_comm (l₁ := x') (l₂ := rf))).append_right y')
  · intro key member present
    rcases List.mem_append.mp (by simpa only [List.map_append] using! present) with l | r
    · exact ld key member l
    · exact rd key member r

def code (key : Key) : Nat := (WholeTraceSSA.quantum key).code

/-- Cached subtree bounds concern actual identities, not the physical qubit budget. -/
def Bounded (lo hi : Nat) (leases : List Lease) : Prop :=
  ∀ lease ∈ leases, lo ≤ code lease.key ∧ code lease.key < hi

theorem bounded_append {lo mid hi : Nat} {left right : List Lease}
    (leftBound : Bounded lo mid left) (rightBound : Bounded mid hi right)
    (ordered : lo ≤ mid ∧ mid ≤ hi) : Bounded lo hi (left ++ right) := by
  intro lease member
  rcases List.mem_append.mp member with l | r
  · have bounds := leftBound lease l
    exact ⟨bounds.1, lt_of_lt_of_le bounds.2 ordered.2⟩
  · have bounds := rightBound lease r
    exact ⟨ordered.1.trans bounds.1, bounds.2⟩

theorem apart_of_bounds {lo hi : Nat} {leases : List Lease} {keys : List Key}
    (bounded : Bounded lo hi leases)
    (outside : ∀ key ∈ keys, code key < lo ∨ hi ≤ code key) :
    ∀ key ∈ keys, key ∉ leases.map Lease.key := by
  intro key member present
  obtain ⟨lease, live, same⟩ := List.mem_map.mp present
  have bounds := bounded lease live
  rw [same] at bounds
  rcases outside key member with below | above <;> omega

theorem length_append (left right : List Lease) (a b : Nat)
    (leftSize : left.length = a) (rightSize : right.length = b) :
    (left ++ right).length = a + b := by rw [List.length_append, leftSize, rightSize]

theorem selected_after {keys : List Key} {before after x y z : List Lease}
    (selection : Selection keys before after x y) (same : y.Perm z) :
    Selection keys before after x z := by
  obtain ⟨foreign, incoming, outgoing, separate⟩ := selection.partition
  exact ⟨foreign, incoming, outgoing.trans (same.append_left foreign), separate⟩

def Covers (env : String → Nat) (keys : List Key) (ops : List SysOp) : Prop :=
  ∀ op ∈ ops, ∀ key ∈ touched env op, key ∈ keys

theorem covers_of_all (env : String → Nat) (keys : List Key) (ops : List SysOp)
    (checked : ops.all (fun op ↦ (touched env op).all keys.contains) = true) :
    Covers env keys ops := by
  intro op member key touchedKey
  exact List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked op member) key touchedKey)

/-- A derivation transports exact canonical execution through lease-list permutations only. -/
def Derivation (timing : SysParams) (env : String → Nat) (ops : List SysOp)
    (before after : Ledger) : Prop :=
  ∀ actual, Equivalent actual before →
    ∃ result, run timing env ops actual = some result ∧ Equivalent result after

theorem nil (timing : SysParams) (env : String → Nat) (before : Ledger) :
    Derivation timing env [] before before := fun actual same ↦ ⟨actual, rfl, same⟩

/-- Local admission supplies ownership and readiness; the global peak uses every retained lease. -/
theorem single {timing : SysParams} {env : String → Nat} {op : SysOp}
    {before after localBefore localAfter : Ledger}
    (selected : Selection (touched env op) before.live after.live localBefore.live localAfter.live)
    (accepted : step timing env localBefore op = some localAfter)
    (clock : before.lastStart ≤ op.startAt.toNs env)
    (peak : after.peak = max before.peak after.live.length)
    (endClock : after.lastStart = op.startAt.toNs env) :
    Derivation timing env [op] before after := by
  intro actual same
  obtain ⟨foreign, incoming, outgoing, separate⟩ := selected.partition
  have placed := LifetimeInterleaving.step_in_partition accepted separate
    (same.live.trans incoming) (by rw [same.clock]; exact clock)
  refine ⟨advance timing env actual op, ?_, placed.2.trans outgoing.symm, ?_, ?_⟩
  · simp only [run, placed.1, Option.bind_some]
  · change max actual.peak (advance timing env actual op).live.length = after.peak
    rw [same.peak, (placed.2.trans outgoing.symm).length_eq, peak]
  · exact endClock.symm

/-- Check a bounded instruction block only against its affected leases. Foreign memory and the
historical peak remain charged throughout; the local peak counts all selected incoming leases. -/
theorem block {timing : SysParams} {env : String → Nat} {ops : List SysOp} {keys : List Key}
    {before after localBefore localAfter : Ledger} {foreignCount : Nat}
    (selected : Selection keys before.live after.live localBefore.live localAfter.live)
    (covered : Covers env keys ops)
    (accepted : run timing env ops localBefore = some localAfter)
    (localPeak : localBefore.peak = localBefore.live.length)
    (clock : localBefore.lastStart = before.lastStart)
    (incoming : before.live.length ≤ before.peak)
    (size : before.live.length = foreignCount + localBefore.live.length)
    (peak : after.peak = max before.peak (foreignCount + localAfter.peak))
    (endClock : after.lastStart = localAfter.lastStart) :
    Derivation timing env ops before after := by
  intro actual same
  obtain ⟨foreign, initial, final, separate⟩ := selected.partition
  have apart : LifetimeFraming.apart env foreign ops := by
    intro op member key touchedKey
    exact separate key (covered op member key touchedKey)
  have foreignSize : foreign.length = foreignCount := by
    have lengths := initial.length_eq
    simp only [List.length_append] at lengths
    omega
  have referenceRun := LifetimeFraming.run_framed_with_history accepted apart before.peak
  have initialSame : Equivalent actual
      (LifetimeFraming.remembering before.peak (LifetimeFraming.framed foreign localBefore)) := by
    refine ⟨same.live.trans initial, ?_, same.clock.trans clock.symm⟩
    change actual.peak = max before.peak (foreign.length + localBefore.peak)
    rw [same.peak, localPeak, foreignSize, ← size, max_eq_left incoming]
  obtain ⟨result, ran, related⟩ := LifetimeInputOrder.run_permuted referenceRun initialSame
  refine ⟨result, ran, related.live.trans final.symm, ?_, related.clock.trans endClock.symm⟩
  rw [related.peak]
  change max before.peak (foreign.length + localAfter.peak) = after.peak
  rw [foreignSize, peak]

theorem append {timing : SysParams} {env : String → Nat} {first rest : List SysOp}
    {before middle after : Ledger}
    (head : Derivation timing env first before middle)
    (tail : Derivation timing env rest middle after) :
    Derivation timing env (first ++ rest) before after := by
  intro actual same
  obtain ⟨mid, front, relation⟩ := head actual same
  obtain ⟨result, back, final⟩ := tail mid relation
  exact ⟨result, by rw [run_append, front, Option.bind_some, back], final⟩

theorem transport {timing : SysParams} {env : String → Nat} {original pieces : List SysOp}
    {before after : Ledger} (same : original = pieces)
    (checked : Derivation timing env pieces before after) :
    Derivation timing env original before after := by rw [same]; exact checked

theorem rebase {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before reference after : Ledger} (same : Equivalent before reference)
    (checked : Derivation timing env ops reference after) :
    Derivation timing env ops before after := by
  intro actual relation
  exact checked actual ⟨relation.live.trans same.live, relation.peak.trans same.peak,
    relation.clock.trans same.clock⟩

theorem exists_run {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Ledger} (checked : Derivation timing env ops before after) :
    ∃ result, run timing env ops before = some result ∧ Equivalent result after :=
  checked before ⟨List.Perm.refl _, rfl, rfl⟩

/-- Closing a local lifetime proof recovers the exact canonical ledger, not just a peak bound. -/
theorem closed_run {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : Ledger} (checked : Derivation timing env ops before after)
    (closed : after.live = []) : run timing env ops before = some after := by
  obtain ⟨result, ran, relation⟩ := exists_run checked
  have live : result.live = after.live := by
    have perm := relation.live
    rw [closed] at perm ⊢
    exact List.perm_nil.mp perm
  have equal : result = after := by
    have peak := relation.peak
    have clock := relation.clock
    cases result
    cases after
    simp only [Ledger.mk.injEq]
    exact ⟨live, peak, clock⟩
  rwa [equal] at ran

#verify_clean direct
#verify_clean skip
#verify_clean join
#verify_clean bounded_append
#verify_clean apart_of_bounds
#verify_clean length_append
#verify_clean selected_after
#verify_clean covers_of_all
#verify_clean nil
#verify_clean single
#verify_clean block
#verify_clean append
#verify_clean transport
#verify_clean rebase
#verify_clean exists_run
#verify_clean closed_run
end FormalRV.QParamSpecSys.LifetimeSelection
