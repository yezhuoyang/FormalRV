import FormalRV.QParamSpecSys.Closed.ClosedExecutionFamilies
import FormalRV.QParamSpecSys.Services.IterationResources
import FormalRV.QParamSpecSys.Services.ClockServices

/-! Resource admission for a finite prefix of closed, record-producing local contracts.
Only the selected instances need contracts. This admits a shorter final decoding batch without
inventing an executable zero-round batch after the loop. Retained records are framed, not erased;
all six service axes use the same canonical machine checker as a concrete trace certificate.
The caller supplies source expansion and global SSA separately.
-/
namespace FormalRV.QParamSpecSys.ClosedFamilyResources
open FormalRV.System.SysProg ClosedExecutionEpoch ClosedExecutionFamilies
open GadgetServices MachineContract
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat} {inputs : List Lifetimes.Key}
  {bound : Nat}

/-- Compose only the existing prefix. Local bodies may differ in work, duration and identities. -/
theorem execution (boundary : Nat → Nat) (ordered : Monotone boundary)
    (bodies : Nat → List SysOp) (allowed : Nat → Protocol.RecordKey → Prop) (n : Nat)
    (saved : ∀ i, i < n → ExecutionComposition.Certificate timing env (bodies i)
      (Lifetimes.initial inputs) (Protocol.initial []) bound)
    (returns : ∀ i h, Boundary inputs (boundary (i + 1) - boundary i) bound
      (saved i h).memoryAfter (saved i h).protocolAfter)
    (nonempty : ∀ i, i < n → bodies i ≠ [])
    (retained : ∀ i, i < n → ∀ key, allowed i key → allowed (i + 1) key)
    (produced : ∀ i h, History (allowed (i + 1)) (saved i h).protocolAfter)
    (fresh : ∀ i, i < n → ∀ op ∈ bodies i, ∀ key, allowed i key →
      key ∉ ProtocolFraming.traffic env op)
    (memory : Lifetimes.Ledger) (protocol : Protocol.State)
    (before : Boundary inputs (boundary 0) bound memory protocol)
    (history : History (allowed 0) protocol) :
    ∃ result : ExecutionComposition.Certificate timing env
        ((List.range n).flatMap (fun i ↦
          (bodies i).map (ClockTranslation.operation env (boundary i)))) memory protocol bound,
      Boundary inputs (boundary n) bound result.memoryAfter result.protocolAfter ∧
        History (allowed n) result.protocolAfter := by
  induction n with
  | zero => exact ⟨⟨memory, protocol, rfl, rfl, before.peak⟩, before, history⟩
  | succ n ih =>
    obtain ⟨first, entered, previous⟩ := ih
      (fun i h ↦ saved i (Nat.lt_succ_of_lt h))
      (fun i h ↦ returns i (Nat.lt_succ_of_lt h))
      (fun i h ↦ nonempty i (Nat.lt_succ_of_lt h))
      (fun i h ↦ retained i (Nat.lt_succ_of_lt h))
      (fun i h ↦ produced i (Nat.lt_succ_of_lt h))
      (fun i h ↦ fresh i (Nat.lt_succ_of_lt h))
    obtain ⟨next, returned, records⟩ := enter_history (saved n (Nat.lt_succ_self n))
      (returns n (Nat.lt_succ_self n)) (nonempty n (Nat.lt_succ_self n)) (boundary n)
      entered (fun op member record present ↦
        fresh n (Nat.lt_succ_self n) op member record.key (previous record present))
      (allowed (n + 1))
      (fun record present ↦ retained n (Nat.lt_succ_self n) record.key (previous record present))
      (produced n (Nat.lt_succ_self n))
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine ⟨ExecutionComposition.sequential first next, ?_, records⟩
    simpa only [Nat.sub_add_cancel (ordered (Nat.le_succ n))] using returned

/-- All-count admission and an upper bound follow from local contracts and fresh-record ranges.
No global lifetime, protocol or machine interpreter result is a premise of this rule. -/
theorem certified {supply : Supply} {factories : List VerifiedResources.FactoryFootprint}
    {width : Nat} (boundary : Nat → Nat) (ordered : Monotone boundary) (starts : boundary 0 = 0)
    (group : Nat → CertifiedGroup timing env (VerifiedResources.factoryDemand factories))
    (allowed : Nat → Protocol.RecordKey → Prop) (n : Nat)
    (saved : ∀ i, i < n → ExecutionComposition.Certificate timing env (group i).ops
      (Lifetimes.initial (VerifiedResources.dataInputs width)) (Protocol.initial []) bound)
    (returned : ∀ i h, Boundary (VerifiedResources.dataInputs width)
      (boundary (i + 1) - boundary i) bound (saved i h).memoryAfter (saved i h).protocolAfter)
    (nonempty : ∀ i, i < n → (group i).ops ≠ [])
    (retained : ∀ i, i < n → ∀ key, allowed i key → allowed (i + 1) key)
    (produced : ∀ i h, History (allowed (i + 1)) (saved i h).protocolAfter)
    (fresh : ∀ i, i < n → ∀ op ∈ (group i).ops, ∀ key, allowed i key →
      key ∉ ProtocolFraming.traffic env op)
    (interval : ∀ i, i < n → (group i).reservation.startNs = 0 ∧
      (group i).reservation.finishNs ≤ boundary (i + 1) - boundary i)
    (reserved : ∀ i, i < n → ∀ axis,
      (group i).reservation.profile.capacity axis ≤ capacity supply axis)
    (initialRoom : width ≤ bound) (room : bound ≤ supply.qubits)
    (supported : ∀ i, i < n → (group i).ops.all (VerifiedResources.supported env) = true)
    (factoryFits : ∀ i, i < n →
      (group i).ops.all (VerifiedResources.factoryFits timing env factories) = true)
    (timed : ∀ i, i < n → (group i).ops.all (MachineContract.timed timing env) = true) :
    ∃ result : VerifiedResources.Certificate timing env supply factories width
        (Materialize.asProgram ((List.range n).flatMap (fun i ↦
          (group i).ops.map (ClockTranslation.operation env (boundary i))))),
      result.ops = (List.range n).flatMap (fun i ↦
          (group i).ops.map (ClockTranslation.operation env (boundary i))) ∧
        AuthoredResourceSpec.Budget.check ⟨bound, boundary n⟩ result = true := by
  obtain ⟨run, final, _⟩ := execution boundary ordered (fun i ↦ (group i).ops) allowed n
    saved returned nonempty retained produced fresh
    (Lifetimes.initial (VerifiedResources.dataInputs width)) (Protocol.initial [])
    (by rw [starts]; apply initial_boundary; simpa [VerifiedResources.dataInputs] using initialRoom)
    (by intro record member; cases member)
  let shifted := fun i ↦ ClockTranslation.group (boundary i) (group i)
  have ends (i : Nat) (h : i < n) :
      (shifted i).reservation.finishNs ≤ boundary (i + 1) := by
    change (group i).reservation.finishNs + boundary i ≤ boundary (i + 1)
    have localEnd := (interval i h).2
    have next : boundary i ≤ boundary (i + 1) := ordered (Nat.le_succ i)
    omega
  have separated : ((List.range n).map shifted).Pairwise
      (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
    apply IterationResources.ordered_groups
    intro i j earlier present
    have endBound := (ends i (earlier.trans present)).trans (ordered (Nat.succ_le_of_lt earlier))
    change (shifted i).reservation.finishNs ≤ (group j).reservation.startNs + boundary j
    rw [(interval j present).1, Nat.zero_add]
    exact endBound
  have machine := machine_check_of_reservations ((List.range n).map shifted)
    (ops := (List.range n).flatMap (fun i ↦ (shifted i).ops))
    (by simp only [List.flatMap_map]; exact List.Perm.refl _) supply
    (fun axis time ↦ sequential_load_bound _ separated axis time (capacity supply axis) (by
      intro g member
      obtain ⟨i, present, rfl⟩ := List.mem_map.mp member
      exact reserved i (List.mem_range.mp present) axis)) bound room
    (IterationResources.all_trips _ n _ (by
      intro i h; simpa only [shifted, ClockTranslation.group, List.all_map] using timed i h))
  have closed : VerifiedResources.closed run.memoryAfter = true := by
    apply List.all_eq_true.mpr
    intro lease member
    have present : lease.key ∈ VerifiedResources.dataInputs width := by
      rw [← final.keys]
      exact List.mem_map.mpr ⟨lease, member, rfl⟩
    obtain ⟨i, _, equal⟩ := List.mem_map.mp present
    change (lease.key.1 == Reg.data) = true
    rw [← equal]
    rfl
  let result := ExecutionComposition.verified run
    (IterationResources.all_trips _ n _ (by
      intro i h; simpa only [List.all_map] using supported i h))
    (IterationResources.all_trips _ n _ (by
      intro i h; simpa only [List.all_map] using factoryFits i h)) closed final.complete machine
  refine ⟨result, rfl, ?_⟩
  have finish : TextResourceAudit.completionNs timing env result.ops ≤ boundary n :=
    IterationResources.completion shifted n _
      (fun i h ↦ (ends i h).trans (ordered (Nat.succ_le_of_lt h)))
  simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨run.peakBound, List.all_eq_true.mpr (fun window member ↦ decide_eq_true
    ((TextResourceAudit.completion_le_iff _ _ _ _).mp finish window member))⟩

#verify_clean execution
#verify_clean certified
end FormalRV.QParamSpecSys.ClosedFamilyResources
