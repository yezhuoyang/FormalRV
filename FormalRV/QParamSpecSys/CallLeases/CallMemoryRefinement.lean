import FormalRV.QParamSpecSys.SourceAssembly.SourceServices
import FormalRV.QParamSpecSys.Execution.LifetimeInterleaving

/-!
# Opaque private reservations and local allocation prefixes

This module connects an opaque private reservation to canonical local allocation prefixes. A physical
`Snapshot` counts caller-owned borrowed inputs once and adds only the private complement of each active
call, described by a `LocalSnapshot` (`of_local_prefix`). The main results are `private_at_prefix`,
`borrowed_partition`, `private_sum_bound`, `Snapshot.live_bound`, `run_two` and `source_machine_bound`.
-/
namespace FormalRV.QParamSpecSys.CallMemoryRefinement
open FormalRV.System.SysProg Lifetimes CallLifetimeContract SourceServices
set_option autoImplicit false

theorem private_at_prefix {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action}
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (localInputs env ops))
    (physicalBound : storage.ledger.peak ≤ memory.final.peak)
    {front rest : List SysOp} {middle : Ledger}
    (partition : ordered env ops = front ++ rest)
    (ran : run timing env front (initial (localInputs env ops)) = some middle) :
    (retained (memorySummary storage memory).borrowed middle).length ≤
      (memorySummary storage memory).privateSlots := by
  have full : run timing env (front ++ rest) (initial (localInputs env ops)) =
      some storage.ledger := by
    rw [← partition]
    exact storage.lifetime
  have size := prefix_live_le_final_peak (initial_live_le_peak _) ran full
  exact CallBorrowedPreservation.private_length_bound _ _ _
    (of_decide_eq_true storage.inputsUnique)
    (CallBorrowedPreservation.borrowed_at_prefix storage partition ran)
    (size.trans physicalBound)

/-- Public inputs and private allocations partition the physical local ownership exactly. -/
theorem borrowed_partition (inputs : List Key) (ledger : Ledger)
    (inputUnique : inputs.Nodup) (localUnique : (ledger.live.map Lease.key).Nodup)
    (present : inputs ⊆ ledger.live.map Lease.key) :
    (ledger.live.map Lease.key).Perm (inputs ++ (retained inputs ledger).map Lease.key) := by
  have same : ((ledger.live.map Lease.key).filter inputs.contains).Perm inputs := by
    apply (List.perm_ext_iff_of_nodup (localUnique.filter _) inputUnique).mpr
    intro key
    simp only [List.mem_filter, List.contains_iff_mem]
    exact ⟨And.right, fun member ↦ ⟨present member, member⟩⟩
  have split := (List.filter_append_perm inputs.contains (ledger.live.map Lease.key)).symm
  have result := split.trans (same.append_right _)
  simpa [retained, List.filter_map] using! result

structure LocalSnapshot where
  id : Nat
  summary : CallMemory.Summary
  localState : Ledger
  privateBound : (retained summary.borrowed localState).length ≤ summary.privateSlots
  peakBound : localState.peak ≤ summary.borrowed.length + summary.privateSlots
  borrowedUnique : summary.borrowed.Nodup
  localUnique : (localState.live.map Lease.key).Nodup
  borrowedPresent : summary.borrowed ⊆ localState.live.map Lease.key

def LocalSnapshot.privateKeys (snapshot : LocalSnapshot) : List Key :=
  (retained snapshot.summary.borrowed snapshot.localState).map Lease.key

def LocalSnapshot.frame (snapshot : LocalSnapshot) : Nat × CallMemory.Summary :=
  (snapshot.id, snapshot.summary)

def of_local_prefix {timing : SysParams} {env : String → Nat}
    {fields : List (String × Nat)} {name : String} {start finish : Nat} {ops : List SysOp}
    {actions : List CallMemory.Action} (id : Nat)
    (storage : CallLifetimeContract.Certificate timing env fields name start finish ops)
    (memory : CallMemory.Certificate timing env actions (localInputs env ops))
    (physicalBound : storage.ledger.peak ≤ memory.final.peak)
    {front rest : List SysOp} {middle : Ledger}
    (partition : ordered env ops = front ++ rest)
    (ran : run timing env front (initial (localInputs env ops)) = some middle) : LocalSnapshot := by
  have full : run timing env (front ++ rest) (initial (localInputs env ops)) =
      some storage.ledger := by
    rw [← partition]
    exact storage.lifetime
  rw [run_append, ran, Option.bind_some] at full
  have bounded := (run_peak_mono full).trans physicalBound
  have initialBound := CallMemory.run_peak_mono memory.executed
  have count : (localInputs env ops).length ≤ memory.final.peak := initialBound
  refine ⟨id, memorySummary storage memory, middle,
    private_at_prefix storage memory physicalBound partition ran, ?_,
    of_decide_eq_true storage.inputsUnique,
    run_unique (initial_unique _ storage.inputsUnique) ran,
    CallBorrowedPreservation.borrowed_at_prefix storage partition ran⟩
  change middle.peak ≤ (localInputs env ops).length +
    (memory.final.peak - (localInputs env ops).length)
  omega

theorem private_sum_bound (locals : List LocalSnapshot) :
    (locals.flatMap LocalSnapshot.privateKeys).length ≤
      (locals.map (fun snapshot ↦ snapshot.summary.privateSlots)).sum := by
  induction locals with
  | nil => simp
  | cons snapshot rest ih =>
    simpa [LocalSnapshot.privateKeys] using! Nat.add_le_add snapshot.privateBound ih

/-- This relation records ownership, not a resource bound or an assumed global execution. -/
structure Snapshot (reserved : CallMemory.State) (physical : Ledger) where
  locals : List LocalSnapshot
  frames : reserved.frames = locals.map LocalSnapshot.frame
  ownership : (physical.live.map Lease.key).Perm
    (reserved.outside.live.map Lease.key ++ locals.flatMap LocalSnapshot.privateKeys)

theorem Snapshot.live_bound {reserved : CallMemory.State} {physical : Ledger}
    (snapshot : Snapshot reserved physical) :
    physical.live.length ≤ CallMemory.demand reserved := by
  have size := snapshot.ownership.length_eq
  have privateBound := private_sum_bound snapshot.locals
  simp only [List.length_map, List.length_append] at size
  simp only [CallMemory.demand, snapshot.frames, List.map_map, LocalSnapshot.frame,
    Function.comp_def]
  omega

/-- Two local partitions reconstruct caller-visible ownership without duplicate borrows. -/
def Snapshot.of_two (reserved : CallMemory.State) (physical : Ledger)
    (left right : LocalSnapshot)
    (frames : reserved.frames = [left.frame, right.frame])
    (outside : (reserved.outside.live.map Lease.key).Perm
      (left.summary.borrowed ++ right.summary.borrowed))
    (partition : physical.live.Perm (left.localState.live ++ right.localState.live)) :
    Snapshot reserved physical := by
  have leftPart := borrowed_partition left.summary.borrowed left.localState
    left.borrowedUnique left.localUnique left.borrowedPresent
  have rightPart := borrowed_partition right.summary.borrowed right.localState
    right.borrowedUnique right.localUnique right.borrowedPresent
  have both := (partition.map Lease.key).trans (by
    simpa only [List.map_append] using! leftPart.append rightPart)
  have swap : ((left.summary.borrowed ++ left.privateKeys) ++
      (right.summary.borrowed ++ right.privateKeys)).Perm
      ((left.summary.borrowed ++ right.summary.borrowed) ++
        (left.privateKeys ++ right.privateKeys)) := by
    simpa only [List.append_assoc] using!
      (List.perm_append_comm (l₁ := left.privateKeys) (l₂ := right.summary.borrowed)).append_right
        right.privateKeys |>.append_left left.summary.borrowed
  refine ⟨[left, right], frames, ?_⟩
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using!
    (both.trans swap).trans
      (outside.symm.append_right (left.privateKeys ++ right.privateKeys))

/-- Canonical local runs construct a real global execution for every chronological weave.
No global run or global resource bound is assumed. Prior peak history is retained explicitly. -/
theorem run_two {timing : SysParams} {env : String → Nat}
    (left right : LocalSnapshot) (reserved : CallMemory.State)
    (frames : reserved.frames = [left.frame, right.frame])
    (outside : (reserved.outside.live.map Lease.key).Perm
      (left.summary.borrowed ++ right.summary.borrowed))
    {a b out : List SysOp} {global : Ledger}
    (leftRun : run timing env a (initial left.summary.borrowed) = some left.localState)
    (rightRun : run timing env b (initial right.summary.borrowed) = some right.localState)
    (leftCover : LifetimeInterleaving.covers env left.summary.footprint a)
    (rightCover : LifetimeInterleaving.covers env right.summary.footprint b)
    (disjoint : List.Disjoint left.summary.footprint right.summary.footprint)
    (partition : global.live.Perm
      ((initial left.summary.borrowed).live ++ (initial right.summary.borrowed).live))
    (weave : LifetimeInterleaving.Weave a b out)
    (chronological : LifetimeInterleaving.chronological env out global.lastStart) :
    ∃ result, run timing env out global = some result ∧
      Nonempty (Snapshot reserved result) ∧
      result.peak ≤ max global.peak (CallMemory.demand reserved) := by
  have leftWithin : LifetimeInterleaving.within left.summary.footprint
      (initial left.summary.borrowed) := by
    intro key member
    exact List.mem_append_left _ (by simpa [initial, List.map_map] using! member)
  have rightWithin : LifetimeInterleaving.within right.summary.footprint
      (initial right.summary.borrowed) := by
    intro key member
    exact List.mem_append_left _ (by simpa [initial, List.map_map] using! member)
  have count := outside.length_eq
  simp only [List.length_map, List.length_append] at count
  have budget : left.localState.peak + right.localState.peak ≤ CallMemory.demand reserved := by
    simp only [CallMemory.demand, frames, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, LocalSnapshot.frame]
    have first := left.peakBound
    have second := right.peakBound
    omega
  obtain ⟨result, ran, finalPartition, bound⟩ := LifetimeInterleaving.run_weave disjoint weave
    leftRun rightRun leftCover rightCover leftWithin rightWithin
    (initial_live_le_peak _) (initial_live_le_peak _) partition (Nat.le_max_left _ _)
    (budget.trans (Nat.le_max_right _ _)) chronological
  exact ⟨result, ran, ⟨Snapshot.of_two reserved result left right frames outside finalPartition⟩,
    bound⟩

/-- A physical ownership snapshot inherits the source-bound machine and program limits. -/
theorem source_machine_bound {timing : SysParams} {extra : MachineContract.Axis → SysOp → Nat}
    {fields : List (String × Nat)} {supply : MachineContract.Supply}
    {file : FormalRV.QParamSys.Parser.SysFile}
    (certificate : SourceServices.Certificate timing extra fields supply file)
    {front rest : List CallMemory.Event} {reserved : CallMemory.State} {physical : Ledger}
    (partition : CallMemory.events file.env certificate.block.actions = front ++ rest)
    (ran : CallMemory.run timing file.env front
      (CallMemory.initial (VerifiedResources.dataInputs
        (certificate.totals.data.eval file.env))) = some reserved)
    (snapshot : Snapshot reserved physical) :
    physical.live.length ≤ supply.qubits ∧
      physical.live.length ≤ certificate.budget.qubits := by
  have bound := certificate.memory_prefix partition ran
  exact ⟨snapshot.live_bound.trans bound.1, snapshot.live_bound.trans bound.2⟩

#verify_clean source_machine_bound
#verify_clean run_two
#verify_clean private_at_prefix
#verify_clean borrowed_partition
#verify_clean private_sum_bound
#verify_clean Snapshot.live_bound
end FormalRV.QParamSpecSys.CallMemoryRefinement
