import FormalRV.QParamSpecSys.Certificate.VerifiedResources
import FormalRV.QParamSpecSys.Core.PoolEmbedding

/-!
# Persistent physical-slot placement for the lifetime ledger

This module gives persistent physical-slot placement for the lifetime ledger. A `Placement` is only
auxiliary proof data: the allocation transitions, identities, readiness and peak computation stay those
of `Lifetimes`, and retained names keep their slots across every instruction (`Stable`,
`step_placement`). `Realizes` relates a run to a placement (`Realizes.run`, `Realizes.append`,
`Realizes.split`, `Realizes.peak_le`), and `run_realizes`, `initial_pool_minimal`,
`certificate_realizes` and `certificate_pool_minimal` are the main results.

## Scope

Slots are homogeneous capacity units. This does not establish geometric packing, routing latency, reset
or partial-trace semantics, or a physical factory implementation. A returned slot is not presumed to
contain a fresh quantum state; reuse still requires the checked reset.
-/

namespace FormalRV.QParamSpecSys.PoolRealization

open FormalRV.System.SysProg Lifetimes

def liveKeys (ledger : Ledger) : Finset Key := (ledger.live.map Lease.key).toFinset

abbrev Placement (capacity : Nat) (ledger : Ledger) := liveKeys ledger ↪ Fin capacity

/-- Every name live on both sides keeps its physical slot. -/
def Stable {capacity : Nat} {before after : Ledger}
    (incoming : Placement capacity before) (outgoing : Placement capacity after) : Prop :=
  ∀ key (old : key ∈ liveKeys before) (live : key ∈ liveKeys after),
    outgoing ⟨key, live⟩ = incoming ⟨key, old⟩

theorem liveKeys_card (ledger : Ledger) (unique : (ledger.live.map Lease.key).Nodup) :
    (liveKeys ledger).card = ledger.live.length := by
  simp [liveKeys, List.toFinset_card_of_nodup unique]

theorem placement_live_le {capacity : Nat} {ledger : Ledger}
    (placement : Placement capacity ledger) (unique : (ledger.live.map Lease.key).Nodup) :
    ledger.live.length ≤ capacity := by
  have bound := Fintype.card_le_of_embedding placement
  simpa [Fintype.card_coe, liveKeys_card ledger unique] using! bound

theorem placement_exists (capacity : Nat) (ledger : Ledger)
    (unique : (ledger.live.map Lease.key).Nodup) (bound : ledger.live.length ≤ capacity) :
    Nonempty (Placement capacity ledger) :=
  PoolEmbedding.placement_exists (liveKeys ledger) capacity
    (by rwa [liveKeys_card ledger unique])

/-- The physical domain is derived from the checked transition, including factory workspace. -/
theorem step_live_iff {P : SysParams} {env : String → Nat} {before after : Ledger}
    {op : SysOp} (checked : step P env before op = some after) (key : Key) :
    key ∈ liveKeys after ↔
      (key ∈ liveKeys before ∧ key ∉ releasedKeys env op) ∨
        key ∈ allocationKeys env op ++ workspaceKeys env op := by
  rw [step_eq_advance checked]
  simp [liveKeys, advance_live_keys]

/-- An opened name is fresh even when a workspace request accompanies an existing output port. -/
theorem step_open_fresh {P : SysParams} {env : String → Nat} {before after : Ledger}
    {op : SysOp} (checked : step P env before op = some after) {key : Key}
    (opened : key ∈ allocationKeys env op ++ workspaceKeys env op) :
    key ∉ liveKeys before := by
  have valid := step_valid checked
  simp only [validStep, Bool.and_eq_true] at valid
  have fresh := List.all_eq_true.mp valid.1.1.2 key opened
  intro old
  obtain ⟨lease, member, equal⟩ := List.mem_map.mp (List.mem_toFinset.mp old)
  have present : before.live.any (fun lease ↦ lease.key == key) = true :=
    List.any_eq_true.mpr ⟨lease, member, by simp [equal]⟩
  rw [present] at fresh
  cases fresh

/-- Exactly the explicit return ends a name's placement; measurement does not return it. -/
theorem step_released_absent {P : SysParams} {env : String → Nat} {before after : Ledger}
    {op : SysOp} (checked : step P env before op = some after) {key : Key}
    (released : key ∈ releasedKeys env op) : key ∉ liveKeys after := by
  obtain ⟨lease, member, equal, _⟩ :=
    step_owned_ready checked (List.mem_append_right _ released)
  have old : key ∈ liveKeys before :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨lease, member, equal⟩)
  intro live
  rcases (step_live_iff checked key).mp live with retained | opened
  · exact retained.2 released
  · exact step_open_fresh checked opened old

/-- A checked transition extends any incoming placement without moving a retained qubit. -/
theorem step_placement {P : SysParams} {env : String → Nat} {capacity : Nat}
    {before after : Ledger} {op : SysOp} (checked : step P env before op = some after)
    (unique : (before.live.map Lease.key).Nodup) (bound : after.live.length ≤ capacity)
    (incoming : Placement capacity before) :
    ∃ outgoing : Placement capacity after, Stable incoming outgoing :=
  PoolEmbedding.extend_placement (liveKeys before) (liveKeys after) capacity incoming
    (by rwa [liveKeys_card after (step_unique unique checked)])

/-- New allocations cannot alias a surviving qubit, including an existing magic output port. -/
theorem opened_slot_not_retained {P : SysParams} {env : String → Nat} {capacity : Nat}
    {before after : Ledger} {op : SysOp} (checked : step P env before op = some after)
    {incoming : Placement capacity before} {outgoing : Placement capacity after}
    (stable : Stable incoming outgoing) {key : Key}
    (opened : key ∈ allocationKeys env op ++ workspaceKeys env op)
    (retained : Key) (old : retained ∈ liveKeys before) (live : retained ∈ liveKeys after) :
    outgoing ⟨key, (step_live_iff checked key).mpr (Or.inr opened)⟩ ≠ incoming ⟨retained, old⟩ := by
  intro aliases
  rw [← stable retained old live] at aliases
  have equal : key = retained := congrArg Subtype.val (outgoing.injective aliases)
  exact step_open_fresh checked opened (equal.symm ▸ old)

/-- A placement history witnesses every actual checked transition and its retained locations. -/
inductive Realizes (P : SysParams) (env : String → Nat) (capacity : Nat) :
    {before : Ledger} → Placement capacity before → List SysOp →
      {after : Ledger} → Placement capacity after → Prop
  | nil {ledger} (placement : Placement capacity ledger) :
      Realizes P env capacity placement [] placement
  | cons {before next final} {incoming : Placement capacity before}
      {middle : Placement capacity next} {outgoing : Placement capacity final}
      {op : SysOp} {ops : List SysOp}
      (checked : step P env before op = some next) (stable : Stable incoming middle)
      (rest : Realizes P env capacity middle ops outgoing) :
      Realizes P env capacity incoming (op :: ops) outgoing

/-- Placement proof data cannot describe a different allocation run. -/
theorem Realizes.run {P : SysParams} {env : String → Nat} {capacity : Nat}
    {before after : Ledger} {incoming : Placement capacity before}
    {outgoing : Placement capacity after} {ops : List SysOp}
    (realized : Realizes P env capacity incoming ops outgoing) :
    Lifetimes.run P env ops before = some after := by
  induction realized with
  | nil => rfl
  | cons checked _ _ ih => simp [Lifetimes.run, checked, ih]

/-- Adjacent certified regions share the same boundary placement, without relocating names. -/
theorem Realizes.append {P : SysParams} {env : String → Nat} {capacity : Nat}
    {before middle after : Ledger} {incoming : Placement capacity before}
    {boundary : Placement capacity middle} {outgoing : Placement capacity after}
    {left right : List SysOp} (first : Realizes P env capacity incoming left boundary)
    (second : Realizes P env capacity boundary right outgoing) :
    Realizes P env capacity incoming (left ++ right) outgoing := by
  induction first with
  | nil => exact second
  | cons checked stable _ ih => exact .cons checked stable (ih second)

/-- Every boundary in a realized run exposes its actual intermediate placement. -/
theorem Realizes.split {P : SysParams} {env : String → Nat} {capacity : Nat}
    {before after : Ledger} {incoming : Placement capacity before}
    {outgoing : Placement capacity after} {left right : List SysOp}
    (realized : Realizes P env capacity incoming (left ++ right) outgoing) :
    ∃ middle : Ledger, ∃ boundary : Placement capacity middle,
      Realizes P env capacity incoming left boundary ∧
        Realizes P env capacity boundary right outgoing := by
  induction left generalizing before with
  | nil => exact ⟨before, incoming, .nil incoming, realized⟩
  | cons op ops ih =>
      cases realized with
      | cons checked stable rest =>
          obtain ⟨middle, boundary, first, second⟩ := ih rest
          exact ⟨middle, boundary, .cons checked stable first, second⟩

/-- Any persistent placement bounds the ledger's peak if its incoming history already fits. -/
theorem Realizes.peak_le {P : SysParams} {env : String → Nat} {capacity : Nat}
    {before after : Ledger} {incoming : Placement capacity before}
    {outgoing : Placement capacity after} {ops : List SysOp}
    (realized : Realizes P env capacity incoming ops outgoing)
    (unique : (before.live.map Lease.key).Nodup) (history : before.peak ≤ capacity) :
    after.peak ≤ capacity := by
  induction realized with
  | nil => exact history
  | @cons before next final incoming middle outgoing op ops checked stable rest ih =>
      have nextUnique := step_unique unique checked
      have nextLive := placement_live_le middle nextUnique
      have peak : next.peak = max before.peak next.live.length := by
        rw [step_eq_advance checked]
        rfl
      exact ih nextUnique (by rw [peak]; exact max_le history nextLive)

/-- A sufficient final peak constructs one coherent placement history for the actual run. -/
theorem run_realizes {P : SysParams} {env : String → Nat} {capacity : Nat}
    {ops : List SysOp} {before after : Ledger}
    (checked : Lifetimes.run P env ops before = some after)
    (unique : (before.live.map Lease.key).Nodup) (bound : after.peak ≤ capacity)
    (incoming : Placement capacity before) :
    ∃ outgoing : Placement capacity after, Realizes P env capacity incoming ops outgoing := by
  induction ops generalizing before with
  | nil =>
      cases Option.some.inj checked
      exact ⟨incoming, .nil incoming⟩
  | cons op ops ih =>
      obtain ⟨next, hs, hr⟩ := Option.bind_eq_some_iff.mp checked
      have nextBound := (step_live_le_peak hs).trans ((run_peak_mono hr).trans bound)
      obtain ⟨middle, stable⟩ := step_placement hs unique nextBound incoming
      obtain ⟨outgoing, rest⟩ := ih hr (step_unique unique hs) middle
      exact ⟨outgoing, .cons hs stable rest⟩

/-- For canonical initial ownership, the ledger peak is the exact homogeneous pool size. -/
theorem initial_pool_minimal {P : SysParams} {env : String → Nat} {ops : List SysOp}
    {inputs : List Key} {final : Ledger} (unique : Lifetimes.unique inputs = true)
    (checked : Lifetimes.run P env ops (initial inputs) = some final) (capacity : Nat) :
    (∃ incoming : Placement capacity (initial inputs),
      ∃ outgoing : Placement capacity final, Realizes P env capacity incoming ops outgoing) ↔
      final.peak ≤ capacity := by
  constructor
  · rintro ⟨incoming, outgoing, realized⟩
    have inputBound := placement_live_le incoming (initial_unique inputs unique)
    exact realized.peak_le (initial_unique inputs unique) (by simpa [initial] using! inputBound)
  · intro bound
    have inputBound := (initial_live_le_peak inputs).trans ((run_peak_mono checked).trans bound)
    obtain ⟨incoming⟩ := placement_exists capacity (initial inputs)
      (initial_unique inputs unique) inputBound
    obtain ⟨outgoing, realized⟩ :=
      run_realizes checked (initial_unique inputs unique) bound incoming
    exact ⟨incoming, outgoing, realized⟩

/-- The existing certificate suffices; ownership and capacity are not checked a second way. -/
theorem certificate_realizes {P : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {dataWidth : Nat} {program : SysProg}
    (certificate : VerifiedResources.Certificate P env supply factories dataWidth program) :
    ∃ incoming : Placement supply.qubits (initial (VerifiedResources.dataInputs dataWidth)),
      ∃ outgoing : Placement supply.qubits certificate.ledger,
        Realizes P env supply.qubits incoming certificate.ops outgoing :=
  (initial_pool_minimal (VerifiedResources.dataInputs_unique dataWidth) certificate.lifetime
    supply.qubits).mpr (MachineContract.check_qubit_bound _ _ _ _ _ certificate.capacity)

/-- Smaller candidate pools are possible exactly when they still meet the same attained peak. -/
theorem certificate_pool_minimal {P : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {dataWidth : Nat} {program : SysProg}
    (certificate : VerifiedResources.Certificate P env supply factories dataWidth program)
    (capacity : Nat) :
    (∃ incoming : Placement capacity (initial (VerifiedResources.dataInputs dataWidth)),
      ∃ outgoing : Placement capacity certificate.ledger,
        Realizes P env capacity incoming certificate.ops outgoing) ↔
      certificate.ledger.peak ≤ capacity :=
  initial_pool_minimal (VerifiedResources.dataInputs_unique dataWidth) certificate.lifetime capacity

#verify_clean liveKeys_card
#verify_clean placement_live_le
#verify_clean placement_exists
#verify_clean step_live_iff
#verify_clean step_open_fresh
#verify_clean step_released_absent
#verify_clean step_placement
#verify_clean opened_slot_not_retained
#verify_clean Realizes.run
#verify_clean Realizes.append
#verify_clean Realizes.split
#verify_clean Realizes.peak_le
#verify_clean run_realizes
#verify_clean initial_pool_minimal
#verify_clean certificate_realizes
#verify_clean certificate_pool_minimal

end FormalRV.QParamSpecSys.PoolRealization
