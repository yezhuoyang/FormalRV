import FormalRV.QParamSpecSys.Public.PublicProtocolContract
import FormalRV.QParamSpecSys.Composition.ResourceTransport
import FormalRV.QParamSpecSys.Composition.ClockTranslation

/-! Transport public record effects together with a saved execution. These rules preserve
ready times, decoded status and exact record identities. A caller never rechecks a callee's
instructions to move its contract to a fresh address range and entry time. -/
namespace FormalRV.QParamSpecSys.PublicProtocolCoordinates
open FormalRV.System.SysProg Protocol PublicProtocolContract
set_option autoImplicit false

def record (ρ : ResourceTransport.Renaming) (delta : Nat) (item : Record) :=
  ClockTranslation.record delta (ResourceTransport.record ρ item)

def state (ρ : ResourceTransport.Renaming) (delta : Nat) (before : State) :=
  ClockTranslation.protocol delta (ResourceTransport.protocol ρ before)

theorem records (ρ : ResourceTransport.Renaming) (delta : Nat) (before : State) :
    (state ρ delta before).records = before.records.map (record ρ delta) := by
  simp only [state, ClockTranslation.protocol, ResourceTransport.protocol, List.map_map]
  rfl

theorem keys (ρ : ResourceTransport.Renaming) (delta : Nat) (before : State) :
    ((state ρ delta before).records.map Record.key) =
      (before.records.map Record.key).map ρ.classical := by
  rw [records]
  simp only [List.map_map]
  rfl

/-- Public postconditions transport as a whole, including decoded and pending records. -/
theorem returned (ρ : ResourceTransport.Renaming) (delta : Nat)
    {original actual : GadgetInterfaceSpec.Declaration} {fromEnv toEnv : String → Nat}
    {finish : Nat} {before after : State}
    (saved : Return original fromEnv finish before after)
    (reads : inputs actual toEnv = (inputs original fromEnv).map ρ.classical)
    (writes : outputs actual toEnv = (outputs original fromEnv).map ρ.classical)
    (decodes : recordKeys toEnv actual.decodes =
      (recordKeys fromEnv original.decodes).map ρ.classical)
    (pending : recordKeys toEnv actual.pending =
      (recordKeys fromEnv original.pending).map ρ.classical) :
    Return actual toEnv (finish + delta) (state ρ delta before) (state ρ delta after) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, Nat.add_le_add_right saved.clock delta⟩
  · rw [keys, footprint, reads, writes, ← List.map_append]
    exact saved.keys.map ρ.classical
  · intro item member
    rw [records] at member
    obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
    exact Nat.add_le_add_right (saved.ready old present) delta
  · intro key member
    rw [decodes] at member
    obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
    rw [state, ClockTranslation.frame_ready, ResourceTransport.frame_ready]
    exact saved.decoded old present
  · intro item member untouched
    rw [records] at member ⊢
    obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
    apply List.mem_map.mpr
    refine ⟨old, saved.unchanged old present ?_, rfl⟩
    intro decoded
    apply untouched
    rw [decodes]
    exact List.mem_map.mpr ⟨old.key, decoded, rfl⟩
  · intro item member produced
    rw [records] at member
    obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
    have originalOutput : old.key ∈ outputs original fromEnv := by
      rw [writes] at produced
      change ρ.classical old.key ∈ _ at produced
      simpa only [List.mem_map, ResourceTransport.classical_equal, exists_eq_right] using produced
    have effect := saved.pending old present originalOutput
    rw [pending]
    change ((ρ.classical old.key).1 = .syndrome ∧ old.decodedAt.map (· + delta) = none ↔
      ρ.classical old.key ∈ _)
    simpa only [ρ.classical_register, Option.map_eq_none_iff, List.mem_map,
      ResourceTransport.classical_equal, exists_eq_right] using effect

theorem decodedBy_image (ρ : ResourceTransport.Renaming) {fromEnv toEnv : String → Nat}
    {source target : SysOp} (image : ResourceTransport.OpImage ρ fromEnv toEnv source target) :
    decodedBy toEnv target = (decodedBy fromEnv source).map ρ.classical := by
  cases kind : source.kind <;> simp only [decodedBy, image.kind, kind, List.map_nil]
  all_goals exact image.reads

theorem decoded_images (ρ : ResourceTransport.Renaming) {fromEnv toEnv : String → Nat}
    {sources targets : List SysOp}
    (images : List.Forall₂ (ResourceTransport.OpImage ρ fromEnv toEnv) sources targets) :
    targets.flatMap (decodedBy toEnv) = (sources.flatMap (decodedBy fromEnv)).map ρ.classical := by
  induction images with
  | nil => rfl
  | cons image tail ih =>
    simp only [List.flatMap_cons, decodedBy_image ρ image, ih, List.map_append]

theorem decoded_clock (env : String → Nat) (delta : Nat) (ops : List SysOp) :
    (ops.map (ClockTranslation.operation env delta)).flatMap (decodedBy env) =
      ops.flatMap (decodedBy env) := by
  rw [List.flatMap_map]
  apply congrArg (fun f ↦ ops.flatMap f)
  funext op
  cases op.kind <;> rfl

/-- The canonical execution already checks monotonically increasing issue times. -/
theorem chronological {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : State} (saved : Protocol.Execution timing env before ops after) :
    ops.Pairwise (fun a b ↦ a.startAt.toNs env ≤ b.startAt.toNs env) ∧
      ∀ op ∈ ops, before.lastStart ≤ op.startAt.toNs env := by
  induction saved with
  | nil before => simp
  | @cons before after op rest valid tail ih =>
    have clock : before.lastStart ≤ op.startAt.toNs env := by
      simp only [Protocol.validStep, Bool.and_eq_true, decide_eq_true_eq] at valid
      exact valid.2
    have later : ∀ next ∈ rest, op.startAt.toNs env ≤ next.startAt.toNs env := ih.2
    refine ⟨List.pairwise_cons.mpr ⟨later, ih.1⟩, ?_⟩
    intro next member
    rcases List.mem_cons.mp member with rfl | inRest
    · exact clock
    · exact clock.trans (later next inRest)

theorem ordered {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {before after : State} (ran : run timing env ops before = some after) :
    CallLifetimeContract.ordered env ops = ops := by
  rw [CallLifetimeContract.ordered, StableSort.byTime_eq]
  exact List.Pairwise.insertionSort_eq (chronological (Protocol.run_sound ran)).1

#verify_clean records
#verify_clean keys
#verify_clean returned
#verify_clean decodedBy_image
#verify_clean decoded_images
#verify_clean decoded_clock
#verify_clean chronological
#verify_clean ordered
end FormalRV.QParamSpecSys.PublicProtocolCoordinates
