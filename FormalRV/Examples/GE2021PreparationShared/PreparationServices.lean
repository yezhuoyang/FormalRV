import FormalRV.Examples.GE2021PreparationShared.PreparationProtocolSource
import FormalRV.QParamSpecSys.Services.SequentialServiceContract
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveServiceGroups
import FormalRV.QParamSpecSys.Services.IterationResources

/-! All six service axes of the actual maintenance loop, composed from public extraction
reservations and exact decoder demands. Machine capacity is a universally quantified input.
The statements concern this maintenance subprogram; prefix allocation is a separate obligation. -/
namespace FormalRV.Examples.GE2021PreparationShared.PreparationServices
open FormalRV.System.SysProg QParamSpecSys Materialize MachineContract GadgetServices
open PreparationProtocol
open PreparationLoop (epoch)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev Group (globals : Bindings) := CertifiedGroup Input.timing (envOf globals) (VerifiedResources.factoryDemand [])

def roundGroup (globals : Bindings) (batch round : Nat) : Group globals :=
  ⟨PlacementContract.parent (epoch batch round), roundOps globals batch round,
    PlacementContract.services globals _ _ _ _ (PreparationLoop.borrowed_private_separate batch round)⟩

def decoderGroup (globals : Bindings) (batch : Nat) : Group globals :=
  PrimitiveServiceGroups.group Input.timing (envOf globals) (VerifiedResources.factoryDemand []) (decoder globals batch)

def decoderProfile : Profile := ⟨0, 0, 1, 182, 0, 0⟩

theorem decoder_weight (globals : Bindings) (batch : Nat) (legal : batch < 9) (axis : Axis) :
    weight Input.timing (envOf globals) axis (decoder globals batch) (VerifiedResources.factoryDemand []) =
      decoderProfile.capacity axis := by
  have bits : bandBits (envOf globals) (decoder globals batch).reads = 2184 := by
    rw [decoder_reads]
    change 0 + (decoderBand globals batch).lenOf (envOf globals) = _
    rw [decoder_width globals batch legal]
  have writes : (decoder globals batch).writes = [] := rfl
  have hold : opHoldNsAt Input.timing (envOf globals) (decoder globals batch).kind = 12000 := by
    rw [decoder_kind]; rfl
  cases axis <;>
    simp only [weight, decoder_kind, wGate, wMagicAt, wMagic, wDecodeAt, preparedQubits,
      VerifiedResources.factoryDemand, decoderProfile, Profile.capacity, Nat.add_zero]
  · rw [bits, writes]
    change ratePerUs (2184 + 0) 12000 = 182
    decide +kernel
  · change ratePerUs 0 12000 = 0
    decide +kernel

theorem decoder_interval (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    (decoderGroup globals batch).reservation.startNs = epoch batch 3 ∧
      (decoderGroup globals batch).reservation.finishNs = epoch (batch+1) 0 := by
  constructor
  · exact decoder_start globals batch legal
  · change (decoder globals batch).startAt.toNs (envOf globals) + 12000 = _
    rw [decoder_start globals batch legal]
    unfold epoch
    omega

def children (globals : Bindings) (batch : Nat) : List (Group globals) :=
  (List.range 3).map (roundGroup globals batch) ++ [decoderGroup globals batch]

def parent (batch : Nat) : Reservation := ⟨epoch batch 0, epoch (batch+1) 0, PlacementContract.profile⟩

theorem ordered (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    (children globals batch).Pairwise (fun a b ↦ a.reservation.finishNs ≤ b.reservation.startNs) := by
  rw [children, List.pairwise_append]
  refine ⟨IterationResources.ordered_groups _ 3 ?_, by simp, ?_⟩
  · intro i j later _
    change epoch batch i + 353800 ≤ epoch batch j
    unfold epoch
    omega
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi := List.mem_range.mp hi
    have same := List.mem_singleton.mp hb
    subst b
    rw [(decoder_interval globals batch legal).1]
    change epoch batch i + 353800 ≤ epoch batch 3
    unfold epoch
    omega

theorem contained (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    ∀ item ∈ children globals batch, (parent batch).startNs ≤ item.reservation.startNs ∧
      item.reservation.finishNs ≤ (parent batch).finishNs := by
  intro item member
  rcases List.mem_append.mp member with round | decode
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp round
    have hi := List.mem_range.mp hi
    change epoch batch 0 ≤ epoch batch i ∧ epoch batch i + 353800 ≤ epoch (batch+1) 0
    unfold epoch
    omega
  · have same := List.mem_singleton.mp decode
    subst item
    rw [(decoder_interval globals batch legal).1, (decoder_interval globals batch legal).2]
    change epoch batch 0 ≤ epoch batch 3 ∧ epoch (batch+1) 0 ≤ epoch (batch+1) 0
    unfold epoch
    omega

theorem fits (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    ∀ item ∈ children globals batch, ∀ axis,
      item.reservation.profile.capacity axis ≤ (parent batch).profile.capacity axis := by
  intro item member axis
  rcases List.mem_append.mp member with round | decode
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp round
    exact Nat.le_refl _
  · have same := List.mem_singleton.mp decode
    subst item
    rw [show (decoderGroup globals batch).reservation.profile.capacity axis =
      weight Input.timing (envOf globals) axis (decoder globals batch) (VerifiedResources.factoryDemand [])
      from PrimitiveServiceGroups.profile_capacity _ _ _ _ axis, decoder_weight globals batch legal axis]
    change decoderProfile.capacity axis ≤ PlacementContract.profile.capacity axis
    cases axis <;> decide +kernel

def batchGroup (globals : Bindings) (batch : Nat) (legal : batch < 9) : Group globals :=
  SequentialServiceContract.compose (children globals batch) (parent batch)
    (by dsimp [parent, epoch]; omega) (ordered globals batch legal)
    (contained globals batch legal) (fits globals batch legal)

theorem batch_ops (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    (batchGroup globals batch legal).ops = batchOps globals batch := by
  change (children globals batch).flatMap CertifiedGroup.ops = _
  simp only [children, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, roundGroup, decoderGroup, PrimitiveServiceGroups.group]
  rfl

-- Total indexing is only a proof convenience; legal source indices simplify to themselves.
def indexed (globals : Bindings) (batch : Nat) : Group globals :=
  batchGroup globals (batch % 9) (Nat.mod_lt _ (by decide))

theorem indexed_reservation (globals : Bindings) (batch : Nat) (legal : batch < 9) :
    (indexed globals batch).reservation = parent batch := by
  change parent (batch % 9) = parent batch
  rw [Nat.mod_eq_of_lt legal]

theorem exact_ops (globals : Bindings) :
    ((List.range 9).map (indexed globals)).flatMap CertifiedGroup.ops =
      PreparationProtocolSource.operations globals := by
  simp only [List.flatMap_map, PreparationProtocolSource.operations, PublicRecordIterations.operations]
  apply List.flatMap_congr
  intro i member
  rw [show (indexed globals i).ops = batchOps globals (i%9) from batch_ops globals _ _,
    Nat.mod_eq_of_lt (List.mem_range.mp member)]

theorem service_load (globals : Bindings) (supply : Supply)
    (room : ∀ axis, PlacementContract.profile.capacity axis ≤ capacity supply axis)
    (axis : Axis) (time : Nat) :
    Laws.loadAt (weight Input.timing (envOf globals) axis (extra := VerifiedResources.factoryDemand []))
      (traceWindows Input.timing (envOf globals) (PreparationProtocolSource.operations globals)) time ≤
        capacity supply axis := by
  apply admitted_load_bound ((List.range 9).map (indexed globals))
    (List.Perm.of_eq (exact_ops globals).symm) supply ?_ axis time
  intro service t
  apply sequential_load_bound _ (IterationResources.ordered_groups _ 9 ?_) service t
    (capacity supply service) ?_
  · intro i j later legal
    rw [indexed_reservation globals i (by omega), indexed_reservation globals j legal]
    dsimp [parent, epoch]
    omega
  · intro group member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    rw [indexed_reservation globals i (List.mem_range.mp hi)]
    exact room service

theorem fixed_machine (globals : Bindings) (axis : Axis) (time : Nat) :
    Laws.loadAt (weight Input.timing (envOf globals) axis (extra := VerifiedResources.factoryDemand []))
      (traceWindows Input.timing (envOf globals) (PreparationProtocolSource.operations globals)) time ≤
        capacity Input.supply axis :=
  service_load globals Input.supply (by intro service; cases service <;> decide +kernel) axis time

theorem upper (globals : Bindings) :
    TextResourceAudit.completionNs Input.timing (envOf globals)
      (PreparationProtocolSource.operations globals) ≤ 11396320 := by
  rw [← exact_ops globals]
  simp only [List.flatMap_map]
  apply IterationResources.completion (indexed globals) 9 11396320
  intro i legal
  rw [indexed_reservation globals i legal]
  dsimp [parent, epoch]
  omega

#verify_clean decoder_weight
#verify_clean decoder_interval
#verify_clean ordered
#verify_clean contained
#verify_clean fits
#verify_clean batchGroup
#verify_clean batch_ops
#verify_clean indexed_reservation
#verify_clean exact_ops
#verify_clean service_load
#verify_clean fixed_machine
#verify_clean upper
end FormalRV.Examples.GE2021PreparationShared.PreparationServices
