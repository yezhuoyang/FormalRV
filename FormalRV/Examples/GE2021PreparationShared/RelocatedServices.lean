import FormalRV.Examples.GE2021PreparationShared.RelocatedBlock
import FormalRV.QParamSpecSys.SourceAssembly.PrimitiveReservationTransport

/-! Address parameters preserve all six whole-call service reservations. This proof compares
only the immediate caller reservations and reuses the saved admission of the preparation. -/
namespace FormalRV.Examples.GE2021PreparationShared.RelocatedServices
open FormalRV.System.SysProg QParamSpecSys Materialize GadgetServices
open EncoderInput (env)
open RelocatedSource RelocatedBlock
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

abbrev Group := CertifiedGroup Input.timing (envOf []) (VerifiedResources.factoryDemand [])
def reservations (groups : List Group) := groups.map CertifiedGroup.reservation

theorem primitive (abase sbase : Nat) (old actual : List SysOp)
    (same : actual.map (OperandNormalization.operation env) =
      old.map (RelocatedOperations.move abase sbase)) :
    reservations (PrimitiveServiceGroups.groups Input.timing (envOf [])
      (VerifiedResources.factoryDemand []) actual) =
    reservations (PrimitiveServiceGroups.groups Input.timing (envOf [])
      (VerifiedResources.factoryDemand []) old) := by
  have aligned : actual.map (OperandNormalization.operation (envOf [])) =
      old.map (RelocatedOperations.move abase sbase) := same
  have normalized := congrArg
    (List.map (PrimitiveServiceGroups.reservation Input.timing (envOf [])
      (VerifiedResources.factoryDemand []))) aligned
  simp only [List.map_map, Function.comp_def,
    PrimitiveReservationTransport.normalized] at normalized
  change actual.map (PrimitiveServiceGroups.reservation Input.timing (envOf [])
    (VerifiedResources.factoryDemand [])) = _ at normalized
  simp only [reservations, PrimitiveServiceGroups.groups, List.map_map, Function.comp_def,
    PrimitiveServiceGroups.group]
  rw [normalized]
  apply List.map_congr_left
  intro op _
  exact PrimitiveReservationTransport.image
    (RegisterOffset.image env (RetainedRelocation.quantum abase)
      (RetainedRelocation.classical sbase) op) Input.timing []

theorem round (abase sbase batch i : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    reservations (roundFamily abase sbase batch active fresh i).groups =
      reservations (PreparationMemory.roundFamily [] [] batch (by rfl) i).groups := by
  change [PlacementContract.parent (1073400*batch+i*353800+1735720)] = _
  rfl

theorem batch (abase sbase index : Nat) (active : List String) (legal : index < 9)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    reservations (batchBlock abase sbase index active fresh).groups =
      reservations (PreparationMemory.batchBlock [] [] index (by rfl)).groups := by
  have count := PreparationLoop.trip_count
    (envOf ([("rv_maint_decode", index)] ++ bindings abase sbase)) legal
  have original := PreparationLoop.trip_count (envOf [("rv_maint_decode", index)]) legal
  change reservations ((SourceLoopAssembly.collect (roundFamily abase sbase index active fresh)
    (List.range (PreparationLoop.rounds.eval
      (envOf ([("rv_maint_decode", index)] ++ bindings abase sbase)) - 0))).groups ++
      PrimitiveServiceGroups.groups Input.timing (envOf []) (VerifiedResources.factoryDemand [])
        [decoder abase sbase index]) =
    reservations ((SourceLoopAssembly.collect (PreparationMemory.roundFamily [] [] index (by rfl))
      (List.range (PreparationLoop.rounds.eval (envOf [("rv_maint_decode", index)]) - 0))).groups ++
        [PreparationServices.decoderGroup [] index])
  rw [count, original, Nat.sub_zero, SourceLoopAssembly.collect_groups,
    SourceLoopAssembly.collect_groups]
  simp only [reservations, List.map_append, List.map_flatMap]
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro i _
    exact round abase sbase index i active fresh
  · exact primitive abase sbase [PreparationProtocol.decoder [] index] [decoder abase sbase index]
      (congrArg List.singleton (RelocatedOperations.decode abase sbase index))

theorem maintenance (abase sbase : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    reservations (RelocatedBlock.maintenance abase sbase active fresh).groups =
      reservations (PreparationMemory.block [] [] (by rfl)).groups := by
  change reservations (SourceLoopAssembly.collect (outerFamily abase sbase active fresh)
    (List.range 9)).groups = reservations
      (SourceLoopAssembly.collect (PreparationMemory.outerFamily [] [] (by rfl))
        (List.range 9)).groups
  rw [SourceLoopAssembly.collect_groups, SourceLoopAssembly.collect_groups]
  simp only [reservations, List.map_flatMap]
  apply List.flatMap_congr
  intro i member
  exact batch abase sbase i active (List.mem_range.mp member) fresh

theorem reservations_eq (abase sbase : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    reservations (block abase sbase active fresh).groups =
      reservations (RetainedPreparation.block [] (by rfl)).groups := by
  change reservations (PrimitiveServiceGroups.groups Input.timing (envOf [])
    (VerifiedResources.factoryDemand []) (allocationOps abase sbase) ++
      (PrimitiveServiceGroups.groups Input.timing (envOf []) (VerifiedResources.factoryDemand [])
        ((EncoderInput.operations.map RelocationInput.operation).map
          (instantiateOp (bindings abase sbase) 0)) ++
            (RelocatedBlock.maintenance abase sbase active fresh).groups)) =
    reservations (PrimitiveServiceGroups.groups Input.timing (envOf [])
      (VerifiedResources.factoryDemand [])
      AllocationLoop.operations ++ (PrimitiveServiceGroups.groups Input.timing (envOf [])
        (VerifiedResources.factoryDemand []) (EncoderInput.operations.map (instantiateOp [] 0)) ++
          (PreparationMemory.block [] [] (by rfl)).groups))
  rw [WholeSource.normalized]
  simp only [reservations, List.map_append]
  apply congrArg₂ List.append
  · exact primitive abase sbase _ _ (RelocatedOperations.allocation abase sbase)
  · apply congrArg₂ List.append
    · simpa only [List.map_map, Function.comp_def, encoderOps] using
        primitive abase sbase _ _ (RelocatedOperations.encoder abase sbase)
    · exact maintenance abase sbase active fresh

theorem parent_equivalence (left right : List Group) (same : reservations left = reservations right)
    (parent : Reservation) :
    ReservationAdmission.parentFits left parent = ReservationAdmission.parentFits right parent := by
  let check (items : List Reservation) :=
    decide (parent.startNs ≤ parent.finishNs) &&
      items.all (fun item ↦ decide
        (parent.startNs ≤ item.startNs ∧ item.finishNs ≤ parent.finishNs)) &&
      items.all (fun anchor ↦ MachineContract.Axis.all.all (fun axis ↦
        decide ((items.map (fun item ↦ item.load axis anchor.startNs)).sum ≤
          parent.profile.capacity axis)))
  simpa only [check, reservations, List.all_map, List.map_map, Function.comp_def,
    ReservationAdmission.parentFits, ReservationAdmission.fits, GadgetServices.load]
    using congrArg check same

theorem admitted (abase sbase : Nat) (active : List String)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    ReservationAdmission.parentFits (block abase sbase active fresh).groups
      RetainedServices.parent = true := by
  exact (parent_equivalence _ _ (reservations_eq abase sbase active fresh)
    RetainedServices.parent).trans RetainedServices.admitted

#verify_clean primitive
#verify_clean round
#verify_clean batch
#verify_clean maintenance
#verify_clean reservations_eq
#verify_clean parent_equivalence
#verify_clean admitted
end FormalRV.Examples.GE2021PreparationShared.RelocatedServices
