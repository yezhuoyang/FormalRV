import FormalRV.Examples.GE2021PreparationShared.PlacementMemory
import FormalRV.Examples.GE2021PreparationShared.AncillaProtocol
import FormalRV.QParamSpecSys.Public.PublicProtocolCoordinates

/-! The actual extraction helper's record and routing contract at every address and epoch.
All internal executions and effects are transported from the saved leaf. Only fresh public
record ranges, disjoint ownership, and service reservations remain caller obligations. -/
namespace FormalRV.Examples.GE2021PreparationShared.PlacementProtocol
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round
open Protocol PublicProtocolContract
open PlacementMemory (declaration)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

def after (data ancilla syndrome epoch : Nat) (separate : data + 729 ≤ ancilla) :=
  PublicProtocolCoordinates.state
    (BorrowedAncillaOperations.placement 729 data ancilla syndrome separate)
    epoch Resource.protocol_leaf.final

theorem run (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    Protocol.run Input.timing (envOf globals) (PlacementTemplate.ops globals data ancilla syndrome epoch)
      ⟨[], [], epoch⟩ = some (after data ancilla syndrome epoch separate) := by
  let ρ := BorrowedAncillaOperations.placement 729 data ancilla syndrome separate
  have moved := ResourceTransport.protocol_run ρ Input.timing
    (PlacementBounds.images data ancilla syndrome separate) (Protocol.initial [])
  have seed : Protocol.run Input.timing Resource.program.env LeafInput.leafOps (Protocol.initial []) =
      some Resource.protocol_leaf.final := Resource.protocol_leaf.run
  rw [seed] at moved
  change Protocol.run Input.timing Resource.program.env (PlacementTemplate.relocated data ancilla syndrome)
    (ResourceTransport.protocol ρ (Protocol.initial [])) = some (ResourceTransport.protocol ρ
      Resource.protocol_leaf.final) at moved
  have shifted := ClockTranslation.protocol_run Input.timing Resource.program.env epoch
    (PlacementTemplate.relocated data ancilla syndrome)
    (ResourceTransport.protocol ρ (Protocol.initial []))
  rw [moved] at shifted
  have initialEq : ClockTranslation.protocol epoch (ResourceTransport.protocol ρ (Protocol.initial [])) =
      (⟨[], [], epoch⟩ : State) := by
    simp [ClockTranslation.protocol, ResourceTransport.protocol, Protocol.initial]
  rw [initialEq] at shifted
  simp only [Option.map_some] at shifted
  have normalized := IdentityTransport.protocol_run OperandNormalization.identity Input.timing
    (OperandNormalization.images Resource.program.env (PlacementTemplate.ops globals data ancilla syndrome epoch))
    (⟨[], [], epoch⟩ : State)
  rw [OperandNormalization.protocol, PlacementTemplate.normalized] at normalized
  change Protocol.run Input.timing Resource.program.env (PlacementTemplate.reference data ancilla syndrome epoch)
    ⟨[], [], epoch⟩ = some (after data ancilla syndrome epoch separate) at shifted
  rw [shifted] at normalized
  simp only [Option.map_some, OperandNormalization.protocol] at normalized
  have inScope := IdentityTransport.protocol_run OperandNormalization.identity Input.timing
    (ClosedOperationEnvironment.images Resource.program.env (envOf globals)
      (PlacementTemplate.ops globals data ancilla syndrome epoch)
      (PlacementContract.closed globals data ancilla syndrome epoch)) (⟨[], [], epoch⟩ : State)
  rw [OperandNormalization.protocol, normalized] at inScope
  simpa only [Option.map_some, OperandNormalization.protocol] using inScope

theorem outputs_range (env : String → Nat) (data ancilla syndrome : Nat) :
    outputs (declaration data ancilla syndrome) env =
      (List.range 728).map (fun i ↦ (CReg.syndrome, syndrome + i)) := by
  change recordKeys env [⟨.lit syndrome, .lit (syndrome + 727), .syndrome⟩] = _
  simp only [recordKeys, List.flatMap_cons, List.flatMap_nil, List.append_nil, bandKeys,
    RecordBand.lenOf, nexpr_eval]
  congr 2
  omega

theorem wellFormed (env : String → Nat) (data ancilla syndrome : Nat) :
    WellFormed (declaration data ancilla syndrome) env := by
  refine ⟨List.nodup_nil, ?_, List.disjoint_nil_left _,
    (show ([] : List RecordKey) ⊆ [] from List.Subset.refl _),
    (show ([] : List RecordKey) ⊆ _ from List.nil_subset _),
    List.Subset.refl _, ?_, List.disjoint_nil_right _⟩
  · rw [outputs_range]
    exact List.nodup_range.map (by intro i j h; exact Nat.add_left_cancel (congrArg Prod.snd h))
  · change ∀ key ∈ outputs (declaration data ancilla syndrome) env, key.1 = .syndrome
    rw [outputs_range]
    intro key member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl

theorem seed_records : AncillaProtocol.after.records = Resource.protocol_leaf.final.records := by
  have identity : ResourceTransport.record AncillaLeaf.placement = id := by
    funext item
    cases item
    rfl
  change (Resource.protocol_leaf.final.records.map _) = _
  rw [identity, List.map_id]

theorem returned (env : String → Nat) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    Return (declaration data ancilla syndrome) env (epoch + 353800)
      ⟨[], [], epoch⟩ (after data ancilla syndrome epoch separate) := by
  let ρ := BorrowedAncillaOperations.placement 729 data ancilla syndrome separate
  have writes : outputs (declaration data ancilla syndrome) env =
      (outputs AncillaBoundary.declaration AncillaLeaf.env).map ρ.classical := by
    rw [outputs_range]
    change _ = ((List.range 728).map (fun i ↦ (CReg.syndrome, i))).map ρ.classical
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro i _
    change (CReg.syndrome, syndrome + i) = (CReg.syndrome, i + syndrome)
    rw [Nat.add_comm]
  have saved := PublicProtocolCoordinates.returned ρ epoch AncillaProtocol.returned
    (actual := declaration data ancilla syndrome) (toEnv := env) (by rfl) writes (by rfl) writes
  have actual := saved.transport (actualBefore := ⟨[], [], epoch⟩)
    (actualAfter := after data ancilla syndrome epoch separate) rfl (by
      rw [PublicProtocolCoordinates.records, seed_records]
      rfl) rfl
  simpa only [Nat.add_comm 353800 epoch] using actual

theorem seed_no_decoding : LeafInput.leafOps.flatMap (decodedBy Resource.program.env) = [] := by
  have seed : Input.operations.flatMap (decodedBy AncillaLeaf.env) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro key member
    have impossible := AncillaProtocol.decodes.mem_iff.mp (List.mem_eraseDups.mpr member)
    exact List.not_mem_nil impossible
  have transported := PublicProtocolCoordinates.decoded_images AncillaLeaf.placement AncillaLeaf.images
  rw [seed] at transported
  exact List.map_eq_nil_iff.mp transported.symm

theorem decodes (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    ((PlacementTemplate.ops globals data ancilla syndrome epoch).flatMap
      (decodedBy (envOf globals))).eraseDups.Perm
        (recordKeys (envOf globals) (declaration data ancilla syndrome).decodes) := by
  have closed := PublicProtocolCoordinates.decoded_images OperandNormalization.identity.resource
    (IdentityTransport.resource_images (ClosedOperationEnvironment.images Resource.program.env (envOf globals)
      (PlacementTemplate.ops globals data ancilla syndrome epoch)
      (PlacementContract.closed globals data ancilla syndrome epoch)))
  have normalized := PublicProtocolCoordinates.decoded_images OperandNormalization.identity.resource
    (IdentityTransport.resource_images (OperandNormalization.images Resource.program.env
      (PlacementTemplate.ops globals data ancilla syndrome epoch)))
  rw [PlacementTemplate.normalized, PlacementTemplate.reference,
    PublicProtocolCoordinates.decoded_clock] at normalized
  have moved := PublicProtocolCoordinates.decoded_images
    (BorrowedAncillaOperations.placement 729 data ancilla syndrome separate)
    (PlacementBounds.images data ancilla syndrome separate)
  rw [seed_no_decoding, List.map_nil] at moved
  unfold PlacementTemplate.relocated at normalized
  rw [moved, List.map_nil] at normalized
  rw [normalized, List.map_nil] at closed
  rw [closed]
  exact List.Perm.refl []

def certificate (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    Certificate (declaration data ancilla syndrome) Input.timing (envOf globals)
      epoch (epoch + 353800) (PlacementTemplate.ops globals data ancilla syndrome epoch) :=
  PublicProtocolFromExecution.close (wellFormed _ _ _ _) rfl (decodes globals _ _ _ _ separate)
    (by intro empty; have count := PlacementTemplate.operation_count globals data ancilla syndrome epoch
        rw [empty] at count; cases count)
    (run globals _ _ _ _ separate) (returned _ _ _ _ _ separate)

theorem routing (globals : Bindings) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    PublicRoutingContract.Admitted Input.timing (envOf globals)
      ((PlacementTemplate.ops globals data ancilla syndrome epoch).map CallMemory.Action.primitive) :=
  PublicRoutingFromProtocol.admitted (run globals _ _ _ _ separate) rfl
    (PublicProtocolCoordinates.ordered (run globals _ _ _ _ separate))

theorem nonvacuous (globals : Bindings) (data ancilla syndrome epoch : Nat) :
    ∃ before, Entry (declaration data ancilla syndrome) (envOf globals) epoch before ∧
      before.routes = [] := (wellFormed _ _ _ _).entry_exists epoch

#verify_clean run
#verify_clean outputs_range
#verify_clean wellFormed
#verify_clean seed_records
#verify_clean returned
#verify_clean seed_no_decoding
#verify_clean decodes
#verify_clean certificate
#verify_clean routing
#verify_clean nonvacuous
end FormalRV.Examples.GE2021PreparationShared.PlacementProtocol
