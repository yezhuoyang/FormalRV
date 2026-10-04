import FormalRV.Examples.GE2021PreparationShared.AncillaBoundary
import FormalRV.QParamSpecSys.Public.PublicProtocolFromExecution
import FormalRV.QParamSpecSys.Decode.ProtocolDecoderAssembly
import FormalRV.QParamSpecSys.Certificate.OperationListChecks

/-! The helper promises exactly 728 fresh pending syndrome records. Its public contract is
uniform over caller history and incoming routes; the enclosing caller must decode the outputs.
The saved extraction execution is transported, never rerun by this public-boundary proof. -/
namespace FormalRV.Examples.GE2021PreparationShared.AncillaProtocol
open FormalRV.System.SysProg QParamSpecSys GE2021Round
open AncillaLeaf (env placement)
open AncillaBoundary (declaration)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

def after := ResourceTransport.protocol placement Resource.protocol_leaf.final

theorem wellFormed : PublicProtocolContract.WellFormed declaration env := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ([] : List Protocol.RecordKey).Nodup
    exact List.nodup_nil
  · change ((List.range 728).map (fun i ↦ (CReg.syndrome, i))).Nodup
    exact List.nodup_range.map (fun _ _ equal ↦ congrArg Prod.snd equal)
  · change List.Disjoint [] _
    exact List.disjoint_nil_left _
  · change ([] : List Protocol.RecordKey) ⊆ []
    exact List.Subset.refl _
  · change ([] : List Protocol.RecordKey) ⊆ _
    simp
  · exact List.Subset.refl _
  · change ∀ key ∈ (List.range 728).map (fun i ↦ (CReg.syndrome, i)), key.1 = .syndrome
    intro key member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl
  · change List.Disjoint _ []
    exact List.disjoint_nil_right _

run_cmd do
  IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-ancilla-protocol-stage.txt"
    "well-formed interface checked\n"

theorem decodes : ((Input.operations.flatMap (PublicProtocolContract.decodedBy env)).eraseDups).Perm
    (Protocol.recordKeys env declaration.decodes) := by
  have checked : Input.operations.all (fun op ↦
      (PublicProtocolContract.decodedBy env op).isEmpty) = true := by sys_check_operations
  have none : Input.operations.flatMap (PublicProtocolContract.decodedBy env) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro key member
    obtain ⟨op, present, touched⟩ := List.mem_flatMap.mp member
    have empty := List.isEmpty_iff.mp (List.all_eq_true.mp checked op present)
    simp only [empty, List.not_mem_nil] at touched
  rw [none]
  exact List.Perm.refl []

run_cmd do
  IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-ancilla-protocol-stage.txt"
    "decoding effects checked\n"

theorem returned : PublicProtocolContract.Return declaration env 353800
    (Protocol.initial []) after := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide +kernel⟩
  · have covered := ProtocolDecoderAssembly.record_range after.records .syndrome 0 728
      (ProtocolSSA.run_unique AncillaLeaf.protocol (by simp [Protocol.initial]))
      (by decide +kernel) (by
        have checked : after.records.all (fun record ↦ decide
            (record.key.1 = .syndrome ∧ 0 ≤ record.key.2 ∧ record.key.2 < 0 + 728)) = true := by
          decide +kernel
        exact fun record member ↦ of_decide_eq_true (List.all_eq_true.mp checked record member))
    exact covered
  · have checked : after.records.all (fun record ↦ decide (record.readyAt ≤ 353800)) = true := by
      decide +kernel
    exact fun record member ↦ of_decide_eq_true (List.all_eq_true.mp checked record member)
  · change ∀ key ∈ ([] : List Protocol.RecordKey), _
    simp
  · change ∀ record ∈ ([] : List Protocol.Record), _
    simp
  · have checked : after.records.all (fun record ↦ decide
        (record.key.1 = .syndrome ∧ record.decodedAt = none)) = true := by decide +kernel
    intro record member produced
    exact ⟨fun _ ↦ produced,
      fun _ ↦ of_decide_eq_true (List.all_eq_true.mp checked record member)⟩

run_cmd do
  IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-ancilla-protocol-stage.txt"
    "return interface checked\n"

theorem coverage : ∀ op ∈ Input.operations,
    ProtocolFraming.traffic env op ⊆ PublicProtocolContract.footprint declaration env := by
  intro op member key touched
  exact returned.keys.mem_iff.mp
    (PublicProtocolFromExecution.traffic_retained AncillaLeaf.protocol op member touched)

def certificate : PublicProtocolContract.Certificate declaration Input.timing env
    0 353800 Input.operations :=
  PublicProtocolFromExecution.close wellFormed (by rfl) decodes
    (by intro empty; have count := Input.operation_count; rw [empty] at count; cases count)
    AncillaLeaf.protocol returned

theorem nonvacuous : ∃ before, PublicProtocolContract.Entry declaration env 0 before ∧
    before.routes = [] := wellFormed.entry_exists 0

theorem pending : Protocol.complete after = false ∧ after.records.length = 728 := by
  decide +kernel

#verify_clean wellFormed
#verify_clean coverage
#verify_clean decodes
#verify_clean returned
#verify_clean certificate
#verify_clean nonvacuous
#verify_clean pending
end FormalRV.Examples.GE2021PreparationShared.AncillaProtocol
