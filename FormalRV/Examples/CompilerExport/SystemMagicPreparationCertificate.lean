import FormalRV.Compile.System.Protocol.SystemMagicPreparation
import FormalRV.Examples.CompilerExport.SystemMagicSource
import FormalRV.Examples.CompilerExport.SystemResourceCertificate

/-!
Bind the exact exported QEC preparation pair to operations 61 and 62 of the existing 06 artifact.
The logical band is [0,1); the physical output is the nine ordered ancillas [8,16]. The explicit
code comes from the same export, never from the output width. The following two releases remain
in the exact unconsumed system suffix and in the original resource certificate.

This is a scoped QEC-to-system delivery witness and factory-resource binding. It proves no
injection, QPPM correspondence, whole-program source association, or encoded factory-state
correctness. Mutated region controls below are reader controls, not resource certificates.
-/

namespace FormalRV.Examples.CompilerExport.SystemMagicPreparationCertificate

open FormalRV.Compile
open FormalRV.Compile.SystemMagicPreparation
open FormalRV.QParamSpecSys
open FormalRV.QParamQEC.Syntax
open FormalRV.System.SysProg (SysOp Site Time)

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

abbrev code := SystemCode.sourceCode
abbrev source := SystemMagicSource.source
abbrev operationStart := SystemMagicSource.prefixOperationCount
abbrev ops := SystemResourceCertificate.certificate.ops
abbrev env := SystemResourceCertificate.env

def qecEnv : TranslationValidation.Environment := {}

def witness : QecPreparationWitness code qecEnv env source ops 0 operationStart :=
  (read code qecEnv env source ops 0 operationStart).get (by decide +kernel)

theorem actual_read : read code qecEnv env source ops 0 operationStart = some witness :=
  (Option.some_get _).symm

theorem actual_code_and_source : code.n = 9 ∧ code.k = 1 ∧
    CodeInterpretation.checkCode code = true ∧ witness.species = .tState ∧
    qecEnv.eval witness.band.lo = 0 ∧ qecEnv.eval witness.band.hi = 1 ∧
    qecEnv.eval witness.count = 1 ∧ witness.sourceTail = [] := by decide +kernel

theorem whole_preparation_source :
    source.spine = sourcePair witness.species witness.count witness.band := by
  have split := source_split witness
  simpa only [List.take_zero, List.nil_append, actual_code_and_source.2.2.2.2.2.2.2,
    List.append_nil] using split

theorem actual_boundary : operationStart = 61 ∧ ops.length = 65 := by decide +kernel

theorem exact_system_split :
    ops = ops.take operationStart ++ [witness.allocation, witness.delivery] ++ witness.systemTail :=
  system_split witness

theorem actual_indexed_pair : ops[operationStart]? = some witness.allocation ∧
    ops[operationStart + 1]? = some witness.delivery := indexed_operations witness

theorem actual_species_and_count : witness.allocation.kind = .requestAncilla (.lit 9) ∧
    witness.delivery.kind = .requestMagic 0 ∧ witness.allocationCount.eval env = 9 := by
  decide +kernel

theorem full_physical_port :
    witness.port = (List.range 9).map (fun i ↦ (.anc, 8 + i)) ∧
    Lifetimes.allocationKeys env witness.allocation = witness.port ∧
    Lifetimes.keysOf env 1 witness.delivery.qubits = witness.port ∧
    witness.port.Nodup ∧ witness.port.length = 9 := by decide +kernel

theorem actual_times : Time.toNs env witness.allocation.startAt = 421 ∧
    Time.toNs env witness.delivery.startAt = 424 ∧
    Time.toNs env witness.delivery.startAt +
      opHoldNsAt SystemResourceCertificate.timing env witness.delivery.kind = 443 := by
  decide +kernel

theorem actual_workspace : Lifetimes.workspaceKeys env witness.delivery =
    (List.range 18).map (fun i ↦ (.anc, 17 + i)) := by decide +kernel

/-- The exact suffix contains workspace and output releases as distinct operations. -/
theorem separate_release_suffix : witness.systemTail.length = 2 ∧
    witness.systemTail.map (Lifetimes.releasedKeys env) =
      [(List.range 18).map (fun i ↦ (.anc, 17 + i)), witness.port] ∧
    witness.systemTail.map (fun op ↦ Time.toNs env op.startAt) = [443, 443] := by decide +kernel

theorem delivery_member : witness.delivery ∈ ops :=
  List.mem_of_getElem? actual_indexed_pair.2

/-- The existing certificate supplies the resource contract for this exact actual delivery. -/
theorem actual_factory_contract :
    ∃ factory, VerifiedResources.factoryFor SystemResourceCertificate.factories 0 = some factory ∧
      0 < factory.minimumLatencyNs ∧
      factory.minimumLatencyNs ≤
        opHoldNsAt SystemResourceCertificate.timing env witness.delivery.kind ∧
      (Lifetimes.keysOf env 1 witness.delivery.qubits).length = factory.outputQubits ∧
      factory.workspaceQubits ≤ (Lifetimes.workspaceKeys env witness.delivery).length ∧
      ∀ axis, VerifiedResources.factoryDemand SystemResourceCertificate.factories axis
        witness.delivery = factory.services.demand axis :=
  VerifiedResources.request_contract SystemResourceCertificate.certificate witness.delivery
    delivery_member 0 actual_species_and_count.2.1

private def accepts (selectedCode : CodeBlock) (qec : Prog) (instructions : List SysOp)
    (boundary : Nat := operationStart) : Bool :=
  (read selectedCode qecEnv env qec instructions 0 boundary).isSome

private def replaceDelivery (delivery : SysOp) : List SysOp :=
  ops.set (operationStart + 1) delivery

private def tSource (allocationBand deliveryBand : Band) (count : Nat) : Prog :=
  .seq (.stmt (.alloc .logical allocationBand))
    (.stmt (.magic .tState (.lit count) (some deliveryBand)))

private def unitBand : Band := ⟨.lit 0, .lit 1⟩

theorem missing_request_refused : accepts code source
    (replaceDelivery { witness.delivery with kind := .gate1q 0 }) = false := by decide +kernel

theorem wrong_species_refused : accepts code source
    (replaceDelivery { witness.delivery with kind := .requestMagic 1 }) = false := by decide +kernel

theorem wrong_boundary_refused : accepts code source ops (operationStart + 1) = false := by
  decide +kernel

theorem partial_port_refused : accepts code source (replaceDelivery { witness.delivery with
    qubits := [⟨.anc, .lit 8, some (.lit 15), none⟩] }) = false := by decide +kernel

theorem equal_width_other_port_refused : accepts code source
    (replaceDelivery { witness.delivery with
      qubits := [⟨.anc, .lit 9, some (.lit 17), none⟩] }) = false := by decide +kernel

theorem reversed_port_refused : accepts code source
    (replaceDelivery { witness.delivery with
      qubits := witness.port.reverse.map
        (fun key ↦ (⟨key.1, .lit key.2, none, none⟩ : Site)) }) = false := by decide +kernel

private def duplicateSites : List Site := List.replicate 9 ⟨.anc, .lit 8, some (.lit 8), none⟩

/-- Duplicate-key refusal is isolated from count and full-port checks in this control. -/
theorem duplicate_control_has_full_width :
    let allocation := { witness.allocation with qubits := duplicateSites }
    let delivery := { witness.delivery with qubits := duplicateSites }
    (Lifetimes.allocationKeys env allocation).length = 9 ∧
      Lifetimes.keysOf env 1 delivery.qubits = Lifetimes.allocationKeys env allocation ∧
      ¬(Lifetimes.allocationKeys env allocation).Nodup := by decide +kernel

theorem duplicate_port_refused : accepts code source
    ((ops.set operationStart { witness.allocation with qubits := duplicateSites }).set
      (operationStart + 1) { witness.delivery with qubits := duplicateSites }) = false := by
  decide +kernel

private def dataSites : List Site := [⟨.data, .lit 8, some (.lit 16), none⟩]

theorem data_port_refused : accepts code source
    ((ops.set operationStart { witness.allocation with qubits := dataSites }).set
      (operationStart + 1) { witness.delivery with qubits := dataSites }) = false := by
  decide +kernel

theorem wrong_allocation_count_refused : accepts code source
    (ops.set operationStart { witness.allocation with kind := .requestAncilla (.lit 8) }) = false :=
  by
  decide +kernel

theorem source_band_mismatch_refused :
    accepts code (tSource unitBand ⟨.lit 1, .lit 2⟩ 1) ops = false := by decide +kernel

theorem source_extent_refused :
    accepts code (tSource ⟨.lit 0, .lit 2⟩ ⟨.lit 0, .lit 2⟩ 1) ops = false := by decide +kernel

theorem source_delivery_count_refused :
    accepts code (tSource unitBand unitBand 2) ops = false := by decide +kernel

/-- Logical indices name the source port; they are not physical offsets in this scoped reader. -/
theorem logical_offset_is_independent :
    accepts code (tSource ⟨.lit 50, .lit 51⟩ ⟨.lit 50, .lit 51⟩ 1) ops = true := by decide +kernel

theorem invalid_code_refused :
    accepts { code with logZ := code.logX } source ops = false := by decide +kernel

theorem zero_width_code_refused : accepts { code with n := 0 } source ops = false := by
  decide +kernel

theorem multiple_logicals_refused : accepts { code with k := 2 } source ops = false := by
  decide +kernel

theorem adaptive_delivery_refused : accepts code source
    (replaceDelivery { witness.delivery with adaptive := true }) = false := by decide +kernel

private def cczSource : Prog :=
  .seq (.stmt (.alloc .logical ⟨.lit 0, .lit 3⟩))
    (.stmt (.magic .cczState (.lit 1) (some ⟨.lit 0, .lit 3⟩)))

private def cczAllocation : SysOp := { witness.allocation with
  kind := .requestAncilla (.lit 27), qubits := [⟨.anc, .lit 8, some (.lit 34), none⟩] }

private def cczDelivery : SysOp := { witness.delivery with
  kind := .requestMagic 1, qubits := [⟨.anc, .lit 8, some (.lit 34), none⟩],
  work := [⟨.anc, .lit 35, some (.lit 88), none⟩] }

/-- Synthetic reader control only: one joint CCZ output occupies three full encoded blocks. -/
theorem ccz_full_port_accepted :
    accepts code cczSource [cczAllocation, cczDelivery] 0 = true := by decide +kernel

theorem ccz_partial_port_refused : accepts code cczSource
    [cczAllocation, { cczDelivery with qubits := witness.delivery.qubits }] 0 = false := by
  decide +kernel

theorem ccz_wrong_species_refused : accepts code cczSource
    [cczAllocation, { cczDelivery with kind := .requestMagic 0 }] 0 = false := by decide +kernel

#verify_clean actual_read
#verify_clean actual_code_and_source
#verify_clean whole_preparation_source
#verify_clean actual_boundary
#verify_clean exact_system_split
#verify_clean actual_indexed_pair
#verify_clean actual_species_and_count
#verify_clean full_physical_port
#verify_clean actual_times
#verify_clean actual_workspace
#verify_clean separate_release_suffix
#verify_clean delivery_member
#verify_clean actual_factory_contract
#verify_clean missing_request_refused
#verify_clean wrong_species_refused
#verify_clean wrong_boundary_refused
#verify_clean partial_port_refused
#verify_clean equal_width_other_port_refused
#verify_clean reversed_port_refused
#verify_clean duplicate_control_has_full_width
#verify_clean duplicate_port_refused
#verify_clean data_port_refused
#verify_clean wrong_allocation_count_refused
#verify_clean source_band_mismatch_refused
#verify_clean source_extent_refused
#verify_clean source_delivery_count_refused
#verify_clean logical_offset_is_independent
#verify_clean invalid_code_refused
#verify_clean zero_width_code_refused
#verify_clean multiple_logicals_refused
#verify_clean adaptive_delivery_refused
#verify_clean ccz_full_port_accepted
#verify_clean ccz_partial_port_refused
#verify_clean ccz_wrong_species_refused

end FormalRV.Examples.CompilerExport.SystemMagicPreparationCertificate
