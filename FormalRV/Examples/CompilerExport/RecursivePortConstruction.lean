import FormalRV.Examples.CompilerExport.RecursivePortPreservationChecks
import FormalRV.Compile.FileCertificate.ConstructedTraversal

/-! Build both receipts, all allocation checks and returned bindings from the complete native
export for depths 0–3. These finite checks are not universal compiler coverage. -/
namespace FormalRV.CompilerExportTests.RecursivePortConstruction

open FormalRV.Compile FormalRV.QParamPPM
open TranslationValidation
open RecursivePortPreservationFixture (source target)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def environment (n : Nat) : Environment := { vars := [("n", n)] }

def candidate (n : Nat) := ConstructedTraversal.certify source target (environment n)
  (n + 1) (8 * n + 32)

theorem constructed (n : Fin 4) : (candidate n).isSome = true := by
  revert n
  decide +kernel

def receipt (n : Fin 4) := (candidate n).get (constructed n)

theorem whole_file_scope (n : Fin 4) :
    DynamicFileScope.check source target (environment n)
      (SourceExecution.expand source.gadgets (n + 1)
        (CheckedExecution.sourceContext (environment n)) (source.progBody.getD .nop))
      (receipt n).emitted.tree = true := by
  revert n
  decide +kernel

theorem final_port_and_records (n : Fin 4) :
    ∀ c ∈ (receipt n).sourceReceipt.after,
      c.addressing.ancilla 7 = some ("LogicalAncilla", 0, 0) ∧
      c.reserved = 1 ∧
      c.records.lookup .c 0 = some (6 * (n : Nat) + 4, 6 * (n : Nat) + 6) ∧
      c.records.lookup .c 1 = some (6 * (n : Nat) + 10, 6 * (n : Nat) + 12) := by
  revert n
  decide +kernel

def overlapping : Protocol :=
  let p := RecursivePortPreservationChecks.measured
  { p with
    allocatedData := ⟨.lit 0, .lit 1⟩
    preparedData := ⟨.lit 0, .lit 1⟩
    allocatedChecks := ⟨.lit 1, .lit 7⟩
    merged := { p.merged with manc := ⟨.lit 0, .lit 1⟩, mcheckAnc := ⟨.lit 1, .lit 7⟩ }
    extraction := { p.extraction with eanc := some ⟨.lit 7, .lit 31⟩ } }

/-- Local protocol validity alone does not certify inter-operation physical allocation. -/
theorem overlap_still_locally_valid :
    overlapping.check target.codes[0] target.mergedDecls (environment 0) = true := by
  decide +kernel

def firstMeasurement : Protocol :=
  ((readPrefix target.gadgets[0].gbody.spine).get (by decide +kernel)).1

theorem overlap_allocation_rejected : DynamicFileScope.checkBands 62
    (DynamicFileScope.collect [.measurement (environment 0) firstMeasurement,
      .measurement (environment 0) overlapping]).physical = false := by decide +kernel

def wrongPort : Protocol :=
  let p := RecursivePortPreservationChecks.measured
  let factors := p.target.map (fun f ↦ { f with patch := .lit 1 })
  { p with
    target := factors
    split := { p.split with yields := factors }
    extraction := { p.extraction with eparents := some factors } }

theorem wrong_port_locally_valid :
    wrongPort.check target.codes[0] target.mergedDecls (environment 0) = true := by
  decide +kernel

def finalCheck (p : Protocol) := PreparationMatch.checkAtom target.codes[0] target.mergedDecls
  ((RecursivePortPreservationChecks.initial.write true .c 0 (4, 6)).matching)
  (.leaf (CheckedExecution.sourceContext (environment 0))
    (match source.progBody with | some (.app _ (.app _ last)) => last | _ => .nop))
  (.measurement (environment 0) p)

theorem final_measurement_matches :
    (finalCheck RecursivePortPreservationChecks.measured).isSome = true := by decide +kernel

theorem wrong_port_rejected : (finalCheck wrongPort).isSome = false := by decide +kernel

def wrongPlus : Protocol :=
  { RecursivePortPreservationChecks.measured with preparedData := ⟨.lit 0, .lit 1⟩ }

theorem wrong_plus_rejected : (finalCheck wrongPlus).isSome = false := by decide +kernel

/-- The emitted allocation derivation is computed along with the source history. -/
theorem allocations_constructed (n : Fin 4) :
    (ConstructedTraversal.certifyAllocated source target (environment n)
      (n + 1) (8 * n + 32) {}).isSome = true := by
  revert n
  decide +kernel

theorem overlapping_derivation_rejected :
    (ReservationProducer.certify {} (.seq
      (.atom (.measurement (environment 0) firstMeasurement))
      (.atom (.measurement (environment 0) overlapping)))).isSome = false := by
  decide +kernel

theorem guarded_reservation_preserved :
    (ReservationProducer.certify {} (.seq
      (.guard [(0, 1)] (.atom (.measurement (environment 0) firstMeasurement)))
      (.atom (.measurement (environment 0) overlapping)))).isSome = false := by
  decide +kernel

#verify_clean allocations_constructed
#verify_clean overlapping_derivation_rejected
#verify_clean guarded_reservation_preserved
#verify_clean constructed
#verify_clean whole_file_scope
#verify_clean final_port_and_records
#verify_clean overlap_still_locally_valid
#verify_clean overlap_allocation_rejected
#verify_clean final_measurement_matches
#verify_clean wrong_port_locally_valid
#verify_clean wrong_port_rejected
#verify_clean wrong_plus_rejected

end FormalRV.CompilerExportTests.RecursivePortConstruction
