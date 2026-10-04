import FormalRV.Compile.Register.CursorLogicalLayout
import FormalRV.Compile.Register.PartialLogicalObservation
import FormalRV.Examples.CompilerExport.InventoryLayoutControls

/-! Sparse source ancillas and missing bindings have explicit generated semantics. Ten source
slots with only anc[0] and anc[9] bound require two active storage slots, not ten. -/
namespace FormalRV.CompilerArtifactTests.SparseCursorControls

open FormalRV.Compile
open InventoryLayoutControls

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def sparsePorts : PreparationExecution.Ports :=
  { addressing.ancilla := fun i ↦
      if i = 0 then some ("LogicalAncilla", 7, 0)
      else if i = 9 then some ("LogicalAncilla", 2, 0) else none }

theorem sparse_accepted :
    (CursorLogicalLayout.generate code 0 10 inventory sparsePorts).isOk = true := by decide +kernel

def receipt := (CursorLogicalLayout.generate code 0 10 inventory sparsePorts).toOption.get
  (by decide +kernel)

theorem exact_support : (PartialLogicalLayout.support receipt.mapping).map Fin.val = [0, 9] := by
  decide +kernel

theorem holes_stay_unbound : receipt.mapping 4 = none := by decide +kernel

theorem sparse_uses_two_slots : (PartialLogicalLayout.support receipt.mapping).length = 2 := by
  decide +kernel

theorem dense_capacity_refused :
    (InventoryLogicalLayout.generate code 0 10 inventory sparsePorts).isSome = false := by
  decide +kernel

def badPorts : PreparationExecution.Ports :=
  { addressing.ancilla := fun i ↦
      if i = 9 then some ("LogicalAncilla", 99, 0) else sparsePorts.addressing.ancilla i }

theorem missing_bound_block_refused :
    (CursorLogicalLayout.generate code 0 10 inventory badPorts).isOk = false := by decide +kernel

def aliasPorts : PreparationExecution.Ports :=
  { addressing.ancilla := fun i ↦
      if i = 9 then some ("LogicalAncilla", 7, 0) else sparsePorts.addressing.ancilla i }

theorem aliased_active_ports_refused :
    (CursorLogicalLayout.generate code 0 10 inventory aliasPorts).isOk = false := by decide +kernel

theorem empty_support_accepted :
    (CursorLogicalLayout.generate code 0 10 inventory {}).isOk = true := by decide +kernel

noncomputable def full := BlockRegister.certificate GeneratedObservationControls.codeReceipt.block 3

theorem sparse_initial_recovers
    (ρ : Matrix (Fin (2 ^ (PartialLogicalLayout.support receipt.mapping).length))
      (Fin (2 ^ (PartialLogicalLayout.support receipt.mapping).length)) ℂ) :
    (PartialLogicalObservation.observation receipt.layout full).run
        (EncodingIsometry.encodeDensity (PartialLogicalObservation.initial receipt.layout full) ρ) =
      EncodingIsometry.encodeDensity (PartialLogicalObservation.inclusion receipt.mapping) ρ :=
  PartialLogicalObservation.initial_recovers receipt.layout full ρ

#verify_clean sparse_accepted
#verify_clean exact_support
#verify_clean holes_stay_unbound
#verify_clean sparse_uses_two_slots
#verify_clean dense_capacity_refused
#verify_clean missing_bound_block_refused
#verify_clean aliased_active_ports_refused
#verify_clean empty_support_accepted
#verify_clean sparse_initial_recovers

end FormalRV.CompilerArtifactTests.SparseCursorControls
