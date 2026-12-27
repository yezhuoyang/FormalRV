import FormalRV.Compile.Lowering.Walk.Hierarchical.HierarchicalStructure
import FormalRV.Compile.FileCertificate.PhysicalFileCoverage
import FormalRV.Compile.FileCertificate.FileQuantum

/-!
# Quantum certificate coverage of hierarchical file receipts

This module derives quantum certificate coverage from constructed hierarchical file receipts
(`FileReceipt.quantum_complete`), and `FileReceipt.common_quantum_complete` reaches the common sparse-capable
producer. Global header, scope, replay, decoding and initial logical layout are conclusions, not supplied
certificates. The remaining premises are local source bounds, code validity and virtual physical layout.
-/

namespace FormalRV.Compile.HierarchicalLowering

open TranslationValidation
open AddressedPauliMatrix
open LocalLowering (InputHeader)

theorem FileReceipt.quantum_complete
    (receipt : FileReceipt cfg env source width result fuel) (input : InputHeader cfg source env)
    (body : source.progBody = some program) (size : source.progQubits = some declared)
    (indexed : declared.eval env.vars env.arrays = env.eval width)
    (empty : env.ancilla = fun _ ↦ none) (physicalWidth dataCapacity sourceWidth : Nat)
    (place : Placement) (inventory : List GroundFactor) (loopBudget : Nat)
    (code : CodeInterpretation.checkCode cfg.code = true)
    (sign : CodeRankCertificate.SignedConsistent cfg.code)
    (rank : Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan cfg.code) + cfg.code.k =
      cfg.code.n)
    (sourceRequirements : SourceTraversal.All
      (SourceTraversal.LeafBounds (env.eval width) dataCapacity sourceWidth)
      source.gadgets fuel (CheckedExecution.sourceContext env) program)
    (layout : VirtualLayout.Valid physicalWidth cfg.code.n place inventory)
    (actions : PhysicalActionRequirements.All cfg.code inventory (result.output.tree cfg env))
    (dataBound : env.dataOffset + declared.eval env.vars env.arrays ≤ dataCapacity)
    (capacity : dataCapacity ≤ sourceWidth) (family : env.dataFamily ≠ "LogicalAncilla")
    (present : ∀ i < dataCapacity,
      (env.dataFamily, i / cfg.code.k) ∈ addresses inventory) :
    (DynamicFileQuantum.certify source (result.file cfg source width) env empty
      physicalWidth dataCapacity sourceWidth place inventory loopBudget fuel result.output.budget
        ).isOk = true := by
  have header := generated_header cfg source env width result input body size indexed
  let initial := InitialLogicalLayout.certificate cfg.code dataCapacity sourceWidth inventory
    (DynamicFileStructure.initialCursor env).ports empty input.logical present
  apply DynamicFileCoverage.complete source (result.file cfg source width) env empty
    physicalWidth dataCapacity sourceWidth place inventory loopBudget fuel result.output.budget
    (by rw [header]; rfl) rfl code sign rank
    (show source.progBody = some (source.progBody.getD .nop) by simp [body])
    (receipt.expanded input.ancillaFamily) receipt.replay receipt.scope layout.checked
    (PhysicalActionRequirements.all_checked cfg.code code layout _ actions)
    size dataBound capacity family ?_ initial.mapping initial.resolved initial.layout.injective
  · simpa only [body, Option.getD_some] using! sourceRequirements.bounds.2

#verify_clean FileReceipt.quantum_complete

/-- Constructed compiler receipts also reach the common sparse-capable producer. -/
theorem FileReceipt.common_quantum_complete
    (receipt : FileReceipt cfg env source width result fuel) (input : InputHeader cfg source env)
    (body : source.progBody = some program) (size : source.progQubits = some declared)
    (indexed : declared.eval env.vars env.arrays = env.eval width)
    (empty : env.ancilla = fun _ ↦ none) (physicalWidth dataCapacity sourceWidth : Nat)
    (place : Placement) (inventory : List GroundFactor) (loopBudget : Nat)
    (code : CodeInterpretation.checkCode cfg.code = true)
    (sign : CodeRankCertificate.SignedConsistent cfg.code)
    (rank : Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan cfg.code) + cfg.code.k =
      cfg.code.n)
    (sourceRequirements : SourceTraversal.All
      (SourceTraversal.LeafBounds (env.eval width) dataCapacity sourceWidth)
      source.gadgets fuel (CheckedExecution.sourceContext env) program)
    (layout : VirtualLayout.Valid physicalWidth cfg.code.n place inventory)
    (actions : PhysicalActionRequirements.All cfg.code inventory (result.output.tree cfg env))
    (dataBound : env.dataOffset + declared.eval env.vars env.arrays ≤ dataCapacity)
    (capacity : dataCapacity ≤ sourceWidth) (family : env.dataFamily ≠ "LogicalAncilla")
    (present : ∀ i < dataCapacity,
      (env.dataFamily, i / cfg.code.k) ∈ addresses inventory) :
    (FileQuantum.certify source (result.file cfg source width) env empty
      physicalWidth dataCapacity sourceWidth place inventory loopBudget fuel result.output.budget
        ).isOk = true :=
  FileQuantum.dense_complete _ _ _ _ _ _ _ _ _ _ _ _
    (receipt.quantum_complete input body size indexed empty physicalWidth dataCapacity sourceWidth
      place inventory loopBudget code sign rank sourceRequirements layout actions dataBound capacity
      family present)

#verify_clean FileReceipt.common_quantum_complete

end FormalRV.Compile.HierarchicalLowering
