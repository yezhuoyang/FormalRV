import FormalRV.Compile.RecursiveChoiceScope
import FormalRV.Compile.HierarchicalCoverage

/-! Constructed recursive-choice receipts reach the common sparse-capable quantum producer.
Header, replay, scope, target decoding and the initial logical layout are derived, not supplied. -/
namespace FormalRV.Compile.RecursiveChoice

open TranslationValidation AddressedPauliMatrix
open LocalLowering (InputHeader)

theorem FileReceipt.structural_complete
    (receipt : FileReceipt cfg env source width result fuel) (input : InputHeader cfg source env)
    (body : source.progBody = some program) (size : source.progQubits = some declared)
    (indexed : declared.eval env.vars env.arrays = env.eval width)
    (physicalWidth : Nat) (place : Placement) (inventory : List GroundFactor) (loopBudget : Nat)
    (code : CodeInterpretation.checkCode cfg.code = true)
    (sign : CodeRankCertificate.SignedConsistent cfg.code)
    (rank : Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan cfg.code) + cfg.code.k =
      cfg.code.n)
    (layout : VirtualLayout.Valid physicalWidth cfg.code.n place inventory)
    (actions : PhysicalActionRequirements.All cfg.code inventory (result.output.tree cfg env)) :
    (FileStructure.certify source (result.file cfg source width) env physicalWidth place inventory
      loopBudget fuel result.output.budget).isOk = true := by
  have header := generated_header cfg source env width result input body size indexed
  apply FileStructure.certify_complete source (result.file cfg source width) env
    physicalWidth place inventory loopBudget fuel result.output.budget
    (by rw [header]; rfl) rfl code sign rank
    (show source.progBody = some (source.progBody.getD .nop) by simp [body])
    (receipt.expanded input.ancillaFamily) (receipt.replay.accepted (by simp)) receipt.scope
    layout.checked (PhysicalActionRequirements.all_checked cfg.code code layout _ actions)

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
    (FileQuantum.certify source (result.file cfg source width) env empty physicalWidth dataCapacity
      sourceWidth place inventory loopBudget fuel result.output.budget).isOk = true := by
  have accepted := receipt.structural_complete input body size indexed physicalWidth place inventory
    loopBudget code sign rank layout actions
  cases checked : FileStructure.certify source (result.file cfg source width) env physicalWidth
      place inventory loopBudget fuel result.output.budget with
  | error message => simp [checked, Except.isOk, Except.toBool] at accepted
  | ok structural =>
      have sameCode : structural.code = cfg.code := by
        simpa only [Result.file, LocalLowering.Result.file, List.cons.injEq, and_true]
          using structural.codeDeclared.symm
      have sameBody : structural.body = program :=
        Option.some.inj (structural.sourceBody.symm.trans body)
      let initial := InitialLogicalLayout.certificate cfg.code dataCapacity sourceWidth inventory
        (DynamicFileStructure.initialCursor env).ports empty input.logical present
      apply FileQuantum.sparse_complete
      apply FileQuantum.certifySparse_complete source (result.file cfg source width) env empty
        physicalWidth dataCapacity sourceWidth place inventory loopBudget fuel result.output.budget
        structural checked size dataBound capacity family
      · simpa only [sameBody] using sourceRequirements.bounds.2
      · rw [sameCode]
        exact CursorObservationFamily.generate_complete initial

#verify_clean FileReceipt.structural_complete
#verify_clean FileReceipt.common_quantum_complete

end FormalRV.Compile.RecursiveChoice
