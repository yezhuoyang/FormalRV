import FormalRV.Compile.Register.AddressedActionComplete
import FormalRV.Compile.Register.PreparationLayoutComplete
import FormalRV.Compile.FileCertificate.DynamicFileStructure

/-!
# Local requirements for every physical action in a guarded tree

This module shows that local numeric and address requirements (`Operands`, `Leaf`, `All`) suffice for every
physical action in a guarded tree (`leaf_checked`, `all_checked`, `sequence`). The requirements mention
logical operands and exact preparation bands, not physical Pauli checks or a successful whole-file
certificate. All guarded branches must satisfy them.
-/

namespace FormalRV.Compile.PhysicalActionRequirements

open FormalRV.QParamQEC.Syntax (CodeBlock)
open TranslationValidation AddressedPauliMatrix

structure Operands (code : CodeBlock) (inventory factors : List GroundFactor) : Prop where
  logical : ∀ f ∈ factors, f.2.2.1 < code.k
  present : ∀ a ∈ addresses factors, a ∈ addresses inventory
  compatible : factors.Pairwise factorsCommute

def Leaf (code : CodeBlock) (inventory : List GroundFactor) : TargetExecution.Action → Prop
  | .measurement env protocol => Operands code inventory (groundTarget env protocol.target)
  | .frame fs => Operands code inventory fs
  | .conditional _ fs => Operands code inventory fs
  | .rotation request => Operands code inventory request.factors
  | .preparation species family band =>
      0 < code.n ∧ 0 < code.k ∧ band.2 = band.1 + PreparationExecution.arity species ∧
        ∀ block < PreparationExecution.arity species,
          (family, band.1 + block) ∈ addresses inventory

def All (code : CodeBlock) (inventory : List GroundFactor) : GuardedTargetExecution.Action → Prop
  | .skip => True
  | .atom instruction => Leaf code inventory instruction
  | .seq first second => All code inventory first ∧ All code inventory second
  | .guard _ body => All code inventory body

theorem leaf_checked (code : CodeBlock) (checked : CodeInterpretation.checkCode code = true)
    (layout : VirtualLayout.Valid width code.n place inventory) (action : TargetExecution.Action)
    (valid : Leaf code inventory action) :
    DynamicFileStructure.checkAction code width place inventory action = true := by
  cases action with
  | preparation species family band =>
      exact PreparationLayoutComplete.checked code layout species family band
        valid.1 valid.2.1 valid.2.2.1 valid.2.2.2
  | measurement env protocol | frame fs | conditional pair fs | rotation request =>
      exact AddressedActionComplete.checked code checked layout _
        valid.logical valid.present valid.compatible

theorem all_checked (code : CodeBlock) (checked : CodeInterpretation.checkCode code = true)
    (layout : VirtualLayout.Valid width code.n place inventory)
    (tree : GuardedTargetExecution.Action)
    (valid : All code inventory tree) :
    (GuardedTargetExecution.atoms tree).all
      (DynamicFileStructure.checkAction code width place inventory) = true := by
  induction tree with
  | skip => rfl
  | atom action =>
      simpa [GuardedTargetExecution.atoms] using! leaf_checked code checked layout action valid
  | seq first second left right =>
      simp only [GuardedTargetExecution.atoms, List.all_append, Bool.and_eq_true]
      exact ⟨left valid.1, right valid.2⟩
  | guard selectors body ih => exact ih valid

theorem sequence (code : CodeBlock) (inventory : List GroundFactor)
    (trees : List GuardedTargetExecution.Action) (valid : ∀ tree ∈ trees, All code inventory tree) :
    All code inventory (GuardedTargetExecution.sequence trees) := by
  induction trees with
  | nil => trivial
  | cons tree rest ih =>
      exact ⟨valid tree (by simp), ih (fun t ht ↦ valid t (by simp [ht]))⟩

#verify_clean leaf_checked
#verify_clean all_checked
#verify_clean sequence

end FormalRV.Compile.PhysicalActionRequirements
