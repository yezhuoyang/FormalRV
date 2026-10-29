import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackCondition

/-!
# Add-back conditional triple for the actual command

This module proves that the proposed add-back assertions form a local conditional triple for the actual
command (`conditional`). The callee hypothesis `CalleeRows` is consumed (`from_child`), and its closed
instance uses the existing parsed adder row (`child_rows`); `input_exact` fixes the input. Canonical source
installation and migration of the old basis consumers remain separate.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackConditional

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open HoareModAddBackPlacement (Layout command)
open HoareModAddBackEnvelope (family target)
open HoareModAddBackCondition (condition)
open ModAddBackRow (flagW)
open ResourceProof (gDefs)

noncomputable def CalleeRows (F : Nat) (c : Ctx) (v : String → Nat) : Prop :=
  underBinders gDefs (F + 1) HoareConstAddCoherent.maskedRow.binders.tail
    (HoareConstAddCoherent.context c (v "dim") (v "base") (v "bits" + 1)
      (v "cb") (v "p") (flagW (v "bits"))) (fun cc ↦
      SProp'.holds gDefs (F + 1) cc HoareConstAddCoherent.maskedRow.requires →
        BlockAt HoareConstAddCoherent.maskedRow gDefs (F + 1) cc (v "dim")
          (HoareConditionalAddPlacement.command (v "dim") (v "base") (v "bits" + 1)
            (v "cb") (v "p") (flagW (v "bits"))))

theorem input_exact (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (rho : DensityMat (v "dim"))
    (hrho : StateAssertionHolds gDefs (F + 1) c (v "dim")
      (some { ket := family false }) rho) :
    rho = PreparedState gDefs (F + 1) c (v "dim") { ket := family false } := by
  have hh := hrho.1
  change forgetRest (v "dim") (restWires (v "dim")
    (Ket.wires gDefs (F + 1) c (family false))) rho =
      forgetRest (v "dim") (restWires (v "dim")
        (Ket.wires gDefs (F + 1) c (family false)))
          (PreparedState gDefs (F + 1) c (v "dim") { ket := family false }) at hh
  rw [HoareModAddBackFootprint.input_rest _ _ _ hv h] at hh
  exact hh

theorem from_child (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2)) (rows : CalleeRows F c v)
    (m : Fin (2 ^ 1)) (hm : m.val = v "m") :
    Triple (StateAssertionHolds gDefs (F + 1) c (v "dim") (some { ket := family false }))
      (command (v "dim") (v "base") (v "bits") (v "p") (v "cb") (v "rOff"))
      (ConditionalPost gDefs (F + 1) c (v "dim") condition (some { ket := target })) := by
  intro rho hrho
  rw [input_exact F c v hv h rho hrho]
  rw [HoareModAddBackCondition.conditionalPost_iff _ _ _ hv h hr m hm]
  refine ⟨⟨_, rfl, rfl⟩, HoareModAddBackRecord.command_classical _ _ _ _ _ _ h _, ?_, ?_⟩
  · exact HoareModAddBackPrepared.prepared_selected F c v hv h rows m hm
  · simp [cregHolds]

theorem child_rows (F : Nat) (c : Ctx) (v : String → Nat) : CalleeRows F c v := by
  have hh := HoareConstAddConsume.placed_masked (F + 1)
    (HoareConstAddCoherent.context c (v "dim") (v "base") (v "bits" + 1)
      (v "cb") (v "p") (flagW (v "bits")))
    (v "dim") (v "base") (v "bits" + 1) (v "cb") (v "p") (flagW (v "bits"))
    (HoareConstAddCoherent.context_values c _ _ _ _ _ _)
  exact hh

theorem conditional (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2)) (m : Fin (2 ^ 1)) (hm : m.val = v "m") :
    Triple (StateAssertionHolds gDefs (F + 1) c (v "dim") (some { ket := family false }))
      (command (v "dim") (v "base") (v "bits") (v "p") (v "cb") (v "rOff"))
      (ConditionalPost gDefs (F + 1) c (v "dim") condition (some { ket := target })) :=
  from_child F c v hv h hr (child_rows F c v) m hm

#verify_clean input_exact
#verify_clean from_child
#verify_clean child_rows
#verify_clean conditional

end FormalRV.Audit.Gidney2025.HoareModAddBackConditional
