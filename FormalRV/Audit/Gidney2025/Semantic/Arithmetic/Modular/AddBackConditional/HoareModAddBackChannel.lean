import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackLabels
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeConsume

/-!
# Add-back command's selected coherent branches

This module gives the placed add-back command's selected coherent branches, consuming its conditional-adder
row through the existing command and its sign-copy gate: `copy_family` and `command_selected`. An authored
source family has to establish the input facts and identify its conditional postcondition with these
branches.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackChannel

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open ModAddBackRow (flagW releaseCell)
open HoareModAddBackPlacement (Layout command)
open HoareModAddBackLabels (InputFacts copied index afterAdd)
open HoareConstAddCoherent (context context_values)
open ResourceProof (gDefs)

theorem copy_family (dim off bits cb rOff : Nat) (h : Layout dim off bits cb rOff)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn) :
    c_eval (.embedU (BaseUCom.CNOT (off + (3 * bits + 1)) (off + flagW bits)))
      (superOf dim S a f) = superOf dim S a (fun i ↦ copied off bits (f i)) := by
  let G : FormalRV.Framework.Gate := .CX (off + (3 * bits + 1)) (off + flagW bits)
  have hg : FormalRV.Arithmetic.Gate.WellTyped dim G := by
    have hd := h.records_after
    have hr := h.records_fit
    simp only [G, FormalRV.Arithmetic.Gate.WellTyped, flagW]
    omega
  exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_map dim S a f (gateCom dim G)
    (FormalRV.Arithmetic.Gate.applyNat G) (fun _ _ _ _ ↦ IsPairChannel.gateCom dim G hg _ _)

theorem command_selected (F dim off bits p cb rOff : Nat) (c : Ctx)
    (h : Layout dim off bits cb rOff) {I : Type} (S : Finset I) (a : I → ℂ)
    (b : I → Nat) (f : I → BasisFn) (hb : ∀ i ∈ S, b i < 2 ^ (bits + 1))
    (hf : ∀ i ∈ S, InputFacts off bits cb rOff (b i) (f i))
    (rs : List Nat) (hcover : ∀ w, cb ≤ w → w < cb + bits → w ∈ rs)
    (hdis : ∀ w ∈ rs, w ≠ off + flagW bits ∧ w ≠ cb + rOff)
    (rows : underBinders gDefs F HoareConstAddCoherent.maskedRow.binders.tail
      (context c dim off (bits + 1) cb p (flagW bits)) (fun cc ↦
        SProp'.holds gDefs F cc HoareConstAddCoherent.maskedRow.requires →
          BlockAt HoareConstAddCoherent.maskedRow gDefs F cc dim
            (HoareConditionalAddPlacement.command dim off (bits + 1) cb p (flagW bits))))
    (m : Fin (2 ^ 1)) :
    forgetRest dim rs (RecordPartition.branch dim (cb + rOff) 1 m
      (c_eval (command dim off bits p cb rOff) (superOf dim S a f))) =
      forgetRest dim rs ((1 / 2 : ℂ) •
        HoareXReadoutBranches.familyState dim (off + flagW bits) 1 (cb + rOff) 1 S a
          (fun i ↦ afterAdd dim off bits cb p (b i) (f i)) m) := by
  have hd := h.records_after
  have hr := h.records_fit
  unfold command
  change forgetRest dim rs (RecordPartition.branch dim (cb + rOff) 1 m
    (c_eval (.useq _ _) (c_eval (.embedU _) (superOf dim S a f)))) = _
  rw [copy_family dim off bits cb rOff h]
  rw [HoareCascadeConsume.superOf_congr_on dim S a _ _
    (fun i hi q hq ↦ HoareModAddBackLabels.copied_shape dim off bits cb rOff
      (b i) (f i) h (hf i hi) q hq)]
  exact HoareModAddBackCoherentTail.from_row F
    (context c dim off (bits + 1) cb p (flagW bits)) dim off (bits + 1) cb p
    (flagW bits) (cb + rOff) (context_values c dim off (bits + 1) cb p (flagW bits))
    (HoareConditionalAddSourcePlacement.layoutAt_of_layout _ _ _ _ _ h.child)
    (by unfold flagW; omega) (by omega) (by unfold flagW; omega)
    S a (fun i ↦ index dim off bits (b i) (f i))
    (fun i hi ↦ HoareModAddBackLabels.index_mem dim off bits (b i) (f i) (hb i hi))
    _ (fun _ _ ↦ rfl)
    (fun i hi ↦ HoareModAddBackLabels.afterAdd_persistent dim off bits cb rOff p
      (b i) (f i) h (hf i hi)) rs (by simpa only [Nat.add_sub_cancel] using! hcover) hdis rows m

#verify_clean copy_family
#verify_clean command_selected

end FormalRV.Audit.Gidney2025.HoareModAddBackChannel
