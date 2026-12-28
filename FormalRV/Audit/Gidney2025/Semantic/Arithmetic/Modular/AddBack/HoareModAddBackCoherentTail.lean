import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareModAddBackBranches

/-!
# Coherent add-back tail from the conditional-adder row

This module proves `from_row`: the coherent add-back tail consumes the supplied conditional-adder
source row and then selects the persistent flag branch. Input labels and the fresh persistent record
are explicit premises to be supplied by the add-back source family; no parsed conditional row is
claimed.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackCoherentTail

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareConstAddCoherent (Values LayoutAt Index indices labIn labOut row)
open ResourceProof (gDefs)
open ModAddBackRow (releaseCell)

theorem from_row (F : Nat) (c : Ctx) (dim off W cb p flag rec : Nat)
    (hv : Values c dim off W cb p flag) (h : LayoutAt true dim off W cb flag)
    (hf : off + flag < dim) (hr : rec < dim) (hne : off + flag ≠ rec)
    {I : Type} (S : Finset I) (a : I → ℂ) (canon : I → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices true dim W) (f : I → BasisFn)
    (hinput : ∀ i ∈ S, f i = labIn true off W cb flag
      (canon i).1 (canon i).2.1 (canon i).2.2)
    (hz : ∀ i ∈ S, labOut true off W cb flag p
      (canon i).1 (canon i).2.1 (canon i).2.2 rec = false)
    (rs : List Nat) (hcover : ∀ w, cb ≤ w → w < cb + (W - 1) → w ∈ rs)
    (hdis : ∀ w ∈ rs, w ≠ off + flag ∧ w ≠ rec)
    (rows : underBinders gDefs F (row true).binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc (row true).requires →
        BlockAt (row true) gDefs F cc dim
          (HoareConditionalAddPlacement.command dim off W cb p flag)))
    (m : Fin (2 ^ 1)) :
    forgetRest dim rs (RecordPartition.branch dim rec 1 m
      (c_eval (.useq (HoareConditionalAddPlacement.command dim off W cb p flag)
        (releaseCell dim (off + flag) rec)) (superOf dim S a f))) =
      forgetRest dim rs ((1 / 2 : ℂ) •
        HoareXReadoutBranches.familyState dim (off + flag) 1 rec 1 S a
          (fun i ↦ labOut true off W cb flag p
            (canon i).1 (canon i).2.1 (canon i).2.2) m) := by
  have hadd := HoareConstAddConsume.row_on_superposition true F c dim off W cb p flag
    hv h S a canon hcan f hinput rs hcover _ rows
  exact HoareModAddBackBranches.release_selected_marginal dim (off + flag) rec
    hf hr hne rs hdis S a _ hz _ hadd m

#verify_clean from_row

end FormalRV.Audit.Gidney2025.HoareModAddBackCoherentTail
