import FormalRV.Compile.Source.SourceTraversal

/-!
# Numerical source preconditions for traversal leaf obligations

This module shows that numerical source preconditions discharge the leaf obligations used by
`SourceTraversal`. The predicate `Factor` states the numerical bounds of one source factor, and `data`,
`word`, `words`, `measurement`, `frame`, `rotation` and `preparation` discharge the leaf obligations
for each instruction kind. Data placement is checked against both the declaration and the modeled
capacity; ancilla indices are separate source slots and do not inherit a data embedding or a physical
block offset.
-/

namespace FormalRV.Compile.SourceLeafBounds

open FormalRV.QParamPPM
open SourceTraversal (LeafBounds)

def Factor (dataWidth dataCapacity sourceWidth : Nat) (ctx : Instrument.Context)
    (f : PFactorS) : Prop :=
  match f.reg with
  | .q => ∃ i, ctx.site .q f.qubit = .ok i ∧
      i < dataWidth ∧ i < dataCapacity ∧ i < sourceWidth
  | .anc => dataCapacity + ctx.index f.qubit < sourceWidth

theorem data (f : PFactorS) (valid : Factor dataWidth dataCapacity sourceWidth ctx f) :
    DynamicFileScope.dataFactor dataWidth ctx f = true := by
  cases hr : f.reg with
  | anc => simp [DynamicFileScope.dataFactor, hr]
  | q =>
      obtain ⟨i, hi, hd, _, _⟩ := (show ∃ i, ctx.site .q f.qubit = .ok i ∧
        i < dataWidth ∧ i < dataCapacity ∧ i < sourceWidth from by
          simpa [Factor, hr] using! valid)
      simp [DynamicFileScope.dataFactor, hr, hi, hd]

theorem word (f : PFactorS) (valid : Factor dataWidth dataCapacity sourceWidth ctx f) :
    ∃ w, CanonicalSourceExecution.sourceWord dataCapacity sourceWidth ctx f = some w := by
  cases hr : f.reg with
  | anc =>
      have bound : dataCapacity + ctx.index f.qubit < sourceWidth := by
        simpa [Factor, hr] using! valid
      refine ⟨(f.kind, dataCapacity + ctx.index f.qubit), ?_⟩
      simp [CanonicalSourceExecution.sourceWord, hr, Instrument.Context.site,
        Except.toOption, Option.bind, bound]
  | q =>
      obtain ⟨i, hi, _, hc, hs⟩ := (show ∃ i, ctx.site .q f.qubit = .ok i ∧
        i < dataWidth ∧ i < dataCapacity ∧ i < sourceWidth from by
          simpa [Factor, hr] using! valid)
      exact ⟨(f.kind, i), by
        simp [CanonicalSourceExecution.sourceWord, hr, hi, Except.toOption, Option.bind, hc, hs]⟩

theorem words (fs : List PFactorS)
    (valid : ∀ f ∈ fs, Factor dataWidth dataCapacity sourceWidth ctx f) :
    (CanonicalSourceExecution.sourceWords dataCapacity sourceWidth ctx fs).isSome = true := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
      obtain ⟨w, hw⟩ := word f (valid f (by simp))
      have tail := ih (fun g hg ↦ valid g (by simp [hg]))
      obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.mp tail
      simp only [CanonicalSourceExecution.sourceWords] at hws ⊢
      simp [List.mapM_cons, hw, hws]

theorem measurement (fs : List PFactorS) (site : CSite)
    (valid : ∀ f ∈ fs, Factor dataWidth dataCapacity sourceWidth ctx f) :
    LeafBounds dataWidth dataCapacity sourceWidth ctx (.measP fs site) := by
  exact ⟨List.all_eq_true.mpr (fun f hf ↦ data f (valid f hf)), words fs valid⟩

theorem frame (fs : List PFactorS)
    (valid : ∀ f ∈ fs, Factor dataWidth dataCapacity sourceWidth ctx f) :
    LeafBounds dataWidth dataCapacity sourceWidth ctx (.frameP fs) := by
  exact ⟨List.all_eq_true.mpr (fun f hf ↦ data f (valid f hf)), words fs valid⟩

theorem rotation (fs : List PFactorS)
    (valid : ∀ f ∈ fs, Factor dataWidth dataCapacity sourceWidth ctx f) :
    LeafBounds dataWidth dataCapacity sourceWidth ctx
      (.ppmRot negative fs exponent magic ancLo ancHi bitLo bitHi) := by
  exact ⟨List.all_eq_true.mpr (fun f hf ↦ data f (valid f hf)), words fs valid⟩

theorem preparation (species : MagicSpecies)
    (bound : dataCapacity + ctx.index destination + PreparationExecution.arity species ≤
      sourceWidth) :
    LeafBounds dataWidth dataCapacity sourceWidth ctx (.prepMagic species destination) :=
  ⟨rfl, (CanonicalPreparation.carrier_available _ _ _ _).mpr bound⟩

#verify_clean data
#verify_clean word
#verify_clean words
#verify_clean measurement
#verify_clean frame
#verify_clean rotation
#verify_clean preparation

end FormalRV.Compile.SourceLeafBounds
