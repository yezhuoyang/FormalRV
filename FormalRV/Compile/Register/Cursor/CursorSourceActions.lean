import FormalRV.Compile.Register.Cursor.CursorSourceFactors
import FormalRV.Compile.Preparation.CanonicalPreparation

/-!
# Source Pauli-product observation equation

This module derives the whole source Pauli-product observation equation from successful independent source
interpretation and target grounding (`factor_action`, `product_action`, `compatible`), preserving factor order
and signed Y actions.
-/

namespace FormalRV.Compile.CursorSourceActions

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open CursorRegister AddressedPauliMatrix TranslationValidation
open CanonicalSourceExecution (Word sourceWord sourceWords product)
open ExecutionMatch (groundSourceFactor groundSource)

variable {code : CodeBlock} {dataCapacity sourceWidth width : Nat}
  {inventory : List GroundFactor} {ports : PreparationExecution.Ports} {place : Placement}

theorem factor_action
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (ctx : Instrument.Context) (f : PFactorS)
    (word : Word) (target : GroundFactor)
    (hs : sourceWord dataCapacity sourceWidth ctx f = some word)
    (ht : groundSourceFactor code ports.addressing ctx f = some target)
    (branch : Fin (observation c h block).count) :
    (observation c h block).operator branch * (AddressedExecution.model width place).factor
        code target = product sourceWidth [word] * (observation c h block).operator branch ∧
      (AddressedExecution.model width place).factor code target *
        ((observation c h block).operator branch).conjTranspose =
      ((observation c h block).operator branch).conjTranspose * product sourceWidth [word] := by
  obtain ⟨wire, port, rfl, hb, rfl⟩ :=
    CursorSourceFactors.resolved code dataCapacity sourceWidth ports ctx f word target hs ht
  have hp : product sourceWidth [(f.kind, wire.val)] =
      FormalRV.PauliRotation.axisMat sourceWidth [⟨wire.val, f.kind⟩] := by
    simpa only [product, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Matrix.mul_one] using! CanonicalLogicalAction.logical_word_axis sourceWidth f.kind wire
  rw [hp]
  exact ⟨CursorRegisterActions.action c h block wire port hb f.kind branch,
    CursorRegisterActions.action_right c h block wire port hb f.kind branch⟩

theorem product_action
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (ctx : Instrument.Context)
    (factors : List PFactorS) (words : List Word) (target : List GroundFactor)
    (hs : sourceWords dataCapacity sourceWidth ctx factors = some words)
    (ht : groundSource code ports.addressing ctx factors = some target)
    (branch : Fin (observation c h block).count) :
    (observation c h block).operator branch * (AddressedExecution.model width place).product
        code target = product sourceWidth words * (observation c h block).operator branch ∧
      (AddressedExecution.model width place).product code target *
        ((observation c h block).operator branch).conjTranspose =
      ((observation c h block).operator branch).conjTranspose * product sourceWidth words := by
  induction factors generalizing words target with
  | nil =>
    simp [sourceWords] at hs
    simp [groundSource] at ht
    subst words
    subst target
    simp [OperatorModel.product, product]
  | cons f fs ih =>
    cases hw : sourceWord dataCapacity sourceWidth ctx f with
    | none => simp [sourceWords, List.mapM_cons, hw] at hs
    | some word =>
      cases hws : sourceWords dataCapacity sourceWidth ctx fs with
      | none =>
        simp only [sourceWords] at hws
        simp [sourceWords, List.mapM_cons, hw, hws] at hs
      | some rest =>
        simp only [sourceWords] at hws
        have he : words = word :: rest := by
          simpa [sourceWords, List.mapM_cons, hw, hws] using! hs.symm
        subst words
        cases hg : groundSourceFactor code ports.addressing ctx f with
        | none => simp [groundSource, List.mapM_cons, hg] at ht
        | some factor =>
          cases hgs : groundSource code ports.addressing ctx fs with
          | none =>
            simp only [groundSource] at hgs
            simp [groundSource, List.mapM_cons, hg, hgs] at ht
          | some tail =>
            simp only [groundSource] at hgs
            have he : target = factor :: tail := by
              simpa [groundSource, List.mapM_cons, hg, hgs] using! ht.symm
            subst target
            obtain ⟨hl, hr⟩ := factor_action c h block ctx f word factor hw hg branch
            obtain ⟨htl, htr⟩ := ih rest tail hws hgs
            simp only [product, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
              Matrix.mul_one] at hl hr
            simp only [OperatorModel.product, ← List.prod_eq_foldl, product,
              List.map_cons, List.prod_cons] at htl htr ⊢
            constructor
            · rw [← Matrix.mul_assoc, hl, Matrix.mul_assoc, htl, ← Matrix.mul_assoc]
            · rw [Matrix.mul_assoc, htr, ← Matrix.mul_assoc, hr, Matrix.mul_assoc]

theorem compatible
    (c : Cursor (code := code) (dataCapacity := dataCapacity)
      (sourceWidth := sourceWidth) (inventory := inventory) (ports := ports))
    (h : layoutValid width code.n place inventory = true)
    (block : CertifiedCodeBlock.Certificate code) (ctx : Instrument.Context)
    (program : QParamPPMAST) (factors : List PFactorS) (words : List Word)
    (target : List GroundFactor)
    (hf : ExecutionEncoding.leafFactors program = some factors)
    (hs : sourceWords dataCapacity sourceWidth ctx factors = some words)
    (ht : groundSource code ports.addressing ctx factors = some target) :
    ObservedPreparationExecution.ProductCompatible
      (CanonicalPreparation.model dataCapacity sourceWidth) (AddressedExecution.model width place)
      code ports (observation c h block) ctx program := by
  refine ⟨factors, target, hf, ht, ?_, ?_⟩
  · intro branch
    simpa only [CanonicalPreparation.model, hs, Option.map_some, Option.getD_some] using!
      (product_action c h block ctx factors words target hs ht branch).1
  · intro branch
    simpa only [CanonicalPreparation.model, hs, Option.map_some, Option.getD_some] using!
      (product_action c h block ctx factors words target hs ht branch).2

#verify_clean factor_action
#verify_clean product_action
#verify_clean compatible

end FormalRV.Compile.CursorSourceActions
