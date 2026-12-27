import FormalRV.Compile.Register.Signed.SignedDelivery
import FormalRV.Compile.Register.Logical.LogicalSubsystem

/-!
# Signed resource delivery at arbitrary virtual wire selections

This module defines signed resource delivery at arbitrary virtual wire selections. The complete finite
layout producer `generate` (complete by `generate_complete`) fixes each selected physical bit and fills
the spectator permutation automatically. The resulting `Certificate.carrier` satisfies
`Certificate.isometry`, `Certificate.normalized`, `Certificate.selected_bit` and `Certificate.trace`.
No surface-code, contiguous-address, or unsigned-encoder assumption is used.
-/

namespace FormalRV.Compile.SignedPlacedDelivery

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open PreparationExecution
open scoped Matrix BigOperators

structure Certificate (code : CodeBlock) (species : MagicSpecies) (extra : Nat)
    (selected : Fin (code.n * arity species) → Fin (code.n * arity species + extra)) where
  block : CertifiedCodeBlock.Certificate code
  logical : 0 < code.k
  layout : LogicalSubsystem.Certificate selected

def generate (code : CodeBlock) (species : MagicSpecies) (extra : Nat)
    (selected : Fin (code.n * arity species) → Fin (code.n * arity species + extra)) :
    Except String (Certificate code species extra selected) := do
  let block ← LogicalEncoderSearch.generate code
  if hk : 0 < code.k then
    let some layout := LogicalSubsystem.generate selected
      | throw "signed placed delivery: aliased resource wires"
    return ⟨block, hk, layout⟩
  else throw "signed placed delivery: no logical resource slot"

variable {code : CodeBlock}

noncomputable def Certificate.carrier (c : Certificate code species extra selected) :
    Carrier (Fin (2 ^ (code.n * arity species + extra))) species where
  spectators := 2 ^ extra
  physical := CanonicalDelivery.physicalCard code.n species
  partition := c.layout.split.symm.trans (Equiv.prodCongr (Equiv.refl _)
    (finCongr (CanonicalDelivery.physicalCard_eq code.n species)))
  encoder := SignedDelivery.encoder c.block c.logical species

theorem Certificate.isometry (c : Certificate code species extra selected) :
    c.carrier.encoder.conjTranspose * c.carrier.encoder = 1 :=
  SignedDelivery.encoder_isometry c.block c.logical species

theorem Certificate.normalized (c : Certificate code species extra selected) :
    ∑ i, c.carrier.prepared i * star (c.carrier.prepared i) = 1 :=
  PreparationStates.encoded_normalized _ c.isometry _ (PreparationStates.ket_normalized species)

/-- Before the dimension-only cast, every resource bit is the selected ambient bit. -/
theorem Certificate.selected_bit (c : Certificate code species extra selected)
    (i : Fin (2 ^ (code.n * arity species + extra))) (j : Fin (code.n * arity species)) :
    finFunctionFinEquiv.symm ((c.layout.split.symm i).2) j =
      finFunctionFinEquiv.symm i (selected j) := by
  have h := c.layout.bit (c.layout.split.symm i).1 (c.layout.split.symm i).2 j
  simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using! h.symm

theorem Certificate.trace (c : Certificate code species extra selected)
    (ρ : Matrix (Fin (2 ^ (code.n * arity species + extra)))
      (Fin (2 ^ (code.n * arity species + extra))) ℂ) :
    Matrix.trace (c.carrier.targetChannel ρ) = Matrix.trace ρ :=
  PreparationTrace.carrier_trace c.carrier c.isometry ρ

theorem generate_complete (code : CodeBlock) (species : MagicSpecies) (extra : Nat)
    (selected : Fin (code.n * arity species) → Fin (code.n * arity species + extra))
    (hc : CodeInterpretation.checkCode code = true)
    (hs : CodeRankCertificate.SignedConsistent code)
    (hr : Module.finrank (ZMod 2) (CodeRankCertificate.stabilizerSpan code) + code.k = code.n)
    (hk : 0 < code.k) (hi : Function.Injective selected) :
    (generate code species extra selected).isOk = true := by
  have he := LogicalEncoderComplete.generate_complete code hc hs hr
  have hl := (LogicalSubsystem.generate_complete selected).mpr hi
  cases hg : LogicalEncoderSearch.generate code with
  | error message =>
    rw [hg] at he
    exact False.elim (Bool.false_ne_true he)
  | ok block =>
    cases ho : LogicalSubsystem.generate selected with
    | none => simp [ho] at hl
    | some layout => simp [generate, hg, hk, ho, Except.isOk, Except.toBool]

#verify_clean generate
#verify_clean Certificate.isometry
#verify_clean Certificate.normalized
#verify_clean Certificate.selected_bit
#verify_clean Certificate.trace
#verify_clean generate_complete

end FormalRV.Compile.SignedPlacedDelivery
