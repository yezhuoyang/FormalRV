import FormalRV.Compile.Register.Signed.SignedPlacedDelivery
import FormalRV.Compile.Preparation.PreparationDeliveryLayout
import FormalRV.Compile.Preparation.PreparationPositivity

/-!
# Signed delivery from the emitted band

This module generates signed magic-state delivery from the emitted band and actual virtual placement. From an
accepted delivery check (`checked_parts`), `wire` and `positions` tie every resource bit to that band's
selected wire (`wire_injective`, `capacity`, `selected_bit`), and `placed` and `carrier` build the delivery
with `encoder_exact`, `isometry`, `trace` and `positive`. No caller-supplied permutation, encoder matrix or
delivery equation enters the construction.
-/

namespace FormalRV.Compile.EmittedSignedDelivery

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open PreparationExecution PreparationDeliveryLayout AddressedPauliMatrix
open TranslationValidation (GroundFactor)
open scoped ComplexOrder BigOperators

variable {code : CodeBlock} {width : Nat} {place : Placement} {inventory : List GroundFactor}
  {species : MagicSpecies} {family : String} {band : TargetExecution.Pair}

theorem checked_parts (h : check code width place inventory species family band = true) :
    0 < code.n ∧ 0 < code.k ∧ band.2 = band.1 + arity species ∧
      (selected code place species family band).Nodup ∧
      ∀ position ∈ selected code place species family band, position < width := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

def wire (h : check code width place inventory species family band = true)
    (i : Fin (code.n * arity species)) : Fin width :=
  ⟨place (family, band.1 + i.val / code.n) (i.val % code.n),
    (checked_parts h).2.2.2.2 _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)⟩

theorem wire_injective (h : check code width place inventory species family band = true) :
    Function.Injective (wire h) := by
  intro i j he
  have hn := (checked_parts h).2.2.2.1
  have hi : i.val < (selected code place species family band).length := by
    simpa [selected] using! i.isLt
  have hj : j.val < (selected code place species family band).length := by
    simpa [selected] using! j.isLt
  have hv : (selected code place species family band)[i.val] =
      (selected code place species family band)[j.val] := by
    simpa [selected, wire] using! congrArg Fin.val he
  exact Fin.ext (hn.getElem_inj_iff.mp hv)

theorem capacity (h : check code width place inventory species family band = true) :
    code.n * arity species ≤ width := by
  simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective _ (wire_injective h)

def positions (h : check code width place inventory species family band = true) :
    Fin (code.n * arity species) →
      Fin (code.n * arity species + (width - code.n * arity species)) :=
  finCongr (Nat.add_sub_of_le (capacity h)).symm ∘ wire h

def placed (h : check code width place inventory species family band = true)
    (block : CertifiedCodeBlock.Certificate code) :
    SignedPlacedDelivery.Certificate code species (width - code.n * arity species) (positions h) :=
  ⟨block, (checked_parts h).2.1,
    (LogicalSubsystem.generate (positions h)).get
      ((LogicalSubsystem.generate_complete _).mpr
        ((finCongr _).injective.comp (wire_injective h)))⟩

noncomputable def carrier (h : check code width place inventory species family band = true)
    (block : CertifiedCodeBlock.Certificate code) : Carrier (Fin (2 ^ width)) species where
  spectators := (placed h block).carrier.spectators
  physical := (placed h block).carrier.physical
  partition := (finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le (capacity h)))).symm.trans
    (placed h block).carrier.partition
  encoder := (placed h block).carrier.encoder

theorem selected_bit (h : check code width place inventory species family band = true)
    (block : CertifiedCodeBlock.Certificate code) (i : Fin (2 ^ width))
    (j : Fin (code.n * arity species)) :
    finFunctionFinEquiv.symm
        ((finCongr (CanonicalDelivery.physicalCard_eq code.n species)).symm
          ((carrier h block).partition i).2) j =
      finFunctionFinEquiv.symm i (wire h j) := by
  have he := (placed h block).selected_bit
    ((finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le (capacity h)))).symm i) j
  have cast_bit {n m : Nat} (hn : n = m) (v : Fin (2 ^ m)) (q : Fin m) :
      finFunctionFinEquiv.symm ((finCongr (congrArg (2 ^ ·) hn)).symm v)
        ((finCongr hn).symm q) = finFunctionFinEquiv.symm v q := by
    subst m
    rfl
  simpa only [carrier, SignedPlacedDelivery.Certificate.carrier, Equiv.trans_apply,
    Equiv.prodCongr_apply, Equiv.symm_apply_apply, positions, Function.comp_apply,
    cast_bit] using! he

theorem encoder_exact (h : check code width place inventory species family band = true)
    (block : CertifiedCodeBlock.Certificate code) :
    (carrier h block).encoder = SignedDelivery.encoder block (checked_parts h).2.1 species := rfl

theorem isometry (h : check code width place inventory species family band = true)
    (block : CertifiedCodeBlock.Certificate code) :
    (carrier h block).encoder.conjTranspose * (carrier h block).encoder = 1 :=
  (placed h block).isometry

theorem trace (h : check code width place inventory species family band = true)
    (block : CertifiedCodeBlock.Certificate code) (ρ : Density width) :
    Matrix.trace ((carrier h block).targetChannel ρ) = Matrix.trace ρ :=
  PreparationTrace.carrier_trace _ (isometry h block) ρ

theorem positive (h : check code width place inventory species family band = true)
    (block : CertifiedCodeBlock.Certificate code) (ρ : Density width) (hρ : ρ.PosSemidef) :
    ((carrier h block).targetChannel ρ).PosSemidef :=
  PreparationPositivity.carrier_positive _ ρ hρ

#verify_clean checked_parts
#verify_clean wire_injective
#verify_clean capacity
#verify_clean placed
#verify_clean selected_bit
#verify_clean encoder_exact
#verify_clean isometry
#verify_clean trace
#verify_clean positive

end FormalRV.Compile.EmittedSignedDelivery
