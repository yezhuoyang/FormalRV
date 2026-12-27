import FormalRV.Compile.Preparation.CanonicalDelivery

/-!
# Address certificates for delivery at virtual placements

This module gives finite address certificates for ideal delivery at arbitrary virtual placements. In a
`Certificate`, checked by `check`, the carrier's `selected` bits are exactly the emitted band, its
`spectators` are the remaining physical bits (gathered by `bits`, position zero least significant), and its
encoder is the checked code's fixed one-port or three-block resource encoder (`Certificate.addresses`,
`Certificate.declared_block`, `Certificate.isometry`, `Certificate.normalized`, `Certificate.trace`). These
conditions prevent a service and an observation from silently agreeing on the wrong block.
-/

namespace FormalRV.Compile.PreparationDeliveryLayout

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open PreparationExecution
open TranslationValidation (GroundFactor)
open AddressedPauliMatrix (Placement)

def selected (code : CodeBlock) (place : Placement) (species : MagicSpecies)
    (family : String) (band : TargetExecution.Pair) : List Nat :=
  (List.range (code.n * arity species)).map fun i ↦
    place (family, band.1 + i / code.n) (i % code.n)

def spectators (width : Nat) (selected : List Nat) : List Nat :=
  (List.range width).filter fun i ↦ !selected.contains i

/-- Gather physical bits in the listed order, with list position zero least significant. -/
def bits (positions : List Nat) (basis : Nat) : Nat :=
  (positions.zipIdx).foldl
    (fun result item ↦ result + if basis.testBit item.1 then 2 ^ item.2 else 0) 0

def check (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) (species : MagicSpecies) (family : String)
    (band : TargetExecution.Pair) : Bool :=
  decide (0 < code.n ∧ 0 < code.k ∧ band.2 = band.1 + arity species ∧
    (selected code place species family band).Nodup ∧
    ∀ position ∈ selected code place species family band, position < width) &&
  (List.range (arity species)).all fun block ↦
    decide ((family, band.1 + block) ∈ AddressedPauliMatrix.addresses inventory)

structure Certificate (code : CodeBlock) (width : Nat) (place : Placement)
    (inventory : List GroundFactor) (species : MagicSpecies) (family : String)
    (band : TargetExecution.Pair) (carrier : Carrier (Fin (2 ^ width)) species)
    (encoder : ExactCodeEncoder.Certificate code) where
  accepted : check code width place inventory species family band = true
  logical : 0 < code.k
  physical : carrier.physical = CanonicalDelivery.physicalCard code.n species
  encoder_eq : carrier.encoder = (CanonicalDelivery.encoder encoder logical species).submatrix
    (finCongr physical) id
  port_bits : ∀ i : Fin (2 ^ width), (carrier.partition i).2.val =
    bits (selected code place species family band) i.val
  spectator_bits : ∀ i : Fin (2 ^ width), (carrier.partition i).1.val =
    bits (spectators width (selected code place species family band)) i.val

variable {code : CodeBlock} {width : Nat} {place : Placement} {inventory : List GroundFactor}
  {species : MagicSpecies} {family : String} {band : TargetExecution.Pair}
  {carrier : Carrier (Fin (2 ^ width)) species} {encoder : ExactCodeEncoder.Certificate code}

theorem Certificate.addresses
    (c : Certificate code width place inventory species family band carrier encoder) :
    0 < code.n ∧ 0 < code.k ∧ band.2 = band.1 + arity species ∧
      (selected code place species family band).Nodup ∧
      ∀ position ∈ selected code place species family band, position < width := by
  have h := c.accepted
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem Certificate.declared_block
    (c : Certificate code width place inventory species family band carrier encoder)
    (block : Nat) (hblock : block < arity species) :
    (family, band.1 + block) ∈ AddressedPauliMatrix.addresses inventory := by
  have h := c.accepted
  simp only [check, Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.2 block (List.mem_range.mpr hblock))

theorem Certificate.isometry
    (c : Certificate code width place inventory species family band carrier encoder) :
    carrier.encoder.conjTranspose * carrier.encoder = 1 := by
  rw [c.encoder_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  simpa using! CanonicalDelivery.encoder_isometry encoder c.logical species

theorem Certificate.normalized
    (c : Certificate code width place inventory species family band carrier encoder) :
    ∑ i, carrier.prepared i * star (carrier.prepared i) = 1 :=
  PreparationStates.encoded_normalized carrier.encoder c.isometry (ket species)
    (PreparationStates.ket_normalized species)

theorem Certificate.trace
    (c : Certificate code width place inventory species family band carrier encoder)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    Matrix.trace (carrier.targetChannel ρ) = Matrix.trace ρ :=
  PreparationTrace.carrier_trace carrier c.isometry ρ

#verify_clean Certificate.addresses
#verify_clean Certificate.declared_block
#verify_clean Certificate.isometry
#verify_clean Certificate.normalized
#verify_clean Certificate.trace

end FormalRV.Compile.PreparationDeliveryLayout
