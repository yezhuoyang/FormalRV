import FormalRV.Compile.Injection.Canonical.CanonicalQuarterExecution
import FormalRV.Compile.Injection.Canonical.CanonicalCompatibleAxes

/-!
# Quarter-rotation branch equations for the canonical Y service

This module proves the quarter-rotation branch equations for the actual canonical Y reset and source
Pauli operators. `branch_channel` takes distinct source axes and `branch_channel_compatible`
compatible ones (`CanonicalCompatibleAxes.Compatible`); both include both rotation signs, all reset
terms and arbitrary entangled inputs.
-/

namespace FormalRV.Compile.CanonicalQuarterChannel

open FormalRV.QParamPPM FormalRV.Framework Instrument
open FormalRV.PauliRotation FormalRV.QParamSpecPPM.Junk
open CanonicalSourceExecution ObservedPreparationExecution
open scoped BigOperators

theorem branch_channel_compatible (dataCapacity width : Nat) (destination : Nat)
    (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (distinct : CanonicalCompatibleAxes.Compatible words)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (carrier : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (negative : Bool) (first second : ExternalInjectionBranches.Slot)
    (initial : CReg → Nat → Bool) (a b : Bool) (ρ : Density (Fin (2 ^ width))) :
    let C := product width words
    let Z := pad_u width (width - (dataCapacity + destination) - 1) σz
    let B := pad_u width (width - (dataCapacity + destination) - 1) σx
    (ExternalQuarterExecution.branch negative (C * Z) B C first second
      ⟨c.carrier.targetChannel ρ, initial⟩ a b).quantum =
      (1 / 2 : ℂ) • conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4) C)
        (conjBy (projHalf B b) (c.carrier.targetChannel ρ)) := by
  dsimp only
  have available := (CanonicalPreparation.carrier_available dataCapacity width .yState
    destination).mp (by rw [carrier]; rfl)
  have bound : dataCapacity + destination < width := by
    change dataCapacity + destination + 1 ≤ width at available
    omega
  let helper : Fin width := ⟨dataCapacity + destination, bound⟩
  let C := product width words
  let Z := pad_u width (width - (dataCapacity + destination) - 1) σz
  let B := pad_u width (width - (dataCapacity + destination) - 1) σx
  have hCC : C * C = 1 := CanonicalCompatibleAxes.square width words bounds distinct
  obtain ⟨hAA, hAB, hCA, hAh, hBh⟩ :=
    CanonicalCompatibleAxes.joint width words bounds distinct helper fresh
  have hY (old : Fin 2) : B * c.carrier.kraus old =
      Complex.I • (C * ((C * Z) * c.carrier.kraus old)) := by
    have he : C * ((C * Z) * c.carrier.kraus old) = Z * c.carrier.kraus old := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc C C Z, hCC, Matrix.one_mul]
    rw [he]
    exact CanonicalInjectionReset.y_invariant dataCapacity width destination c carrier old
  have one (old : Fin 2) :
      (ExternalQuarterExecution.branch negative (C * Z) B C first second
        ⟨conjBy (c.carrier.kraus old) ρ, initial⟩ a b).quantum =
        (1 / 2 : ℂ) • conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4) C)
          (conjBy (projHalf B b) (conjBy (c.carrier.kraus old) ρ)) :=
    ExternalQuarterExecution.channel negative (C * Z) B C (c.carrier.kraus old)
      hAh hBh hAA hCC hAB hCA (hY old) first second initial a b ρ
  change (ExternalQuarterExecution.branch negative (C * Z) B C first second
    ⟨c.carrier.targetChannel ρ, initial⟩ a b).quantum = _
  rw [PreparationExecution.Carrier.target_eq_kraus, ExternalQuarterExecution.branch_sum]
  change (∑ old : Fin 2, (ExternalQuarterExecution.branch negative (C * Z) B C first second
      ⟨conjBy (c.carrier.kraus old) ρ, initial⟩ a b).quantum) = _
  simp_rw [one]
  simp only [conjBy, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  rfl

theorem branch_channel (dataCapacity width : Nat) (destination : Nat)
    (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (distinct : (words.map Prod.snd).Nodup)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (carrier : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (negative : Bool) (first second : ExternalInjectionBranches.Slot)
    (initial : CReg → Nat → Bool) (a b : Bool) (ρ : Density (Fin (2 ^ width))) :
    let C := product width words
    let Z := pad_u width (width - (dataCapacity + destination) - 1) σz
    let B := pad_u width (width - (dataCapacity + destination) - 1) σx
    (ExternalQuarterExecution.branch negative (C * Z) B C first second
      ⟨c.carrier.targetChannel ρ, initial⟩ a b).quantum =
      (1 / 2 : ℂ) • conjBy (rotOf (if negative then -(Real.pi / 4) else Real.pi / 4) C)
        (conjBy (projHalf B b) (c.carrier.targetChannel ρ)) := by
  exact branch_channel_compatible dataCapacity width destination words bounds
    (CanonicalCompatibleAxes.of_distinct distinct) fresh c carrier negative first second initial a
    b ρ

#verify_clean branch_channel_compatible
#verify_clean branch_channel

end FormalRV.Compile.CanonicalQuarterChannel
