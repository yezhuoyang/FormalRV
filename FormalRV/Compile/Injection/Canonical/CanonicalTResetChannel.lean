import FormalRV.Compile.Injection.Canonical.CanonicalQuarterDiscard
import FormalRV.QParamPPM.T.TProjectionBridge

/-!
# Corrected T-prefix channel for the canonical reset

This module proves the corrected T-prefix channel for the complete canonical T reset, including old-one
storage. `yReference` is a Y carrier on the same wire used as a mathematical reference, not an emitted
service; `t_factor` and `y_factor` factor the two reset Kraus terms, and `corrected_sum` sums the corrected
branches. `branch_channel` and `branch_discard` give the channel with and without the helper, each with a
version for compatible source axes (`branch_channel_compatible`, `branch_discard_compatible`).
-/

namespace FormalRV.Compile.CanonicalTResetChannel

open FormalRV.Framework FormalRV.QParamPPM FormalRV.PauliRotation
open FormalRV.QParamSpecPPM.Junk Instrument QuarterRotEncapsulation
open PreparationExecution ObservedPreparationExecution CanonicalSourceExecution
open CanonicalInjectionReset
open scoped BigOperators

def yReference {width : Nat} (c : LogicalCarrier (Fin (2 ^ width)) .tState) :
    LogicalCarrier (Fin (2 ^ width)) .yState := ⟨c.spectators, c.partition⟩

theorem reference_found (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .tState)
    (hc : CanonicalPreparation.carrier dataCapacity width .tState destination = some c) :
    CanonicalPreparation.carrier dataCapacity width .yState destination = some (yReference c) := by
  unfold CanonicalPreparation.carrier at hc ⊢
  split at hc
  · rename_i h
    cases Option.some.inj hc
    exact dite_eq_left h
  · contradiction

theorem t_factor (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .tState)
    (hc : CanonicalPreparation.carrier dataCapacity width .tState destination = some c)
    (old : Fin 2) :
    c.carrier.kraus old =
      pad_u width (width - (dataCapacity + destination) - 1) TPreparation.prepT *
        pad_u width (width - (dataCapacity + destination) - 1) (erase old) := by
  rw [t_kraus dataCapacity width destination c hc old, pad_u_mul_pad_u,
    ← NamedInjectionPreparation.t_column, column_erase (ket .tState) old]

theorem y_factor (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .tState)
    (hc : CanonicalPreparation.carrier dataCapacity width .tState destination = some c)
    (old : Fin 2) :
    (yReference c).carrier.kraus old =
      pad_u width (width - (dataCapacity + destination) - 1) prepY *
        pad_u width (width - (dataCapacity + destination) - 1) (erase old) := by
  rw [y_kraus dataCapacity width destination (yReference c)
    (reference_found dataCapacity width destination c hc) old, pad_u_mul_pad_u,
    ← NamedInjectionPreparation.y_column, column_erase (ket .yState) old]

theorem corrected_sum {width : Nat} {ι : Type*} [Fintype ι]
    (A B C U : Density (Fin (2 ^ width))) (first second : ExternalInjectionBranches.Slot)
    (different : first ≠ second)
    (initial : CReg → Nat → Bool) (a b : Bool) (ρ : ι → Density (Fin (2 ^ width))) :
    (ExternalInjectionBranches.guard first U
      (ExternalInjectionBranches.branch A B C first second ⟨∑ i, ρ i, initial⟩ a b)).quantum =
      ∑ i, (ExternalInjectionBranches.guard first U
        (ExternalInjectionBranches.branch A B C first second ⟨ρ i, initial⟩ a b)).quantum := by
  simp only [ExternalInjectionBranches.guard,
    (ExternalInjectionBranches.branch_records A B C first second different _ a b).1]
  cases a <;> cases b <;>
    simp [ExternalInjectionBranches.branch, ExternalInjectionBranches.gate,
      measuredState, Matrix.mul_sum, Matrix.sum_mul]

theorem branch_channel_compatible (dataCapacity width destination : Nat)
    (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (distinct : CanonicalCompatibleAxes.Compatible words)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .tState)
    (hc : CanonicalPreparation.carrier dataCapacity width .tState destination = some c)
    (first second : ExternalInjectionBranches.Slot) (different : first ≠ second)
    (initial : CReg → Nat → Bool) (a b : Bool) (ρ : Density (Fin (2 ^ width))) :
    let C := product width words
    let Z := pad_u width (width - (dataCapacity + destination) - 1) σz
    let B := pad_u width (width - (dataCapacity + destination) - 1) σx
    (ExternalInjectionBranches.guard first (rotOf (Real.pi / 4) C)
      (ExternalInjectionBranches.branch (C * Z) B C first second
        ⟨c.carrier.targetChannel ρ, initial⟩ a b)).quantum =
      (1 / 2 : ℂ) • conjBy (rotOf (Real.pi / 8) C)
        (conjBy (projHalf B b) ((yReference c).carrier.targetChannel ρ)) := by
  dsimp only
  have available := (CanonicalPreparation.carrier_available dataCapacity width .tState
    destination).mp (by rw [hc]; rfl)
  have bound : dataCapacity + destination < width := by
    change dataCapacity + destination + 1 ≤ width at available
    omega
  let wire := width - (dataCapacity + destination) - 1
  have hw : wire < width := by dsimp [wire]; omega
  let C := product width words
  let Z := pad_u width wire σz
  let B := pad_u width wire σx
  have hCC := CanonicalCompatibleAxes.square width words bounds distinct
  have commutes := CanonicalInjectionRelations.commutes width words bounds
    ⟨dataCapacity + destination, bound⟩ fresh
  obtain ⟨_, _, _, hAh, hBh⟩ := CanonicalCompatibleAxes.joint width words bounds distinct
    ⟨dataCapacity + destination, bound⟩ fresh
  have one (old : Fin 2) :
      (ExternalInjectionBranches.guard first (rotOf (Real.pi / 4) C)
        (ExternalInjectionBranches.branch (C * Z) B C first second
          ⟨conjBy (c.carrier.kraus old) ρ, initial⟩ a b)).quantum =
        (1 / 2 : ℂ) • conjBy (rotOf (Real.pi / 8) C)
          (conjBy (projHalf B b) (conjBy ((yReference c).carrier.kraus old) ρ)) := by
    change (ExternalInjectionBranches.guard first (rotOf (Real.pi / 4) C)
      (ExternalInjectionBranches.branch (C * Z) B C first second
        ⟨EncodingIsometry.encodeDensity (c.carrier.kraus old) ρ, initial⟩ a b)).quantum = _
    rw [ExternalInjectionBranches.corrected_branch_quantum (C * Z) B C
      (rotOf (Real.pi / 4) C) hAh hBh
      first second different initial a b (c.carrier.kraus old) ρ]
    have h := TProjectionBridge.corrected_branch_channel width wire hw C hCC
      (commutes σz) (commutes σx) a b (conjBy (pad_u width wire (erase old)) ρ)
    rw [← commutes σz] at h
    rw [t_factor dataCapacity width destination c hc old,
      y_factor dataCapacity width destination c hc old]
    simpa only [EncodingIsometry.encodeDensity, conjBy, Matrix.conjTranspose_mul,
      Matrix.mul_assoc] using! h
  change (ExternalInjectionBranches.guard first (rotOf (Real.pi / 4) C)
    (ExternalInjectionBranches.branch (C * Z) B C first second
      ⟨c.carrier.targetChannel ρ, initial⟩ a b)).quantum = _
  rw [Carrier.target_eq_kraus,
    corrected_sum _ _ _ _ first second different, Carrier.target_eq_kraus]
  change (∑ old : Fin 2, (ExternalInjectionBranches.guard first (rotOf (Real.pi / 4) C)
    (ExternalInjectionBranches.branch (C * Z) B C first second
      ⟨conjBy (c.carrier.kraus old) ρ, initial⟩ a b)).quantum) = _
  simp_rw [one]
  simp only [conjBy, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  rfl

theorem branch_channel (dataCapacity width destination : Nat)
    (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (distinct : (words.map Prod.snd).Nodup)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .tState)
    (hc : CanonicalPreparation.carrier dataCapacity width .tState destination = some c)
    (first second : ExternalInjectionBranches.Slot) (different : first ≠ second)
    (initial : CReg → Nat → Bool) (a b : Bool) (ρ : Density (Fin (2 ^ width))) :
    let C := product width words
    let Z := pad_u width (width - (dataCapacity + destination) - 1) σz
    let B := pad_u width (width - (dataCapacity + destination) - 1) σx
    (ExternalInjectionBranches.guard first (rotOf (Real.pi / 4) C)
      (ExternalInjectionBranches.branch (C * Z) B C first second
        ⟨c.carrier.targetChannel ρ, initial⟩ a b)).quantum =
      (1 / 2 : ℂ) • conjBy (rotOf (Real.pi / 8) C)
        (conjBy (projHalf B b) ((yReference c).carrier.targetChannel ρ)) := by
  exact branch_channel_compatible dataCapacity width destination words bounds
    (CanonicalCompatibleAxes.of_distinct distinct) fresh c hc first second different initial a b ρ

theorem branch_discard_compatible (dataCapacity width destination : Nat)
    (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (distinct : CanonicalCompatibleAxes.Compatible words)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .tState)
    (hc : CanonicalPreparation.carrier dataCapacity width .tState destination = some c)
    (first second : ExternalInjectionBranches.Slot) (different : first ≠ second)
    (initial : CReg → Nat → Bool) (a b : Bool) (ρ : Density (Fin (2 ^ width))) :
    let C := product width words
    let Z := pad_u width (width - (dataCapacity + destination) - 1) σz
    let B := pad_u width (width - (dataCapacity + destination) - 1) σx
    CanonicalHelperDiscard.forget (yReference c)
      (ExternalInjectionBranches.guard first (rotOf (Real.pi / 4) C)
        (ExternalInjectionBranches.branch (C * Z) B C first second
          ⟨c.carrier.targetChannel ρ, initial⟩ a b)).quantum =
      (1 / 4 : ℂ) • CanonicalHelperDiscard.forget (yReference c)
        (conjBy (rotOf (Real.pi / 8) C) ρ) := by
  dsimp only
  have available := (CanonicalPreparation.carrier_available dataCapacity width .tState
    destination).mp (by rw [hc]; rfl)
  have bound : dataCapacity + destination < width := by
    change dataCapacity + destination + 1 ≤ width at available
    omega
  have commutes := (CanonicalInjectionRelations.commutes width words bounds
    ⟨dataCapacity + destination, bound⟩ fresh).rotOf (Real.pi / 8)
  have hy := reference_found dataCapacity width destination c hc
  rw [branch_channel_compatible dataCapacity width destination words bounds distinct fresh c hc
    first second different initial a b ρ, CanonicalHelperDiscard.forget_smul,
    CanonicalQuarterDiscard.readout_commutes _ commutes,
    CanonicalQuarterDiscard.reset_commutes dataCapacity width destination (yReference c) hy
      _ commutes,
    CanonicalHelperDiscard.readout dataCapacity width destination (yReference c) hy, smul_smul]
  norm_num

theorem branch_discard (dataCapacity width destination : Nat)
    (words : List Word) (bounds : ∀ w ∈ words, w.2 < width)
    (distinct : (words.map Prod.snd).Nodup)
    (fresh : ∀ w ∈ words, w.2 ≠ dataCapacity + destination)
    (c : LogicalCarrier (Fin (2 ^ width)) .tState)
    (hc : CanonicalPreparation.carrier dataCapacity width .tState destination = some c)
    (first second : ExternalInjectionBranches.Slot) (different : first ≠ second)
    (initial : CReg → Nat → Bool) (a b : Bool) (ρ : Density (Fin (2 ^ width))) :
    let C := product width words
    let Z := pad_u width (width - (dataCapacity + destination) - 1) σz
    let B := pad_u width (width - (dataCapacity + destination) - 1) σx
    CanonicalHelperDiscard.forget (yReference c)
      (ExternalInjectionBranches.guard first (rotOf (Real.pi / 4) C)
        (ExternalInjectionBranches.branch (C * Z) B C first second
          ⟨c.carrier.targetChannel ρ, initial⟩ a b)).quantum =
      (1 / 4 : ℂ) • CanonicalHelperDiscard.forget (yReference c)
        (conjBy (rotOf (Real.pi / 8) C) ρ) := by
  exact branch_discard_compatible dataCapacity width destination words bounds
    (CanonicalCompatibleAxes.of_distinct distinct) fresh c hc first second different initial a b ρ

#verify_clean reference_found
#verify_clean t_factor
#verify_clean y_factor
#verify_clean corrected_sum
#verify_clean branch_channel_compatible
#verify_clean branch_channel
#verify_clean branch_discard_compatible
#verify_clean branch_discard

end FormalRV.Compile.CanonicalTResetChannel
