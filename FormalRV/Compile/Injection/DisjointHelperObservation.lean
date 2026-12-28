import FormalRV.Compile.Register.Disjoint.DisjointLogicalChart
import FormalRV.Compile.Injection.Canonical.CanonicalHelperDiscard
import FormalRV.Compile.Register.CanonicalPreparationChart

/-! A data observation factors through discarding any disjoint helper. The remaining
spectator observation is generated from wire selections, without a quantum compatibility premise.
The identity holds on arbitrary operators, including correlations with every discarded wire. -/
namespace FormalRV.Compile.DisjointHelperObservation

open PreparationExecution ObservedPreparationExecution
open scoped BigOperators

variable {source width : Nat} {H S : Type*} [Fintype H] [Fintype S]
variable (p : Fin source → Fin width) (q : Fin 1 → Fin width)
  (hp : Function.Injective p) (hq : Function.Injective q) (disjoint : ∀ i j, p i ≠ q j)

noncomputable def remaining
    (helper : WireObservationChart.Certificate q S) (ρ : Matrix S S ℂ) :
    Matrix (Fin (2 ^ source)) (Fin (2 ^ source)) ℂ :=
  BlockObservation.reduce (ρ.submatrix
    (WireObservationChart.hiddenEquiv (DisjointLogicalChart.resource p q hp hq disjoint) helper)
    (WireObservationChart.hiddenEquiv (DisjointLogicalChart.resource p q hp hq disjoint) helper))

omit [Fintype S] in
theorem factor (data : WireObservationChart.Certificate p H)
    (helper : WireObservationChart.Certificate q S)
    (ρ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :
    BlockObservation.reduce (ρ.submatrix data.index data.index) =
      remaining p q hp hq disjoint helper
        (partialTrace (ρ.submatrix helper.index helper.index)) := by
  rw [WireObservationChart.reduce data (DisjointLogicalChart.before p q hp hq disjoint)]
  ext i j
  simp only [BlockObservation.reduce, remaining, Matrix.submatrix_apply, partialTrace,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  · exact WireObservationChart.index
      (DisjointLogicalChart.resource p q hp hq disjoint) helper (h, i) b
  · exact WireObservationChart.index
      (DisjointLogicalChart.resource p q hp hq disjoint) helper (h, j) b

omit [Fintype S] in
theorem remaining_smul (helper : WireObservationChart.Certificate q S)
    (r : ℂ) (ρ : Matrix S S ℂ) :
    remaining p q hp hq disjoint helper (r • ρ) =
      r • remaining p q hp hq disjoint helper ρ := by
  ext i j
  simp [remaining, BlockObservation.reduce, Finset.mul_sum]

omit [Fintype S] in
include hp hq disjoint in
theorem transport (data : WireObservationChart.Certificate p H)
    (helper : WireObservationChart.Certificate q S) (r : ℂ)
    (ρ σ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (equation : partialTrace (ρ.submatrix helper.index helper.index) =
      r • partialTrace (σ.submatrix helper.index helper.index)) :
    BlockObservation.reduce (ρ.submatrix data.index data.index) =
      r • BlockObservation.reduce (σ.submatrix data.index data.index) := by
  rw [factor p q hp hq disjoint data helper, equation, remaining_smul,
    ← factor p q hp hq disjoint data helper]

def canonical (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c) :
    WireObservationChart.Certificate
      (CanonicalPreparationChart.boundedPorts width (dataCapacity + destination) 1
        ((CanonicalPreparation.carrier_available dataCapacity width .yState destination).mp
          (by rw [hc]; rfl))) (Fin c.spectators) where
  index := c.partition.symm
  selected := by
    unfold CanonicalPreparation.carrier at hc
    split at hc
    · rename_i bound
      cases Option.some.inj hc
      exact (CanonicalPreparationChart.fromBound width
        (dataCapacity + destination) 1 bound).selected
    · contradiction
  inactive := by
    unfold CanonicalPreparation.carrier at hc
    split at hc
    · rename_i bound
      cases Option.some.inj hc
      exact (CanonicalPreparationChart.fromBound width
        (dataCapacity + destination) 1 bound).inactive
    · contradiction

theorem canonical_index (dataCapacity width destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c) :
    (canonical dataCapacity width destination c hc).index = c.partition.symm := rfl

theorem canonical_transport (p : Fin source → Fin width) (hp : Function.Injective p)
    (data : WireObservationChart.Certificate p H) (dataCapacity destination : Nat)
    (c : LogicalCarrier (Fin (2 ^ width)) .yState)
    (hc : CanonicalPreparation.carrier dataCapacity width .yState destination = some c)
    (outside : ∀ i, (p i).val ≠ dataCapacity + destination) (r : ℂ)
    (ρ σ : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (equation : CanonicalHelperDiscard.forget c ρ = r • CanonicalHelperDiscard.forget c σ) :
    BlockObservation.reduce (ρ.submatrix data.index data.index) =
      r • BlockObservation.reduce (σ.submatrix data.index data.index) := by
  let helper := canonical dataCapacity width destination c hc
  refine transport p _ hp (fun _ _ _ ↦ Subsingleton.elim _ _) ?_ data helper r ρ σ equation
  intro i j he
  have hj : j.val = 0 := by omega
  apply outside i
  simpa only [CanonicalPreparationChart.boundedPorts, hj, Nat.add_zero] using
    congrArg Fin.val he

#verify_clean factor
#verify_clean remaining_smul
#verify_clean transport
#verify_clean canonical
#verify_clean canonical_index
#verify_clean canonical_transport

end FormalRV.Compile.DisjointHelperObservation
