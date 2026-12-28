import FormalRV.Compile.Register.WireObservationChart
import FormalRV.Compile.Register.Partial.PartialLogicalShadowObservation

/-!
# Sparse cursor observation as a wire chart

This module shows that the concrete sparse cursor observation satisfies the wire-chart laws: it
builds the `WireObservationChart` `certificate` and proves `observe` and `correct`. Consequently a
source/resource product chart with the same proved bit laws has exactly the same partial trace.
-/

namespace FormalRV.Compile.PartialLogicalObservationChart

open PartialLogicalLayout PartialLogicalSwapBits PartialLogicalSwap

variable {sourceWidth storageWidth : Nat}
  {ports : Fin sourceWidth → Option (Fin storageWidth)}

def certificate (c : Certificate ports) :
    WireObservationChart.Certificate (PartialLogicalShadow.selection ports)
      (Fin (2 ^ storageWidth)) where
  index := PartialLogicalSwapBits.index ports c
  selected := by
    intro h l i
    rw [← active_wire ports c i, bit, PartialLogicalShadow.padding_low]
  inactive := by
    intro wire
    refine Fin.addCases ?_ ?_ wire
    · intro slot outside h a b
      cases hr : reverse ports slot with
      | none => rw [storage_bit, storage_bit, hr]
      | some i =>
        exact False.elim (outside i
          (PartialLogicalShadow.bound ports i slot (reverse_sound ports slot i hr)))
    · intro i outside h a b
      cases hi : ports i with
      | none => exact False.elim (outside i (PartialLogicalShadow.unbound ports i hi))
      | some slot => rw [source_bit, source_bit, hi]

theorem observe [Fintype H] (c : Certificate ports)
    (chart : WireObservationChart.Certificate (PartialLogicalShadow.selection ports) H)
    (ρ : Matrix (Fin (2 ^ (storageWidth + sourceWidth)))
      (Fin (2 ^ (storageWidth + sourceWidth))) ℂ) :
    PartialLogicalShadowObservation.observe c ρ =
      BlockObservation.reduce (ρ.submatrix chart.index chart.index) :=
  WireObservationChart.reduce (certificate c) chart ρ

theorem correct [Fintype H] (c : Certificate ports)
    (chart : WireObservationChart.Certificate (PartialLogicalShadow.selection ports) H)
    (ρ : Matrix (Fin (2 ^ storageWidth)) (Fin (2 ^ storageWidth)) ℂ) :
    BlockObservation.reduce
        ((PartialLogicalShadowObservation.extend ρ).submatrix chart.index chart.index) =
      PartialLogicalReduction.run c ρ := by
  rw [← observe c chart, PartialLogicalShadowObservation.correct]

#verify_clean certificate
#verify_clean observe
#verify_clean correct

end FormalRV.Compile.PartialLogicalObservationChart
