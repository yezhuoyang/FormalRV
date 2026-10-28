import FormalRV.Compile.Register.Partial.PartialLogicalSwapBits
import FormalRV.Compile.Register.Partial.PartialLogicalIndexBits

/-!
# Crossed-coordinate form of the shadow exchange

This module proves `index`: the explicit shadow exchange has an exact crossed-coordinate form in the
generated partial source/storage charts. This is a basis identity for every valid partial selection,
built from the bit laws of `PartialLogicalSwapBits` and `PartialLogicalIndexBits`.
-/

namespace FormalRV.Compile.PartialLogicalCross

open PartialLogicalLayout SystemTensorEmbedding

variable {sourceWidth storageWidth : Nat}
  {ports : Fin sourceWidth → Option (Fin storageWidth)}

theorem index (c : Certificate ports)
    (holes : Fin (2 ^ (sourceWidth - (support ports).length)))
    (hidden : Fin (2 ^ (storageWidth - (support ports).length)))
    (active shadow : Fin (2 ^ (support ports).length)) :
    PartialLogicalSwapBits.index ports c
        (PartialLogicalReduction.index c (hidden, shadow),
          PartialLogicalObservation.sourceIndex ports (holes, active)) =
      paddingIndex storageWidth sourceWidth
        (PartialLogicalReduction.index c (hidden, active),
          PartialLogicalObservation.sourceIndex ports (holes, shadow)) := by
  apply finFunctionFinEquiv.symm.injective
  funext wire
  refine Fin.addCases (fun slot ↦ ?_) (fun i ↦ ?_) wire
  · rw [PartialLogicalSwapBits.storage_bit, PartialLogicalShadow.padding_low]
    cases hr : PartialLogicalSwap.reverse ports slot with
    | none =>
      apply PartialLogicalIndexBits.physical_unused c slot _ hidden shadow active
      intro i hi
      have he := PartialLogicalSwap.reverse_complete ports c i slot hi
      rw [hr] at he
      contradiction
    | some i =>
      exact PartialLogicalIndexBits.bound c holes hidden active i slot
        (PartialLogicalSwap.reverse_sound ports slot i hr)
  · rw [PartialLogicalSwapBits.source_bit, PartialLogicalShadow.padding_high]
    cases hi : ports i with
    | none => exact PartialLogicalIndexBits.source_unbound i hi holes active shadow
    | some slot => exact (PartialLogicalIndexBits.bound c holes hidden shadow i slot hi).symm

#verify_clean index

end FormalRV.Compile.PartialLogicalCross
