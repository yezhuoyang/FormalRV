import FormalRV.QParamSpecSys.Machine.AncillaPreparation

/-! Coordinate translation for the compiler's complete-item allocation loops.
The inclusive upper endpoint contains natural subtraction. Moving a base across
that subtraction requires a nonempty batch, established from the actual loop domain.
These laws justify the allocation-specific comparison in preparation outlining;
they do not certify the entire OCaml outlining pass.
-/
namespace FormalRV.QParamSpecSys.PreparationAllocationTranslation
open DecodeBatching
set_option autoImplicit false

/-- Both endpoint spellings name the same last qubit on every executed batch. -/
theorem endpoint (base count capacity index : Nat) (positive : 0 < capacity)
    (present : index < jobs count capacity) :
    base + (index * capacity + size count capacity index - 1) =
      base + index * capacity + size count capacity index - 1 := by
  have nonempty := positive_size positive present
  omega

/-- The exact subtraction-only batch size printed by the compiler. -/
theorem emitted_endpoint (base count capacity index : Nat) (positive : 0 < capacity)
    (present : index < jobs count capacity) :
    base + (index * capacity + (capacity - (capacity - (count - index * capacity))) - 1) =
      base + index * capacity + (capacity - (capacity - (count - index * capacity))) - 1 := by
  simpa only [emitted_size] using endpoint base count capacity index positive present

/-- The moved interval has exactly the requested cardinality, including the final partial batch. -/
theorem width (base count capacity index : Nat) (positive : 0 < capacity)
    (present : index < jobs count capacity) :
    (base + index * capacity + size count capacity index - 1) + 1 -
      (base + index * capacity) = size count capacity index := by
  have nonempty := positive_size positive present
  omega

/-- Changing the physical address never changes the batch's machine bandwidth obligation. -/
theorem request_fits (count bandwidth reset index : Nat) (positive : 0 < reset) :
    MachineContract.ratePerUs
      (size count (AncillaPreparation.capacity bandwidth reset) index) reset ≤ bandwidth :=
  AncillaPreparation.request_fits count bandwidth reset index positive

/-- A zero-sized request is deliberately outside the translation rule's premise. -/
theorem zero_request_counterexample : (5 + (0 + 0 - 1) : Nat) ≠ 5 + 0 + 0 - 1 := by
  decide

#verify_clean endpoint
#verify_clean emitted_endpoint
#verify_clean width
#verify_clean request_fits
#verify_clean zero_request_counterexample
end FormalRV.QParamSpecSys.PreparationAllocationTranslation
