import FormalRV.Compile.Lowering.Records.AffineLoopLookup

/-!
# Returning an admitted loop summary to the caller record store

This module returns an admitted loop summary into an arbitrary caller record store: the history is
computed from the loop sites and taken branches, and the caller's record base shifts only new
measurement bands. `lookup` gives the lookup after the return, and `miss_preserves_caller` shows
that a proven miss preserves the earlier caller binding.
-/

namespace FormalRV.Compile.AffineLoopReturn

open FormalRV.QParamPPM
open AffineLoopSummary (Entry cell)

theorem lookup (count : Nat) (sites : List Nat) (entries : Nat → Entry)
    (certain : Nat → Bool) (pairs : Nat → Nat → TargetExecution.Pair)
    (taken : Nat → Nat → Bool)
    (executes : ∀ s ∈ sites, certain s = true → ∀ i < count, taken i s = true)
    (reg : CReg) (index : Nat) (result : Option TargetExecution.Pair)
    (accepted : AffineLoopLookup.resolve count sites entries certain pairs reg index = .ok result)
    (base : Nat) (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply ((LoopRecordSummary.executed (List.range count).reverse sites
      (cell entries pairs taken)).map (RecordLedger.shifted base)) caller).lookup reg index =
      (result.map (fun p ↦ (base + p.1, base + p.2))).orElse
        (fun _ ↦ caller.lookup reg index) := by
  rw [RecordLedger.lookup, RecordLedger.latest_shifted,
    AffineLoopLookup.resolve_sound count sites entries certain pairs taken executes
      reg index result accepted]

theorem miss_preserves_caller (count : Nat) (sites : List Nat) (entries : Nat → Entry)
    (certain : Nat → Bool) (pairs : Nat → Nat → TargetExecution.Pair)
    (taken : Nat → Nat → Bool)
    (executes : ∀ s ∈ sites, certain s = true → ∀ i < count, taken i s = true)
    (reg : CReg) (index : Nat)
    (accepted : AffineLoopLookup.resolve count sites entries certain pairs reg index = .ok none)
    (base : Nat) (caller : ExecutionSimulation.Records) :
    (RecordLedger.apply ((LoopRecordSummary.executed (List.range count).reverse sites
      (cell entries pairs taken)).map (RecordLedger.shifted base)) caller).lookup reg index =
      caller.lookup reg index :=
  lookup count sites entries certain pairs taken executes reg index none accepted base caller

#verify_clean lookup
#verify_clean miss_preserves_caller

end FormalRV.Compile.AffineLoopReturn
