import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4StepChannel
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.Calls.HoareLoop4StepLowering
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.ParityGridPair

/-!
# Fourth-loop phaseup as a record-parity grid

Each fourth-loop phaseup is one record-parity grid (`HoareLoop4StepLowering.phaseCom`, an instance of
`FormalRV.Shor.ProgramAdapters.ParityGridPair.mppCom`). On a superposition whose records are fixed it
multiplies each branch by the product, over the records that read `1`, of that record's masked-phase sign
(`vent_grid`); on any pair it multiplies by the grid's pair coefficient (`vent_grid_pair`). `grid_sign` and
`grid_sign_self` are the grid's sign on one label.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4PhaseConsume

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareLoop4StepLowering
open HoareLoop4StepChannel (ventSign)

/-- the grid's sign on one label whose records are fixed: the product of the selected records'
    masked-phase signs -/
theorem grid_sign (v : String → Nat) (tb : Nat → Nat) (rec base : Nat) (a : Nat → Bool)
    (record : Nat → Bool) (hrec : ∀ b < v "f" + 1, a (rec + b) = record b) :
    (-1 : ℂ) ^ FormalRV.Shor.ProgramAdapters.ParityGridPair.mppCount (phaseMask v tb base) (v "ppBase")
        (v "ppBase" + 2 ^ half v) rec (v "f" + 1) (2 ^ half v) (2 ^ rest v) a =
      ∏ b ∈ Finset.range (v "f" + 1), if record b then ventSign v tb base b a else 1 := by
  rw [FormalRV.Shor.ProgramAdapters.ParityGridPair.mppCount_sign _ _ _ _ _ _ _ a record (fun k hk ↦ hrec k hk)]
  rfl

/-- the grid's sign on one label, its records read off the label itself -/
theorem grid_sign_self (v : String → Nat) (tb : Nat → Nat) (rec base : Nat) (a : Nat → Bool) :
    (-1 : ℂ) ^ FormalRV.Shor.ProgramAdapters.ParityGridPair.mppCount (phaseMask v tb base) (v "ppBase")
        (v "ppBase" + 2 ^ half v) rec (v "f" + 1) (2 ^ half v) (2 ^ rest v) a =
      ∏ b ∈ Finset.range (v "f" + 1), if a (rec + b) then ventSign v tb base b a else 1 :=
  grid_sign v tb rec base a (fun b ↦ a (rec + b)) (fun _ _ ↦ rfl)

/-- one phaseup on a superposition whose records are fixed -/
theorem vent_grid (v : String → Nat) (tb : Nat → Nat) (rec base : Nat)
    (hpr : v "ppBase" + 2 ^ half v + 2 ^ rest v ≤ rec) (hr : rec + (v "f" + 1) ≤ v "dim")
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (lab : ι → Nat → Bool) (record : Nat → Bool)
    (hrec : ∀ x ∈ S, ∀ b < v "f" + 1, lab x (rec + b) = record b) :
    c_eval (phaseCom v tb rec base) (superOf (v "dim") S α lab) =
      superOf (v "dim") S (fun x ↦ α x * ∏ b ∈ Finset.range (v "f" + 1),
        if record b then ventSign v tb base b (lab x) else 1) lab := by
  rw [phaseCom, FormalRV.Shor.ProgramAdapters.ParityGridPair.mpp_super _ _ _ _ _ _ _ _ le_rfl hpr hr S α lab record
    (fun x hx k hk ↦ hrec x hx k hk)]
  exact FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp _ S _ _ lab (fun x hx ↦ by
    rw [grid_sign v tb rec base (lab x) record (fun b hb ↦ hrec x hx b hb)])

/-- one phaseup on any pair: the grid's coefficient -/
theorem vent_grid_pair (v : String → Nat) (tb : Nat → Nat) (rec base : Nat)
    (hpr : v "ppBase" + 2 ^ half v + 2 ^ rest v ≤ rec) (hr : rec + (v "f" + 1) ≤ v "dim")
    (f g : Nat → Bool) :
    c_eval (phaseCom v tb rec base) (outerOf (v "dim") f g) =
      FormalRV.Shor.ProgramAdapters.ParityGridPair.mppKappa (phaseMask v tb base) (v "ppBase") (v "ppBase" + 2 ^ half v) rec
        (v "f" + 1) (2 ^ half v) (2 ^ rest v) f g • outerOf (v "dim") f g :=
  FormalRV.Shor.ProgramAdapters.ParityGridPair.mpp_pair_any _ _ _ _ _ _ _ _ le_rfl hpr hr f g

#verify_clean grid_sign
#verify_clean grid_sign_self
#verify_clean vent_grid
#verify_clean vent_grid_pair

end FormalRV.Audit.Gidney2025.HoareLoop4PhaseConsume
