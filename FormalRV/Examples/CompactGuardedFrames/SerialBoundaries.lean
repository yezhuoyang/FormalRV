import FormalRV.Examples.CompactGuardedFrames.SerialResources
import FormalRV.QParamSpecSys.Guarded.GuardedClosedCallBlocks
import FormalRV.QParamSpecSys.Instrument.CountedCallPaths

/-! Admit all immediate opaque cell windows of the actual serial source. The call index is
linked to the original pair of argument scopes by exact event equality. Each saved local
implementation retains its whole interface and service reservation, including skipped slack.
This supplies canonical boundary admission; named recursive receipts and guards are separate.
-/
namespace FormalRV.Examples.CompactGuardedFrames.SerialBoundaries
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemInstrumentPaths SystemInstrumentTrace GuardedCallInterface GuardedBoundaryAssembly
open CellResources
open SourceSSA (Variant period delay)
open SerialCell (inputs port)
open SerialState (side pick)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def interfaces (j : Nat) : Interface := interface (port (side j)) j (j * 3500)
def languages (n j : Nat) : Language := language n (port (side j)) j (j * 3500)
def selectedEvents (n : Nat) (choices : Nat → Bool × Bool) (j : Nat) : List Event :=
  events n (port (side j)) j (j * 3500) (pick choices j)

theorem event_order (variant : Variant) (serial : variant ≠ .fast)
    (n : Nat) (choices : Nat → Bool × Bool) :
    (List.range (2 * n)).flatMap (selectedEvents n choices) =
      (List.range n).flatMap (fun i ↦ SourceChoices.rowEvents variant n i (choices i)) := by
  rw [CountedCallPaths.pairs]
  apply congrArg (fun body : Nat → List Event ↦ (List.range n).flatMap body)
  funext i
  have even : side (2 * i) = false := by simp [side]
  have odd : side (2 * i + 1) = true := by simp [side]
  have halfEven : 2 * i / 2 = i := by omega
  have halfOdd : (2 * i + 1) / 2 = i := by omega
  simp only [selectedEvents, SourceChoices.rowEvents, pick, even, odd, port,
    halfEven, halfOdd, Bool.false_eq_true, ↓reduceIte, period, delay, if_neg serial,
    show 2 * i * 3500 = i * 7000 by omega,
    show (2 * i + 1) * 3500 = i * 7000 + 3500 by omega]

theorem actual_calls (variant : Variant) (serial : variant ≠ .fast) (n : Nat)
    (trace : List Event)
    (permitted : SystemExecutionPaths.language (SourceSSA.output variant).gadgets
      (SourceSSA.globals n) 1 (SourceSSA.scope n) 0 (SourceSSA.output variant).body trace) :
    trips (languages n) (List.range (2 * n)) trace := by
  obtain ⟨choices, same⟩ := SourceChoices.every_path variant n trace permitted
  rw [same, ← event_order variant serial n choices]
  exact CountedCallPaths.selected (languages n) (selectedEvents n choices)
    (fun j ↦ SourceChoices.cell_path n (port (side j)) j (j * 3500) (pick choices j)) _

theorem scope (j : Nat) :
    CallMemoryClosedFamily.Scope inputs (GuardedClosedCallAssembly.summaries interfaces j) := by
  cases selected : side j <;> constructor <;>
    simp [GuardedClosedCallAssembly.summaries, interfaces, interface, Interface.summary,
      window, CallMemory.Summary.valid, Lifetimes.unique, inputs, port, selected]

theorem admission (variant : Variant) (serial : variant ≠ .fast) (n : Nat)
    (trace : List Event)
    (permitted : SystemExecutionPaths.language (SourceSSA.output variant).gadgets
      (SourceSSA.globals n) 1 (SourceSSA.scope n) 0 (SourceSSA.output variant).body trace) :
    ∃ block : Block timing env (VerifiedResources.factoryDemand []) trace,
      List.Forall₂ (GuardedCallContracts.CallEvidence timing env
        (VerifiedResources.factoryDemand []) interfaces (fun _ ↦ Protocol.initial [])
        (languages n) (GuardedClosedCallAssembly.summaries interfaces))
        (List.range (2 * n)) block.groups ∧
      block.actions = GuardedClosedCallAssembly.actions interfaces (2 * n) ∧
      ∃ admitted : Admission block inputs (Specifications.supply variant) 3 (period variant * n),
        admitted.memory.final.outside.live.map Lifetimes.Lease.key = inputs := by
  have assembled := GuardedClosedCallBlocks.assemble interfaces (fun _ ↦ Protocol.initial [])
    (languages n) (fun j ↦ j * 3500)
    (fun _ _ h ↦ Nat.mul_lt_mul_of_pos_right h (by decide +kernel)) profile
    (fun j ↦ by simp [interfaces, interface, window, Nat.add_mul])
    inputs (Specifications.supply variant) 3 (2 * n) (by decide +kernel) (by decide +kernel)
    scope (fun j ↦ by simp [inputs, interfaces, interface])
    (by cases variant <;> decide +kernel)
    (fun axis ↦ by
      simpa only [Services.profile, if_neg serial] using Services.machine_profile variant axis)
    (fun j events allowed ↦ local_contract n (port (side j)) j (j * 3500) events allowed)
    trace (actual_calls variant serial n trace permitted)
  have finish : 2 * n * 3500 = period variant * n := by
    simp only [period, if_neg serial]
    omega
  rw [← finish]
  exact assembled

#verify_clean event_order
#verify_clean actual_calls
#verify_clean scope
#verify_clean admission
end FormalRV.Examples.CompactGuardedFrames.SerialBoundaries
