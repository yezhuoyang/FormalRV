import FormalRV.Examples.SplitBinding.split1000
import FormalRV.Compile.System.Physical.SystemPrimitiveChannels
import FormalRV.Compile.System.Physical.SystemArenaPrimitive
import FormalRV.QParamSpecSys.Instrument.ChannelSchedule

/-!
The two seam-check bodies in the actual optimized split example. The scheduler starts the
second check's H before completing the first check. This proves that concrete interleaving
preserves every pair of retained syndrome outcomes on arbitrary (possibly entangled) input.
Reset, route, decoder, split, and release operations are not erased by this slice theorem;
their complete resource admission is the imported whole-program certificate.
-/

namespace FormalRV.Examples.SplitBinding.Channels

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpecSys
open FormalRV.Compile FormalRV.System.SysProg
open SystemCheckPhase SystemPrimitiveChannels SystemPrimitiveIndependence

private instance : NeZero split1000.raw.length := ⟨by decide +kernel⟩

/-- Source check order, selected by occurrence ID from the compiled artifact. -/
def canonical : List SysOp :=
  ([3, 6, 7, 9, 5, 10, 11] : List (Fin split1000.raw.length)).map split1000.raw.get

private instance : NeZero canonical.length := ⟨by decide +kernel⟩

def scheduled : IndexedSchedule.Witness split1000.program.env canonical where
  order := [0, 4, 1, 2, 3, 5, 6]
  complete := by decide +kernel
  chronological := by decide +kernel

theorem actual_order : IndexedSchedule.select canonical scheduled.order =
    ([3, 5, 6, 7, 9, 10, 11] : List (Fin split1000.raw.length)).map split1000.raw.get := by
  decide +kernel

theorem named_order :
    ScheduledResources.preservesNamedOrder split1000.program.env canonical scheduled = true := by
  decide +kernel

def firstCheck : SystemSurgery.Check :=
  ⟨false, .x, (.anc, 1),
    [.controlled 1 (.anc, 1) (.data, 0), .controlled 0 (.anc, 1) (.anc, 0)],
    (.c, 0)⟩

def secondCheck : SystemSurgery.Check :=
  ⟨false, .x, (.anc, 2), [.controlled 0 (.anc, 2) (.anc, 0)], (.c, 1)⟩

/-- The selected occurrences are exactly the two check bodies, including record destinations. -/
theorem actual_check_bodies : SystemSurgery.tokenize split1000.program.env canonical =
    some (firstCheck.tokens ++ secondCheck.tokens) := by decide +kernel

def layout : SystemKeyLayout.Layout :=
  ⟨[(.data, 0), (.data, 1)], (.anc, 0), [(.anc, 1), (.anc, 2), (.anc, 3)]⟩

theorem layout_valid : SystemKeyLayout.Valid layout := by decide +kernel

/-- Both operand positions come from the existing physical arena resolver. -/
theorem resolved_gates :
    firstCheck.atoms.mapM (SystemArenaPrimitive.resolveAtom layout) =
      some [.controlled 3 0 .z, .controlled 3 2 .x] ∧
    secondCheck.atoms.mapM (SystemArenaPrimitive.resolveAtom layout) =
      some [.controlled 4 2 .x] := by decide +kernel

theorem resolved_single_wires :
    SystemPhysicalArena.resolve layout firstCheck.ancilla = some 3 ∧
    SystemPhysicalArena.resolve layout secondCheck.ancilla = some 4 := by decide +kernel

-- Coordinates: data 0,1; carrier 2; seam checks 3,4; parent scratch 5; reference 6.
-- This static mathematical arena has seven coordinates; the physical peak remains five.
noncomputable def localMatrix (q : Nat) (M : Matrix (Fin 2) (Fin 2) ℂ) : Square 7 :=
  pad_u 7 (7 - q - 1) M

/-- Existing primitive and readout matrices in the explicit common coordinate convention. -/
noncomputable def matrices (outcomes : Bool × Bool) (i : Fin canonical.length) :
    List (Square 7) :=
  [match i.val with
    | 0 => localMatrix 3 FormalRV.PauliRotation.hMat
    | 1 => (Resolved.controlled 3 0 .z).matrix 7
    | 2 => (Resolved.controlled 3 2 .x).matrix 7
    | 3 => localMatrix 3 (SystemSurgeryQuantum.readout .x outcomes.1)
    | 4 => localMatrix 4 FormalRV.PauliRotation.hMat
    | 5 => (Resolved.controlled 4 2 .x).matrix 7
    | _ => localMatrix 4 (SystemSurgeryQuantum.readout .x outcomes.2)]

theorem inverted_pairs (i j : Fin canonical.length) (before : i.val < j.val)
    (reversed : (scheduled.position j).val < (scheduled.position i).val) :
    j = 4 ∧ (i = 1 ∨ i = 2 ∨ i = 3) := by
  revert i j
  decide +kernel

theorem local_commutation (outcomes : Bool × Bool) (i j : Fin canonical.length)
    (before : i.val < j.val)
    (reversed : (scheduled.position j).val < (scheduled.position i).val) :
    ∀ A ∈ matrices outcomes i, ∀ B ∈ matrices outcomes j, Commute A B := by
  obtain ⟨rfl, hi⟩ := inverted_pairs i j before reversed
  rcases hi with rfl | rfl | rfl
  · intro A hA B hB
    simp only [matrices, List.mem_singleton] at hA hB
    subst A
    subst B
    exact primitive_pad_comm 7 (.controlled 3 0 .z) (by decide +kernel) 4
      (by decide +kernel) FormalRV.PauliRotation.hMat
  · intro A hA B hB
    simp only [matrices, List.mem_singleton] at hA hB
    subst A
    subst B
    exact primitive_pad_comm 7 (.controlled 3 2 .x) (by decide +kernel) 4
      (by decide +kernel) FormalRV.PauliRotation.hMat
  · intro A hA B hB
    simp only [matrices, List.mem_singleton] at hA hB
    subst A
    subst B
    exact PadComm.of_pad (by decide +kernel : (3 : Nat) ≠ 2)
      (SystemSurgeryQuantum.readout .x outcomes.1) FormalRV.PauliRotation.hMat

/-- Both syndrome bits retain their joint branch density and probability on every input. -/
theorem scheduled_check_instrument (ρ : DensityMat 7) :
    (fun outcomes ↦ scheduled.order.foldl
      (fun state i ↦ krausApply (matrices outcomes i) state) ρ) =
    (fun outcomes ↦ (List.finRange canonical.length).foldl
      (fun state i ↦ krausApply (matrices outcomes i) state) ρ) :=
  ChannelSchedule.every_branch scheduled matrices local_commutation ρ

#verify_clean actual_order
#verify_clean named_order
#verify_clean actual_check_bodies
#verify_clean layout_valid
#verify_clean resolved_gates
#verify_clean resolved_single_wires
#verify_clean inverted_pairs
#verify_clean local_commutation
#verify_clean scheduled_check_instrument

end FormalRV.Examples.SplitBinding.Channels
