import FormalRV.Compile.System.Protocol.SystemKeyLayout
import FormalRV.Compile.System.Protocol.SystemCheckPrimitive

/-!
Connect finite physical-key normalization to the existing surgery target-coordinate reader.
The canonical layout supplies only that reader's data base and surgery-carrier index. Its other
fields are zero and do not certify source addresses, record placement, or resource allocation.
No physical-key fallback or alternative execution semantics is introduced.
-/

namespace FormalRV.Compile.SystemKeyCoordinates

open SystemKeyLayout

def canonical (layout : Layout) : SystemSurgery.Layout :=
  { dataBase := 0, surgeryAncilla := layout.carrier.2, checkAncillaBase := 0,
    parentAncillaBase := 0, outcomeBase := 0, syndromeBase := 0 }

def targetCoordinate (layout : Layout) (withSurgery : Bool) (raw : Key) : Option Nat :=
  if raw ∈ layout.targets then some (layout.targets.idxOf raw)
  else if withSurgery = true ∧ raw = layout.carrier then some layout.targets.length
  else none

theorem check_ne_carrier {layout : Layout} (valid : Valid layout) {key : Key}
    (member : key ∈ layout.checks) : key.2 ≠ layout.carrier.2 := by
  intro sameIndex
  have same : key = layout.carrier :=
    Prod.ext ((valid.checksAncilla key member).trans valid.carrierAncilla.symm) sameIndex
  exact valid.carrierNotCheck (same ▸ member)

theorem check_address_valid {layout : Layout} (valid : Valid layout) (withSurgery : Bool)
    (check : SystemSurgery.Check) (member : check.ancilla ∈ layout.checks) :
    SystemCheckPrimitive.AddressValid (canonical layout) withSurgery check :=
  ⟨valid.checksAncilla check.ancilla member, fun _ ↦ check_ne_carrier valid member⟩

theorem targetCoordinate_target (layout : Layout) (withSurgery : Bool) {raw : Key}
    (member : raw ∈ layout.targets) :
    targetCoordinate layout withSurgery raw = some (layout.targets.idxOf raw) := by
  simp [targetCoordinate, member]

theorem targetCoordinate_carrier {layout : Layout} (valid : Valid layout) (withSurgery : Bool) :
    targetCoordinate layout withSurgery layout.carrier =
      if withSurgery then some layout.targets.length else none := by
  simp [targetCoordinate, valid.carrierNotTarget]

theorem targetCoordinate_check_none {layout : Layout} (valid : Valid layout)
    (withSurgery : Bool) {key : Key} (member : key ∈ layout.checks) :
    targetCoordinate layout withSurgery key = none := by
  have notCarrier : key ≠ layout.carrier := fun same ↦
    check_ne_carrier valid member (congrArg Prod.snd same)
  simp [targetCoordinate, valid.checksOutsideTargets key member, notCarrier]

/-- The existing target lookup reads exactly the coordinates authorized by this finite layout. -/
theorem targetIndex_rename {layout : Layout} (valid : Valid layout) (withSurgery : Bool)
    (raw : Key) :
    (rename layout raw).bind
      (SystemSurgery.targetIndex layout.targets.length (canonical layout) withSurgery) =
        targetCoordinate layout withSurgery raw := by
  by_cases target : raw ∈ layout.targets
  · simp [rename, targetCoordinate, target, SystemSurgery.targetIndex, canonical,
      List.idxOf_lt_length_of_mem target]
  · by_cases carrier : raw = layout.carrier
    · subst raw
      rw [rename_carrier valid, targetCoordinate_carrier valid]
      simp only [Option.bind_some]
      have carrierKey : layout.carrier = (.anc, layout.carrier.2) :=
        Prod.ext valid.carrierAncilla rfl
      rw [carrierKey]
      simp [SystemSurgery.targetIndex, canonical]
    · by_cases check : raw ∈ layout.checks
      · rw [rename_check valid check, targetCoordinate_check_none valid withSurgery check]
        simp only [Option.bind_some]
        have checkKey : raw = (.anc, raw.2) := Prod.ext (valid.checksAncilla raw check) rfl
        rw [checkKey]
        simp [SystemSurgery.targetIndex, canonical, check_ne_carrier valid check]
      · rw [rename_unknown layout target carrier check]
        simp [targetCoordinate, target, carrier]

/-- Bounds come directly from the existing target-index theorem after the exact correspondence. -/
theorem targetCoordinate_bound {layout : Layout} (valid : Valid layout) (withSurgery : Bool)
    (raw : Key) (index : Nat) (accepted : targetCoordinate layout withSurgery raw = some index) :
    index < layout.targets.length + if withSurgery then 1 else 0 := by
  have shared := (targetIndex_rename valid withSurgery raw).trans accepted
  obtain ⟨renamed, _, indexed⟩ := Option.bind_eq_some_iff.mp shared
  exact SystemSurgeryQuantum.targetIndex_bound _ _ _ renamed index indexed

/-- Target indices and the optional carrier coordinate never identify distinct physical keys. -/
theorem targetCoordinate_injective (layout : Layout) (withSurgery : Bool)
    {left right : Key} {index : Nat}
    (leftAccepted : targetCoordinate layout withSurgery left = some index)
    (rightAccepted : targetCoordinate layout withSurgery right = some index) : left = right := by
  unfold targetCoordinate at leftAccepted rightAccepted
  split at leftAccepted
  next leftTarget =>
    have leftIndex := Option.some.inj leftAccepted
    split at rightAccepted
    next rightTarget =>
      exact (List.idxOf_inj leftTarget).mp (leftIndex.trans (Option.some.inj rightAccepted).symm)
    next notRightTarget =>
      split at rightAccepted
      next carrier =>
        have bound := List.idxOf_lt_length_of_mem leftTarget
        have rightIndex := Option.some.inj rightAccepted
        omega
      next => contradiction
  next notLeftTarget =>
    split at leftAccepted
    next leftCarrier =>
      have leftIndex := Option.some.inj leftAccepted
      split at rightAccepted
      next rightTarget =>
        have bound := List.idxOf_lt_length_of_mem rightTarget
        have rightIndex := Option.some.inj rightAccepted
        omega
      next notRightTarget =>
        split at rightAccepted
        next rightCarrier => exact leftCarrier.2.trans rightCarrier.2.symm
        next => contradiction
    next => contradiction

namespace Controls

private def mixed : Layout :=
  ⟨[(.data, 5), (.anc, 0), (.anc, 1)], (.anc, 21), [(.anc, 22)]⟩

theorem physical_targets_keep_order :
    [(.data, 5), (.anc, 0), (.anc, 1)].map (targetCoordinate mixed true) =
      [some 0, some 1, some 2] := by decide +kernel

theorem carrier_flag_and_check_separation :
    targetCoordinate mixed true (.anc, 21) = some 3 ∧
    targetCoordinate mixed false (.anc, 21) = none ∧
    targetCoordinate mixed true (.anc, 22) = none := by decide +kernel

theorem unknown_data_cannot_bypass_renaming :
    SystemSurgery.targetIndex 3 (canonical mixed) true (.data, 0) = some 0 ∧
    (rename mixed (.data, 0)).bind
      (SystemSurgery.targetIndex 3 (canonical mixed) true) = none := by decide +kernel

end Controls

#verify_clean check_ne_carrier
#verify_clean check_address_valid
#verify_clean targetCoordinate_target
#verify_clean targetCoordinate_carrier
#verify_clean targetCoordinate_check_none
#verify_clean targetIndex_rename
#verify_clean targetCoordinate_bound
#verify_clean targetCoordinate_injective
#verify_clean Controls.physical_targets_keep_order
#verify_clean Controls.carrier_flag_and_check_separation
#verify_clean Controls.unknown_data_cannot_bypass_renaming

end FormalRV.Compile.SystemKeyCoordinates
