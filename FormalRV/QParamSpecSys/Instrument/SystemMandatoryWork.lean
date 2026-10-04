import FormalRV.QParamSpecSys.Instrument.SystemExecutionPaths

/-! Mandatory additive work follows the source control flow. Optional guarded bodies cannot
supply mandatory work; calls export a proved local floor at their actual arguments and start.
The rules count source occurrences, independently of any chosen execution schedule. A separate
metric-image proof connects those occurrences to canonical physical resource work or traffic.
-/
namespace FormalRV.QParamSpecSys.SystemMandatoryWork
open FormalRV.System.SysProg SystemInstrumentPaths SystemInstrumentTrace Materialize
set_option autoImplicit false

def amount (weight : Event → Nat) (events : List Event) := (events.map weight).sum

def floor (weight : Event → Nat) (calls : String → List Nat → Nat → Nat)
    (scope : SystemInstrument.Environment) (offset : Nat) : SysProg → Nat
  | .skip => 0
  | .op op => weight ⟨scope, offset, op⟩
  | .seq a b => floor weight calls scope offset a + floor weight calls scope offset b
  | .guard _ _ => 0
  | .forRange name lo hi period body =>
      ((List.range (hi.eval scope - lo.eval scope)).map (fun i ↦ floor weight calls
        (SystemInstrument.bind scope name (lo.eval scope + i))
        (offset + i * period.toNs scope) body)).sum
  | .call name args time => calls name (args.map (fun arg ↦ arg.eval scope))
      (offset + time.toNs scope)

theorem trips_floor (weight : Event → Nat) (allowed : Nat → Language) (lower : Nat → Nat)
    (indices : List Nat)
    (localFloor : ∀ i ∈ indices, ∀ events, allowed i events → lower i ≤ amount weight events)
    (events : List Event) (permitted : trips allowed indices events) :
    (indices.map lower).sum ≤ amount weight events := by
  induction indices generalizing events with
  | nil => subst events; exact Nat.le_refl _
  | cons i rest ih =>
      obtain ⟨first, tail, firstAllowed, tailAllowed, rfl⟩ := permitted
      have firstBound := localFloor i (by simp) first firstAllowed
      have restBound := ih (fun j member ↦ localFloor j (by simp [member])) tail tailAllowed
      simpa only [List.map_cons, List.sum_cons, amount, List.map_append, List.sum_append]
        using Nat.add_le_add firstBound restBound

theorem source_floor (weight : Event → Nat) (allowed : CallLanguages)
    (calls : String → List Nat → Nat → Nat)
    (contracts : ∀ name args start events, allowed name args start events →
      calls name args start ≤ amount weight events)
    (scope : SystemInstrument.Environment) (offset : Nat) (program : SysProg)
    (events : List Event) (permitted : paths allowed scope offset program events) :
    floor weight calls scope offset program ≤ amount weight events := by
  induction program generalizing scope offset events with
  | skip => subst events; exact Nat.le_refl _
  | op op => subst events; simp [floor, amount]
  | seq a b first second =>
      obtain ⟨left, right, leftAllowed, rightAllowed, rfl⟩ := permitted
      simpa only [floor, amount, List.map_append, List.sum_append] using
        Nat.add_le_add (first scope offset left leftAllowed)
          (second scope offset right rightAllowed)
  | guard bands body child => exact Nat.zero_le _
  | forRange name lo hi period body child =>
      exact trips_floor weight _ _ _ (fun i _ ↦ child _ _) events permitted
  | call name args time => exact contracts name _ _ events permitted

theorem reified_metric (weight : Event → Nat) (metric : SysOp → Nat)
    (image : ∀ bindings offset op, opClosed bindings op = true →
      weight ⟨envOf bindings, offset, op⟩ = metric (instantiateOp bindings offset op))
    {events : List Event} {ops : List SysOp} (exact : Reifies events ops) :
    amount weight events = (ops.map metric).sum := by
  induction exact with
  | nil => rfl
  | cons closed tail ih =>
      simp only [amount, List.map_cons, List.sum_cons] at ih ⊢
      rw [image _ _ _ closed, ih]

theorem reified_floor (weight : Event → Nat) (metric : SysOp → Nat)
    (image : ∀ bindings offset op, opClosed bindings op = true →
      weight ⟨envOf bindings, offset, op⟩ = metric (instantiateOp bindings offset op))
    (allowed : CallLanguages) (calls : String → List Nat → Nat → Nat)
    (contracts : ∀ name args start events, allowed name args start events →
      calls name args start ≤ amount weight events)
    (scope : SystemInstrument.Environment) (offset : Nat) (program : SysProg)
    (events : List Event) (permitted : paths allowed scope offset program events)
    (ops : List SysOp) (exact : Reifies events ops) :
    floor weight calls scope offset program ≤ (ops.map metric).sum := by
  rw [← reified_metric weight metric image exact]
  exact source_floor weight allowed calls contracts scope offset program events permitted

#verify_clean trips_floor
#verify_clean source_floor
#verify_clean reified_metric
#verify_clean reified_floor
end FormalRV.QParamSpecSys.SystemMandatoryWork
