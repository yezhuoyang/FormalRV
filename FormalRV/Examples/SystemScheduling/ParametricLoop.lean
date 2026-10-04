import FormalRV.QParamSpecSys.LowerBounds.SourceScheduleBounds

/-! The same source loop at every natural iteration count and every printed period. -/
namespace FormalRV.Examples.SystemScheduling.ParametricLoop
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Materialize SourceScheduleBounds

def pulse : SysOp :=
  {kind := .gate1q 0, qubits := [⟨.data, .lit 0, none, none⟩],
    startAt := ⟨.lit 0, .ns⟩}

def source (n period : Nat) : SysProg :=
  .forRange "i" (.lit 0) (.lit n) ⟨.lit period, .ns⟩ (.op pulse)

def trip (period j : Nat) : SysOp := instantiateOp [("i",j)] (j * period) pulse
def trace (n period : Nat) : List SysOp := (List.range n).map (trip period)

theorem trips_expand (period : Nat) (indices : List Nat) :
    Trips [] [] [] [] 0 "i" 0 period (.op pulse) indices (indices.map (trip period)) := by
  induction indices with
  | nil => exact .nil
  | cons j js ih =>
    apply Trips.cons (head := [trip period j]) (tail := js.map (trip period)) _ ih
    have closed : opClosed ([("i",j)] ++ []) pulse = true := by rfl
    simpa only [Nat.zero_add, List.append_nil, trip] using
      (Expands.op (gadgets := []) (globals := []) (locals := [("i",j)])
        (active := []) (offset := j * period) closed)

theorem source_expands (n period : Nat) :
    Expands [] [] [] [] 0 (source n period) (trace n period) := by
  apply Expands.loop
  · rfl
  · simpa [Time.toNs, nexpr_eval, trace] using
      trips_expand period (List.range n)

/-- The lower bound is independent of the source's period, including a zero printed period.
The candidate must be an actually legal retiming; no existence is inferred from the source times. -/
theorem every_schedule_lower (n period : Nat) (timing : SysParams) (env : String → Nat)
    (schedule : Retiming env (trace n period)) {before after : Lifetimes.Ledger}
    (legal : Lifetimes.run timing env schedule.ops before = some after) :
    n * timing.gate1qNs ≤ TextResourceAudit.completionNs timing env schedule.ops := by
  have uses : ∀ op ∈ trace n period, (.data,0) ∈ CausalLowerBounds.occupied env op := by
    intro op member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    simp [trip, instantiateOp, pulse, CausalLowerBounds.occupied, Lifetimes.allocationKeys,
      Lifetimes.workspaceKeys, Lifetimes.usedKeys, Lifetimes.keysOf, Lifetimes.siteKeys,
      siteKeysAt, literalBindings, substOp, substIdx, nexpr_eval]
  have holds : ∀ op ∈ trace n period, opHoldNsAt timing env op.kind = timing.gate1qNs := by
    intro op member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    rfl
  have lower := uniform_same_key_lower schedule legal (.data,0) uses timing.gate1qNs holds
  simpa [trace] using lower

#verify_clean source_expands
#verify_clean every_schedule_lower
end FormalRV.Examples.SystemScheduling.ParametricLoop
