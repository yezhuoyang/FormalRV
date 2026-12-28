import FormalRV.Resource.Runtime.Compose

/-!
# The written runtime specification of a program stage

`Resource/Runtime/<stage>.runtime` writes a bound `B` (exact nanoseconds) for one stage of a
paper program at its selected input, against a `.services` file of assumptions. Its meaning:
the stage's events, in program order, admit a valid start-time certificate under the services
whose makespan times the tick is at most `B` (`Satisfies`). By `execution_meets_makespan`,
an execution following that certificate completes every executed event, for every outcome,
within `B` once the services meet their stated durations, capacities and supply.

The table's layer bound is the written `B`, never a tighter number an evaluator prints.

For the full programs the events are too many to list: the checker composes certificates of
units with barriers (`valid_chain`); `satisfies_chain` is the meaning of that composition.
The best bound over several certificates of the same stage is the least written bound of a
nonempty set (`Regressions.bestBound`); each candidate certifies the same events, under the
same services and input.
-/

set_option autoImplicit false

namespace FormalRV.Resource.Runtime

/-- A written runtime specification: the stage's bound in nanoseconds. -/
structure WrittenSpec where
  boundNs : ℚ

/-- **The meaning of a written runtime specification.** -/
def Satisfies (c : Contract) (ready : List ℕ) (events : List Event) (spec : WrittenSpec) : Prop :=
  ∃ ts : List Timed, ts.map Timed.ev = events ∧ Valid c ready ts ∧ boundNs c ts ≤ spec.boundNs

theorem boundNs_nonneg (c : Contract) (hc : 0 ≤ c.tickNs) (ts : List Timed) : 0 ≤ boundNs c ts :=
  mul_nonneg hc (Nat.cast_nonneg _)

/-- **What a satisfied specification guarantees.** Under the service guarantee, every executed
event of every outcome completes within the written bound (in nanoseconds). -/
theorem satisfies_runtime {c : Contract} {ready : List ℕ} {events : List Event} {spec : WrittenSpec}
    (hc : 0 ≤ c.tickNs) (h : Satisfies c ready events spec) :
    ∃ ts : List Timed, ts.map Timed.ev = events ∧ Valid c ready ts ∧
      ∀ (runs : ℕ → Bool) (done : ℕ → ℕ), Guarantee c ts runs done →
        ∀ i, i < ts.length → runs i = true → c.tickNs * (done i : ℚ) ≤ spec.boundNs := by
  obtain ⟨ts, hev, hv, hb⟩ := h
  refine ⟨ts, hev, hv, fun runs done hg i hi hr => le_trans ?_ hb⟩
  have := (execution_meets_makespan hv hg).1 i hi hr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) hc

/-- A larger written bound is still satisfied. -/
theorem satisfies_mono {c : Contract} {ready : List ℕ} {events : List Event} {s s' : WrittenSpec}
    (h : Satisfies c ready events s) (hle : s.boundNs ≤ s'.boundNs) :
    Satisfies c ready events s' := by
  obtain ⟨ts, hev, hv, hb⟩ := h
  exact ⟨ts, hev, hv, le_trans hb hle⟩

/-- The events a chain of units runs, in program order. -/
def chainEvents : List PlanUnit → List Event
  | [] => []
  | (ts, _, _) :: rest => ts.map Timed.ev ++ chainEvents rest

theorem chain_events : ∀ us : List PlanUnit, (chain us).map Timed.ev = chainEvents us
  | [] => rfl
  | (ts, T, s) :: rest => by
    simp only [chain, chainEvents, List.map_append]
    rw [shiftAll_ev, chain_events rest]

/-- **A chain checked unit by unit satisfies the written bound of the whole stage** when the sum
of the units' ticks, times the tick, is within it. -/
theorem satisfies_chain {c : Contract} (hc : 0 ≤ c.tickNs) {s : List ℕ} {us : List PlanUnit}
    (h : ChainOK c s us) {spec : WrittenSpec}
    (hb : c.tickNs * (chainTicks us : ℚ) ≤ spec.boundNs) :
    Satisfies c s (chainEvents us) spec := by
  obtain ⟨hv, hm, -⟩ := valid_chain us s h
  refine ⟨chain us, chain_events us, hv, le_trans ?_ hb⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hc

/-! These results use only the standard axioms: Lean's `#print axioms`, pinned by `#guard_msgs` (the
resource layer imports no proof gate). -/

/-- info: 'FormalRV.Resource.Runtime.satisfies_runtime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms satisfies_runtime
/-- info: 'FormalRV.Resource.Runtime.satisfies_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms satisfies_chain

end FormalRV.Resource.Runtime
