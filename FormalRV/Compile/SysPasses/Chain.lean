import FormalRV.Compile.SysPasses.Census
import FormalRV.Compile.SysPasses.Order
import FormalRV.Compile.SysPasses.Allocation
import FormalRV.Compile.SysPasses.Spans

/-!
# What the staged checkers prove together, at one parameter point

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.8 and §7.  OCaml: `Sysc.compile_shared`
(K4–K6 after each pass, C5 after P5), `Sysc.listing_report` (L1–L3, C6).

Each checker has its own model and its own soundness theorem (`Census.census_eq`,
`Census.census_keeps`, `Order.check_sound`, `Spans.within_span`, `Allocation.bands_disjoint`).
This module states them over one execution of the listing at one parameter point, so that the
conclusion reads as the handoff's item 3: completeness of work, causality, the declared span,
and disjoint ancilla bands.

The execution is a list of timed operation instances `tr`.  What ties the models together is
stated as hypotheses, and these are exactly the links that rest on the OCaml (not on Lean):
* `hkinds`: the trace's operation kinds, in order, are the listing's `run` (the expansion of the
  listing's loops and guards at this point);
* `hspan`: every operation ends within the unit's declared span, as `Spans.within_span` gives
  for the listing's span model;
* `hbands`: the trace's ancilla bands are the allocation model's `bands`.
The checker verdicts are the other hypotheses: K6 (`hkeep`), L2 (`hdemand`), C6 dependences
(`horder`), C5 (`hc5`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.SysPasses.Chain

open FormalRV.Compile.SysPasses

variable {α C : Type} [DecidableEq C]

/-- One executed operation: its kind (what K6 and L2 count), its timing and cells (what C6
compares), and the ancilla band it allocates, if any. -/
structure Exec (α C : Type) where
  kind : α
  ev : Order.Ev C
  band : Option (ℕ × ℕ)

/-- The bands of a trace, in order. -/
def bandsOf (tr : List (Exec α C)) : List (ℕ × ℕ) := tr.filterMap (·.band)

/-- Resource soundness at one point: under the checker verdicts and the three model links,
(1) every kind of demanded work is executed at least as often as demanded, by the allocated
program and by the listing's execution alike; (2) dependent operations are ordered in time;
(3) every operation ends within the declared span; (4) the ancilla bands are pairwise
disjoint. -/
theorem resource_sound (A L : Keep.Prog α) (tr : List (Exec α C)) (demand : (α → Bool) → ℕ)
    (keys : List (α → Bool)) (span : ℕ) (P : Allocation.Prog) (lo hi : ℕ)
    -- checker verdicts
    (hkeep : Keep.Keeps A L)
    (hdemand : ∀ key ∈ keys, demand key ≤ Census.census key L)
    (horder : Order.Check (fun _ => (0, 0)) (tr.map (·.ev)))
    (hc5 : Allocation.Checked P lo hi)
    -- model links (OCaml)
    (hkinds : tr.map (·.kind) = Keep.run L)
    (hspan : ∀ x ∈ tr, x.ev.fin ≤ span)
    (hbands : bandsOf tr = Allocation.bands P) :
    (∀ key ∈ keys, demand key ≤ (Keep.run A).countP key ∧ demand key ≤ (tr.map (·.kind)).countP key)
    ∧ (tr.map (·.ev)).Pairwise (fun a b => Order.Dep a b → a.fin ≤ b.start)
    ∧ (∀ x ∈ tr, x.ev.fin ≤ span)
    ∧ (bandsOf tr).Pairwise Allocation.Disjoint := by
  refine ⟨fun key hk => ?_, Order.check_sound _ horder, hspan, ?_⟩
  · have h1 := hdemand key hk
    have hA : Census.census key L = (Keep.run A).countP key := by
      rw [← Census.census_keeps key hkeep, Census.census_eq]
    have hL : Census.census key L = (tr.map (·.kind)).countP key := by
      rw [hkinds, Census.census_eq]
    exact ⟨hA ▸ h1, hL ▸ h1⟩
  · rw [hbands]; exact Allocation.bands_disjoint hc5

omit [DecidableEq C] in
/-- The span link from the span checker's own model: a unit whose body (as `Spans.Prog`) passes
C6 spans and whose ends are the trace's ends satisfies `hspan`. -/
theorem span_link (q : Spans.Prog) (span : ℕ) (tr : List (Exec α C))
    (hok : Spans.Ok q) (hb : Spans.bound q ≤ span) (hends : tr.map (·.ev.fin) = Spans.ends q) :
    ∀ x ∈ tr, x.ev.fin ≤ span := by
  intro x hx
  have hm : x.ev.fin ∈ Spans.ends q := hends ▸ List.mem_map_of_mem hx
  exact Spans.within_span q span hok hb _ hm

end FormalRV.Compile.SysPasses.Chain
