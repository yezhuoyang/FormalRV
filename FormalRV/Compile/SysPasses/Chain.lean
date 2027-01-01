import FormalRV.Compile.SysPasses.Census
import FormalRV.Compile.SysPasses.Order
import FormalRV.Compile.SysPasses.Allocation
import FormalRV.Compile.SysPasses.Spans

/-!
# What the staged checkers prove together, at one parameter point

Design: `docs/design/QEC_TO_SYS_PASSES.md` §4.8 and §7.  OCaml: `Sysc.compile_once`
(K4–K6 after each pass, C5 after P5), `Listing_report.listing_report` (L1–L3, C6).

Each checker has its own model and its own soundness theorem (`Census.census_eq`,
`Census.census_keeps`, `Order.check_sound`, `Spans.within_span`, `Allocation.bands_disjoint`).
This module states them over one execution of the listing at one parameter point, so that the
conclusion reads as four properties: completeness of work, causality, the declared span,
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

/-! ## A unit of a listing at one point, and its two projections

`Unit` is a listing unit at one parameter point (guards resolved, loop trip counts and periods
evaluated): operations at their start times with their durations, sequences, loops of `n`
trips every `per`, guards.  `trace` is its execution, as the VMs replay it.  `toKeep` and
`toSpans` are what K6/L2 and C6 spans read of it; `ends` is when every operation of the full
execution ends, the callees' operations included.  `kinds_eq` and `ends_eq` are two of the
links `resource_sound` takes as hypotheses, here proved for every unit: they do not rest on
the OCaml once the listing is read as a `Unit`. -/

/-- A listing unit at one point. -/
inductive Unit (α : Type) where
  | op (a : α) (t d : ℕ)
  /-- an ancilla band `[base, base + len)` the unit allocates at this point -/
  | alloc (base len : ℕ)
  | seq (a b : Unit α)
  /-- `n` trips every `per`; trip `k`'s ancilla addresses are `k * stride` above trip 0's -/
  | loop (n per stride : ℕ) (body : Unit α)
  | guard (taken : Bool) (body : Unit α)
  /-- a loop with a declared trip clock: trip `k` starts at the sum of the steps before it -/
  | clocked (n : ℕ) (step : ℕ → ℕ) (body : Unit α)
  /-- a call: one operation of the caller (kind `a`) at `t`, charged the span `s`; the callee
      runs from `t` -/
  | call (a : α) (t s : ℕ) (callee : Unit α)

/-- Its own execution (what K6 and L2 count): each operation instance with its start and
duration; a call is one instance, of its span. -/
def trace : Unit α → List (α × ℕ × ℕ)
  | .op a t d => [(a, t, d)]
  | .alloc _ _ => []
  | .seq a b => trace a ++ trace b
  | .loop n per _ b => (List.range n).flatMap
    (fun k => (trace b).map (fun x => (x.1, x.2.1 + k * per, x.2.2)))
  | .guard t b => if t then trace b else []
  | .clocked n step b =>
      (List.range n).flatMap (fun k => (trace b).map
        (fun x => (x.1, x.2.1 + ∑ j ∈ Finset.range k, step j, x.2.2)))
  | .call a t s _ => [(a, t, s)]

/-- When every operation of the full execution ends (the callees' operations included). -/
def ends : Unit α → List ℕ
  | .op _ t d => [t + d]
  | .alloc _ _ => []
  | .seq a b => ends a ++ ends b
  | .loop n per _ b => (List.range n).flatMap (fun k => (ends b).map (· + k * per))
  | .guard t b => if t then ends b else []
  | .clocked n step b => (List.range n).flatMap
    (fun k => (ends b).map (· + ∑ j ∈ Finset.range k, step j))
  | .call _ t _ q => (ends q).map (t + ·)

/-- What K6 and L2 read: the operations, sequences, loops and guards. -/
def toKeep : Unit α → Keep.Prog α
  | .op a _ _ => .op a
  | .alloc _ _ => .seq []
  | .seq a b => .seq [toKeep a, toKeep b]
  | .loop n _ _ b => .loop n (toKeep b)
  | .guard t b => .guard t (toKeep b)
  | .clocked n _ b => .loop n (toKeep b)
  | .call a _ _ _ => .op a

/-- What C6 spans reads: the times. -/
def toSpans : Unit α → Spans.Prog
  | .op _ t d => .op t d
  | .alloc _ _ => .skip
  | .seq a b => .seq (toSpans a) (toSpans b)
  | .loop n per _ b => .loop n per (toSpans b)
  | .guard t b => if t then toSpans b else .skip
  | .clocked n step b => .clocked n step (fun _ => toSpans b)
  | .call _ t s q => .call t s (toSpans q)

theorem kinds_eq : (u : Unit α) → (trace u).map (·.1) = Keep.run (toKeep u)
  | .op a t d => by simp [trace, toKeep, Keep.run]
  | .alloc _ _ => by simp [trace, toKeep, Keep.run, Keep.runs]
  | .seq a b => by
      simp only [trace, toKeep, List.map_append, kinds_eq a, kinds_eq b, Keep.run, Keep.runs,
        List.append_nil]
  | .loop n per _ b => by
      simp only [trace, toKeep, Keep.run, List.map_flatMap, List.map_map]
      have h : (fun k => List.map ((·.1) ∘ fun (x : α × ℕ × ℕ) => (x.1, x.2.1 + k * per, x.2.2))
        (trace b)) = fun _ => Keep.run (toKeep b) := by
        funext k; rw [← kinds_eq b]; rfl
      rw [h]
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; simp
  | .guard t b => by cases t <;> simp [trace, toKeep, Keep.run, kinds_eq b]
  | .clocked n step b => by
      simp only [trace, toKeep, Keep.run, List.map_flatMap, List.map_map]
      have h : (fun k => List.map
        ((·.1) ∘ fun (x : α × ℕ × ℕ) => (x.1, x.2.1 + ∑ j ∈ Finset.range k, step j, x.2.2))
        (trace b)) = fun _ => Keep.run (toKeep b) := by
        funext k; rw [← kinds_eq b]; rfl
      rw [h]
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']; simp
  | .call a t s q => by simp [trace, toKeep, Keep.run]

theorem ends_eq : (u : Unit α) → ends u = Spans.ends (toSpans u)
  | .op a t d => by simp [ends, toSpans, Spans.ends]
  | .alloc _ _ => by simp [ends, toSpans, Spans.ends]
  | .seq a b => by simp only [ends, toSpans, Spans.ends, ends_eq a, ends_eq b]
  | .loop n per _ b => by simp only [ends, toSpans, Spans.ends, ends_eq b]
  | .guard t b => by cases t <;> simp [ends, toSpans, Spans.ends, ends_eq b]
  | .clocked n step b => by simp only [ends, toSpans, Spans.ends, ends_eq b]
  | .call a t s q => by simp only [ends, toSpans, Spans.ends, ends_eq q]

/-- Without calls, the full ends are the own trace's ends. -/
def noCalls : Unit α → Bool
  | .op _ _ _ | .alloc _ _ => true
  | .seq a b => noCalls a && noCalls b
  | .loop _ _ _ b | .guard _ b | .clocked _ _ b => noCalls b
  | .call _ _ _ _ => false

theorem trace_ends : (u : Unit α) → noCalls u = true → (trace u).map (fun x => x.2.1 + x.2.2) =
    ends u
  | .op a t d, _ => by simp [trace, ends]
  | .alloc _ _, _ => by simp [trace, ends]
  | .seq a b, h => by
      simp only [noCalls, Bool.and_eq_true] at h
      simp only [trace, ends, List.map_append, trace_ends a h.1, trace_ends b h.2]
  | .loop n per _ b, h => by
      simp only [noCalls] at h
      simp only [trace, ends, List.map_flatMap, List.map_map]
      congr 1; funext k
      rw [← trace_ends b h, List.map_map]
      congr 1; funext x; simp only [Function.comp]; omega
  | .guard t b, h => by
      simp only [noCalls] at h
      cases t <;> simp [trace, ends, trace_ends b h]
  | .clocked n step b, h => by
      simp only [noCalls] at h
      simp only [trace, ends, List.map_flatMap, List.map_map]
      congr 1; funext k
      rw [← trace_ends b h, List.map_map]
      congr 1; funext x; simp only [Function.comp]; omega

/-- The ancilla bands the unit allocates at this point (its own; a callee's are in its frame). -/
def bandsU : Unit α → List (ℕ × ℕ)
  | .op _ _ _ => []
  | .alloc b l => [(b, l)]
  | .seq a b => bandsU a ++ bandsU b
  | .loop n _ st b => (List.range n).flatMap
    (fun k => (bandsU b).map (fun x => (x.1 + k * st, x.2)))
  | .guard t b => if t then bandsU b else []
  | .clocked n _ b => (List.range n).flatMap (fun _ => bandsU b)
  | .call _ _ _ _ => []

/-- An allocation program moved up by `s` addresses. -/
def shiftA : Allocation.Prog → ℕ → Allocation.Prog
  | .alloc b l, s => .alloc (b + s) l
  | .seq a b, s => .seq (shiftA a s) (shiftA b s)
  | .loop n body, s => .loop n (fun k => shiftA (body k) s)

theorem bands_shiftA : (p : Allocation.Prog) → (s : ℕ) →
    Allocation.bands (shiftA p s) = (Allocation.bands p).map (fun x => (x.1 + s, x.2))
  | .alloc b l, s => by simp [shiftA, Allocation.bands]
  | .seq a b, s => by simp [shiftA, Allocation.bands, bands_shiftA a s, bands_shiftA b s]
  | .loop n body, s => by
      simp only [shiftA, Allocation.bands, List.map_flatMap]
      congr 1; funext k; exact bands_shiftA (body k) s

/-- No allocation. -/
def emptyA : Allocation.Prog := .loop 0 (fun _ => .alloc 0 0)

/-- What C5 reads: the bands, a loop's trips moved by their stride. -/
def toAlloc : Unit α → Allocation.Prog
  | .op _ _ _ => emptyA
  | .alloc b l => .alloc b l
  | .seq a b => .seq (toAlloc a) (toAlloc b)
  | .loop n _ st b => .loop n (fun k => shiftA (toAlloc b) (k * st))
  | .guard t b => if t then toAlloc b else emptyA
  | .clocked n _ b => .loop n (fun _ => toAlloc b)
  | .call _ _ _ _ => emptyA

theorem bands_eq : (u : Unit α) → bandsU u = Allocation.bands (toAlloc u)
  | .op _ _ _ => by simp [bandsU, toAlloc, emptyA, Allocation.bands]
  | .alloc b l => by simp [bandsU, toAlloc, Allocation.bands]
  | .seq a b => by simp [bandsU, toAlloc, Allocation.bands, bands_eq a, bands_eq b]
  | .loop n _ st b => by
      simp only [bandsU, toAlloc, Allocation.bands]
      congr 1; funext k; rw [bands_shiftA, bands_eq b]
  | .guard t b => by cases t <;> simp [bandsU, toAlloc, emptyA, Allocation.bands, bands_eq b]
  | .clocked n _ b => by simp only [bandsU, toAlloc, Allocation.bands, bands_eq b]
  | .call _ _ _ _ => by simp [bandsU, toAlloc, emptyA, Allocation.bands]

/-- `resource_sound` for a unit read as a `Unit`: the kinds link and the span link are
theorems, and so is the band link (`bands_eq`, addresses affine in the trip index); what remains
a hypothesis is the timing and cells of each instance for C6 dependences (`evOf`). -/
theorem unit_resource_sound (A : Keep.Prog α) (u : Unit α) (demand : (α → Bool) → ℕ)
    (keys : List (α → Bool)) (span : ℕ) (evOf : α × ℕ × ℕ → Order.Ev C)
    (hkeep : Keep.Keeps A (toKeep u))
    (hdemand : ∀ key ∈ keys, demand key ≤ Census.census key (toKeep u))
    (hspans : Spans.Ok (toSpans u)) (hbound : Spans.bound (toSpans u) ≤ span)
    (horder : Order.Check (fun _ => (0, 0)) ((trace u).map evOf))
    {lo hi : ℕ} (hc5 : Allocation.Checked (toAlloc u) lo hi) :
    (∀ key ∈ keys, demand key ≤ (Keep.run A).countP key ∧ demand key ≤
    ((trace u).map (·.1)).countP key)
    ∧ ((trace u).map evOf).Pairwise (fun a b => Order.Dep a b → a.fin ≤ b.start)
    ∧ (∀ e ∈ ends u, e ≤ span)
    ∧ (bandsU u).Pairwise Allocation.Disjoint := by
  refine ⟨fun key hk => ?_, Order.check_sound _ horder, fun x hx => ?_, ?_⟩
  · have h1 := hdemand key hk
    have hA : Census.census key (toKeep u) = (Keep.run A).countP key := by
      rw [← Census.census_keeps key hkeep, Census.census_eq]
    have hL : Census.census key (toKeep u) = ((trace u).map (·.1)).countP key := by
      rw [kinds_eq, Census.census_eq]
    exact ⟨hA ▸ h1, hL ▸ h1⟩
  · rw [ends_eq] at hx
    exact Spans.within_span _ span hspans hbound _ hx
  · rw [bands_eq]; exact Allocation.bands_disjoint hc5

/-! ## The dependence link for a loop (C6 within a trip, C6 trips across trips)

C6 dependences check each scope in program order (`Order.check_sound` for one trip's events),
and the cross-trip check (F32, F34–F36, `Trip_order.c6_trips`) compares trip k with trip k + d.
Together they order the loop's whole trace. -/

/-- The order a dependence needs. -/
def Ordered (a b : Order.Ev C) : Prop := Order.Dep a b → a.fin ≤ b.start

omit [DecidableEq C] in
/-- A loop's trace, its trips one after another, is ordered when each trip is and every
dependent pair of different trips is. -/
theorem loop_ordered (trips : ℕ → List (Order.Ev C)) (n : ℕ)
    (hin : ∀ k < n, (trips k).Pairwise Ordered)
    (hx : ∀ k k', k < k' → k' < n → ∀ a ∈ trips k, ∀ b ∈ trips k', Ordered a b) :
    ((List.range n).flatMap trips).Pairwise Ordered := by
  rw [List.pairwise_flatMap]
  refine ⟨fun k hk => hin k (List.mem_range.mp hk), ?_⟩
  refine (List.pairwise_lt_range (n := n)).imp_of_mem ?_
  intro k k' _ hk' hlt a ha b hb
  exact hx k k' hlt (List.mem_range.mp hk') a ha b hb

/-- Operation `x` of trip `k`: from `start x k + k * P` to `fin x k + k * P` (times that may read
the trip index, F34), on the cells `acc x k`. -/
def tripEv {β : Type} (P : ℕ) (start fin : β → ℕ → ℕ) (acc : β → ℕ → List (C × Bool)) (k : ℕ)
    (x : β) : Order.Ev C :=
  ⟨start x k + k * P, fin x k - start x k, acc x k⟩

omit [DecidableEq C] in
/-- The loop's trace is ordered under C6 within each trip and the cross-trip check's condition,
`fin x k ≤ d * P + start y (k + d)` for every dependent pair of trips k and k + d < n. -/
theorem loop_trips_ordered {β : Type} (ops : List β) (n P : ℕ) (start fin : β → ℕ → ℕ)
    (acc : β → ℕ → List (C × Bool)) (hwf : ∀ x k, start x k ≤ fin x k)
    (hin : ∀ k < n, (ops.map (tripEv P start fin acc k)).Pairwise Ordered)
    (hcheck : ∀ x ∈ ops, ∀ y ∈ ops, ∀ k d, 1 ≤ d → k + d < n →
      Order.Dep (tripEv P start fin acc k x) (tripEv P start fin acc (k + d) y) →
      fin x k ≤ d * P + start y (k + d)) :
    ((List.range n).flatMap (fun k => ops.map (tripEv P start fin acc k))).Pairwise Ordered := by
  apply loop_ordered _ n hin
  intro k k' hlt hk' a ha b hb hdep
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  obtain ⟨d, rfl⟩ : ∃ d, k' = k + (d + 1) := ⟨k' - k - 1, by omega⟩
  have h := hcheck x hx y hy k (d + 1) (by omega) hk' hdep
  have hw := hwf x k
  have : (k + (d + 1)) * P = k * P + (d + 1) * P := Nat.add_mul _ _ _
  simp only [tripEv, Order.Ev.fin]
  omega

end FormalRV.Compile.SysPasses.Chain
