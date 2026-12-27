import FormalRV.Core.FoldMax
import FormalRV.QParamSpecSys.Core.Bounds
import FormalRV.QParamSpecSys.Core.Laws
import FormalRV.Verifier.ProofGate

/-!
# Proofs that the makespan bounds are lower bounds

This module proves that the numbers computed in `Bounds` bound every feasible schedule. The critical path
bounds every start and hence the makespan (`chainStart_le_start`, `criticalPath_le_achieved`), a feasible
schedule bounds the load at every instant so the area bound holds (`load_le_cap_of_feasible`,
`areaBoundAll_le_achieved`), and together `lowerBound_le_achieved`. The bound is a property of the
program, not of the schedule (`lowerBound_retime`), which gives `optimal_certificate`. Controls show that
the `Nodup` hypothesis is satisfiable and that the conclusion fails without it.

The section titles below label the statements; each assumes `scheduleFeasible`, and (T3) and (T4) also
assume `(ts.map Task.idx).Nodup`:

* (T1) the critical path bounds every start;
* (T2) `criticalPath ≤ achievedMakespan`;
* (T3) `areaBoundAll ≤ achievedMakespan`;
* (T4) `lowerBound ≤ achievedMakespan`;
* (T5) `lowerBound` is invariant under re-timing, so (T4) holds for every schedule of the same program,
  which makes `isProvablyOptimal` a certificate rather than a coincidence of two computations.

Definitions live in `Bounds.lean` and `Schedule.lean`; this file holds proofs only, except the §11
fixtures, which are controls kept beside the theorems they falsify.
-/

namespace FormalRV.QParamSpecSys

open FormalRV.QEC.Parametric
open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser

namespace BoundsProofs

/-! ## §1. The fold lemmas — reusable, and the only induction the critical-path proof needs.

Every column in `Bounds.lean` is a `List.foldl`, so a bound on one is a comparison of two folds.
`foldl_mono` is that comparison, stated once: if each element's contribution is dominated pointwise
and the seeds are ordered, the folds are ordered. -/

/-- **The workhorse.**  Two folds over the same list, compared elementwise.
`F` and `G` are arbitrary — the `match depBetween …` shape of `chainStart`/`releaseOf` is not
special, so the same lemma serves both §3 and §4. -/
theorem foldl_mono {α : Type} (F G : Nat → α → Nat) :
    ∀ (l : List α), (∀ a ∈ l, ∀ x y : Nat, x ≤ y → F x a ≤ G y a) →
      ∀ i j : Nat, i ≤ j → l.foldl F i ≤ l.foldl G j := by
  intro l
  induction l with
  | nil => intro _ i j hij; simpa using! hij
  | cons a t ih =>
      intro h i j hij
      simp only [List.foldl_cons]
      exact ih (fun b hb => h b (List.mem_cons_of_mem a hb)) _ _ (h a (by simp) i j hij)

/-- A `max`-fold never falls below its seed. -/
theorem foldl_max_ge_init {α : Type} (f : α → Nat) :
    ∀ (l : List α) (i : Nat), i ≤ l.foldl (fun acc x => max acc (f x)) i := by
  intro l
  induction l with
  | nil => intro i; simp
  | cons a t ih => intro i; exact le_trans (le_max_left i (f a)) (ih _)

/-- …and it dominates every element.  This is what makes `achievedMakespan` an upper bound on each
task's own finish, which §6 needs in order to fit every window inside `[0, M)`. -/
theorem foldl_max_ge_mem {α : Type} (f : α → Nat) :
    ∀ (l : List α) (i : Nat) (a : α), a ∈ l → f a ≤ l.foldl (fun acc x => max acc (f x)) i := by
  intro l
  induction l with
  | nil => intro i a ha; cases ha
  | cons b t ih =>
      intro i a ha
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact le_trans (le_max_right i (f a)) (foldl_max_ge_init f t _)
      · exact ih _ a ha'

-- foldl_max_le: the one copy is FormalRV.Core.foldl_max_le (Core/FoldMax.lean); the globally-bounded shape is foldl_max_le_of_forall.

/-! ### §1b. The same four, for a bare `List Nat` max-fold.  §7 picks a sweep instant as the
largest start below `u`, and `natMax_eq_or_mem` is what says that instant is one of the starts —
i.e. one of the breakpoints `fitsAtB` actually tested, not an invented time. -/

theorem natMax_le : ∀ (l : List Nat) (i m : Nat), i ≤ m → (∀ x ∈ l, x ≤ m) → l.foldl max i ≤ m := by
  intro l
  induction l with
  | nil => intro i m him _; simpa using! him
  | cons a t ih =>
      intro i m him h
      exact ih _ m (max_le him (h a (by simp))) (fun x hx => h x (List.mem_cons_of_mem a hx))

/-- The maximum is attained — either at the seed or at an element.  A max-fold that could return
some third number would let §7 test an instant no `fitsAtB` sweep ever visited. -/
theorem natMax_eq_or_mem : ∀ (l : List Nat) (i : Nat), l.foldl max i = i ∨ l.foldl max i ∈ l := by
  intro l
  induction l with
  | nil => intro i; left; simp
  | cons a t ih =>
      intro i
      simp only [List.foldl_cons]
      rcases ih (max i a) with h | h
      · have hm : max i a = i ∨ max i a = a := by omega
        rcases hm with hm | hm
        · left; rw [h, hm]
        · right; rw [h, hm]; simp
      · right; exact List.mem_cons_of_mem a h

/-! ## §2. What feasibility gives you, unpacked once. -/

/-- **The release half of `scheduleFeasible`.**  This is the only consequence of feasibility that
the critical-path bound uses: the resource half (`fitsAtB`) plays no part in §3/§4, which is exactly
the sense in which the critical path is "a bound no amount of hardware can beat". -/
theorem releaseOf_le_start (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) (hf : scheduleFeasible P bg cap ts = true) (b : Task) (hb : b ∈ ts) :
    releaseOf P ts b ≤ b.start := by
  simp only [scheduleFeasible, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
  exact (hf b hb).1

/-- **The resource half.**  At `b.start` and with the whole region's breakpoints — the exact
spelling `scheduleFeasible` uses, so §7 may not silently sweep a different instant set. -/
theorem fitsAtB_of_feasible (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) (hf : scheduleFeasible P bg cap ts = true) (b : Task) (hb : b ∈ ts) :
    fitsAtB bg cap (breaks ts) ts b b.start = true := by
  simp only [scheduleFeasible, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
  exact (hf b hb).2

/-- …and what one swept instant of it says on one axis. -/
theorem fitsAtB_load (bg : Res → Nat) (cap : Res → Option Nat) (bks : List Nat)
    (ts : List Task) (b : Task) (t : Nat) (h : fitsAtB bg cap bks ts b t = true)
    (v : Nat) (hv : v ∈ t :: bks.filter (fun u => decide (t < u) && decide (u < t + b.dur)))
    (r : Res) (c : Nat) (hc : cap r = some c) :
    loadAt bg (others ts b) v r + b.demand r ≤ c := by
  simp only [fitsAtB, Bool.and_eq_true] at h
  have h1 := (List.all_eq_true.mp h.1) v hv
  have h2 := (List.all_eq_true.mp h1) r (by cases r <;> simp [Res.all])
  rw [hc] at h2
  simpa using! h2

/-! ## §3. (T1) the critical path is a lower bound on every start. -/

/-- **The chain ending at `b` cannot have started later than `b` did.**

This is the theorem that turns `chainStart` from a computation into a bound.  The induction is on the
fuel, and the step is the observation that `chainStart`'s fold and `releaseOf`'s fold range over the
same predecessors with the same edge weights — `releaseOf` uses `a.start + occ`, `chainStart` uses
`chainStart a + occ`, with `occ = a.siteHold` on a `.site` edge and `a.dur` otherwise in both — so
the induction hypothesis dominates the folds termwise.

It holds at every fuel, not only at `ts.length`.  Stating it only at the fixed point would make the
bound depend on the fuel budget being large enough, which is a defect this layer has hit before. -/
theorem chainStart_le_start (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) (hf : scheduleFeasible P bg cap ts = true) :
    ∀ (n : Nat) (b : Task), b ∈ ts → chainStart P ts n b ≤ b.start := by
  intro n
  induction n with
  | zero => intro b _; simp [chainStart]
  | succ n ih =>
      intro b hb
      refine le_trans ?_ (releaseOf_le_start P bg cap ts hf b hb)
      simp only [chainStart, releaseOf]
      refine foldl_mono _ _ ts ?_ 0 0 (le_refl 0)
      intro a ha x y hxy
      have hIH := ih a ha
      -- The edge kinds are split, not collapsed: `.site` releases at `siteFin` and the other two
      --   at `fin`, and `chainStart`'s `occ` makes exactly the same split.  A single arm here would
      --   be a bound computed with a different release rule — i.e. about a different program.
      cases depBetween P a b with
      | none => simpa using! hxy
      | some kl =>
          obtain ⟨k, lam⟩ := kl
          cases k with
          | site =>
              simp only [relEnd, Task.siteFin]
              exact max_le_max hxy (by omega)
          | record =>
              simp only [relEnd, Task.fin]
              exact max_le_max hxy (by omega)
          | reaction =>
              simp only [relEnd, Task.fin]
              exact max_le_max hxy (by omega)

/-! ## §4. (T2) hence the critical path bounds the makespan. -/

/-- **No feasible schedule of this program finishes before its longest chain.**

`criticalPath` maxes `chainStart … b + b.dur` over `b`; `achievedMakespan` maxes `b.fin = b.start +
b.dur`.  §3 dominates the first by the second termwise, and `foldl_mono` lifts it. -/
theorem criticalPath_le_achieved (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) (hf : scheduleFeasible P bg cap ts = true) :
    criticalPath P ts ≤ achievedMakespan ts := by
  simp only [criticalPath, achievedMakespan]
  refine foldl_mono _ _ ts ?_ 0 0 (le_refl 0)
  intro b hb x y hxy
  have h := chainStart_le_start P bg cap ts hf ts.length b hb
  exact max_le_max hxy (by simp only [Task.fin]; omega)

/-! ## §5. The sum algebra — `foldl (+)` is `List.sum`, and `loadAt` is a filtered sum.

Nothing here is about scheduling.  It is the arithmetic §6 needs, kept separate so that the
counting argument reads as a counting argument. -/

theorem foldl_add_eq_sum {α : Type} (f : α → Nat) :
    ∀ (l : List α) (i : Nat), l.foldl (fun acc a => acc + f a) i = i + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro i; simp
  | cons a t ih => intro i; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

theorem workOn_eq_sum (ts : List Task) (r : Res) :
    workOn ts r = (ts.map (fun a => a.demand r * a.dur)).sum := by
  simp only [workOn, foldl_add_eq_sum, Nat.zero_add]

theorem loadAt_eq_sum (bg : Res → Nat) (ts : List Task) (u : Nat) (r : Res) :
    loadAt bg ts u r
      = bg r + ((ts.filter (fun a => a.start ≤ u && u < a.fin)).map (fun a => a.demand r)).sum := by
  simp only [loadAt]
  congr 1
  have := foldl_add_eq_sum (α := Nat) id
             ((ts.filter (fun a => a.start ≤ u && u < a.fin)).map (fun a => a.demand r)) 0
  simpa using! this

theorem loadAt_nil (bg : Res → Nat) (u : Nat) (r : Res) : loadAt bg [] u r = bg r := by
  simp [loadAt_eq_sum]

/-- The window is spelled `a.start + a.dur`, not `a.fin`, and that is not cosmetic.  Rewriting
`Task.fin` inside the statement leaves the `Decidable` instance mentioning `a.fin` while the
proposition mentions `a.start + a.dur`, and every later `rw` then fails to match. -/
theorem loadAt_cons (ts : List Task) (a : Task) (u : Nat) (r : Res) :
    loadAt noBackground (a :: ts) u r
      = (if a.start ≤ u ∧ u < a.start + a.dur then a.demand r else 0)
        + loadAt noBackground ts u r := by
  simp only [loadAt_eq_sum, noBackground, Nat.zero_add, List.filter_cons]
  by_cases h : a.start ≤ u ∧ u < a.start + a.dur
  · rw [ite_eq_left (show (decide (a.start ≤ u) && decide (u < a.fin)) = true by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h), ite_eq_left h]; simp
  · rw [ite_eq_right (show ¬ (decide (a.start ≤ u) && decide (u < a.fin)) = true by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h), ite_eq_right h]; simp

/-- `∑_{u<M} [s ≤ u < s+d] · w = w·d`, provided the window fits inside `[0, M)`.
This is the whole "area" idea: a task's contribution to the total work is its demand counted once
per instant it is running. -/
theorem sum_indicator (M s d w : Nat) (h : s + d ≤ M) :
    (∑ u ∈ Finset.range M, (if s ≤ u ∧ u < s + d then w else 0)) = w * d := by
  rw [← Finset.sum_filter]
  have hset : (Finset.range M).filter (fun u => s ≤ u ∧ u < s + d) = Finset.Ico s (s + d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_const, Nat.card_Ico]
  simp [Nat.mul_comm]

/-- Filtering by a weaker predicate can only grow a sum of naturals. -/
theorem filter_map_sum_le {α : Type} (f : α → Nat) (p q : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, p a = true → q a = true) →
      ((l.filter p).map f).sum ≤ ((l.filter q).map f).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a t ih =>
      intro h
      have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
      simp only [List.filter_cons]
      by_cases hp : p a = true
      · have hq : q a = true := h a (by simp) hp
        simp only [ite_eq_left hp, ite_eq_left hq, List.map_cons, List.sum_cons]
        omega
      · simp only [ite_eq_right hp]
        by_cases hq : q a = true
        · simp only [ite_eq_left hq, List.map_cons, List.sum_cons]; omega
        · simp only [ite_eq_right hq]; exact ht

/-- **Pulling one task out of a filtered sum — and `Nodup` is what makes it an equality.**

`others ts b` deletes by `idx`.  With a duplicated index it would delete more than `b`, the identity
below would become a strict `>`, and §7's chain would break in the unsafe direction (the bound would
be claimed on too small a load).  This is the single place the `Nodup` hypothesis is used. -/
theorem taskSum_split (f : Task → Nat) (p : Task → Bool) :
    ∀ (l : List Task) (b : Task), b ∈ l → (l.map Task.idx).Nodup → p b = true →
      ((l.filter p).map f).sum
        = f b + (((l.filter (fun a => a.idx != b.idx)).filter p).map f).sum := by
  intro l
  induction l with
  | nil => intro b hb _ _; cases hb
  | cons a t ih =>
      intro b hb hnd hpb
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hb with heq | hbt
      · subst heq
        have hrest : t.filter (fun x => x.idx != b.idx) = t := by
          refine List.filter_eq_self.mpr ?_
          intro x hx
          simp only [bne_iff_ne, ne_eq]
          intro hEq
          exact hnd.1 (hEq ▸ List.mem_map_of_mem hx)
        simp only [List.filter_cons, ite_eq_left hpb, bne_self_eq_false, Bool.false_eq_true,
          ite_false, hrest, List.map_cons, List.sum_cons]
      · have hne : (a.idx != b.idx) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro hEq
          exact hnd.1 (hEq ▸ List.mem_map_of_mem hbt)
        have hIH := ih b hbt hnd.2 hpb
        simp only [List.filter_cons, ite_eq_left hne]
        by_cases hpa : p a = true
        · simp only [ite_eq_left hpa, List.map_cons, List.sum_cons, hIH]; omega
        · simp only [ite_eq_right hpa, hIH]

/-- Load is monotone along any relabelling of instants that keeps every window it met. -/
theorem loadAt_mono (ts : List Task) (u v : Nat) (r : Res)
    (h : ∀ a ∈ ts, a.start ≤ u → u < a.fin → (a.start ≤ v ∧ v < a.fin)) :
    loadAt noBackground ts u r ≤ loadAt noBackground ts v r := by
  simp only [loadAt_eq_sum, noBackground, Nat.zero_add]
  refine filter_map_sum_le _ _ _ ts ?_
  intro a ha hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
  exact h a ha hp.1 hp.2

/-- **Every start is a breakpoint.**  `breaks` sorts and deduplicates, and both steps have to be
shown transparent to membership or §7's chosen instant might not be one the sweep visited.
`Laws.sortBy_perm` is that fact for the sort, and it is cited, not restated. -/
theorem mem_breaks_of_mem (ts : List Task) (a : Task) (ha : a ∈ ts) : a.start ∈ breaks ts := by
  simp only [breaks]
  refine (Laws.sortBy_perm _ _).mem_iff.mpr ?_
  refine List.mem_eraseDups.mpr ?_
  exact List.mem_flatMap.mpr ⟨a, ha, by simp⟩

/-! ## §6. (T3a) the counting core of the area bound.

This half is pure counting and has no `scheduleFeasible` in it.  Work equals the integral of the
instantaneous load; if the load never exceeds `c` on `[0, M)` and every window ends by `M`, the work
is at most `c·M`.  §7 is the other half — that a feasible schedule really does bound the load at
every instant, not just at the ones `fitsAtB` tested. -/

/-- **Work is the integral of the load.**  An equality, not an inequality: with every window
inside `[0, M)` nothing is lost off either end. -/
theorem workOn_eq_sum_load (M : Nat) (r : Res) :
    ∀ (ts : List Task), (∀ a ∈ ts, a.fin ≤ M) →
      workOn ts r = ∑ u ∈ Finset.range M, loadAt noBackground ts u r := by
  intro ts
  induction ts with
  | nil => intro _; simp [workOn_eq_sum, loadAt_nil, noBackground]
  | cons a t ih =>
      intro hfin
      have hIH := ih (fun b hb => hfin b (List.mem_cons_of_mem a hb))
      have ha : a.start + a.dur ≤ M := hfin a (by simp)
      simp only [loadAt_cons]
      rw [Finset.sum_add_distrib, ← hIH, sum_indicator M a.start a.dur (a.demand r) ha]
      simp [workOn_eq_sum]

theorem workOn_le_cap_mul (M c : Nat) (r : Res) (ts : List Task)
    (hfin : ∀ a ∈ ts, a.fin ≤ M) (hload : ∀ u, u < M → loadAt noBackground ts u r ≤ c) :
    workOn ts r ≤ c * M := by
  rw [workOn_eq_sum_load M r ts hfin]
  calc ∑ u ∈ Finset.range M, loadAt noBackground ts u r
      ≤ ∑ _u ∈ Finset.range M, c :=
        Finset.sum_le_sum (fun u hu => hload u (Finset.mem_range.mp hu))
    _ = c * M := by simp [Nat.mul_comm]

/-- **The ceiling is the right rounding.**  `⌈w/c⌉ ≤ M ↔ w ≤ c·M`; rounding down would give a number
smaller than one every schedule exceeds, which is not a bound.
The `none` and `c = 0` arms are `0 ≤ M` — an axis with no declared ceiling imposes no area
constraint, and the theorem must not pretend otherwise. -/
theorem areaBound_le (cap : Res → Option Nat) (ts : List Task) (r : Res) (M : Nat)
    (h : ∀ c, cap r = some c → 0 < c → workOn ts r ≤ c * M) : areaBound cap ts r ≤ M := by
  simp only [areaBound]
  cases hc : cap r with
  | none => simp
  | some c =>
      by_cases hc0 : c = 0
      · simp [hc0]
      · have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
        have hw := h c hc hcpos
        have hb : (c == 0) = false := by simp [hc0]
        show (if (c == 0) = true then 0 else (workOn ts r + c - 1) / c) ≤ M
        rw [hb]
        simp only [Bool.false_eq_true, ite_false]
        have hring : (M + 1) * c = c * M + c := by ring
        have hlt : workOn ts r + c - 1 < (M + 1) * c := by omega
        have := (Nat.div_lt_iff_lt_mul hcpos).mpr hlt
        omega

/-! ## §7. (T3b) a feasible schedule bounds the load at *every* instant.

**`fitsAtB` tests breakpoints, and §6 needs all of `[0, M)`.**  The gap is real and this is
where it is closed.  Given an arbitrary instant `u`:

  * if no task is running at `u`, the load is `0` and there is nothing to prove;
  * otherwise pick a running task `b`.  Feasibility swept `b`'s own window.  Take `v` := the largest
    task start that is `≤ u`, floored at `b.start`.  Then `v` is one of the instants that sweep
    visited (it is `b.start`, or it is some task's start, hence a breakpoint strictly inside `b`'s
    window), and every task running at `u` is already running at `v` — because its start is `≤ u`,
    hence `≤ v` by maximality, and `v ≤ u` is before its finish.

  So `load(u) ≤ load(v) ≤ c`, and the load at the untested instant is bounded by the tested one.
  The direction is load-bearing: `v ≤ u` and the active set only grows going back to `v`. -/
theorem load_le_cap_of_feasible (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) (hf : scheduleFeasible P bg cap ts = true)
    (hnd : (ts.map Task.idx).Nodup) (r : Res) (c : Nat) (hc : cap r = some c) (u : Nat) :
    loadAt noBackground ts u r ≤ c := by
  by_cases hex : ∃ b, b ∈ ts ∧ b.start ≤ u ∧ u < b.fin
  · obtain ⟨b, hb, hbs, hbf⟩ := hex
    have hbf' : u < b.start + b.dur := hbf
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ :
        ∃ v, b.start ≤ v ∧ v ≤ u ∧ (v = b.start ∨ ∃ a ∈ ts, a.start = v)
             ∧ (∀ a ∈ ts, a.start ≤ u → a.start ≤ v) := by
      refine ⟨((ts.map Task.start).filter (fun s => decide (s ≤ u))).foldl max b.start,
              FormalRV.Core.foldl_max_ge_init _ _, ?_, ?_, ?_⟩
      · refine natMax_le _ _ u hbs ?_
        intro x hx
        rw [List.mem_filter] at hx
        simpa using! hx.2
      · rcases natMax_eq_or_mem ((ts.map Task.start).filter (fun s => decide (s ≤ u))) b.start
          with h | h
        · exact Or.inl h
        · rw [List.mem_filter] at h
          obtain ⟨a, ha, hav⟩ := List.mem_map.mp h.1
          exact Or.inr ⟨a, ha, hav⟩
      · intro a ha hau
        refine FormalRV.Core.le_foldl_max _ b.start a.start ?_
        rw [List.mem_filter]
        exact ⟨List.mem_map_of_mem ha, by simpa using! hau⟩
    have hmem : v ∈ b.start :: (breaks ts).filter
        (fun w => decide (b.start < w) && decide (w < b.start + b.dur)) := by
      by_cases hvb : v = b.start
      · rw [hvb]; exact List.mem_cons_self ..
      · obtain ⟨a, ha, hav⟩ : ∃ a ∈ ts, a.start = v := by
          rcases hv3 with h | h
          · exact absurd h hvb
          · exact h
        refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_, ?_⟩)
        · rw [← hav]; exact mem_breaks_of_mem ts a ha
        · have hlt : b.start < v := lt_of_le_of_ne hv1 (Ne.symm hvb)
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          omega
    have hfit := fitsAtB_of_feasible P bg cap ts hf b hb
    have hload := fitsAtB_load bg cap (breaks ts) ts b b.start hfit v hmem r c hc
    have hsplit : loadAt noBackground ts u r
        = b.demand r + loadAt noBackground (others ts b) u r := by
      simp only [loadAt_eq_sum, noBackground, Nat.zero_add, others]
      exact taskSum_split (fun a => a.demand r) _ ts b hb hnd (by simp [hbs, hbf])
    have hmono : loadAt noBackground (others ts b) u r
        ≤ loadAt noBackground (others ts b) v r := by
      refine loadAt_mono _ _ _ _ ?_
      intro a ha h1 h2
      have ha' : a ∈ ts := by rw [others, List.mem_filter] at ha; exact ha.1
      exact ⟨hv4 a ha' h1, lt_of_le_of_lt hv2 h2⟩
    have hbgle : loadAt noBackground (others ts b) v r ≤ loadAt bg (others ts b) v r := by
      simp only [loadAt_eq_sum, noBackground]
      omega
    omega
  · have hnil : ts.filter (fun a => decide (a.start ≤ u) && decide (u < a.fin)) = [] := by
      refine List.filter_eq_nil_iff.mpr ?_
      intro a ha hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hex ⟨a, ha, hp.1, hp.2⟩
    simp [loadAt_eq_sum, noBackground, hnil]

/-! ## §8. (T3) and (T4) — the bounds, assembled. -/

/-- **(T3) on one axis.**  Total work over capacity is a lower bound on the makespan.

**The area bound divides by the full capacity and ignores the background, so it is weaker than it
could be — and that is the safe direction.**  `idle_extract` consumes `bg .decoders` lanes for the
whole makespan, so the capacity actually available to the tasks is `cap − bg` and `⌈work/(cap−bg)⌉`
would be a larger, still-valid bound.  `areaBound` (`Bounds.lean` §4) divides by `cap`, so this
theorem proves the weaker claim.  A reader must not upgrade it: the number certified here is
`⌈work/cap⌉`, not the strongest area bound available.

`bg` is unconstrained in the hypothesis, and that is deliberate — feasibility against a larger
background is a stronger assumption, so quantifying over `bg` makes the theorem apply to the
`noBackground` checks the corpus actually runs as well as to the loaded ones. -/
theorem areaBound_le_achieved (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) (hf : scheduleFeasible P bg cap ts = true)
    (hnd : (ts.map Task.idx).Nodup) (r : Res) :
    areaBound cap ts r ≤ achievedMakespan ts := by
  refine areaBound_le cap ts r (achievedMakespan ts) ?_
  intro c hc _
  refine workOn_le_cap_mul (achievedMakespan ts) c r ts ?_ ?_
  · intro a ha; exact foldl_max_ge_mem Task.fin ts 0 a ha
  · intro u _; exact load_le_cap_of_feasible P bg cap ts hf hnd r c hc u

/-- **(T3) over all five axes.** -/
theorem areaBoundAll_le_achieved (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) (hf : scheduleFeasible P bg cap ts = true)
    (hnd : (ts.map Task.idx).Nodup) :
    areaBoundAll cap ts ≤ achievedMakespan ts := by
  simp only [areaBoundAll]
  exact FormalRV.Core.foldl_max_le _ Res.all 0 _ (Nat.zero_le _)
    (fun r _ => areaBound_le_achieved P bg cap ts hf hnd r)

/-- **(T4) the lower bound is a lower bound.**

Both halves are established — the critical path by §4 and the area bound by §8 — so `lowerBound`,
their maximum, is one too.  It is still not the optimum: the two relaxations do not see each
other, and a resource-constrained optimum can exceed both.  `boundGap`'s docstring says so and this
theorem does not upgrade it. -/
theorem lowerBound_le_achieved (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) (hf : scheduleFeasible P bg cap ts = true)
    (hnd : (ts.map Task.idx).Nodup) :
    lowerBound P cap ts ≤ achievedMakespan ts :=
  max_le (criticalPath_le_achieved P bg cap ts hf) (areaBoundAll_le_achieved P bg cap ts hf hnd)

/-! ## §9. (T5) the bound is a property of the program, not of the schedule.

**Without this, §8 is only about the one list it is handed.**  `lowerBound P cap ts` is a
function of `ts`, and `ts` carries the `start` times — so on its face §8 says "this schedule is no
shorter than a number computed from this schedule".  The theorems here say the number does not
depend on the start times at all: `depBetween` reads `idx`/`sites`/`writes`/`reads`/`adaptive`/
`isDecode`, `chainStart` adds `dur`/`siteHold`, `workOn` adds `demand` — and none of them reads
`start`.  Re-timing therefore leaves `lowerBound` fixed, and §8 applies to every re-timing at once.

That is what makes `isProvablyOptimal` a certificate. -/

/-- Re-timing does not move the dependence graph — `depBetween` never reads `start`. -/
theorem depBetween_retime (P : SysParams) (g : Task → Nat) (a b : Task) :
    depBetween P { a with start := g a } { b with start := g b } = depBetween P a b := rfl

theorem chainStart_retime (P : SysParams) (g : Task → Nat) (ts : List Task) :
    ∀ (n : Nat) (b : Task),
      chainStart P (ts.map (fun a => { a with start := g a })) n { b with start := g b }
        = chainStart P ts n b := by
  intro n
  induction n with
  | zero => intro b; rfl
  | succ n ih =>
      intro b
      simp only [chainStart, List.foldl_map]
      congr 1
      funext acc a
      rw [depBetween_retime]
      cases depBetween P a b with
      | none => rfl
      | some kl => obtain ⟨k, lam⟩ := kl; cases k <;> simp [ih a]

theorem criticalPath_retime (P : SysParams) (g : Task → Nat) (ts : List Task) :
    criticalPath P (ts.map (fun a => { a with start := g a })) = criticalPath P ts := by
  simp only [criticalPath, List.foldl_map, List.length_map]
  congr 1
  funext acc b
  rw [chainStart_retime]

theorem workOn_retime (g : Task → Nat) (ts : List Task) (r : Res) :
    workOn (ts.map (fun a => { a with start := g a })) r = workOn ts r := by
  simp only [workOn, List.foldl_map]

theorem areaBoundAll_retime (cap : Res → Option Nat) (g : Task → Nat) (ts : List Task) :
    areaBoundAll cap (ts.map (fun a => { a with start := g a })) = areaBoundAll cap ts := by
  simp only [areaBoundAll, areaBound, workOn_retime]

/-- **The lower bound is re-timing invariant.** -/
theorem lowerBound_retime (P : SysParams) (cap : Res → Option Nat) (g : Task → Nat)
    (ts : List Task) :
    lowerBound P cap (ts.map (fun a => { a with start := g a })) = lowerBound P cap ts := by
  simp only [lowerBound, criticalPath_retime, areaBoundAll_retime]

/-- **The certificate, as a theorem.**

`isProvablyOptimal` on a feasible listing means: no re-timing of the same instructions is both
feasible and shorter.  "The same instructions" is the scope, and it is the honest one — the
statement quantifies over start times, not over compilations.  A different lowering of the same
`.sysprog` is a different `ts` and this says nothing about it.

`bg'` is allowed to differ: the rival schedule may even be checked against a smaller background
load, and it still cannot beat the bound.  That direction is the safe one. -/
theorem optimal_certificate (P : SysParams) (cap : Res → Option Nat) (ts : List Task)
    (hnd : (ts.map Task.idx).Nodup) (hopt : isProvablyOptimal P cap ts = true)
    (g : Task → Nat) (bg' : Res → Nat)
    (hf' : scheduleFeasible P bg' cap (ts.map (fun a => { a with start := g a })) = true) :
    achievedMakespan ts ≤ achievedMakespan (ts.map (fun a => { a with start := g a })) := by
  have h1 : achievedMakespan ts = lowerBound P cap ts := by
    simpa [isProvablyOptimal] using! hopt
  have hnd' : ((ts.map (fun a => { a with start := g a })).map Task.idx).Nodup := by
    simpa [List.map_map, Function.comp_def] using! hnd
  rw [h1, ← lowerBound_retime P cap g ts]
  exact lowerBound_le_achieved P bg' cap _ hf' hnd'

/-! ## §10. The `Nodup` hypothesis is not an unsatisfiable one.

`unsatisfiable-hypothesis-passes-every-gate` is the trap: a theorem whose hypothesis nothing can
meet is true and worthless.  This section discharges it at the source — every list `tasksOfRegion`
builds has distinct `idx`s, because it `filterMap`s a `zipIdx` and every arm copies the tag straight
into the field.  So §8's second hypothesis is free on the pipeline and never has to be assumed. -/

/-- Generic: a `filterMap` over an index-tagged list that copies the tag into `idx` yields distinct
`idx`s whenever the tags are distinct. -/
theorem filterMap_idx_nodup {α : Type} (F : α × Nat → Option Task) :
    ∀ (l : List (α × Nat)), (l.map Prod.snd).Nodup →
      (∀ si ∈ l, ∀ t, F si = some t → t.idx = si.2) →
      ((l.filterMap F).map Task.idx).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons si t ih =>
      intro hnd hF
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hIH := ih hnd.2 (fun sj hj => hF sj (List.mem_cons_of_mem si hj))
      rw [List.filterMap_cons]
      cases hFsi : F si with
      | none => simpa using! hIH
      | some x =>
          have hx : x.idx = si.2 := hF si (by simp) x hFsi
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, hIH⟩
          intro hmem
          obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
          obtain ⟨sj, hsj, hsjy⟩ := List.mem_filterMap.mp hy
          have hyj : y.idx = sj.2 := hF sj (List.mem_cons_of_mem si hsj) y hsjy
          apply hnd.1
          rw [← hx, ← hyx, hyj]
          exact List.mem_map_of_mem hsj

theorem zipIdx_snd_nodup {α : Type} (l : List α) : ((l.zipIdx).map Prod.snd).Nodup := by
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' 1

/-- **Every region the layer builds has distinct indices.**  All five arms are checked,
including the two that produce nothing (`skip`, `seq`) and the `call` arm's `none` — an unresolvable
callee must not be able to smuggle a task with a foreign index. -/
theorem tasksOfRegion_idx_nodup (P : SysParams) (env : String → Nat) (G : List SysGadget)
    (p : SysProg) : ((tasksOfRegion P env G p).map Task.idx).Nodup := by
  simp only [tasksOfRegion]
  refine filterMap_idx_nodup _ _ (zipIdx_snd_nodup _) ?_
  intro si _ t ht
  cases hs : si.1 with
  | skip => rw [hs] at ht; simp at ht
  | seq a b => rw [hs] at ht; simp at ht
  | op o =>
      rw [hs] at ht
      dsimp only at ht
      by_cases ho : Sched.isIdleOp o = true
      · rw [ite_eq_left ho] at ht; simp at ht
      · rw [ite_eq_right ho] at ht
        injection ht with h
        subst h
        rfl
  | call nm args tm =>
      rw [hs] at ht
      dsimp only [Sched.callTask] at ht
      cases hg : G.find? (fun g => g.name == nm) with
      | none => rw [hg] at ht; simp at ht
      | some g =>
          rw [hg] at ht
          dsimp only at ht
          injection ht with h
          subst h
          rfl
  | forRange v lo hi pd b =>
      rw [hs] at ht
      dsimp only at ht
      injection ht with h
      subst h
      rfl
  | guard records body =>
      rw [hs] at ht
      dsimp only at ht
      injection ht with h
      subst h
      rfl

/-- **The form the artifacts actually need.**  On a region read off a `.sysprog`, feasibility
alone implies the bound — the `Nodup` side condition is discharged by §10. -/
theorem lowerBound_le_achieved_region (P : SysParams) (env : String → Nat) (G : List SysGadget)
    (p : SysProg) (bg : Res → Nat) (cap : Res → Option Nat)
    (hf : scheduleFeasible P bg cap (tasksOfRegion P env G p) = true) :
    lowerBound P cap (tasksOfRegion P env G p) ≤ achievedMakespan (tasksOfRegion P env G p) :=
  lowerBound_le_achieved P bg cap _ hf (tasksOfRegion_idx_nodup P env G p)

/-! ## §11. The controls.

A bound theorem is worthless if its conclusion is true anyway, and this one is easy to write that
way: `criticalPath` and `achievedMakespan` are both maxima over the same list, and a careless reader
could take `≤` for a fact of arithmetic.  It is not.  §11a exhibits a list on which it fails.

The four things pinned here, all measured (`#eval`, read, pinned, removed — no number below was
guessed):

  fixture     feasible  crit  area   LB   achieved   what it controls
  badPair     false      200    50   200      100    (T2)'s conclusion is false without feasibility
  overPair    false      100   200   200      100    (T3)'s conclusion is false without feasibility
  tightPair   true       200    50   200      200    the bound is attained — not a strict `<`
  slackPair   true       200    50   200      600    …and not always attained — not an equality
  optPair     true       100   200   200      200    the area half is load-bearing in `lowerBound` -/

/-- A fixture parameter point.  `depBetween` reads only `decoderLatencyNs`, and no fixture below
carries an `adaptive`/`isDecode` flag, so every field here is inert — deliberately, so that these
controls test the theorem and not a machine table. -/
private def Pc : SysParams :=
  { gate1qNs := 40, gate2qNs := 80, measureNs := 500, resetNs := 500
  , routeLatencyNs := 100, decoderLatencyNs := 1000, magicLatencyNs := 2000, frameUpdateNs := 40 }

/-- One fixture task: index `i`, start `s`, duration `d`, one site `data[q]`, demand `dem` on
`gates` alone.  On `gates` alone, and that is not tidiness: a `fun _ => dem` fixture loads all five
axes at once, so a control meant to straddle the gate limit can fire on `factories` instead and
"pass" for a reason that has nothing to do with what is under test. -/
private def mkT (i s d q dem : Nat) : Task :=
  { idx := i, start := s, dur := d, siteHold := d
  , sites := [(Reg.data, q)], writes := [], reads := []
  , adaptive := false, isDecode := false
  , demand := fun r => if r == Res.gates then dem else 0 }

/-- Every axis capped at 4.  No `none` anywhere — an unbounded axis can never witness a block, and
a control resting on one would pass for free. -/
private def capC : Res → Option Nat := fun _ => some 4

/-! ### §11a. The negative control — the conclusion is false without the hypothesis.

`badPair` runs two instructions on the same qubit at the same instant.  `depBetween` draws a site
edge, so the chain is 200 ns long, but the listing claims to finish in 100.  This is not a bound
that happens to be loose — it is the bound violated, and it is only possible because the listing is
infeasible.  Delete `scheduleFeasible` from (T2) and this is the counterexample. -/
private def badPair : List Task := [mkT 0 0 100 0 1, mkT 1 0 100 0 1]

#guard !scheduleFeasible Pc noBackground capC badPair
#guard criticalPath Pc badPair == 200
#guard achievedMakespan badPair == 100
/-! And so, explicitly: (T2)'s conclusion is false here. -/
#guard achievedMakespan badPair < criticalPath Pc badPair

/-- And the same for the area half, which `badPair` cannot test — its area bound is only 50, so it
would leave (T3) true for the wrong reason.  `overPair` runs two instructions on disjoint qubits
(hence no dependence edge, `criticalPath = 100`) each demanding all four gate slots at once: eight
gate-slots against a cap of four.  The area bound is 200 and the listing claims 100. -/
private def overPair : List Task := [mkT 0 0 100 0 4, mkT 1 0 100 1 4]

#guard !scheduleFeasible Pc noBackground capC overPair
#guard criticalPath Pc overPair == 100
#guard areaBoundAll capC overPair == 200
#guard achievedMakespan overPair == 100
/-! (T3)'s conclusion, false. -/
#guard achievedMakespan overPair < areaBoundAll capC overPair

/-! ### §11b. And it is satisfiable — in both directions.

A bound that is never attained is a weak bound; one that is always attained is an equality wearing a
`≤`.  Neither is the case. -/

/-- Attained: two instructions chained on one qubit, back to back.  `crit = ach = 200`. -/
private def tightPair : List Task := [mkT 0 0 100 0 1, mkT 1 100 100 0 1]

#guard scheduleFeasible Pc noBackground capC tightPair
#guard criticalPath Pc tightPair == 200
#guard achievedMakespan tightPair == 200

/-- Not attained: the same chain, with the second instruction placed 400 ns late.  Still feasible —
`releaseOf = 100 ≤ 500` — and the bound is now loose by 400. -/
private def slackPair : List Task := [mkT 0 0 100 0 1, mkT 1 500 100 0 1]

#guard scheduleFeasible Pc noBackground capC slackPair
#guard criticalPath Pc slackPair == 200
#guard achievedMakespan slackPair == 600

/-! ### §11c. The area half is load-bearing in `lowerBound`, not decoration.

`optPair` is two saturating instructions on disjoint qubits, run one after the other.  No dependence
edge orders them, so the critical path sees only 100 — and the schedule takes 200.  The area bound is
what proves that 200 is optimal.  Drop `areaBoundAll` from `lowerBound` and this listing stops
being certifiable; `isProvablyOptimal` would read `false` on an optimal schedule. -/
private def optPair : List Task := [mkT 0 0 100 0 4, mkT 1 100 100 1 4]

#guard scheduleFeasible Pc noBackground capC optPair
#guard criticalPath Pc optPair == 100
#guard areaBoundAll capC optPair == 200
#guard lowerBound Pc capC optPair == 200
#guard achievedMakespan optPair == 200
#guard isProvablyOptimal Pc capC optPair
/-! The critical path alone would have missed it. -/
#guard criticalPath Pc optPair < achievedMakespan optPair

/-! ## §12. The verifier gate — every theorem above, checked for `sorryAx` and stray axioms. -/

#verify_clean foldl_mono
#verify_clean foldl_max_ge_init
#verify_clean foldl_max_ge_mem
#verify_clean FormalRV.Core.foldl_max_le
#verify_clean natMax_le
#verify_clean natMax_eq_or_mem

#verify_clean releaseOf_le_start
#verify_clean fitsAtB_of_feasible
#verify_clean fitsAtB_load

#verify_clean chainStart_le_start
#verify_clean criticalPath_le_achieved

#verify_clean foldl_add_eq_sum
#verify_clean workOn_eq_sum
#verify_clean loadAt_eq_sum
#verify_clean loadAt_nil
#verify_clean loadAt_cons
#verify_clean sum_indicator
#verify_clean filter_map_sum_le
#verify_clean taskSum_split
#verify_clean loadAt_mono
#verify_clean mem_breaks_of_mem

#verify_clean workOn_eq_sum_load
#verify_clean workOn_le_cap_mul
#verify_clean areaBound_le
#verify_clean load_le_cap_of_feasible

#verify_clean areaBound_le_achieved
#verify_clean areaBoundAll_le_achieved
#verify_clean lowerBound_le_achieved

#verify_clean depBetween_retime
#verify_clean chainStart_retime
#verify_clean criticalPath_retime
#verify_clean workOn_retime
#verify_clean areaBoundAll_retime
#verify_clean lowerBound_retime
#verify_clean optimal_certificate

#verify_clean filterMap_idx_nodup
#verify_clean zipIdx_snd_nodup
#verify_clean tasksOfRegion_idx_nodup
#verify_clean lowerBound_le_achieved_region

end BoundsProofs
end FormalRV.QParamSpecSys
