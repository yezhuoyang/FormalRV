/-
  FormalRV/QParamSpecSys/BoundsProofs.lean — ★★★ **WHY `lowerBound` IS A *BOUND*.**

  ## §0. THE GAP THIS FILE CLOSES

  `Bounds.lean` COMPUTES two numbers and takes their maximum.  Nothing in that file says either
  number is a lower bound on anything: `isProvablyOptimal` compares two computations, and until the
  theorems below existed, agreement between them was a COINCIDENCE — two functions of the same list
  happening to return the same `Nat`.

  ⚠⚠⚠ **A LOWER BOUND IS A UNIVERSALLY QUANTIFIED STATEMENT AND A `def` CANNOT BE ONE.**  What has
  to be proved is that the number is a property of the dependence GRAPH which EVERY feasible
  schedule satisfies.  Three statements, in order of strength:

      (T2)  scheduleFeasible → criticalPath   ≤ achievedMakespan
      (T3)  scheduleFeasible → areaBoundAll   ≤ achievedMakespan
      (T4)  scheduleFeasible → lowerBound     ≤ achievedMakespan
      (T5)  lowerBound is INVARIANT under re-timing — so (T4) transfers to EVERY schedule of the
            same program, which is what makes `isProvablyOptimal` a CERTIFICATE rather than a
            coincidence.  `optimal_certificate` is the headline.

  ## §0b. THE ANTI-VACUITY POSITION, STATED UP FRONT

  ⚠⚠ THE HYPOTHESIS `scheduleFeasible` IS THE WHOLE CONTENT AND IT MUST BE SHOWN TO BE LOAD-BEARING.
  §11a exhibits `badPair`, a two-instruction list on which `criticalPath = 200 > 100 =
  achievedMakespan` — so (T2) is NOT true merely because its conclusion always holds.  Likewise
  `overPair` refutes (T3) without feasibility.  And the bound is neither always attained nor never
  attained: `tightPair` attains it, `slackPair` does not.

  ⚠ (T3) AND (T4) CARRY A SECOND HYPOTHESIS, `(ts.map Task.idx).Nodup`, and it is NOT decoration:
  `others ts b` deletes BY `idx`, so a duplicated index would delete two tasks and the load split in
  §7 would be false.  §10 proves it holds of every list `tasksOfRegion` builds, so the hypothesis is
  not vacuously unsatisfiable — the trap `unsatisfiable-hypothesis-passes-every-gate` records.

  ⚠ House rule: definitions live in `Bounds.lean`/`Schedule.lean`, proofs here (spec ⟂ proof).
  The only exception is the fixtures of §11, which are CONTROLS and belong beside the theorem they
  falsify.

  ⚠ THE IMPORT OF `Laws` IS FOR `sortBy_perm` ALONE — `breaks` is a `sortBy`, and §7 needs to know
  that sorting the breakpoints neither loses nor invents one.  Re-deriving it here would be a second
  vocabulary for the same notion.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpecSys.Bounds
import FormalRV.QParamSpecSys.Laws
import FormalRV.Verifier.ProofGate

namespace FormalRV.QParamSpecSys

open FormalRV.QEC.Parametric
open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser

namespace BoundsProofs

/-! ## §1. THE FOLD LEMMAS — reusable, and the only induction the critical-path proof needs.

⚠ EVERY COLUMN IN `Bounds.lean` IS A `List.foldl`, so a bound on one is a comparison of two folds.
`foldl_mono` is that comparison, stated once: if each element's contribution is dominated pointwise
and the seeds are ordered, the folds are ordered. -/

/-- **THE WORKHORSE.**  Two folds over the SAME list, compared elementwise.
★ `F` and `G` are arbitrary — the `match depBetween …` shape of `chainStart`/`releaseOf` is not
special, so the same lemma serves both §3 and §4. -/
theorem foldl_mono {α : Type} (F G : Nat → α → Nat) :
    ∀ (l : List α), (∀ a ∈ l, ∀ x y : Nat, x ≤ y → F x a ≤ G y a) →
      ∀ i j : Nat, i ≤ j → l.foldl F i ≤ l.foldl G j := by
  intro l
  induction l with
  | nil => intro _ i j hij; simpa using hij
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

/-- …and it dominates every element.  ★ This is what makes `achievedMakespan` an upper bound on each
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

/-- …and it is the LEAST such bound. -/
theorem foldl_max_le {α : Type} (f : α → Nat) :
    ∀ (l : List α) (i m : Nat), i ≤ m → (∀ a ∈ l, f a ≤ m) →
      l.foldl (fun acc x => max acc (f x)) i ≤ m := by
  intro l
  induction l with
  | nil => intro i m him _; simpa using him
  | cons a t ih =>
      intro i m him h
      exact ih _ m (max_le him (h a (by simp))) (fun b hb => h b (List.mem_cons_of_mem a hb))

/-! ### §1b. The same four, for a bare `List Nat` max-fold.  ★ §7 picks a SWEEP INSTANT as the
largest start below `u`, and `natMax_eq_or_mem` is what says that instant is one of the starts —
i.e. one of the breakpoints `fitsAtB` actually tested, not an invented time. -/

theorem natMax_ge_init : ∀ (l : List Nat) (i : Nat), i ≤ l.foldl max i := by
  intro l
  induction l with
  | nil => intro i; simp
  | cons a t ih => intro i; exact le_trans (le_max_left i a) (ih _)

theorem natMax_ge_mem : ∀ (l : List Nat) (i x : Nat), x ∈ l → x ≤ l.foldl max i := by
  intro l
  induction l with
  | nil => intro i x hx; cases hx
  | cons a t ih =>
      intro i x hx
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right i x) (natMax_ge_init t _)
      · exact ih _ x hx'

theorem natMax_le : ∀ (l : List Nat) (i m : Nat), i ≤ m → (∀ x ∈ l, x ≤ m) → l.foldl max i ≤ m := by
  intro l
  induction l with
  | nil => intro i m him _; simpa using him
  | cons a t ih =>
      intro i m him h
      exact ih _ m (max_le him (h a (by simp))) (fun x hx => h x (List.mem_cons_of_mem a hx))

/-- ★ THE MAXIMUM IS ATTAINED — either at the seed or at an element.  A max-fold that could return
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

/-! ## §2. WHAT FEASIBILITY GIVES YOU, unpacked once. -/

/-- **THE RELEASE HALF OF `scheduleFeasible`.**  ★ This is the ONLY consequence of feasibility that
the critical-path bound uses: the resource half (`fitsAtB`) plays no part in §3/§4, which is exactly
the sense in which the critical path is "a bound no amount of hardware can beat". -/
theorem releaseOf_le_start (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) (hf : scheduleFeasible P bg cap ts = true) (b : Task) (hb : b ∈ ts) :
    releaseOf P ts b ≤ b.start := by
  simp only [scheduleFeasible, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
  exact (hf b hb).1

/-- **THE RESOURCE HALF.**  ⚠ AT `b.start` AND WITH THE WHOLE REGION'S BREAKPOINTS — the exact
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
  simpa using h2

/-! ## §3. ★★★ **(T1) THE CRITICAL PATH IS A LOWER BOUND ON EVERY START.** -/

/-- **★★★ THE CHAIN ENDING AT `b` CANNOT HAVE STARTED LATER THAN `b` DID.**

This is the theorem that turns `chainStart` from a computation into a bound.  The induction is on the
FUEL, and the step is the observation that `chainStart`'s fold and `releaseOf`'s fold range over the
SAME predecessors with the SAME edge weights — `releaseOf` uses `a.start + occ`, `chainStart` uses
`chainStart a + occ`, with `occ = a.siteHold` on a `.site` edge and `a.dur` otherwise in BOTH — so
the induction hypothesis dominates the folds termwise.

⚠ IT HOLDS AT EVERY FUEL, NOT ONLY AT `ts.length`.  Stating it only at the fixed point would make the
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
      -- ⚠ THE EDGE KINDS ARE SPLIT, NOT COLLAPSED: `.site` releases at `siteFin` and the other two
      --   at `fin`, and `chainStart`'s `occ` makes exactly the same split.  A single arm here would
      --   be a bound computed with a different release rule — i.e. about a different program.
      cases depBetween P a b with
      | none => simpa using hxy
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

/-! ## §4. ★★★ **(T2) HENCE THE CRITICAL PATH BOUNDS THE MAKESPAN.** -/

/-- **★★★ NO FEASIBLE SCHEDULE OF THIS PROGRAM FINISHES BEFORE ITS LONGEST CHAIN.**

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

/-! ## §5. THE SUM ALGEBRA — `foldl (+)` is `List.sum`, and `loadAt` is a filtered sum.

★ NOTHING HERE IS ABOUT SCHEDULING.  It is the arithmetic §6 needs, kept separate so that the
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
  simpa using this

theorem loadAt_nil (bg : Res → Nat) (u : Nat) (r : Res) : loadAt bg [] u r = bg r := by
  simp [loadAt_eq_sum]

/-- ⚠ THE WINDOW IS SPELLED `a.start + a.dur`, NOT `a.fin`, AND THAT IS NOT COSMETIC.  Rewriting
`Task.fin` inside the statement leaves the `Decidable` instance mentioning `a.fin` while the
proposition mentions `a.start + a.dur`, and every later `rw` then fails to match. -/
theorem loadAt_cons (ts : List Task) (a : Task) (u : Nat) (r : Res) :
    loadAt noBackground (a :: ts) u r
      = (if a.start ≤ u ∧ u < a.start + a.dur then a.demand r else 0)
        + loadAt noBackground ts u r := by
  simp only [loadAt_eq_sum, noBackground, Nat.zero_add, List.filter_cons]
  by_cases h : a.start ≤ u ∧ u < a.start + a.dur
  · rw [if_pos (show (decide (a.start ≤ u) && decide (u < a.fin)) = true by
          simpa [Task.fin] using h), if_pos h]; simp
  · rw [if_neg (show ¬ (decide (a.start ≤ u) && decide (u < a.fin)) = true by
          simpa [Task.fin] using h), if_neg h]; simp

/-- `∑_{u<M} [s ≤ u < s+d] · w = w·d`, provided the window fits inside `[0, M)`.
★ THIS IS THE WHOLE "AREA" IDEA: a task's contribution to the total work is its demand counted once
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

/-- Filtering by a WEAKER predicate can only grow a sum of naturals. -/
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
        simp only [if_pos hp, if_pos hq, List.map_cons, List.sum_cons]
        omega
      · simp only [if_neg hp]
        by_cases hq : q a = true
        · simp only [if_pos hq, List.map_cons, List.sum_cons]; omega
        · simp only [if_neg hq]; exact ht

/-- **★★ PULLING ONE TASK OUT OF A FILTERED SUM — AND `Nodup` IS WHAT MAKES IT AN EQUALITY.**

`others ts b` deletes by `idx`.  With a duplicated index it would delete MORE than `b`, the identity
below would become a strict `>`, and §7's chain would break in the unsafe direction (the bound would
be claimed on too small a load).  ⚠ This is the single place the `Nodup` hypothesis is used. -/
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
        simp only [List.filter_cons, if_pos hpb, bne_self_eq_false, Bool.false_eq_true,
          if_false, hrest, List.map_cons, List.sum_cons]
      · have hne : (a.idx != b.idx) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro hEq
          exact hnd.1 (hEq ▸ List.mem_map_of_mem hbt)
        have hIH := ih b hbt hnd.2 hpb
        simp only [List.filter_cons, if_pos hne]
        by_cases hpa : p a = true
        · simp only [if_pos hpa, List.map_cons, List.sum_cons, hIH]; omega
        · simp only [if_neg hpa, hIH]

/-- Load is monotone along any relabelling of instants that keeps every window it met. -/
theorem loadAt_mono (ts : List Task) (u v : Nat) (r : Res)
    (h : ∀ a ∈ ts, a.start ≤ u → u < a.fin → (a.start ≤ v ∧ v < a.fin)) :
    loadAt noBackground ts u r ≤ loadAt noBackground ts v r := by
  simp only [loadAt_eq_sum, noBackground, Nat.zero_add]
  refine filter_map_sum_le _ _ _ ts ?_
  intro a ha hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
  exact h a ha hp.1 hp.2

/-- **EVERY START IS A BREAKPOINT.**  ⚠ `breaks` SORTS AND DEDUPLICATES, and both steps have to be
shown transparent to membership or §7's chosen instant might not be one the sweep visited.
★ `Laws.sortBy_perm` is that fact for the sort, and it is CITED, not restated. -/
theorem mem_breaks_of_mem (ts : List Task) (a : Task) (ha : a ∈ ts) : a.start ∈ breaks ts := by
  simp only [breaks]
  refine (Laws.sortBy_perm _ _).mem_iff.mpr ?_
  refine List.mem_eraseDups.mpr ?_
  exact List.mem_flatMap.mpr ⟨a, ha, by simp⟩

/-! ## §6. ★★★ **(T3a) THE COUNTING CORE OF THE AREA BOUND.**

⚠⚠ THIS HALF IS PURE COUNTING AND HAS NO `scheduleFeasible` IN IT.  Work equals the integral of the
instantaneous load; if the load never exceeds `c` on `[0, M)` and every window ends by `M`, the work
is at most `c·M`.  §7 is the other half — that a feasible schedule really does bound the load at
EVERY instant, not just at the ones `fitsAtB` tested. -/

/-- **★★★ WORK IS THE INTEGRAL OF THE LOAD.**  An EQUALITY, not an inequality: with every window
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

/-- **THE CEILING IS THE RIGHT ROUNDING.**  `⌈w/c⌉ ≤ M ↔ w ≤ c·M`; rounding down would give a number
smaller than one every schedule exceeds, which is not a bound.
⚠ THE `none` AND `c = 0` ARMS ARE `0 ≤ M` — an axis with no declared ceiling imposes no area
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
        simp only [Bool.false_eq_true, if_false]
        have hring : (M + 1) * c = c * M + c := by ring
        have hlt : workOn ts r + c - 1 < (M + 1) * c := by omega
        have := (Nat.div_lt_iff_lt_mul hcpos).mpr hlt
        omega

/-! ## §7. ★★★ **(T3b) A FEASIBLE SCHEDULE BOUNDS THE LOAD AT *EVERY* INSTANT.**

⚠⚠⚠ **`fitsAtB` TESTS BREAKPOINTS, AND §6 NEEDS ALL OF `[0, M)`.**  The gap is real and this is
where it is closed.  Given an arbitrary instant `u`:

  * if NO task is running at `u`, the load is `0` and there is nothing to prove;
  * otherwise pick a running task `b`.  Feasibility swept `b`'s own window.  Take `v` := the LARGEST
    task start that is `≤ u`, floored at `b.start`.  Then `v` is one of the instants that sweep
    visited (it is `b.start`, or it is some task's start, hence a breakpoint strictly inside `b`'s
    window), and EVERY task running at `u` is already running at `v` — because its start is `≤ u`,
    hence `≤ v` by maximality, and `v ≤ u` is before its finish.

  ★ So `load(u) ≤ load(v) ≤ c`, and the load at the untested instant is bounded by the tested one.
  ⚠ THE DIRECTION IS LOAD-BEARING: `v ≤ u` and the active set only GROWS going back to `v`. -/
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
              natMax_ge_init _ _, ?_, ?_, ?_⟩
      · refine natMax_le _ _ u hbs ?_
        intro x hx
        rw [List.mem_filter] at hx
        simpa using hx.2
      · rcases natMax_eq_or_mem ((ts.map Task.start).filter (fun s => decide (s ≤ u))) b.start
          with h | h
        · exact Or.inl h
        · rw [List.mem_filter] at h
          obtain ⟨a, ha, hav⟩ := List.mem_map.mp h.1
          exact Or.inr ⟨a, ha, hav⟩
      · intro a ha hau
        refine natMax_ge_mem _ b.start a.start ?_
        rw [List.mem_filter]
        exact ⟨List.mem_map_of_mem ha, by simpa using hau⟩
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

/-! ## §8. ★★★ **(T3) AND (T4) — THE BOUNDS, ASSEMBLED.** -/

/-- **★★★ (T3) ON ONE AXIS.**  Total work over capacity is a lower bound on the makespan.

⚠⚠ **THE AREA BOUND DIVIDES BY THE FULL CAPACITY AND IGNORES THE BACKGROUND, SO IT IS WEAKER THAN IT
COULD BE — AND THAT IS THE SAFE DIRECTION.**  `idle_extract` consumes `bg .decoders` lanes for the
whole makespan, so the capacity actually available to the tasks is `cap − bg` and `⌈work/(cap−bg)⌉`
would be a LARGER, still-valid bound.  `areaBound` (`Bounds.lean` §4) divides by `cap`, so this
theorem proves the weaker claim.  ★ A reader must not upgrade it: the number certified here is
`⌈work/cap⌉`, not the strongest area bound available.

⚠ `bg` IS UNCONSTRAINED IN THE HYPOTHESIS, and that is deliberate — feasibility against a LARGER
background is a STRONGER assumption, so quantifying over `bg` makes the theorem apply to the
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

/-- **★★★ (T3) OVER ALL FIVE AXES.** -/
theorem areaBoundAll_le_achieved (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) (hf : scheduleFeasible P bg cap ts = true)
    (hnd : (ts.map Task.idx).Nodup) :
    areaBoundAll cap ts ≤ achievedMakespan ts := by
  simp only [areaBoundAll]
  exact foldl_max_le _ Res.all 0 _ (Nat.zero_le _)
    (fun r _ => areaBound_le_achieved P bg cap ts hf hnd r)

/-- **★★★★ (T4) THE LOWER BOUND IS A LOWER BOUND.**

BOTH halves are established — the critical path by §4 and the area bound by §8 — so `lowerBound`,
their maximum, is one too.  ⚠ It is still NOT the optimum: the two relaxations do not see each
other, and a resource-constrained optimum can exceed both.  `boundGap`'s docstring says so and this
theorem does not upgrade it. -/
theorem lowerBound_le_achieved (P : SysParams) (bg : Res → Nat) (cap : Res → Option Nat)
    (ts : List Task) (hf : scheduleFeasible P bg cap ts = true)
    (hnd : (ts.map Task.idx).Nodup) :
    lowerBound P cap ts ≤ achievedMakespan ts :=
  max_le (criticalPath_le_achieved P bg cap ts hf) (areaBoundAll_le_achieved P bg cap ts hf hnd)

/-! ## §9. ★★★ **(T5) THE BOUND IS A PROPERTY OF THE PROGRAM, NOT OF THE SCHEDULE.**

⚠⚠⚠ **WITHOUT THIS, §8 IS ONLY ABOUT THE ONE LIST IT IS HANDED.**  `lowerBound P cap ts` is a
function of `ts`, and `ts` carries the `start` times — so on its face §8 says "this schedule is no
shorter than a number computed from this schedule".  The theorems here say the number does not
depend on the start times at all: `depBetween` reads `idx`/`sites`/`writes`/`reads`/`adaptive`/
`isDecode`, `chainStart` adds `dur`/`siteHold`, `workOn` adds `demand` — and none of them reads
`start`.  Re-timing therefore leaves `lowerBound` FIXED, and §8 applies to every re-timing at once.

★ THAT is what makes `isProvablyOptimal` a certificate. -/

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

/-- **★★★★ THE LOWER BOUND IS RE-TIMING INVARIANT.** -/
theorem lowerBound_retime (P : SysParams) (cap : Res → Option Nat) (g : Task → Nat)
    (ts : List Task) :
    lowerBound P cap (ts.map (fun a => { a with start := g a })) = lowerBound P cap ts := by
  simp only [lowerBound, criticalPath_retime, areaBoundAll_retime]

/-- **★★★★★ THE CERTIFICATE, AS A THEOREM.**

`isProvablyOptimal` on a feasible listing means: NO re-timing of the same instructions is both
feasible and shorter.  ⚠ "THE SAME INSTRUCTIONS" IS THE SCOPE, and it is the honest one — the
statement quantifies over start times, not over compilations.  A different lowering of the same
`.sysprog` is a different `ts` and this says nothing about it.

★ `bg'` IS ALLOWED TO DIFFER: the rival schedule may even be checked against a SMALLER background
load, and it still cannot beat the bound.  That direction is the safe one. -/
theorem optimal_certificate (P : SysParams) (cap : Res → Option Nat) (ts : List Task)
    (hnd : (ts.map Task.idx).Nodup) (hopt : isProvablyOptimal P cap ts = true)
    (g : Task → Nat) (bg' : Res → Nat)
    (hf' : scheduleFeasible P bg' cap (ts.map (fun a => { a with start := g a })) = true) :
    achievedMakespan ts ≤ achievedMakespan (ts.map (fun a => { a with start := g a })) := by
  have h1 : achievedMakespan ts = lowerBound P cap ts := by
    simpa [isProvablyOptimal] using hopt
  have hnd' : ((ts.map (fun a => { a with start := g a })).map Task.idx).Nodup := by
    simpa [List.map_map, Function.comp_def] using hnd
  rw [h1, ← lowerBound_retime P cap g ts]
  exact lowerBound_le_achieved P bg' cap _ hf' hnd'

/-! ## §10. ⚠⚠ **THE `Nodup` HYPOTHESIS IS NOT AN UNSATISFIABLE ONE.**

`unsatisfiable-hypothesis-passes-every-gate` is the trap: a theorem whose hypothesis nothing can
meet is true and worthless.  ★ THIS SECTION DISCHARGES IT AT THE SOURCE — every list `tasksOfRegion`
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
      | none => simpa using hIH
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

/-- **★★★ EVERY REGION THE LAYER BUILDS HAS DISTINCT INDICES.**  ⚠ ALL FIVE ARMS ARE CHECKED,
including the two that produce NOTHING (`skip`, `seq`) and the `call` arm's `none` — an unresolvable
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
      · rw [if_pos ho] at ht; simp at ht
      · rw [if_neg ho] at ht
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

/-- **★★★★ THE FORM THE ARTIFACTS ACTUALLY NEED.**  On a region read off a `.sysprog`, feasibility
ALONE implies the bound — the `Nodup` side condition is discharged by §10. -/
theorem lowerBound_le_achieved_region (P : SysParams) (env : String → Nat) (G : List SysGadget)
    (p : SysProg) (bg : Res → Nat) (cap : Res → Option Nat)
    (hf : scheduleFeasible P bg cap (tasksOfRegion P env G p) = true) :
    lowerBound P cap (tasksOfRegion P env G p) ≤ achievedMakespan (tasksOfRegion P env G p) :=
  lowerBound_le_achieved P bg cap _ hf (tasksOfRegion_idx_nodup P env G p)

/-! ## §11. ⚠⚠⚠ **THE CONTROLS.**

A bound theorem is worthless if its conclusion is true anyway, and this one is easy to write that
way: `criticalPath` and `achievedMakespan` are both maxima over the same list, and a careless reader
could take `≤` for a fact of arithmetic.  IT IS NOT.  §11a exhibits a list on which it FAILS.

The four things pinned here, all MEASURED (`#eval`, read, pinned, removed — no number below was
guessed):

  fixture     feasible  crit  area   LB   achieved   what it controls
  badPair     FALSE      200    50   200      100    (T2)'s conclusion is FALSE without feasibility
  overPair    FALSE      100   200   200      100    (T3)'s conclusion is FALSE without feasibility
  tightPair   true       200    50   200      200    the bound is ATTAINED — not a strict `<`
  slackPair   true       200    50   200      600    …and not always attained — not an equality
  optPair     true       100   200   200      200    the AREA half is load-bearing in `lowerBound` -/

/-- ★ A FIXTURE PARAMETER POINT.  `depBetween` reads only `decoderLatencyNs`, and no fixture below
carries an `adaptive`/`isDecode` flag, so every field here is inert — deliberately, so that these
controls test the THEOREM and not a machine table. -/
private def Pc : SysParams :=
  { gate1qNs := 40, gate2qNs := 80, measureNs := 500, resetNs := 500
  , routeLatencyNs := 100, decoderLatencyNs := 1000, magicLatencyNs := 2000, frameUpdateNs := 40 }

/-- One fixture task: index `i`, start `s`, duration `d`, one site `data[q]`, demand `dem` on
`gates` ALONE.  ⚠ ON `gates` ALONE, and that is not tidiness: a `fun _ => dem` fixture loads all five
axes at once, so a control meant to straddle the gate limit can fire on `factories` instead and
"pass" for a reason that has nothing to do with what is under test. -/
private def mkT (i s d q dem : Nat) : Task :=
  { idx := i, start := s, dur := d, siteHold := d
  , sites := [(Reg.data, q)], writes := [], reads := []
  , adaptive := false, isDecode := false
  , demand := fun r => if r == Res.gates then dem else 0 }

/-- Every axis capped at 4.  ⚠ NO `none` ANYWHERE — an unbounded axis can never witness a block, and
a control resting on one would pass for free. -/
private def capC : Res → Option Nat := fun _ => some 4

/-! ### §11a. ⚠⚠⚠ **THE NEGATIVE CONTROL — the conclusion is FALSE without the hypothesis.**

`badPair` runs two instructions on the SAME qubit AT THE SAME INSTANT.  `depBetween` draws a site
edge, so the chain is 200 ns long, but the listing claims to finish in 100.  ★ This is not a bound
that happens to be loose — it is the bound VIOLATED, and it is only possible because the listing is
infeasible.  Delete `scheduleFeasible` from (T2) and this is the counterexample. -/
private def badPair : List Task := [mkT 0 0 100 0 1, mkT 1 0 100 0 1]

#guard !scheduleFeasible Pc noBackground capC badPair
#guard criticalPath Pc badPair == 200
#guard achievedMakespan badPair == 100
/-! ★ AND SO, EXPLICITLY: (T2)'s CONCLUSION IS FALSE HERE. -/
#guard achievedMakespan badPair < criticalPath Pc badPair

/-- ⚠ AND THE SAME FOR THE AREA HALF, WHICH `badPair` CANNOT TEST — its area bound is only 50, so it
would leave (T3) true for the wrong reason.  `overPair` runs two instructions on DISJOINT qubits
(hence NO dependence edge, `criticalPath = 100`) each demanding all four gate slots at once: eight
gate-slots against a cap of four.  The area bound is 200 and the listing claims 100. -/
private def overPair : List Task := [mkT 0 0 100 0 4, mkT 1 0 100 1 4]

#guard !scheduleFeasible Pc noBackground capC overPair
#guard criticalPath Pc overPair == 100
#guard areaBoundAll capC overPair == 200
#guard achievedMakespan overPair == 100
/-! ★ (T3)'s CONCLUSION, FALSE. -/
#guard achievedMakespan overPair < areaBoundAll capC overPair

/-! ### §11b. ★★ **AND IT IS SATISFIABLE — IN BOTH DIRECTIONS.**

A bound that is never attained is a weak bound; one that is always attained is an equality wearing a
`≤`.  Neither is the case. -/

/-- ATTAINED: two instructions chained on one qubit, back to back.  `crit = ach = 200`. -/
private def tightPair : List Task := [mkT 0 0 100 0 1, mkT 1 100 100 0 1]

#guard scheduleFeasible Pc noBackground capC tightPair
#guard criticalPath Pc tightPair == 200
#guard achievedMakespan tightPair == 200

/-- NOT ATTAINED: the same chain, with the second instruction placed 400 ns late.  Still feasible —
`releaseOf = 100 ≤ 500` — and the bound is now loose by 400. -/
private def slackPair : List Task := [mkT 0 0 100 0 1, mkT 1 500 100 0 1]

#guard scheduleFeasible Pc noBackground capC slackPair
#guard criticalPath Pc slackPair == 200
#guard achievedMakespan slackPair == 600

/-! ### §11c. ⚠⚠ **THE AREA HALF IS LOAD-BEARING IN `lowerBound`, NOT DECORATION.**

`optPair` is two SATURATING instructions on DISJOINT qubits, run one after the other.  No dependence
edge orders them, so the critical path sees only 100 — and the schedule takes 200.  The AREA bound is
what proves that 200 is optimal.  ★ Drop `areaBoundAll` from `lowerBound` and this listing stops
being certifiable; `isProvablyOptimal` would read `false` on an optimal schedule. -/
private def optPair : List Task := [mkT 0 0 100 0 4, mkT 1 100 100 1 4]

#guard scheduleFeasible Pc noBackground capC optPair
#guard criticalPath Pc optPair == 100
#guard areaBoundAll capC optPair == 200
#guard lowerBound Pc capC optPair == 200
#guard achievedMakespan optPair == 200
#guard isProvablyOptimal Pc capC optPair
/-! ★ THE CRITICAL PATH ALONE WOULD HAVE MISSED IT. -/
#guard criticalPath Pc optPair < achievedMakespan optPair

/-! ### §11d. ★★★ **AND THE HYPOTHESES ARE MET BY SHIPPED TEXT, NOT ONLY BY FIXTURES.**

⚠ A CONTROL SUITE BUILT ENTIRELY FROM HAND-MADE LISTS PROVES THE THEOREM IS NON-VACUOUS AND NOTHING
ABOUT THE CORPUS.  `srTasks` is `Laws.lean` §11's region: the 52-instruction `surfaceRound` body of
`01_primer`, read off the parsed artifact.  Both hypotheses of (T4) hold on it, MEASURED — so the
theorem says something about the shipped listing.

★★★ AND WHAT IT SAYS IS THAT THE EMITTER'S SCHEDULE OF `surfaceRound` IS **OPTIMAL**: `crit = LB =
achieved = 6525 ns`, so by `optimal_certificate` no re-timing of those 52 instructions is both
feasible and shorter.  ⚠ `area = 2000` — the AREA half is slack here and the CRITICAL PATH is what
binds, which is the opposite of §11c and is why both halves are kept. -/
#guard scheduleFeasible _root_.P3 noBackground _root_.srCap _root_.srTasks
#guard decide ((_root_.srTasks.map Task.idx).Nodup)
#guard criticalPath _root_.P3 _root_.srTasks == 6525
#guard areaBoundAll _root_.srCap _root_.srTasks == 2000
#guard lowerBound _root_.P3 _root_.srCap _root_.srTasks == 6525
#guard achievedMakespan _root_.srTasks == 6525
#guard isProvablyOptimal _root_.P3 _root_.srCap _root_.srTasks

/-! ## §12. THE VERIFIER GATE — every theorem above, checked for `sorryAx` and stray axioms. -/

#verify_clean foldl_mono
#verify_clean foldl_max_ge_init
#verify_clean foldl_max_ge_mem
#verify_clean foldl_max_le
#verify_clean natMax_ge_init
#verify_clean natMax_ge_mem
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
