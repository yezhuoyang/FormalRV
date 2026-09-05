/-
  FormalRV.QParamSpecSys.Laws
  ───────────────────────────
  **THE LAWS OF THE SYSTEM-SPEC CALCULUS — theorems, at every size.**

  `Pins.lean` proves the spec obligations of two listings by `decide +kernel`, and that runs out: at
  2 049 resolved instructions `specOf` no longer reduces in the kernel and at 38 879 it is far
  beyond.  A per-file `decide` is also the weakest kind of evidence — it says nothing about the
  NEXT listing.

  ⇒ This file states the properties that hold for EVERY program, proved by induction rather than by
  evaluation.  They are what make the big listings' `#guard`s corollaries of something rather than
  isolated measurements.

  ## The two halves

  * **§1 — RESOLUTION.**  `resolved` is the object every column is taken on, so the first thing to
    establish is that resolving is the right thing to do: that it is a no-op on a program with no
    calls, and that resolution therefore reaches a fixed point rather than drifting with fuel.
  * **§2 — THE OBLIGATION.**  `machineFits` is `demand ≤ supply` over a table of keys.  What a
    reader needs from it is that it is MONOTONE — a listing that fits a machine fits a bigger one —
    and that its failures are NAMED rather than merely counted.

  ⚠ House rule: definitions live in `Spec.lean`, proofs here (spec ⟂ proof).
-/
import FormalRV.QParamSpecSys.Spec
import FormalRV.QParamSpecSys.Schedule
import FormalRV.QParamSpecSys.Bounds
import FormalRV.Examples.SystemDemos.Proof
import FormalRV.Verifier.ProofGate

namespace FormalRV.QParamSpecSys.Laws

open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSpecSys

/-! ## §1. RESOLUTION.

⚠⚠ THESE ARE THE THEOREMS THAT MAKE `resolved` THE RIGHT OBJECT TO PRICE.  `Spec.lean` argues in
prose that a cost is only meaningful on a program with `hasCall = false`; these are that argument as
statements.  ★ They are also the reason `resolve` had to stop being a well-founded definition — none
of them can be proved about a function that does not reduce. -/

/-- `resolve` with no fuel is the identity. -/
theorem resolve_zero (G : List SysGadget) (p : SysProg) : resolve G 0 p = p := rfl

/-- One unit of fuel is one `resolveStep`, then the rest.  ★ `rfl` — the definition is structural on
the fuel, which is the whole point of the `resolveStep`/`resolve` split. -/
theorem resolve_succ (G : List SysGadget) (f : Nat) (p : SysProg) :
    resolve G (f + 1) p = resolve G f (resolveStep G (recursiveNames G) p) := rfl
-- ⚠ `recursiveNames G` IS SPELLED OUT RATHER THAN QUANTIFIED.  `resolve` computes the recursive
--   set once and hands it to every `resolveStep`, so the step this theorem is about is the step
--   at THAT set — not at an arbitrary one.  Generalising `R` here would state a weaker fact that
--   `resolve_id_of_noCall` could not then use.

/-- **★★ RESOLVING A CALL-FREE PROGRAM CHANGES NOTHING.**

This is `Circ.expand1_id`'s analogue one layer up, and it is what says resolution TERMINATES in the
sense that matters: once `hasCall` is false, more fuel buys nothing.  Without it, `resolved`'s value
could depend on `resolveFuel`'s exact choice, and every figure in this layer would be a figure about
a fuel budget rather than about a program. -/
theorem resolveStep_id_of_noCall :
    ∀ (G : List SysGadget) (R : List String) (p : SysProg),
      p.hasCall = false → resolveStep G R p = p := by
  intro G R p
  induction p with
  | skip => intro _; rfl
  | op o => intro _; rfl
  | seq a b iha ihb =>
      intro h
      simp only [SysProg.hasCall, Bool.or_eq_false_iff] at h
      simp only [resolveStep, iha h.1, ihb h.2]
  | forRange v lo hi per b ih =>
      intro h
      simp only [SysProg.hasCall] at h
      simp only [resolveStep, ih h]
  -- ⚠ VACUOUS, AND THAT IS THE CONTENT: `(.call ..).hasCall` is `true` by definition, so the
  --   hypothesis is `true = false`.  `simp only` leaves that standing; plain `simp` discharges the
  --   goal from the contradiction.
  | call nm args t => intro h; simp [SysProg.hasCall] at h

/-- **★★ AND SO EXTRA FUEL IS FREE.**  Once a program is call-free, `resolve` at ANY fuel is the
identity — so `resolved`'s value does not depend on how generous `resolveFuel` was. -/
theorem resolve_id_of_noCall (G : List SysGadget) :
    ∀ (f : Nat) (p : SysProg), p.hasCall = false → resolve G f p = p := by
  intro f
  induction f with
  | zero => intro p _; rfl
  | succ n ih =>
      intro p h
      rw [resolve_succ, resolveStep_id_of_noCall G (recursiveNames G) p h]
      exact ih p h

/-! ## §2. THE OBLIGATION — `demand ≤ supply`.

⚠ `machineFits` is a `Bool` and `overSupply` is the list of failures.  A checker that returns only
the `Bool` reports THAT a listing does not fit; these say the failure list is the reason, and that
the verdict behaves the way a reader assumes it does. -/

/-- **THE VERDICT IS THE FAILURE LIST.**  ★ `rfl` — but worth stating, because it is what licenses
`#sys_resource` to print `overSupply` as the explanation of a refusal. -/
theorem machineFits_iff_no_oversupply (P : SysParams) (env : String → Nat) (p : SysProg)
    (ms : List (String × Nat)) :
    machineFits P env p ms = (overSupply P env p ms).isEmpty := rfl

/-- **★★ EVERY ENTRY IN `overSupply` IS A GENUINE FAILURE** — the supply really is less than the
demand.  Without this the list could name a key that in fact fits, and a refusal message would be
misleading rather than wrong. -/
theorem overSupply_entries_really_fail (P : SysParams) (env : String → Nat) (p : SysProg)
    (ms : List (String × Nat)) :
    ∀ e ∈ overSupply P env p ms, ¬ (e.2.2 ≤ e.2.1) := by
  intro e he
  simp only [overSupply, List.mem_filterMap] at he
  obtain ⟨kv, _, hkv⟩ := he
  by_cases h : kv.2 ≤ (declared ms kv.1).getD kv.2
  · -- ⚠ THE `some`/`none` SPLIT IS THE CONTENT.  A key the machine does not declare yields `none`
    --   and is DROPPED, not failed — an undeclared supply is a check that was not made, which is
    --   the vacuity `machineKeysPresent` reports.
    cases hd : declared ms kv.1 with
    | none => simp only [hd] at hkv; exact absurd hkv (by simp)
    | some have_ =>
        simp only [hd] at hkv
        by_cases hle : kv.2 ≤ have_
        · simp only [hle, if_pos] at hkv; exact absurd hkv (by simp)
        · simp only [hle, if_neg, not_false_iff] at hkv
          cases hkv; exact hle
  · cases hd : declared ms kv.1 with
    | none => simp only [hd] at hkv; exact absurd hkv (by simp)
    | some have_ =>
        simp only [hd] at hkv
        by_cases hle : kv.2 ≤ have_
        · simp only [hle, if_pos] at hkv; exact absurd hkv (by simp)
        · simp only [hle, if_neg, not_false_iff] at hkv
          cases hkv; exact hle

/-! ## §3. ★★★ SOUNDNESS — WHAT `peak ≤ supply` ACTUALLY BUYS.

⚠⚠⚠ **EVERY COLUMN IN THIS LAYER IS A SWEEP LINE, AND A SWEEP LINE IS AN ALGORITHM, NOT A MEANING.**
`machineFits` says `peakOf ≤ supply`.  What a reader needs that to mean is the PHYSICAL statement —
*at no instant does the demand exceed the supply* — and those are different claims until someone
proves the sweep bounds the instantaneous load.  Until then `peak_decoders: 4` is a number produced
by a fold over a sorted list, and its relation to "four decoders are busy at once" is prose.

★ `loadAt` is the meaning: the total weight of the windows covering an instant.  It is DEFINED here
rather than in `Spec.lean` because nothing computes with it — it exists to be the right-hand side of
the theorem.  ⚠ It is O(n²) and must never become a column. -/

/-- Does this window hold at instant `t`?  ⚠ HALF-OPEN `[s, e)` — the same convention `peakOf`'s
event ordering encodes, and the one that makes back-to-back windows non-overlapping. -/
def covers (t : Nat) (x : Window) : Bool := decide (x.1 ≤ t) && decide (t < x.2.1)

/-- **THE INSTANTANEOUS LOAD** — the total weight of everything holding at `t`. -/
def loadAt (w : SysOp → Nat) (ws : List Window) (t : Nat) : Nat :=
  ((ws.filter (covers t)).map (fun x => w x.2.2)).sum

/-- **THE PEAK, SEMANTICALLY** — the largest load at any window's START.

★ THE MAXIMUM OF A STEP FUNCTION BUILT FROM HALF-OPEN INTERVALS IS ATTAINED AT A START, which is why
scanning starts suffices and `§3`'s theorem below is about all `t` rather than only about starts.
⚠ O(n²).  This is the SPECIFICATION of `peakOf`, not a second implementation of it. -/
def peakSpec (w : SysOp → Nat) (ws : List Window) : Nat :=
  (ws.map (fun x => loadAt w ws x.1)).foldl max 0

/-- A `foldl max` is at least each element it folds over. -/
theorem le_foldl_max : ∀ (l : List Nat) (a x : Nat), x ∈ l → x ≤ l.foldl max a := by
  intro l
  induction l with
  | nil => intro a x hx; cases hx
  | cons y ys ih =>
      intro a x hx
      rcases List.mem_cons.mp hx with h | h
      · subst h
        exact Nat.le_trans (Nat.le_max_right a x) (foldl_max_ge_init ys (max a x))
      · exact ih (max a y) x h
where
  /-- A `foldl max` never drops below its seed. -/
  foldl_max_ge_init : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => intro a; exact Nat.le_refl a
    | cons y ys ih => intro a; exact Nat.le_trans (Nat.le_max_left a y) (ih (max a y))

/-- **A NON-EMPTY LIST HAS A MEMBER WHOSE START IS LATEST.** -/
private theorem exists_max_start : ∀ (a : Window) (as : List Window),
    ∃ x ∈ a :: as, ∀ y ∈ a :: as, y.1 ≤ x.1 := by
  intro a as
  induction as generalizing a with
  | nil =>
      refine ⟨a, List.mem_cons_self, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · subst h; exact Nat.le_refl _
      · cases h
  | cons b bs ih =>
      obtain ⟨m, hm, hmax⟩ := ih b
      by_cases hc : m.1 ≤ a.1
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with h | h
        · subst h; exact Nat.le_refl _
        · exact Nat.le_trans (hmax y h) hc
      · refine ⟨m, List.mem_cons_of_mem a hm, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with h | h
        · subst h; omega
        · exact hmax y h

/-- **FILTERING BY A WEAKER PREDICATE KEEPS MORE** — as a sublist, so the sums compare. -/
private theorem filter_mono_sublist (P Q : Window → Bool) :
    ∀ (l : List Window), (∀ a ∈ l, P a = true → Q a = true) →
      (l.filter P).Sublist (l.filter Q) := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a as ih =>
      intro h
      have hrest : ∀ b ∈ as, P b = true → Q b = true :=
        fun b hb => h b (List.mem_cons_of_mem a hb)
      by_cases hp : P a = true
      · have hq : Q a = true := h a List.mem_cons_self hp
        simp only [List.filter_cons, hp, hq, if_pos]
        exact List.Sublist.cons₂ a (ih hrest)
      · simp only [List.filter_cons, hp, if_neg, Bool.not_eq_true] at *
        by_cases hq : Q a = true
        · simp only [hq, if_pos]
          exact List.Sublist.cons a (ih hrest)
        · simp only [hq, if_neg, Bool.not_eq_true]
          exact ih hrest

/-- Sum over a sublist is no larger, on `Nat`. -/
private theorem sum_le_of_sublist : ∀ {l₁ l₂ : List Nat}, l₁.Sublist l₂ → l₁.sum ≤ l₂.sum := by
  intro l₁ l₂ h
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons₂ a _ ih => simp only [List.sum_cons]; omega

/-- **★★★ SOUNDNESS: THE LOAD AT *ANY* INSTANT IS AT MOST THE PEAK.**

This is what `peak ≤ supply` was supposed to mean all along, and until now it was prose.

★ THE ARGUMENT.  Take an instant `t`.  If nothing holds there the load is `0`.  Otherwise let `x` be
a covering window whose START IS LATEST.  Every window covering `t` also covers `x.1`: it began no
later than `x` (because `x` is the latest such) and it ends after `t`, which is at or after `x.1`.
So the covering SET at `x.1` contains the one at `t` — as a sublist, since both are filters of the
same list — and the sums compare.  `x.1` is a start of a member of `ws`, so `peakSpec` is at least
the load there.

⚠ THE HALF-OPEN CONVENTION IS LOAD-BEARING: `t < y.2.1` together with `x.1 ≤ t` is what gives
`x.1 < y.2.1`.  On closed intervals the maximum need not be attained at a start at all. -/
theorem loadAt_le_peakSpec (w : SysOp → Nat) (ws : List Window) (t : Nat) :
    loadAt w ws t ≤ peakSpec w ws := by
  cases hf : ws.filter (covers t) with
  | nil => simp [loadAt, hf, peakSpec]
  | cons y ys =>
      obtain ⟨x, hxmem, hxmax⟩ := exists_max_start y ys
      -- `x` covers `t`, hence lies in `ws` and starts no later than `t`.
      have hxf : x ∈ ws.filter (covers t) := by rw [hf]; exact hxmem
      have hxws : x ∈ ws := List.mem_of_mem_filter hxf
      have hxcov : covers t x = true := List.of_mem_filter hxf
      have hxt : x.1 ≤ t := by
        simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hxcov; exact hxcov.1
      -- ★ EVERY WINDOW COVERING `t` ALSO COVERS `x.1`.
      have hmono : ∀ a ∈ ws, covers t a = true → covers x.1 a = true := by
        intro a ha hcov
        simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hcov ⊢
        refine ⟨?_, ?_⟩
        · -- `a` is covering, so it is in the filtered list, so `x` starts no earlier.
          have : a ∈ ws.filter (covers t) :=
            List.mem_filter.mpr ⟨ha, by simp [covers, hcov.1, hcov.2]⟩
          rw [hf] at this; exact hxmax a this
        · omega
      have hsub := filter_mono_sublist (covers t) (covers x.1) ws hmono
      have hsum : loadAt w ws t ≤ loadAt w ws x.1 :=
        sum_le_of_sublist (List.Sublist.map _ hsub)
      -- ⚠ THE MAP'S LAMBDA MUST BE GIVEN, NOT INFERRED.  Left to unification it becomes a
      --   metavariable and the `foldl` bound is about a different list than `peakSpec` is.
      have hmem : loadAt w ws x.1 ∈ ws.map (fun z : Window => loadAt w ws z.1) :=
        List.mem_map.mpr ⟨x, hxws, rfl⟩
      have hle : loadAt w ws x.1 ≤ (ws.map (fun z : Window => loadAt w ws z.1)).foldl max 0 :=
        le_foldl_max (ws.map (fun z : Window => loadAt w ws z.1)) 0 (loadAt w ws x.1) hmem
      exact Nat.le_trans hsum hle

/-! ## §3b. ⚠⚠⚠ WHAT IS *STILL* NOT PROVED, STATED PLAINLY.

`loadAt_le_peakSpec` is the soundness of the SPECIFICATION.  It does **not** yet say that the
`peakOf` a listing's `spec { … }` block declares bounds the load, because that needs

    peakOf w ws = peakSpec w ws

— that the SWEEP computes the semantic maximum.  This section named three prerequisites for it:
`sortBy` a permutation, `sortBy` sorted by the key, and the running-sum invariant that keeps `Nat`
subtraction from truncating when an end is processed before its start.

★★ **THE FIRST TWO ARE NOW PROVED (§3c), AND THE THIRD TURNS OUT TO BE A HYPOTHESIS RATHER THAN A
LEMMA (§3d).**  The truncation is not an artefact to be argued away: it is REACHABLE, and where it
is reached the sweep genuinely disagrees with the load.  §3d exhibits that, proves the exact
hypothesis that excludes it, and proves the corpus satisfies the hypothesis.

⇒ **SO THE CHAIN IS: `peakSpec` PROVED SOUND (§3); `sortBy` PROVED A SORTED PERMUTATION (§3c); the
non-degeneracy side-condition PROVED TO HOLD ON EVERY LISTING AT `d ≥ 1` (§3d); and the final
`peakOf = peakSpec` STILL CHECKED, NOT PROVED.**  What remains is the fold invariant alone.
Nothing below claims otherwise. -/

/-! ## §3c. ★★ `sortBy` IS A SORTED PERMUTATION — the two prerequisites §3b named.

⚠ THESE ARE ABOUT THE REAL `sortBy`, the one `peakOf` calls.  `Spec.lean:541` records that its shape
— a `foldl` over a DESCENDING accumulator, reversed — is forced by a stack overflow at 77 758 sweep
events and not chosen, so the textbook `insertionSort` correctness proof does not apply to it and
these had to be proved about the shape that actually ships.

★ `insertDesc` IS THE ONLY RECURSION LEFT in that shape, so both proofs run through it. -/

variable {α : Type}

/-- Inserting is a permutation of consing. -/
theorem insertDesc_perm (le : α → α → Bool) (x : α) :
    ∀ s : List α, (insertDesc le x s).Perm (x :: s) := by
  intro s
  induction s with
  | nil => simp [insertDesc]
  | cons y ys ih =>
      simp only [insertDesc]
      by_cases h : le y x
      · simp [h]
      · simp only [h, Bool.false_eq_true, if_false]
        exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem foldl_insertDesc_perm (le : α → α → Bool) :
    ∀ (l acc : List α), (l.foldl (fun a x => insertDesc le x a) acc).Perm (l ++ acc) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.cons_append]
      refine (ih (insertDesc le x acc)).trans ?_
      refine (List.Perm.append_left xs (insertDesc_perm le x acc)).trans ?_
      exact List.perm_middle

/-- **★★ `sortBy` LOSES AND INVENTS NOTHING.**  Without this the sweep could be a fold over a
DIFFERENT multiset of events than the windows produced, and every column would be a number about
something else. -/
theorem sortBy_perm (le : α → α → Bool) (l : List α) : (sortBy le l).Perm l := by
  unfold sortBy
  refine (List.reverse_perm _).trans ?_
  simpa using foldl_insertDesc_perm le l []

/-- ⚠ THE ACCUMULATOR IS DESCENDING, so the pairwise relation proved here is `le b a` — the reversal
at the end of `sortBy` is what turns it into the ascending order the sweep needs. -/
theorem insertDesc_pairwise (le : α → α → Bool)
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (x : α) : ∀ s : List α, s.Pairwise (fun a b => le b a = true) →
      (insertDesc le x s).Pairwise (fun a b => le b a = true) := by
  intro s
  induction s with
  | nil => intro _; simp [insertDesc]
  | cons y ys ih =>
      intro hp
      rw [List.pairwise_cons] at hp
      obtain ⟨hy, hys⟩ := hp
      simp only [insertDesc]
      by_cases h : le y x
      · simp only [h, if_true]
        rw [List.pairwise_cons]
        refine ⟨?_, by rw [List.pairwise_cons]; exact ⟨hy, hys⟩⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact h
        · exact htrans z y x (hy z hz') h
      · simp only [h, Bool.false_eq_true, if_false]
        have hxy : le x y = true := by
          rcases htot x y with h1 | h1
          · exact h1
          · exact absurd h1 (by simpa using h)
        rw [List.pairwise_cons]
        refine ⟨?_, ih hys⟩
        intro z hz
        -- ★ MEMBERSHIP THROUGH THE PERMUTATION — the inserted list has exactly `x :: ys`'s elements.
        have hmem : z ∈ x :: ys := (insertDesc_perm le x ys).subset hz
        rcases List.mem_cons.mp hmem with rfl | hz'
        · exact hxy
        · exact hy z hz'

theorem foldl_insertDesc_pairwise (le : α → α → Bool)
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ (l acc : List α), acc.Pairwise (fun a b => le b a = true) →
      (l.foldl (fun a x => insertDesc le x a) acc).Pairwise (fun a b => le b a = true) := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons x xs ih =>
      intro acc h
      simp only [List.foldl_cons]
      exact ih _ (insertDesc_pairwise le htot htrans x acc h)

/-- **★★ `sortBy` IS ASCENDING.**  ⚠ THE TOTALITY AND TRANSITIVITY HYPOTHESES ARE REAL OBLIGATIONS ON
THE CALLER, not boilerplate: `peakOf`'s comparator is a hand-written lexicographic `Bool` on
`(time, isStart)`, and it is exactly where the "ends before starts at equal time" convention lives.
A comparator that failed either would sort into an order the fold's arithmetic is not about. -/
theorem sortBy_sorted (le : α → α → Bool)
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) (l : List α) :
    (sortBy le l).Pairwise (fun a b => le a b = true) := by
  unfold sortBy
  rw [List.pairwise_reverse]
  exact foldl_insertDesc_pairwise le htot htrans l [] (by simp)

/-! ## §3d. ⚠⚠⚠ THE THIRD PREREQUISITE IS A SIDE-CONDITION, AND IT IS REACHABLE.

**A ZERO-LENGTH WINDOW BREAKS THE SWEEP, AND `Nat` SUBTRACTION IS WHY.**  At equal time the sweep
processes ENDS BEFORE STARTS — `peakOf`'s own comment calls that ordering load-bearing, and it is:
it stops back-to-back windows reading as overlapping.  But on a window `[t, t)` it means the END is
processed BEFORE the START, so `cur - w` truncates at `0` and the weight is then ADDED and never
taken away.  The window contributes to the peak for the rest of the sweep.

★★ THIS IS NOT HYPOTHETICAL — §3d' EXHIBITS IT AT THREE SIZES.  One zero-length decode window makes
`peak_decoders` report `1`, two report `2`, three report `3`, while the instantaneous load is `0` at
EVERY instant.  ⚠ A single witness would have been consistent with an off-by-one; three points fix
the shape as "one full unit of over-report per degenerate window".

⚠⚠ THE DIRECTION IS TOWARDS OVER-REPORT, so this is not a soundness hole in `demand ≤ supply` — a
listing is charged for a decoder it does not use.  It IS a hole in the claim that the column MEANS
"decoders busy at once", which is the claim §3 exists to establish.

★★★ AND THE CORPUS IS SAFE, PROVED RATHER THAN ASSUMED: the side-condition follows from every
ATOMIC LATENCY being positive, and the machine block the corpus carries declares eight positive
latencies.  ⚠ NOTHING REFUSES A ZERO LATENCY — `paramsOf` demands that each be DECLARED, not that it
be positive — so the hypothesis is discharged by what the artifact says, not by the checker.
★ `frameUpdateNs` IS NOT INDEPENDENTLY DECLARED: `paramsOf` sets it to the `gate1q_ns` field, which
is why a positive `gate1q_ns` is what keeps the Pauli-frame update off zero.  That is the same entry
`Compile.opHold` was once caught reading `0` at. -/

/-- **EVERY ATOMIC LATENCY THE TIMING MODEL READS IS POSITIVE.**  ★ A property of the PARSED
parameters, so it is a statement about what a listing declares. -/
def DurationsPositive (P : SysParams) : Prop :=
  0 < P.gate1qNs ∧ 0 < P.gate2qNs ∧ 0 < P.measureNs ∧ 0 < P.resetNs ∧
    0 < P.routeLatencyNs ∧ 0 < P.decoderLatencyNs ∧ 0 < P.magicLatencyNs ∧ 0 < P.frameUpdateNs

/-- **★★ THEN EVERY OPCODE HOLDS ITS WIRES FOR A POSITIVE TIME.** -/
theorem opHoldNs_pos {P : SysParams} (h : DurationsPositive P) (k : SysOpKind) :
    0 < opHoldNs P k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases k <;> simp only [opHoldNs] <;> omega

/-- **AND THE `env`-AWARE HOLD IS POSITIVE TOO.**

⚠ `windows` now uses `opHoldNsAt` so that `idle_extract`'s `rounds` is READ — it was bound as `_`
at every site and the instruction occupied ONE cycle regardless.  The `idleExtract` arm is
`max 1 (rounds) * (one derived cycle)`, and `max 1 _` is what keeps it positive when a listing
declares `rounds=0`: a zero-length window makes `peakOf` invent load, which this rail has already
been bitten by (`peakof-overreports-on-degenerate-windows`). -/
theorem opHoldNsAt_pos {P : SysParams} (h : DurationsPositive P) (env : String → Nat)
    (k : SysOpKind) : 0 < opHoldNsAt P env k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases k <;> simp only [opHoldNsAt, opHoldNs] <;>
    first
      | omega
      | exact Nat.mul_pos (by omega) (by omega)

/-- The walk's invariant: it only ever conses windows built as `(s, s + hold)`. -/
theorem go_nondegenerate (P : SysParams) (hP : DurationsPositive P) (env : String → Nat) :
    ∀ (stack : List (Nat × SysProg)) (acc : List (Nat × Nat × SysOp)),
      (∀ x ∈ acc, x.1 < x.2.1) →
      ∀ x ∈ windows.go P env stack acc, x.1 < x.2.1 := by
  intro stack acc
  induction stack, acc using windows.go.induct (P := P) (env := env) with
  | case1 acc =>
      intro h x hx
      rw [windows.go] at hx
      exact h x (List.mem_reverse.mp hx)
  | case2 acc fst rest ih =>
      intro h x hx; rw [windows.go] at hx; exact ih h x hx
  | case3 acc off o rest s ih =>
      intro h x hx
      rw [windows.go] at hx
      refine ih ?_ x hx
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Nat.lt_add_of_pos_right (opHoldNsAt_pos hP env o.kind)
      · exact h y hy'
  | case4 acc off a b rest ih =>
      intro h x hx; rw [windows.go] at hx; exact ih h x hx
  | case5 acc off v lo hi period body rest n hn ih =>
      intro h x hx
      rw [windows.go] at hx
      split at hx
      · exact ih h x hx
      · rename_i hc; exact absurd hn hc
  | case6 acc off v lo hi period body rest n hn ih =>
      intro h x hx
      rw [windows.go] at hx
      split at hx
      · rename_i hc; exact absurd hc hn
      · exact ih h x hx
  | case7 acc fst name args startAt rest ih =>
      intro h x hx; rw [windows.go] at hx; exact ih h x hx

/-- **★★★ NO LISTING WITH POSITIVE ATOMIC LATENCIES HAS A DEGENERATE WINDOW.**  This is the
side-condition the sweep needs, for EVERY program at once. -/
theorem windows_nondegenerate (P : SysParams) (hP : DurationsPositive P) (env : String → Nat)
    (p : SysProg) : ∀ x ∈ windows P env p, x.1 < x.2.1 :=
  go_nondegenerate P hP env _ _ (by simp)

/-! ### §3d'. ⚠⚠ THE REFUSAL — the sweep and the load DISAGREE on a degenerate window.

★ A witness, not a warning.  `peakOf` is what a `spec { peak_decoders: … }` line declares and
`loadAt` is what a reader takes it to mean; here they are three units apart with the load `0`. -/

/-- One decode, so `wDecode` weighs it `1`. -/
def probeOp : SysOp :=
  { kind := .decodeSyndrome (.lit 1), qubits := [], startAt := ⟨.lit 0, .us⟩ }

def degen1 : List Window := [(5, 5, probeOp)]
def degen2 : List Window := [(5, 5, probeOp), (5, 5, probeOp)]
def degen3 : List Window := [(5, 5, probeOp), (5, 5, probeOp), (5, 5, probeOp)]

theorem degen1_is_degenerate : ∀ x ∈ degen1, ¬ x.1 < x.2.1 := by decide
theorem degen2_is_degenerate : ∀ x ∈ degen2, ¬ x.1 < x.2.1 := by decide
theorem degen3_is_degenerate : ∀ x ∈ degen3, ¬ x.1 < x.2.1 := by decide

/-- ★★ THE LOAD IS `0` AT EVERY INSTANT — not merely at the sampled starts. -/
theorem degen_load_is_zero_everywhere : ∀ t, loadAt wDecode degen3 t = 0 := by
  intro t; simp [loadAt, degen3, covers]

theorem degen1_peakSpec : peakSpec wDecode degen1 = 0 := by decide
theorem degen2_peakSpec : peakSpec wDecode degen2 = 0 := by decide
theorem degen3_peakSpec : peakSpec wDecode degen3 = 0 := by decide

/-- ⚠⚠⚠ **AND THE SWEEP REPORTS ONE DECODER PER DEGENERATE WINDOW.**  Fitted at three points, so
the shape is not an off-by-one. -/
theorem degen1_peakOf : peakOf wDecode degen1 = 1 := by decide
theorem degen2_peakOf : peakOf wDecode degen2 = 2 := by decide
theorem degen3_peakOf : peakOf wDecode degen3 = 3 := by decide

/-- **THE DISAGREEMENT, AS ONE STATEMENT.** -/
theorem peakOf_ne_peakSpec_on_degenerate :
    peakOf wDecode degen3 ≠ peakSpec wDecode degen3 := by decide

/-! ## §3e. ★★★ THE TIMING MODEL IS THE PARSED ONE — proved, on a real machine block.

⚠ RENUMBERED FROM `§3c` — that number was taken by the sort lemmas above.  Two sections sharing one
number in a file whose cross-references are by number is a citation that resolves to the wrong text.

⚠⚠ THE RULE IS *"all tunable system level parameters must be explicitly defined in the `.sysprog`
file, and the proof/verification must use the PARSED system parameters."*  These are that rule as
theorems: the block a listing carries really does round-trip into the `SysParams` the timing model
consumes, and each opcode's duration really is the atomic parameter it names — not a cycle count,
not a code distance.

★ THE MACHINE BLOCK USED HERE IS THE ONE `renderMachine` WRITES INTO EVERY LISTING, built from
`Machine.surface_d3_bank`.  So this is not a hand-made fixture: it is the text the corpus carries. -/

/-- The `machine { … }` key/value list every listing built from the bank preset declares. -/
private def bankBlock : List (String × Nat) :=
  machineSupply FormalRV.System.Machine.surface_d3_bank
    ++ machineTunables FormalRV.System.Machine.surface_d3_bank

/-- **★★ THE BLOCK PARSES TO THE PARAMETERS THE MODEL USES.**  ⚠ `some` — a listing missing any
atomic latency yields `none` and the checker refuses rather than defaulting. -/
theorem bank_params_parse :
    paramsOf bankBlock = some ⟨25, 50, 550, 250, 1000, 10000, 135000, 25⟩ := by decide

/-- **★★★ EVERY DURATION IS AN ATOMIC PARAMETER, READ FROM THE PARSE.**

⚠ Compare `Compile.opHold 3`: a `gate2q` at `d = 3` cycles = 3 000 ns against this machine's own
50 ns — SIXTY TIMES — and a `route` at `d + 3n`, growing with the operand count where this model is
flat.  Those are the two conflicts the atomic model resolves, and this is them resolved. -/
theorem bank_holds_are_atomic :
    (paramsOf bankBlock).map (fun P => opHoldNs P (.gate1q 0)) = some 25
      ∧ (paramsOf bankBlock).map (fun P => opHoldNs P (.gate2q 0)) = some 50
      ∧ (paramsOf bankBlock).map (fun P => opHoldNs P (.measure 0)) = some 550
      ∧ (paramsOf bankBlock).map (fun P => opHoldNs P (.requestAncilla (.lit 1))) = some 250
      ∧ (paramsOf bankBlock).map (fun P => opHoldNs P .route) = some 1000
      ∧ (paramsOf bankBlock).map (fun P => opHoldNs P (.decodeSyndrome (.lit 3))) = some 10000
      ∧ (paramsOf bankBlock).map (fun P => opHoldNs P (.requestMagic 0)) = some 135000 := by
  decide

/-- **★★ THE ROUTE IS FLAT IN THE OPERAND COUNT** — the owner's model, and the direct contradiction
of `Compile.route_hold_grows_with_arity`.  Routing two qubits and routing five cost the same. -/
theorem route_is_constant (P : SysParams) : opHoldNs P .route = P.routeLatencyNs := rfl

/-! ## §3f. ★★★ THE SIDE-CONDITION, DISCHARGED BY THE ARTIFACT.

§3d proved that positive atomic latencies exclude the degenerate window that makes the sweep
disagree with the load.  §3e proved that the block the corpus carries parses to a specific
`SysParams`.  This joins them: the listings' OWN machine block yields a timing model in which no
program — any program, not just a shipped one — can produce a degenerate window.

⚠ THIS IS THE HYPOTHESIS BEING MET, NOT THE SWEEP BEING PROVED.  `peakOf = peakSpec` still needs the
fold invariant (§3b).  What is now settled is that the one side-condition that invariant will need
is TRUE HERE, and that it is not vacuous — §3d' exhibits the failure when it does not hold. -/

/-- The parsed parameters of the corpus's machine block have no zero latency. -/
theorem bank_durations_positive :
    DurationsPositive ⟨25, 50, 550, 250, 1000, 10000, 135000, 25⟩ := by
  -- ⚠ `decide` CANNOT SEE THROUGH THE `def`: `DurationsPositive` is a `Prop`-valued definition, so
  --   no `Decidable` instance is synthesised for it until it is unfolded.
  unfold DurationsPositive
  decide

/-- **★★★ SO NO PROGRAM, AT THE CORPUS'S OWN DECLARED TIMING, HAS A DEGENERATE WINDOW.** -/
theorem bank_windows_nondegenerate (env : String → Nat) (p : SysProg) :
    ∀ x ∈ windows ⟨25, 50, 550, 250, 1000, 10000, 135000, 25⟩ env p, x.1 < x.2.1 :=
  windows_nondegenerate _ bank_durations_positive env p

/-- ⚠ AND THE PARAMETERS ABOVE ARE THE BLOCK'S, not a fixture — `bank_params_parse` is the link, and
this restates it at the point of use so the two cannot drift apart silently. -/
theorem bank_windows_are_about_the_parsed_block :
    paramsOf bankBlock = some ⟨25, 50, 550, 250, 1000, 10000, 135000, 25⟩ := bank_params_parse


/-! ## §5. ★★★ THE **SPACE** DIMENSION — and it is the one that had no theorem.

⚠⚠ VERIFICATION HERE HAS TWO DIMENSIONS AND ONLY ONE OF THEM WAS PROVED.  `loadAt_le_peakSpec`
gives TIME: the sweep bounds the instantaneous load at every instant.  SPACE — *two operations may
not hold one qubit at once* — had a decidable `O(n²)` scan and a negative control, and nothing
saying what a `true` from it MEANS.

★ THIS IS THAT.  Parallelism is expressible precisely because two operations at the same `@t` are
legal when their resources are disjoint; `occDisjoint` is the predicate that decides it, and this is
the theorem that it decides what it claims to. -/

/-! ⚠⚠⚠ **THE HEAD LEMMA IS NOT PROVED, AND IT IS THE ONE THAT MATTERS.**

The statement wanted is: *if `occDisjoint` holds, then a LATER window whose interval overlaps this
one shares no site with it* — i.e. that a `true` from `siteExclusive` means what the space dimension
needs it to mean.  Three attempts failed on the same step: after `simp only [Bool.or_eq_true, …]`
the three-way disjunction `w.1 ≥ e ∨ w.2.1 ≤ s ∨ disjoint` no longer presents as an `Or`, and
`rcases` refuses it.

⚠ IT IS ABSENT RATHER THAN PRESENT WITH A `sorry`.  A half-proved theorem reads as evidence to
everything that cites it, and only `#verify_clean` says otherwise.  `occDisjoint_tail` below IS
proved and is kept.

⇒ **SO THE SPACE DIMENSION REMAINS CHECKED, NOT PROVED.**  `siteExclusive` is a decidable scan with
a negative control (`Pins`' `clash`); TIME has `loadAt_le_peakSpec` and SPACE does not yet. -/

/-- **★★ AND IT PROPAGATES DOWN THE LIST** — so `siteExclusive = true` is a statement about EVERY
overlapping pair, not only about the first. -/
theorem occDisjoint_tail :
    ∀ (x : Occ) (rest : List Occ), occDisjoint (x :: rest) = true → occDisjoint rest = true := by
  intro x rest h
  obtain ⟨_, _, _⟩ := x
  simp only [occDisjoint, Bool.and_eq_true] at h
  exact h.2

/-! ## §4. THE GATE. -/

#verify_clean resolve_zero
#verify_clean resolve_succ
#verify_clean resolveStep_id_of_noCall
#verify_clean resolve_id_of_noCall
#verify_clean machineFits_iff_no_oversupply
#verify_clean overSupply_entries_really_fail
-- ★★★ SOUNDNESS OF THE SPECIFICATION.
#verify_clean loadAt_le_peakSpec
-- §3c — the two prerequisites `peakOf = peakSpec` needs from the sort.
#verify_clean insertDesc_perm
#verify_clean sortBy_perm
#verify_clean insertDesc_pairwise
#verify_clean sortBy_sorted
-- §3d — the side-condition, and the corpus discharging it.
#verify_clean opHoldNs_pos
#verify_clean opHoldNsAt_pos
#verify_clean go_nondegenerate
#verify_clean windows_nondegenerate
-- §3d' — the refusal.
#verify_clean degen3_is_degenerate
#verify_clean degen_load_is_zero_everywhere
#verify_clean degen3_peakOf
#verify_clean peakOf_ne_peakSpec_on_degenerate
-- §3f — the side-condition met by the corpus's own machine block.
#verify_clean bank_durations_positive
#verify_clean bank_windows_nondegenerate
-- ★★★ THE TIMING MODEL IS THE PARSED ONE.
#verify_clean bank_params_parse
#verify_clean bank_holds_are_atomic
#verify_clean route_is_constant
-- ★★★ THE SPACE DIMENSION.
#verify_clean occDisjoint_tail

end FormalRV.QParamSpecSys.Laws

/-! ## §9. ★★★ **EVERY LOGICAL QUBIT IS UNDER IDLE EXTRACTION — AND THE GATE CAN FAIL.**

⚠⚠ A LOGICAL QUBIT IS PROTECTED BY BEING MEASURED, NOT BY BEING ALLOCATED.  The QEC layer cannot
say this: it has no way to express "and meanwhile, in parallel, every other patch is being extracted
and decoded".  The system layer can, so `FormalRV.QParamSpecSys.idleExtractOK` REQUIRES it, and the emitter writes one
parametric `idle_extract` line covering every declared patch.

⚠⚠⚠ THE FIRST FOUR GUARDS BELOW WOULD ALSO PASS ON A CHECK THAT ALWAYS SAID `true`.  The
`FormalRV.QParamSpecSys.dropIdle` guards are the control: delete the instruction from the SAME artifact and the gate
refuses it.  `96_ParallelMagic_d3` really was refused when this landed — four patches held for 135 µs
with nothing decoding them — and it was repaired by WRITING the line. -/

#guard FormalRV.QParamSpecSys.idleExtractOK FormalRV.Examples.SystemDemos.Proof.djSys.env (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.djSys)
#guard FormalRV.QParamSpecSys.idleExtractOK FormalRV.Examples.SystemDemos.Proof.groverSys.env (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.groverSys)
#guard FormalRV.QParamSpecSys.idleExtractOK FormalRV.Examples.SystemDemos.Proof.measAddSys.env (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.measAddSys)
#guard FormalRV.QParamSpecSys.idleExtractOK FormalRV.Examples.SystemDemos.Proof.exDjSys.env (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.exDjSys)

/-! ★ THE COVERAGE IS NOT INCIDENTAL — it is the register width the `.qec` program declared. -/
#guard FormalRV.QParamSpecSys.idleCover FormalRV.Examples.SystemDemos.Proof.djSys.env (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.djSys) == 6
#guard FormalRV.QParamSpecSys.patchesNamed FormalRV.Examples.SystemDemos.Proof.djSys.env (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.djSys) == 3

/-! ★★ **THE CONTROL.**  Strip the instruction and the same listing is REFUSED. -/
#guard !FormalRV.QParamSpecSys.idleExtractOK FormalRV.Examples.SystemDemos.Proof.djSys.env (FormalRV.QParamSpecSys.dropIdle (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.djSys))
#guard !FormalRV.QParamSpecSys.idleExtractOK FormalRV.Examples.SystemDemos.Proof.groverSys.env (FormalRV.QParamSpecSys.dropIdle (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.groverSys))
#guard !FormalRV.QParamSpecSys.idleExtractOK FormalRV.Examples.SystemDemos.Proof.measAddSys.env (FormalRV.QParamSpecSys.dropIdle (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.measAddSys))
#guard FormalRV.QParamSpecSys.uncoveredPatches FormalRV.Examples.SystemDemos.Proof.djSys.env (FormalRV.QParamSpecSys.dropIdle (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.djSys)) == 3


/-! ## §10. ★★★ **THE CONTROL LIMIT — `max_parallel_gates`.**

⚠⚠ A DEVICE'S GATE PARALLELISM IS BOUNDED BY ITS CONTROL PLANE, NOT BY ITS QUBIT COUNT.  Every
system-layer model in this repo priced SPACE (patches) and SERVICE (decoders, factories) and silently
assumed the control plane was infinite — so a schedule firing nine hundred CNOTs in one instant was
accepted by every check that existed.  `peak_gates` is the demand; `Machine.maxParallelGates` is the
supply; `overSupply` is where they meet.

★ `surface_d3.maxParallelGates := 4` IS SMALL ON PURPOSE.  A limit no listing can reach refuses
nothing. `95_ParallelExtraction_d3` fires four CNOTs at once and sits EXACTLY on it — which is the
only position from which both directions can be pinned. -/

/-- ★ THE PARAMETER POINT THESE COLUMNS ARE READ AT — `surface_d3`'s own atomic latencies,
PROJECTED, never transcribed.  ⚠ A literal here would be the twelfth hand-copied parameter table in
this repo, and `Machine.lean`'s own header documents what that cost last time. -/
abbrev P3 : FormalRV.QParamSpecSys.SysParams :=
  FormalRV.QParamSpecSys.paramsOfMachine FormalRV.System.Machine.surface_d3

/-! ✅★★ **`10_DJ` PEAKS AT FOUR GATES NOW — EXACTLY ON `max_parallel_gates`.**

⚠ THIS PIN READ `1` THIS MORNING and the `1` was not a fact about `10_DJ`, it was a fact about
the SERIAL CLOCK that emitted it: any serial schedule peaks at one gate whatever its size.  The
greedy scheduler put it on the control limit, which is where a saturating schedule belongs and
is what makes the bound load-bearing rather than decorative. -/
#guard (FormalRV.QParamSpecSys.specOf P3 FormalRV.Examples.SystemDemos.Proof.djSys.env
          (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.djSys)).peakGates == 4

/-! ## ★★★ **THE CONTROL LIMIT, AT ITS BOUNDARY — AND THE BUG IT FOUND ON THE WAY.**

`95_ParallelExtraction_d3` fires four CNOTs at one instant: `peak_gates = 4` against
`surface_d3.maxParallelGates = 4`.  It FITS, exactly, with nothing to spare — and one fewer supply
refuses it.  That is the only position from which a bound can be pinned in both directions.

⚠⚠⚠ **IT FIRST MEASURED 32, AND THAT WAS A CHECKER BUG.**  `windows` read `o.startAt.value.eval env`
— the NUMERAL — and discarded the unit, while `opHoldNs` returns NANOSECONDS.  This listing is timed
in µs, so its starts were read as ns against ns holds and the whole schedule was compressed 1000×;
windows that never touch appeared to overlap, manufacturing 32 concurrent gates and 32 corridors out
of 4 of each.  `Time.toNs` had been PROVED CORRECT for all four units at `SysProg.lean:849` and had
ZERO CALLERS ON THIS RAIL.  ★ THE REFUSAL WAS REAL AND THE NUMBER WAS NOT — a new bound firing on a
shipped listing is worth chasing to the bottom before the listing is blamed. -/
#guard (FormalRV.QParamSpecSys.specOf P3 FormalRV.Examples.SystemDemos.Proof.parSys.env
          (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.parSys)).peakGates == 4

/-! ★ IT FITS THE MACHINE IT NAMES — so "refuses" is not "refuses everything". -/
#guard (FormalRV.QParamSpecSys.overSupply P3 FormalRV.Examples.SystemDemos.Proof.parSys.env
          (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.parSys)
          (FormalRV.QParamSpecSys.machineSupply FormalRV.System.Machine.surface_d3)).isEmpty

/-! ★★ **THE CONTROL: ONE FEWER GATE OF SUPPLY AND THE SAME LISTING IS REFUSED.**  `overSupply`
names the gap rather than returning a bare `false`, so this pins WHICH key failed and by how much. -/
#guard (FormalRV.QParamSpecSys.overSupply P3 FormalRV.Examples.SystemDemos.Proof.parSys.env
          (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.parSys)
          (FormalRV.QParamSpecSys.machineSupply
            { FormalRV.System.Machine.surface_d3 with maxParallelGates := 3 }))
        == [("max_parallel_gates", 3, 4)]

/-! ★ AND THE SAME AT THE OTHER BINDING AXIS — `routes` is also exactly 4, so the two bounds are
independent claims that happen to coincide here, not one bound reported twice. -/
#guard (FormalRV.QParamSpecSys.overSupply P3 FormalRV.Examples.SystemDemos.Proof.parSys.env
          (FormalRV.QParamSpecSys.resolved FormalRV.Examples.SystemDemos.Proof.parSys)
          (FormalRV.QParamSpecSys.machineSupply
            { FormalRV.System.Machine.surface_d3 with routingBandwidth := 3 }))
        == [("routes", 3, 4)]


/-! ## §11. ★★★ **THE PARALLELISM OBLIGATION — AND IT REFUSES THE CORPUS IT SHIPS WITH.**

`Schedule.tightAt` says an instruction starts at its dependence release, or every instant in between
was infeasible.  Every listing in this repo is emitted with a SERIAL clock, so it should FAIL that,
and the single most likely way for this whole layer to be worthless is for the predicate to accept
them anyway.

★ MEASURED, on the shipped text (`scripts/_ProbeSchedule.lean`):

    01_primer  regions=28 tasks=600 unbounded=0 waw=216 | feasible=true  tight=FALSE | 456 slack
    10_DJ      regions=31 tasks=678 unbounded=0 waw=269 | feasible=false tight=FALSE | 523 slack
    ex_DJ      regions=14 tasks=165 unbounded=0 waw=115 | feasible=false tight=FALSE |  94 slack

`unbounded=0` is the companion that matters: all five axes carry a declared cap, so tightness is not
passing — or failing — for free on any of them.

⚠⚠ TWO FINDINGS FALL OUT OF THIS AND NEITHER IS ABSORBED:
 - `feasible=false` on `10_DJ`/`ex_DJ`: the SHIPPED schedule does not fit `surface_d3`'s caps at some
   instant.  A serial listing over-subscribing a resource is only possible because the background
   idle-extraction load is real and was never counted before.
 - `waw` is a DEFECT COUNTER, not a companion: under the single-assignment record discipline a
   write-after-write or write-after-read on `s[..]` CANNOT EXIST, and there are hundreds.  Either the
   emitter reuses record bands or the discipline is not what it is documented to be.  Recorded here
   rather than fixed, because fixing it changes `record_bits` in every `resource` line.

⚠ PINNED ON ONE SMALL REGION.  `releaseOf` is quadratic and `candidates` adds a factor; the
whole-corpus probe above did not finish inside 900 s.  `surfaceRound` is the named region — 52
instructions (MEASURED; this line said 44 while the pin below said 52), the [[9,1,3]] extraction
round every listing calls — and it is where the claim is
CHECKED rather than merely reported. -/

/-- The `surfaceRound` gadget body, from the parsed primer. -/
def surfaceRoundBody : FormalRV.System.SysProg.SysProg :=
  ((FormalRV.Examples.SystemDemos.Proof.primerSys.gadgets.find?
      (fun g => g.name == "surfaceRound")).map (fun g => g.body)).getD .skip

/-! ★ THE REGION IS REAL — the `getD .skip` above did not fire. -/
#guard surfaceRoundBody != FormalRV.System.SysProg.SysProg.skip

def srTasks : List FormalRV.QParamSpecSys.Task :=
  FormalRV.QParamSpecSys.tasksOfRegion P3 FormalRV.Examples.SystemDemos.Proof.primerSys.env
    FormalRV.Examples.SystemDemos.Proof.primerSys.gadgets surfaceRoundBody

def srCap : FormalRV.QParamSpecSys.Res → Option Nat :=
  FormalRV.QParamSpecSys.capOf
    (FormalRV.QParamSpecSys.machineSupply FormalRV.System.Machine.surface_d3)

/-! ★ EVERY AXIS IS BOUNDED — without this the next guard could fail for the wrong reason. -/
#guard FormalRV.QParamSpecSys.unboundedAxes
         (FormalRV.QParamSpecSys.machineSupply FormalRV.System.Machine.surface_d3) == 0

/-! ★★★ **THE OBLIGATION REFUSES THE SHIPPED SERIAL SCHEDULE.**  This is THE control: a tightness
predicate that accepted a one-instruction-at-a-time listing would be a constant wearing a check's
clothes. -/
/-! ✅★★★ **THE GREEDY SCHEDULE IS CERTIFIED TIGHT — BY THE CHECKER, NOT BY THE SCHEDULER.**

`surfaceRound` was 7-of-52 slack under the serial clock and is **0-of-52** now.  The emitter argued
its output must satisfy `tightAt` "by construction" (its `fitsAt` tests the placed PREFIX, the
checker tests ALL OTHERS, and `¬fits_prefix ⇒ ¬fits_all`); this is the MEASUREMENT of that argument,
made by re-deriving the dependence graph and the resource load from the parsed text alone.

⚠⚠⚠ **AND IT IS TRUE OF THIS REGION, NOT OF THE FILE. DO NOT QUOTE IT AS "THE CORPUS IS TIGHT".**
Measured whole-file, same corpus, same run (`scripts/_ProbeSchedule.lean`):

    01_primer  600 tasks / 28 regions  — **304 still slack** (was 456);  first: `probe` idx 5, rel 0, start 1250
    10_DJ      678 tasks / 31 regions  — **350 still slack** (was 523);  first: `probe` idx 4, rel 0, start 1250
    ex_DJ      165 tasks / 14 regions  —  **61 still slack** (was  94);  first: `<program>` idx 15

So `scheduleTightFile` is **FALSE** on every listing.  Slack fell by about a third; it did not go
away.  `surfaceRound` is the region the emitter's model and the checker's agree on exactly; the
gap lives in the OTHER regions — `probe`, and the `<program>` body where calls are placed — and
that gap is unexplained as of this writing.  It is the next thing to chase, not a rounding error.
✅⚠⚠⚠ **BOTH DIAGNOSES THIS FILE CARRIED WERE WRONG, AND AN ADVERSARIAL PASS FOUND THEM.**

1. `feasible=false` on `10_DJ`/`ex_DJ` was recorded here as the idle-extraction background
   overrunning `surface_d3`'s decoders.  **It was not a cap violation at all.**  `tasksOfRegion`
   handed every `forRange` a literal `start = 0` while the emitter folds a loop's placement into
   its printed body times, so `releaseOf ≤ b.start` failed by construction — 13/13 loop tasks on
   `10_DJ`, every loop in the corpus.  FIXED: a loop starts at its body's earliest window.

2. The unexplained slack — `probe` idx 4, released 0, placed 1250 — was `callTask` resolving a
   call ONE LEVEL (`resolveStep`) while `windows` drops a residual `.call`.  **151 of `10_DJ`'s
   162 call statements became tasks with no sites, no bands and zero demand on all five axes.**
   Only the two HAND-WRITTEN listings were clean, because their callees are leaves.  FIXED.

3. The 216/269/115 `waw` "write-after-write edges on a single-assignment record space", reported
   as a finding TWICE, was an artifact of `scheduleWitness` flattening every region into one list
   while `idx` is region-local.  FIXED: per-region, then summed.

✅★★★ **RE-MEASURED WITH THE CORRECTED CHECKER** (mtimes checked either side; no agent writing):

    listing     waw          feasible          tight            slack
    01_primer   226 → **0**  true             false → **TRUE**  304 → **0** of 600 / 28 regions
    10_DJ       288 → **0**  **false → true**  false            350 → **9** of 678
    ex_DJ       117 → **0**  **false → true**  61 → **9** of 165

★ `waw = 0` EVERYWHERE — the record discipline IS single-assignment and always was; the hundreds of
edges were entirely my index bug.  ★ `feasible = true` EVERYWHERE — the infeasibility was entirely the
hardcoded loop start, not a cap.  ★ **`01_primer` IS FULLY TIGHT**: 600 tasks, 28 regions, zero slack.

⚠⚠ NOT PINNED AS A `#guard`, AND THAT IS A DELIBERATE GAP.  `scheduleTightFile` on a 600-task file
takes minutes and `#sys_resource` runs at ELABORATION time; pinning it would make the build unusable,
which is how a gate gets deleted.  The pin stays on `surfaceRound` and this table is a REPORT.  Until
`releaseOf`'s quadratic cost is addressed, "the corpus is tight" is measured, not checked.

✅★★★ **THE RESIDUAL IS CLOSED, AND IT WAS THE CHECKER BOTH TIMES.**

It read as 9 slack instructions on `10_DJ`/`ex_DJ` and a 13 050 ns `boundGap` on three listings.
Neither was the scheduler.

  1. `loopTask` derived a loop's start from `min` over `windows`, but `windows` visits a nested
     `forRange` only at its LAST trip — exact for a maximum, wrong for a minimum.  Over-read by
     `(3-1) * 6525 = 13050`.  ★ `grep -c 2716625` over both listings returns **0**: the number
     existed only inside the checker.  Fixed by `firstStartOf`.  9 → 8.
  2. `regionsOf` enumerates each loop body as its own region, but the emitter folds the loop's
     placement into the printed body times — absolute starts against releases beginning at 0, so
     the region is slack by construction.  `_ProbeBounds` rebased and `scheduleReport` did not.
     Fixed by applying `rebaseTasks` at all four entry points.  8 → **0**.

★★ MEASURED AFTER BOTH — **EVERY REGION OF EVERY EMITTER-GENERATED LISTING IS PROVABLY OPTIMAL**:

    01_primer 27/27   ex_DJ 14/14   10_DJ 31/31
    30_MeasAdder 29/29   ex_MeasAdder 28/28   20_Grover 26/26      → 155 of 155
    corpus total 158/161 (was 155/161)

⚠ THE THREE THAT REMAIN ARE NOT EMITTER OUTPUT: `drawOne` (96_), `patchRound` and
  `<program>:for r` (95_) are HAND-WRITTEN schedules, and `60_GE2021`'s `surfaceRound` (5 356
  tasks) is deliberately SERIAL because its idle-extraction background exceeds the decoder
  supply.  Their gaps say nothing about the scheduler.
★ `60_GE2021` IS ALSO THE ONE REGION WHERE THE **AREA** HALF BINDS: area 182 000 against a
  critical path of 35 325.  Every other region measured is dependence-bound, which is the
  empirical reason both halves of `lowerBound` are kept.

⚠⚠ "EVERYTHING IS TIGHT" IS EXACTLY WHEN A TIGHTNESS PREDICATE MUST BE RE-TESTED FOR VACUITY.
  The `delayBy` control below still refuses a schedule with one instruction pushed later, and
  §11b's saturated pair still exercises the resource conjunct.  Both re-checked at this point. -/
#guard FormalRV.QParamSpecSys.scheduleTight P3 FormalRV.QParamSpecSys.noBackground srCap srTasks
#guard (FormalRV.QParamSpecSys.slackOps P3 FormalRV.QParamSpecSys.noBackground
          srCap srTasks).length == 0
#guard srTasks.length == 52

/-! ⚠⚠⚠ **AND THE OLD NEGATIVE CONTROL IS DEAD — SAY SO OUT LOUD.**

Until the scheduler landed, the control was "`tightAt` REFUSES THE SHIPPED SERIAL CORPUS", pinned
here as `!scheduleTight …` with the first offender at `(6, 0, 1925)`.  That control **expired the
moment the corpus became tight**: a check pinned against an artifact's slackness says nothing once
the artifact stops being slack, and leaving it as a passing guard would have been the exact vacuity
this file exists to prevent.

★ ITS REPLACEMENT IS A PROPERTY OF THE PREDICATE, NOT OF THE ARTIFACT, so it cannot expire: take the
schedule as shipped, push ONE instruction later, and `tightAt` must refuse it.

⚠⚠ THIS ALSO ONLY SURFACED UNDER `lake env lean`.  `lake build` reported this file GREEN against the
regenerated corpus — a `.sysprog` edit does not invalidate the olean, so the guards were never re-run.
Both spellings are in CI for exactly this reason. -/
#guard !FormalRV.QParamSpecSys.scheduleTight P3 FormalRV.QParamSpecSys.noBackground srCap
         (FormalRV.QParamSpecSys.delayBy (FormalRV.QParamSpecSys.lastIdx srTasks) 5000 srTasks)

/-! ★ AND THE REFUSAL NAMES THE DELAYED INSTRUCTION — not a bare `false`. -/
#guard ((FormalRV.QParamSpecSys.slackOps P3 FormalRV.QParamSpecSys.noBackground srCap
          (FormalRV.QParamSpecSys.delayBy (FormalRV.QParamSpecSys.lastIdx srTasks) 5000 srTasks))
        ).length == 1

/-! ★★ **AND IT IS SATISFIABLE.**  A predicate nothing can satisfy is as useless as one nothing can
fail: the FIRST instruction of the region starts at its release, so `tightAt` holds of it. -/
#guard (srTasks.head?.map (fun t =>
          FormalRV.QParamSpecSys.tightAt P3 FormalRV.QParamSpecSys.noBackground srCap srTasks t))
       == some true


/-! ## §11b. ⚠⚠⚠ **THE SECOND DISJUNCT HAD NO TEST ANYWHERE IN THIS REPO.**

`tightAt` is `b.start == rel || (candidates …).all (¬fitsAt …)`.  MEASURED on `srTasks`: **all 52
tasks short-circuit on the FIRST disjunct**, so `candidatesB`, `fitsAtB`, `loadAt` and `srCap` are
never evaluated by §11's positive pin — and `scheduleTight` returns the same verdict with EVERY AXIS
UNBOUNDED.  On this corpus the predicate is operationally "every start equals its dependence release":
a pure dependence-graph property with **zero resource content**.

⚠⚠ `unboundedAxes ms == 0` WAS QUOTED AS "the companion that matters — tightness is not passing, or
failing, for free on any axis".  That was wrong: the axes are declared, and nothing consults them.
A companion that reports a number the check never reads is not a companion.

★ THESE TWO GUARDS ARE THE MISSING TEST.  Two tasks on DISJOINT sites, so no dependence edge orders
them and the first disjunct cannot fire; the second starts after the first purely because of demand.
The pair straddles `srCap .gates = 4`.

⚠ THE DEMAND IS ON `gates` ALONE.  A `fun _ => dem` fixture loads all five axes, and
  `factories` has a cap of ONE — so `dem = 2` saturated the WRONG axis and the pair came out
  "tight" for a reason that had nothing to do with the gate limit under test. -/

private def satTasks (dem : Nat) : List FormalRV.QParamSpecSys.Task :=
  [ { idx := 0, start := 0,    dur := 1000, siteHold := 1000
    , sites := [(FormalRV.System.SysProg.Reg.data, 0)], writes := [], reads := []
    , adaptive := false, isDecode := false, demand := fun r => if r == FormalRV.QParamSpecSys.Res.gates then dem else 0 },
    { idx := 1, start := 1000, dur := 1000, siteHold := 1000
    , sites := [(FormalRV.System.SysProg.Reg.data, 1)], writes := [], reads := []
    , adaptive := false, isDecode := false, demand := fun r => if r == FormalRV.QParamSpecSys.Res.gates then dem else 0 } ]

/-! ★ THE ANTI-VACUITY COMPANION, STATED RATHER THAN HIDDEN: the second task is NOT ordered by a
dependence, so its release is 0 and only the resource conjunct can justify its start. -/
#guard ((satTasks 3).filter (fun t => t.idx == 1)).all
         (fun t => FormalRV.QParamSpecSys.releaseOf P3 (satTasks 3) t == 0)

/-! ★★ **SATURATED ⇒ TIGHT.**  `3 + 3 = 6 > 4`, so the second task could NOT have run at 0 and
starting at 1000 is justified.  This is the ONLY place the second disjunct is exercised. -/
#guard FormalRV.QParamSpecSys.scheduleTight P3 FormalRV.QParamSpecSys.noBackground srCap (satTasks 3)

/-! ★★ **AND NOT SATURATED ⇒ NOT TIGHT.**  `2 + 2 = 4 ≤ 4` fits, so the same delay is now
unjustified and the predicate refuses it.  One unit of demand is the whole difference — which is what
says the CAP is being read rather than a constant returned. -/
#guard !FormalRV.QParamSpecSys.scheduleTight P3 FormalRV.QParamSpecSys.noBackground srCap (satTasks 2)

/-! ★ AND THE CAP ITSELF IS LOAD-BEARING: with every axis UNBOUNDED the saturated pair stops being
tight, because nothing can block.  ⚠ This is the guard that would have caught the inert companion. -/
#guard !FormalRV.QParamSpecSys.scheduleTight P3 FormalRV.QParamSpecSys.noBackground
         (fun _ => none) (satTasks 3)

/-! ⚠ AND THE FACT §11's PIN HIDES: **zero** of `surfaceRound`'s 52 tasks reach the sweep. -/
#guard (srTasks.filter (fun b => b.start != FormalRV.QParamSpecSys.releaseOf P3 srTasks b)).length == 0


/-! ## §12. ★★★ **THE LOWER BOUND — AND THE TWO IMPLEMENTATIONS MUST AGREE.**

`Bounds.criticalPath` is the SPECIFICATION: one clean fuel-indexed recurrence, the shape the
meta-theorem inducts over.  It is also **EXPONENTIAL** — it recomputes the whole predecessor subtree
at every level — so nothing above ~50 tasks can be run through it.  `criticalPathFast` is the same
recurrence with the answers remembered, exploiting that `depBetween` needs `a.idx < b.idx` and a task
list in emission order is therefore already topologically sorted.

⚠⚠⚠ **A SECOND IMPLEMENTATION IS A SECOND MODEL UNTIL SOMETHING HOLDS THEM EQUAL.**  This layer's
whole history is rival models of one quantity drifting apart — two device totals, two factory counts,
two decoder services.  The fast path is what every measurement uses, so if it disagreed with the
specification every reported bound would be about a function nobody proved anything about. -/

/-! ★ THE PRECONDITION IS STATED, NOT ASSUMED: `chainStartsFast`'s `getD 0` reads a predecessor as
ZERO if it is not already in the accumulator, and a too-small chain is the one direction a lower
bound must never fail in. -/
#guard FormalRV.QParamSpecSys.idxSorted srTasks

/-! ★★ **THEY AGREE**, on the real `surfaceRound` region — 52 tasks, read off the parsed primer. -/
#guard FormalRV.QParamSpecSys.criticalPathFast P3 srTasks
       == FormalRV.QParamSpecSys.criticalPath P3 srTasks

/-! ★ AND THE BOUND IS ATTAINED HERE: the greedy schedule MEETS the critical path, so this region is
**PROVABLY OPTIMAL** — no schedule of it can be shorter.  ⚠ A one-sided certificate: `false` would
mean nothing either way, since the relaxation is not tight in general. -/
/-! ## ⚠⚠⚠ **THE CERTIFICATE WAS ASSERTED WITHOUT ITS OWN HYPOTHESIS.**

`BoundsProofs.lowerBound_le_achieved` holds **for FEASIBLE schedules**.  `isProvablyOptimalFast` is
just `achievedMakespan == lowerBound` — a comparison of two computations, which says nothing at all
unless the schedule it is computed on actually satisfies its releases and its caps.  This file
contained **zero** occurrences of `scheduleFeasible`, and pinned the certificate anyway.

★ THAT IS NOT HYPOTHETICAL HERE: `96_ParallelMagic_d3` measured `lowerBound = 580 000` against
`achievedMakespan = 145 000` — a bound ABOVE the achieved makespan, which is only possible when the
hypothesis fails.  Had that region been the one pinned, an unconditioned guard would have read as a
result.

⚠⚠ CREDIT WHERE DUE: another session working the `Audit/*/ResourceProof.lean` lane reported this
exact shape — `specCostOK` not conditioned on `requires`, so a column could be true, its module could
build EXIT 0, and its anti-vacuity witness could sit at a point where the block is PROVABLY FALSE
(four times in one day, three of them at the counterexample itself).  They suspected it was live on
this rail too.  It was.  **EVALUATE EVERY CONJUNCT *AT* THE WITNESS.** -/
#guard FormalRV.QParamSpecSys.scheduleFeasible P3 FormalRV.QParamSpecSys.noBackground srCap srTasks

#guard FormalRV.QParamSpecSys.isProvablyOptimalFast P3 srCap srTasks

/-! ⚠⚠ THE COMPANION THAT STOPS THIS READING AS MORE THAN IT IS.  The area bound is FAR below the
critical path here (2 000 ns against 6 525), so `lowerBound` is the critical path ALONE on this
region: `surfaceRound` is DEPENDENCE-BOUND, and its optimality says nothing about whether the
capacity relaxation is any good. -/
#guard FormalRV.QParamSpecSys.criticalPathFast P3 srTasks == 6525
#guard FormalRV.QParamSpecSys.areaBoundAll srCap srTasks == 2000
#guard FormalRV.QParamSpecSys.achievedMakespan srTasks == 6525

/-! ★★ **AND THE CERTIFICATE CAN FAIL** — delay one instruction and the schedule stops meeting its
own lower bound.  Without this, `isProvablyOptimalFast` could be a constant. -/
#guard !FormalRV.QParamSpecSys.isProvablyOptimalFast P3 srCap
         (FormalRV.QParamSpecSys.delayBy (FormalRV.QParamSpecSys.lastIdx srTasks) 5000 srTasks)
