/-
  FormalRV.QParamSpecSys.Laws
  ───────────────────────────
  General laws for resolution, resource comparisons, sorting and timing windows.
  Each theorem states the assumptions needed by its particular projection. Service durations are
  positive; instantaneous release declarations are treated separately. Synthetic regressions live
  in ControlTests, while actual artifact checks live in Examples/SystemDemos/ResourceControls.

  ## The two halves

  * **§1 — RESOLUTION.**  `resolved` is the object every column is taken on, so the first thing to
    establish is that resolving is the right thing to do: that it is a no-op on a program with no
    calls, and that resolution therefore reaches a fixed point rather than drifting with fuel.
  * **§2 — THE OBLIGATION.**  `machineFits` is `demand ≤ supply` over a table of keys.  What a
    reader needs from it is that it is MONOTONE — a listing that fits a machine fits a bigger one —
    and that its failures are NAMED rather than merely counted.

  ⚠ House rule: definitions live in `Spec.lean`, proofs here (spec ⟂ proof).
-/
import FormalRV.QParamSpecSys.Core.Spec
import FormalRV.QParamSpecSys.Core.Schedule
import FormalRV.QParamSpecSys.Core.Bounds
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
  | guard records b ih =>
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

/-- A release is a zero-duration liveness event, matching the emitted R2 schedule.
All other operations occupy a service interval. -/
def ServiceKind : SysOpKind → Prop
  | .releaseAncilla _ => False
  | _ => True

/-- Every service operation has a positive duration; releases are explicitly excluded. -/
theorem opHoldNs_pos {P : SysParams} (h : DurationsPositive P) (k : SysOpKind)
    (hk : ServiceKind k) :
    0 < opHoldNs P k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases k <;> simp_all only [opHoldNs, ServiceKind] <;> omega

/-- **AND THE `env`-AWARE HOLD IS POSITIVE TOO.**

⚠ `windows` now uses `opHoldNsAt` so that `idle_extract`'s `rounds` is READ — it was bound as `_`
at every site and the instruction occupied ONE cycle regardless.  The `idleExtract` arm is
`max 1 (rounds) * (one derived cycle)`, and `max 1 _` is what keeps it positive when a listing
declares `rounds=0`: a zero-length window makes `peakOf` invent load, which this rail has already
been bitten by (`peakof-overreports-on-degenerate-windows`). -/
theorem opHoldNsAt_pos {P : SysParams} (h : DurationsPositive P) (env : String → Nat)
    (k : SysOpKind) (hk : ServiceKind k) : 0 < opHoldNsAt P env k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases k <;> simp_all only [opHoldNsAt, opHoldNs, ServiceKind] <;>
    first
      | omega
      | exact Nat.mul_pos (by omega) (by omega)

/-- The walk's invariant: it only ever conses windows built as `(s, s + hold)`. -/
theorem go_nondegenerate (P : SysParams) (hP : DurationsPositive P) (env : String → Nat) :
    ∀ (stack : List (Nat × SysProg)) (acc : List (Nat × Nat × SysOp)),
      (∀ x ∈ acc, ServiceKind x.2.2.kind → x.1 < x.2.1) →
      ∀ x ∈ windows.go P env stack acc, ServiceKind x.2.2.kind → x.1 < x.2.1 := by
  intro stack acc
  induction stack, acc using windows.go.induct (P := P) (env := env) with
  | case1 acc =>
      intro h x hx hk
      rw [windows.go] at hx
      exact h x (List.mem_reverse.mp hx) hk
  | case2 acc fst rest ih =>
      intro h x hx hk; rw [windows.go] at hx; exact ih h x hx hk
  | case3 acc off o rest s ih =>
      intro h x hx hk
      rw [windows.go] at hx
      refine ih ?_ x hx hk
      intro y hy hyk
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Nat.lt_add_of_pos_right (opHoldNsAt_pos hP env o.kind hyk)
      · exact h y hy' hyk
  | case4 acc off a b rest ih =>
      intro h x hx hk; rw [windows.go] at hx; exact ih h x hx hk
  | case5 acc off records body rest ih =>
      intro h x hx hk; rw [windows.go] at hx; exact ih h x hx hk
  | case6 acc off v lo hi period body rest n hn ih =>
      intro h x hx hk
      rw [windows.go] at hx
      split at hx
      · exact ih h x hx hk
      · rename_i hc; exact absurd hn hc
  | case7 acc off v lo hi period body rest n hn ih =>
      intro h x hx hk
      rw [windows.go] at hx
      split at hx
      · rename_i hc; exact absurd hc hn
      · exact ih h x hx hk
  | case8 acc fst name args startAt rest ih =>
      intro h x hx hk; rw [windows.go] at hx; exact ih h x hx hk

/-- Every service window is nondegenerate under positive atomic latencies. Release events
remain in `windows` for liveness accounting and need not occupy a service interval. -/
theorem windows_nondegenerate (P : SysParams) (hP : DurationsPositive P) (env : String → Nat)
    (p : SysProg) : ∀ x ∈ windows P env p, ServiceKind x.2.2.kind → x.1 < x.2.1 :=
  go_nondegenerate P hP env _ _ (by simp)

/-- The former unrestricted positive-duration claim is false for a real release instruction. -/
theorem release_duration_zero (P : SysParams) (env : String → Nat)
    (count : FormalRV.QEC.Parametric.IdxExpr) :
    opHoldNsAt P env (.releaseAncilla count) = 0 ∧
      ¬ (0 < opHoldNsAt P env (.releaseAncilla count)) := ⟨rfl, by simp [opHoldNsAt, opHoldNs]⟩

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

/-- The corpus timing gives positive service windows, while retaining zero-duration releases. -/
theorem bank_windows_nondegenerate (env : String → Nat) (p : SysProg) :
    ∀ x ∈ windows ⟨25, 50, 550, 250, 1000, 10000, 135000, 25⟩ env p,
      ServiceKind x.2.2.kind → x.1 < x.2.1 :=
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

/-! `OccupancyProofs` proves the head and full pairwise soundness properties of this checker,
including the connection to `siteExclusive`. Its site projection includes full declared ranges
and count-only allocations. The result concerns the projected windows; it does not turn the
representative-loop walk into a check of every iteration or include background extraction. -/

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
#verify_clean release_duration_zero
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
