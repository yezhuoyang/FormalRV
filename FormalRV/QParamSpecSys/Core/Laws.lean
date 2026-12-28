import FormalRV.QParamSpecSys.Core.Spec
import FormalRV.QParamSpecSys.Core.Schedule
import FormalRV.QParamSpecSys.Core.Bounds
import FormalRV.Verifier.ProofGate
import FormalRV.Core.FoldMax

/-!
# Laws for resolution, resource comparison, sorting and timing windows

This module proves general laws for the system-program spec layer. Resolution is a no-op on a
program with no calls (`resolve_id_of_noCall`), `machineFits` is `demand ≤ supply` over a key table
(`machineFits_iff_no_oversupply`), and the sweep's peak bounds the load at every instant
(`loadAt_le_peakSpec`), with `sortBy` a sorted permutation (`sortBy_perm`, `sortBy_sorted`). The
timing model has positive durations and nondegenerate windows (`windows_nondegenerate`,
`bank_windows_nondegenerate`), with degenerate windows treated as a side condition, and for the
space dimension `occDisjoint_tail` shows that the disjointness check `occDisjoint` passes on every
tail of a list it accepts.
-/

namespace FormalRV.QParamSpecSys.Laws

open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSpecSys

/-! ## §1. Resolution.

These are the theorems that make `resolved` the right object to price.  `Spec.lean` argues in
prose that a cost is only meaningful on a program with `hasCall = false`; these are that argument as
statements.  They are also the reason `resolve` had to stop being a well-founded definition — none
of them can be proved about a function that does not reduce. -/

/-- `resolve` with no fuel is the identity. -/
theorem resolve_zero (G : List SysGadget) (p : SysProg) : resolve G 0 p = p := rfl

/-- One unit of fuel is one `resolveStep`, then the rest.  `rfl` — the definition is structural on
the fuel, which is the whole point of the `resolveStep`/`resolve` split. -/
theorem resolve_succ (G : List SysGadget) (f : Nat) (p : SysProg) :
    resolve G (f + 1) p = resolve G f (resolveStep G (recursiveNames G) p) := rfl
-- `recursiveNames G` is spelled out rather than quantified.  `resolve` computes the recursive
--   set once and hands it to every `resolveStep`, so the step this theorem is about is the step
--   at that set — not at an arbitrary one.  Generalising `R` here would state a weaker fact that
--   `resolve_id_of_noCall` could not then use.

/-- **Resolving a call-free program changes nothing.**

This is `Circ.expand1_id`'s analogue one layer up, and it is what says resolution terminates in the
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
  -- Vacuous, and that is the content: `(.call ..).hasCall` is `true` by definition, so the
  --   hypothesis is `true = false`.  `simp only` leaves that standing; plain `simp` discharges the
  --   goal from the contradiction.
  | call nm args t => intro h; simp [SysProg.hasCall] at h

/-- **And so extra fuel is free.**  Once a program is call-free, `resolve` at any fuel is the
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

/-! ## §2. The obligation — `demand ≤ supply`.

`machineFits` is a `Bool` and `overSupply` is the list of failures.  A checker that returns only
the `Bool` reports that a listing does not fit; these say the failure list is the reason, and that
the verdict behaves the way a reader assumes it does. -/

/-- **The verdict is the failure list.**  `rfl` — but worth stating, because it is what licenses
`#sys_resource` to print `overSupply` as the explanation of a refusal. -/
theorem machineFits_iff_no_oversupply (P : SysParams) (env : String → Nat) (p : SysProg)
    (ms : List (String × Nat)) :
    machineFits P env p ms = (overSupply P env p ms).isEmpty := rfl

/-- **Every entry in `overSupply` is a genuine failure** — the supply really is less than the
demand.  Without this the list could name a key that in fact fits, and a refusal message would be
misleading rather than wrong. -/
theorem overSupply_entries_really_fail (P : SysParams) (env : String → Nat) (p : SysProg)
    (ms : List (String × Nat)) :
    ∀ e ∈ overSupply P env p ms, ¬ (e.2.2 ≤ e.2.1) := by
  intro e he
  simp only [overSupply, List.mem_filterMap] at he
  obtain ⟨kv, _, hkv⟩ := he
  by_cases h : kv.2 ≤ (declared ms kv.1).getD kv.2
  · -- The `some`/`none` split is the content.  A key the machine does not declare yields `none`
    --   and is dropped, not failed — an undeclared supply is a check that was not made, which is
    --   the vacuity `machineKeysPresent` reports.
    cases hd : declared ms kv.1 with
    | none => simp only [hd] at hkv; exact absurd hkv (by simp)
    | some have_ =>
        simp only [hd] at hkv
        by_cases hle : kv.2 ≤ have_
        · simp only [hle, ite_eq_left] at hkv; exact absurd hkv (by simp)
        · simp only [hle, ite_eq_right, not_false_iff] at hkv
          cases hkv; exact hle
  · cases hd : declared ms kv.1 with
    | none => simp only [hd] at hkv; exact absurd hkv (by simp)
    | some have_ =>
        simp only [hd] at hkv
        by_cases hle : kv.2 ≤ have_
        · simp only [hle, ite_eq_left] at hkv; exact absurd hkv (by simp)
        · simp only [hle, ite_eq_right, not_false_iff] at hkv
          cases hkv; exact hle

/-! ## §3. Soundness — what `peak ≤ supply` actually buys.

**Every column in this layer is a sweep line, and a sweep line is an algorithm, not a meaning.**
`machineFits` says `peakOf ≤ supply`.  What a reader needs that to mean is the physical statement —
*at no instant does the demand exceed the supply* — and those are different claims until someone
proves the sweep bounds the instantaneous load.  Until then `peak_decoders: 4` is a number produced
by a fold over a sorted list, and its relation to "four decoders are busy at once" is prose.

`loadAt` is the meaning: the total weight of the windows covering an instant.  It is defined here
rather than in `Spec.lean` because nothing computes with it — it exists to be the right-hand side of
the theorem.  It is O(n²) and must never become a column. -/

/-- Does this window hold at instant `t`?  Half-open `[s, e)` — the same convention `peakOf`'s
event ordering encodes, and the one that makes back-to-back windows non-overlapping. -/
def covers (t : Nat) (x : Window) : Bool := decide (x.1 ≤ t) && decide (t < x.2.1)

/-- **The instantaneous load** — the total weight of everything holding at `t`. -/
def loadAt (w : SysOp → Nat) (ws : List Window) (t : Nat) : Nat :=
  ((ws.filter (covers t)).map (fun x => w x.2.2)).sum

/-- **The peak, semantically** — the largest load at any window's start.

The maximum of a step function built from half-open intervals is attained at a start, which is why
scanning starts suffices and `§3`'s theorem below is about all `t` rather than only about starts.
O(n²).  This is the specification of `peakOf`, not a second implementation of it. -/
def peakSpec (w : SysOp → Nat) (ws : List Window) : Nat :=
  (ws.map (fun x => loadAt w ws x.1)).foldl max 0

/-- **A non-empty list has a member whose start is latest.** -/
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

/-- **Filtering by a weaker predicate keeps more** — as a sublist, so the sums compare. -/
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
        simp only [List.filter_cons, hp, hq, ite_eq_left]
        exact List.Sublist.cons_cons a (ih hrest)
      · simp only [List.filter_cons, hp, ite_eq_right, Bool.not_eq_true] at *
        by_cases hq : Q a = true
        · simp only [hq, ite_eq_left]
          exact List.Sublist.cons a (ih hrest)
        · simp only [hq, ite_eq_right, Bool.not_eq_true]
          exact ih hrest

/-- Sum over a sublist is no larger, on `Nat`. -/
private theorem sum_le_of_sublist : ∀ {l₁ l₂ : List Nat}, l₁.Sublist l₂ → l₁.sum ≤ l₂.sum := by
  intro l₁ l₂ h
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.sum_cons]; omega

/-- **Soundness: the load at *any* instant is at most the peak.**

This is what `peak ≤ supply` was supposed to mean all along, and until now it was prose.

The argument.  Take an instant `t`.  If nothing holds there the load is `0`.  Otherwise let `x` be
a covering window whose start is latest.  Every window covering `t` also covers `x.1`: it began no
later than `x` (because `x` is the latest such) and it ends after `t`, which is at or after `x.1`.
So the covering set at `x.1` contains the one at `t` — as a sublist, since both are filters of the
same list — and the sums compare.  `x.1` is a start of a member of `ws`, so `peakSpec` is at least
the load there.

The half-open convention is load-bearing: `t < y.2.1` together with `x.1 ≤ t` is what gives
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
      -- Every window covering `t` also covers `x.1`.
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
      -- The map's lambda must be given, not inferred.  Left to unification it becomes a
      --   metavariable and the `foldl` bound is about a different list than `peakSpec` is.
      have hmem : loadAt w ws x.1 ∈ ws.map (fun z : Window => loadAt w ws z.1) :=
        List.mem_map.mpr ⟨x, hxws, rfl⟩
      have hle : loadAt w ws x.1 ≤ (ws.map (fun z : Window => loadAt w ws z.1)).foldl max 0 :=
        FormalRV.Core.le_foldl_max (ws.map (fun z : Window => loadAt w ws z.1)) 0
          (loadAt w ws x.1) hmem
      exact Nat.le_trans hsum hle

/-! ## §3b. What is not proved.

`loadAt_le_peakSpec` is the soundness of the specification.  It does not say that the `peakOf` a
listing's `spec { … }` block declares bounds the load, because that needs

    peakOf w ws = peakSpec w ws

— that the sweep computes the semantic maximum.  Its prerequisites are `sortBy` a permutation,
`sortBy` sorted by the key, and the running-sum invariant that keeps `Nat` subtraction from
truncating when an end is processed before its start.

The first two are proved (§3c).  The third is a hypothesis rather than a lemma (§3d): the
truncation is reachable, and where it is reached the sweep disagrees with the load
(`peakOf_ne_peakSpec_on_degenerate`); §3d proves the hypothesis that excludes it and that every
listing satisfies it at `d ≥ 1`.  The final `peakOf = peakSpec` is checked, not proved: what
remains is the fold invariant alone. -/

/-! ## §3c. `sortBy` is a sorted permutation — the two prerequisites §3b named.

These are about the real `sortBy`, the one `peakOf` calls.  `gadgetSpanOK` in
`FormalRV/QParamSpecSys/Core/Spec/Invariants.lean` records that its shape — a `foldl` over a
descending accumulator, reversed — is forced by a stack overflow at 77 758 sweep events and not
chosen, so the textbook `insertionSort` correctness proof does not apply to it and these had to be
proved about the shape that actually ships.

`insertDesc` is the only recursion left in that shape, so both proofs run through it. -/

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
      · simp only [h, Bool.false_eq_true, ite_false]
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

/-- **`sortBy` loses and invents nothing.**  Without this the sweep could be a fold over a
different multiset of events than the windows produced, and every column would be a number about
something else. -/
theorem sortBy_perm (le : α → α → Bool) (l : List α) : (sortBy le l).Perm l := by
  unfold sortBy
  refine (List.reverse_perm _).trans ?_
  simpa using foldl_insertDesc_perm le l []

/-- The accumulator is descending, so the pairwise relation proved here is `le b a` — the reversal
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
      · simp only [h, ite_true]
        rw [List.pairwise_cons]
        refine ⟨?_, by rw [List.pairwise_cons]; exact ⟨hy, hys⟩⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact h
        · exact htrans z y x (hy z hz') h
      · simp only [h, Bool.false_eq_true, ite_false]
        have hxy : le x y = true := by
          rcases htot x y with h1 | h1
          · exact h1
          · exact absurd h1 (by simpa using h)
        rw [List.pairwise_cons]
        refine ⟨?_, ih hys⟩
        intro z hz
        -- Membership through the permutation — the inserted list has exactly `x :: ys`'s elements.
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

/-- **`sortBy` is ascending.**  The totality and transitivity hypotheses are real obligations on
the caller, not boilerplate: `peakOf`'s comparator is a hand-written lexicographic `Bool` on
`(time, isStart)`, and it is exactly where the "ends before starts at equal time" convention lives.
A comparator that failed either would sort into an order the fold's arithmetic is not about. -/
theorem sortBy_sorted (le : α → α → Bool)
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) (l : List α) :
    (sortBy le l).Pairwise (fun a b => le a b = true) := by
  unfold sortBy
  rw [List.pairwise_reverse]
  exact foldl_insertDesc_pairwise le htot htrans l [] (by simp)

/-! ## §3d. The third prerequisite is a side-condition, and it is reachable.

**A zero-length window breaks the sweep, and `Nat` subtraction is why.**  At equal time the sweep
processes ends before starts — `peakOf`'s own comment calls that ordering load-bearing, and it is:
it stops back-to-back windows reading as overlapping.  But on a window `[t, t)` it means the end is
processed before the start, so `cur - w` truncates at `0` and the weight is then added and never
taken away.  The window contributes to the peak for the rest of the sweep.

This is not hypothetical — §3d' exhibits it at three sizes.  One zero-length decode window makes
`peak_decoders` report `1`, two report `2`, three report `3`, while the instantaneous load is `0` at
every instant.  A single witness would have been consistent with an off-by-one; three points fix
the shape as "one full unit of over-report per degenerate window".

The direction is towards over-report, so this is not a soundness hole in `demand ≤ supply` — a
listing is charged for a decoder it does not use.  It is a hole in the claim that the column means
"decoders busy at once", which is the claim §3 exists to establish.

And the corpus is safe, proved rather than assumed: the side-condition follows from every
atomic latency being positive, and the machine block the corpus carries declares eight positive
latencies.  Nothing refuses a zero latency — `paramsOf` demands that each be declared, not that it
be positive — so the hypothesis is discharged by what the artifact says, not by the checker.
`frameUpdateNs` is not independently declared: `paramsOf` sets it to the `gate1q_ns` field, which
is why a positive `gate1q_ns` is what keeps the Pauli-frame update off zero.  That is the same entry
`Compile.opHold` was once caught reading `0` at. -/

/-- **Every atomic latency the timing model reads is positive.**  A property of the parsed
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

/-- **And the `env`-aware hold is positive too.**

`windows` now uses `opHoldNsAt` so that `idle_extract`'s `rounds` is read — it was bound as `_`
at every site and the instruction occupied one cycle regardless.  The `idleExtract` arm is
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
      dsimp only at hx
      split at hx
      · exact ih h x hx hk
      · rename_i hc; exact absurd hn hc
  | case7 acc off v lo hi period body rest n hn ih =>
      intro h x hx hk
      rw [windows.go] at hx
      dsimp only at hx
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

/-! ### §3d'. The refusal — the sweep and the load disagree on a degenerate window.

A witness, not a warning.  `peakOf` is what a `spec { peak_decoders: … }` line declares and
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

/-- The load is `0` at every instant — not merely at the sampled starts. -/
theorem degen_load_is_zero_everywhere : ∀ t, loadAt wDecode degen3 t = 0 := by
  intro t; simp [loadAt, degen3, covers]

theorem degen1_peakSpec : peakSpec wDecode degen1 = 0 := by decide
theorem degen2_peakSpec : peakSpec wDecode degen2 = 0 := by decide
theorem degen3_peakSpec : peakSpec wDecode degen3 = 0 := by decide

/-- **And the sweep reports one decoder per degenerate window.**  Fitted at three points, so
the shape is not an off-by-one. -/
theorem degen1_peakOf : peakOf wDecode degen1 = 1 := by decide
theorem degen2_peakOf : peakOf wDecode degen2 = 2 := by decide
theorem degen3_peakOf : peakOf wDecode degen3 = 3 := by decide

/-- **The disagreement, as one statement.** -/
theorem peakOf_ne_peakSpec_on_degenerate :
    peakOf wDecode degen3 ≠ peakSpec wDecode degen3 := by decide

/-! ## §3e. The timing model is the parsed one — proved, on a real machine block.

Renumbered from `§3c` — that number was taken by the sort lemmas above.  Two sections sharing one
number in a file whose cross-references are by number is a citation that resolves to the wrong text.

The rule is *"all tunable system level parameters must be explicitly defined in the `.sysprog`
file, and the proof/verification must use the parsed system parameters."*  These are that rule as
theorems: the block a listing carries really does round-trip into the `SysParams` the timing model
consumes, and each opcode's duration really is the atomic parameter it names — not a cycle count,
not a code distance.

The machine block used here is the one `renderMachine` writes into every listing, built from
`Machine.surface_d3_bank`.  So this is not a hand-made fixture: it is the text the corpus
carries. -/

/-- The `machine { … }` key/value list every listing built from the bank preset declares. -/
private def bankBlock : List (String × Nat) :=
  machineSupply FormalRV.System.Machine.surface_d3_bank
    ++ machineTunables FormalRV.System.Machine.surface_d3_bank

/-- **The block parses to the parameters the model uses.**  `some` — a listing missing any
atomic latency yields `none` and the checker refuses rather than defaulting. -/
theorem bank_params_parse :
    paramsOf bankBlock = some ⟨25, 50, 550, 250, 1000, 10000, 135000, 25⟩ := by decide

/-- **Every duration is an atomic parameter, read from the parse.**

Compare `Compile.opHold 3`: a `gate2q` at `d = 3` cycles = 3 000 ns against this machine's own
50 ns — sixty times — and a `route` at `d + 3n`, growing with the operand count where this model is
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

/-- **The route is flat in the operand count** — the owner's model, and the direct contradiction
of `Compile.route_hold_grows_with_arity`.  Routing two qubits and routing five cost the same. -/
theorem route_is_constant (P : SysParams) : opHoldNs P .route = P.routeLatencyNs := rfl

/-! ## §3f. The side-condition, discharged by the artifact.

§3d proved that positive atomic latencies exclude the degenerate window that makes the sweep
disagree with the load.  §3e proved that the block the corpus carries parses to a specific
`SysParams`.  This joins them: the listings' own machine block yields a timing model in which no
program — any program, not just a shipped one — can produce a degenerate window.

This is the hypothesis being met, not the sweep being proved.  `peakOf = peakSpec` still needs the
fold invariant (§3b).  What is now settled is that the one side-condition that invariant will need
is true here, and that it is not vacuous — §3d' exhibits the failure when it does not hold. -/

/-- The parsed parameters of the corpus's machine block have no zero latency. -/
theorem bank_durations_positive :
    DurationsPositive ⟨25, 50, 550, 250, 1000, 10000, 135000, 25⟩ := by
  -- `decide` cannot see through the `def`: `DurationsPositive` is a `Prop`-valued definition, so
  --   no `Decidable` instance is synthesised for it until it is unfolded.
  unfold DurationsPositive
  decide

/-- The corpus timing gives positive service windows, while retaining zero-duration releases. -/
theorem bank_windows_nondegenerate (env : String → Nat) (p : SysProg) :
    ∀ x ∈ windows ⟨25, 50, 550, 250, 1000, 10000, 135000, 25⟩ env p,
      ServiceKind x.2.2.kind → x.1 < x.2.1 :=
  windows_nondegenerate _ bank_durations_positive env p

/-- And the parameters above are the block's, not a fixture — `bank_params_parse` is the link, and
this restates it at the point of use so the two cannot drift apart silently. -/
theorem bank_windows_are_about_the_parsed_block :
    paramsOf bankBlock = some ⟨25, 50, 550, 250, 1000, 10000, 135000, 25⟩ := bank_params_parse


/-! ## §5. The space dimension — and it is the one that had no theorem.

Verification here has two dimensions and only one of them was proved.  `loadAt_le_peakSpec`
gives time: the sweep bounds the instantaneous load at every instant.  Space — *two operations may
not hold one qubit at once* — had a decidable `O(n²)` scan and a negative control, and nothing
saying what a `true` from it means.

This is that.  Parallelism is expressible precisely because two operations at the same `@t` are
legal when their resources are disjoint; `occDisjoint` is the predicate that decides it, and this is
the theorem that it decides what it claims to. -/

/-! `OccupancyProofs` proves the head and full pairwise soundness properties of this checker,
including the connection to `siteExclusive`. Its site projection includes full declared ranges
and count-only allocations. The result concerns the projected windows; it does not turn the
representative-loop walk into a check of every iteration or include background extraction. -/

/-- **And it propagates down the list** — so `siteExclusive = true` is a statement about every
overlapping pair, not only about the first. -/
theorem occDisjoint_tail :
    ∀ (x : Occ) (rest : List Occ), occDisjoint (x :: rest) = true → occDisjoint rest = true := by
  intro x rest h
  obtain ⟨_, _, _⟩ := x
  simp only [occDisjoint, Bool.and_eq_true] at h
  exact h.2

/-! ## §4. The gate. -/

#verify_clean resolve_zero
#verify_clean resolve_succ
#verify_clean resolveStep_id_of_noCall
#verify_clean resolve_id_of_noCall
#verify_clean machineFits_iff_no_oversupply
#verify_clean overSupply_entries_really_fail
-- Soundness of the specification.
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
-- The timing model is the parsed one.
#verify_clean bank_params_parse
#verify_clean bank_holds_are_atomic
#verify_clean route_is_constant
-- The space dimension.
#verify_clean occDisjoint_tail

end FormalRV.QParamSpecSys.Laws
