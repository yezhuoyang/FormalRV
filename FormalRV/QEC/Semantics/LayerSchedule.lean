/-
  FormalRV.QEC.Semantics.LayerSchedule
  ────────────────────────────────────
  **★★★★★ THE SCHEDULER: GROUPING LOGICAL MEASUREMENTS INTO PARALLEL LAYERS.**

  `LogicalPPMCompile` proves that a LAYER decodes.  It does not say where layers come from.  A
  program is a *sequence* of logical measurements; turning it into a sequence of merges means
  grouping them, and a scheduler that quietly dropped, duplicated or reordered a measurement would
  invalidate everything downstream while leaving every existing theorem true.

  So the property that matters is not "the layers are wide" — it is

  ```
      layering.flatten = program
  ```

  **nothing lost, nothing invented, order preserved.**  §1 makes that the first clause of the check.

  ## ★ THE SCHEDULER IS NOT WRITTEN, AND THAT IS THE POINT

  An earlier draft computed a greedy chunking and then had to prove the chunking correct — a
  well-founded recursion, a termination argument, and three inductions, all to establish a property
  the *caller* can simply be required to exhibit.

  Instead the layering is a **certificate**: the (untrusted, arbitrarily clever) scheduler supplies
  it, and this module checks it.  The checker is four decidable clauses and its soundness is one
  destructuring.  That is smaller, strictly more general — any layering, not just consecutive runs —
  and it keeps the trusted surface at zero, which is the discipline the rest of the development uses.

  ⚠ **THAT RULE IS NOW AMENDED — SEE §4c BEFORE RE-DELETING THE SCHEDULER.**  "The caller can simply
  exhibit the certificate" is true exactly as far as `decide` reaches, and it does not reach the
  objects this development schedules: 4 998 statements for the modular multiplier, 35 070 for the
  end-to-end QPE program, where `decide` is banned on parameters and would not terminate anyway.
  §4b supplies the missing INTRODUCTION rule (`layeringOK_of`) and §4c a greedy width-2 scheduler
  with a ∀-proof of its output.  The checker is untouched and the trusted surface is still zero —
  what changed is that certificates are now produced by a theorem instead of by `decide`.

  ## ⚠ WHAT COMPATIBILITY MEANS HERE

  `admissible` is parametric in the compatibility relation, deliberately.  The note establishes that
  the precondition every provable parallel-surgery scheme uses is **logical** disjointness relative
  to a chosen symplectic basis, and that *physical* overlap is tolerable but costs degree.  Supplying
  the right relation is the caller's obligation; §4 records that rather than hard-wiring a choice
  that would be wrong for some code.

  No `sorry`, no `axiom`, no `native_decide`, no proof by enumeration.
-/
import FormalRV.QEC.Semantics.ShorLPResource
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.Sched

open FormalRV.QEC.Semantics.Compile
open FormalRV.QEC.Semantics.Res

variable {α : Type*} [DecidableEq α]

/-! ## §1. ★★★ THE CHECK. -/

/-- Every layer is pairwise compatible.  Reflexive pairs are exempted, so a singleton layer passes
with nothing to check. -/
def admissible (compat : α → α → Bool) (ls : List (List α)) : Bool :=
  ls.all (fun c => c.all (fun a => c.all (fun b => decide (a = b) || compat a b)))

/-- **THE LAYERING CHECKER.**  Four clauses: the layering runs exactly the program, no layer exceeds
the gadget's width, no layer is empty, and every layer is pairwise compatible. -/
def layeringOK (compat : α → α → Bool) (w : Nat) (p : List α) (ls : List (List α)) : Bool :=
  decide (ls.flatten = p)
    && ls.all (fun c => decide (c.length ≤ w))
    && ls.all (fun c => !c.isEmpty)
    && ls.all (fun c => decide c.Nodup)
    && admissible compat ls

/-! ## §2. ★★★★★ SOUNDNESS. -/

/-- The five conjuncts, peeled once and for all.  Doing this by hand at each use site is where the
first version of this file got the nesting wrong. -/
theorem layeringOK_parts {compat : α → α → Bool} {w : Nat} {p : List α} {ls : List (List α)}
    (h : layeringOK compat w p ls = true) :
    decide (ls.flatten = p) = true
    ∧ ls.all (fun c => decide (c.length ≤ w)) = true
    ∧ ls.all (fun c => !c.isEmpty) = true
    ∧ ls.all (fun c => decide c.Nodup) = true
    ∧ admissible compat ls = true := by
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  have h4 := (Bool.and_eq_true _ _).mp h3.1
  exact ⟨h4.1, h4.2, h3.2, h2.2, h1.2⟩

/-- **★★★★★★ A CHECKED LAYERING RUNS EXACTLY THE PROGRAM.**  Same measurements, same order, none
dropped and none invented.  Every downstream theorem is about a layer; this is what makes them add
up to a statement about the program. -/
theorem layeringOK_flatten {compat : α → α → Bool} {w : Nat} {p : List α} {ls : List (List α)}
    (h : layeringOK compat w p ls = true) : ls.flatten = p :=
  of_decide_eq_true (layeringOK_parts h).1

/-- **★★★ NO LAYER EXCEEDS THE GADGET'S WIDTH.** -/
theorem layeringOK_width {compat : α → α → Bool} {w : Nat} {p : List α} {ls : List (List α)}
    (h : layeringOK compat w p ls = true) : ∀ c ∈ ls, c.length ≤ w := by
  intro c hc
  exact of_decide_eq_true ((List.all_eq_true.mp (layeringOK_parts h).2.1) c hc)

/-- **★★ NO LAYER IS EMPTY** — an empty merge would cost a surgery window and extract nothing, so a
scheduler that emitted one would inflate the cycle count without inflating the output. -/
theorem layeringOK_ne_nil {compat : α → α → Bool} {w : Nat} {p : List α} {ls : List (List α)}
    (h : layeringOK compat w p ls = true) : ∀ c ∈ ls, c ≠ [] := by
  intro c hc
  have := (List.all_eq_true.mp (layeringOK_parts h).2.2.1) c hc
  simpa using this

/-- **★★★ EVERY LAYER IS PAIRWISE COMPATIBLE** — what a consumer relies on when building the layer's
gadget. -/
theorem layeringOK_pairwise {compat : α → α → Bool} {w : Nat} {p : List α} {ls : List (List α)}
    (h : layeringOK compat w p ls = true) :
    ∀ c ∈ ls, ∀ a ∈ c, ∀ b ∈ c, a ≠ b → compat a b = true := by
  intro c hc a ha b hb hab
  have h1 := (List.all_eq_true.mp (layeringOK_parts h).2.2.2.2) c hc
  have h2 := (List.all_eq_true.mp h1) a ha
  have h3 := (List.all_eq_true.mp h2) b hb
  rcases Bool.or_eq_true_iff.mp h3 with h4 | h4
  · exact absurd (of_decide_eq_true h4) hab
  · exact h4

/-- **⚠★★★★★ NO LAYER REPEATS A MEASUREMENT.**

Without this clause the checker accepted `[[7,7,7,7,7]]` — five copies of ONE measurement, reported
as a single merge.  That is precisely the fake speedup `Layered.duplicate_layer_is_refused` and
`BatchRank.duplicate_batch_has_rank_one` exist to refuse, and the reflexive exemption in
`admissible` is what let it through.  The control is `duplicate_layer_rejected` below. -/
theorem layeringOK_nodup {compat : α → α → Bool} {w : Nat} {p : List α} {ls : List (List α)}
    (h : layeringOK compat w p ls = true) : ∀ c ∈ ls, c.Nodup := by
  intro c hc
  exact of_decide_eq_true ((List.all_eq_true.mp (layeringOK_parts h).2.2.2.1) c hc)

/-- **★★★★★ THE FULL GUARANTEE, IN ONE STATEMENT.** -/
theorem layeringOK_sound {compat : α → α → Bool} {w : Nat} {p : List α} {ls : List (List α)}
    (h : layeringOK compat w p ls = true) :
    ls.flatten = p
    ∧ (∀ c ∈ ls, c.length ≤ w)
    ∧ (∀ c ∈ ls, c ≠ [])
    ∧ (∀ c ∈ ls, c.Nodup)
    ∧ (∀ c ∈ ls, ∀ a ∈ c, ∀ b ∈ c, a ≠ b → compat a b = true) :=
  ⟨layeringOK_flatten h, layeringOK_width h, layeringOK_ne_nil h, layeringOK_nodup h,
   layeringOK_pairwise h⟩

/-- **★★★★★ THE CONVERSE — HOW A CERTIFICATE IS *BUILT*.**

⚠ §2 was one-directional: every theorem above consumes `layeringOK … = true` and nothing produced
one except `decide`.  That is fine for a four-element example and useless at 4 998 statements, where
`decide` is banned on parameters and infeasible besides.  This is the introduction rule, and it is
what lets §4c's scheduler emit a checked layering of a program of any size. -/
theorem layeringOK_of {compat : α → α → Bool} {w : Nat} {p : List α} {ls : List (List α)}
    (hf : ls.flatten = p)
    (hw : ∀ c ∈ ls, c.length ≤ w)
    (hne : ∀ c ∈ ls, c ≠ [])
    (hnd : ∀ c ∈ ls, c.Nodup)
    (hc : ∀ c ∈ ls, ∀ a ∈ c, ∀ b ∈ c, a ≠ b → compat a b = true) :
    layeringOK compat w p ls = true := by
  have h1 : decide (ls.flatten = p) = true := decide_eq_true hf
  have h2 : ls.all (fun c => decide (c.length ≤ w)) = true := by
    rw [List.all_eq_true]; intro c hcm; exact decide_eq_true (hw c hcm)
  have h3 : ls.all (fun c => !c.isEmpty) = true := by
    rw [List.all_eq_true]; intro c hcm
    simpa [List.isEmpty_iff] using hne c hcm
  have h4 : ls.all (fun c => decide c.Nodup) = true := by
    rw [List.all_eq_true]; intro c hcm; exact decide_eq_true (hnd c hcm)
  have h5 : admissible compat ls = true := by
    rw [admissible, List.all_eq_true]; intro c hcm
    rw [List.all_eq_true]; intro a ha
    rw [List.all_eq_true]; intro b hb
    by_cases hab : a = b
    · simp [hab]
    · simp [hc c hcm a ha b hb hab]
  unfold layeringOK
  rw [h1, h2, h3, h4, h5]
  rfl

/-- **★★★★ A LAYERING CHECKED AGAINST A STRICTER RELATION PASSES A LOOSER ONE.**

The point of use: a *scheduler* must refuse a pair for every reason at once — anticommutation AND
patch contention — while the downstream obligation (`PPMBridge.LayeredPPM.hlayer`) is stated against
`ppmCompat` alone.  Without this the scheduler's extra caution would have to be discarded and
re-proved. -/
theorem layeringOK_mono {r q : α → α → Bool} (hrq : ∀ a b, r a b = true → q a b = true)
    {w : Nat} {p : List α} {ls : List (List α)} (h : layeringOK r w p ls = true) :
    layeringOK q w p ls = true := by
  obtain ⟨hf, hw, hne, hnd, hc⟩ := layeringOK_sound h
  exact layeringOK_of hf hw hne hnd (fun c hcm a ha b hb hab => hrq a b (hc c hcm a ha b hb hab))

/-! ## §3. ★★★★★ THE RESOURCE CONSEQUENCE. -/

/-- Merges cost: one per layer. -/
def merges (ls : List (List α)) : Nat := ls.length

/-- Total length of a uniform-width layering. -/
theorem sum_lengths_uniform {w : Nat} : ∀ (ls : List (List α)), (∀ c ∈ ls, c.length = w) →
    (ls.map List.length).sum = ls.length * w
  | [], _ => by simp
  | c :: rest, h => by
      have hc : c.length = w := h c List.mem_cons_self
      have hr := sum_lengths_uniform rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, hc, hr]
      ring

/-- **★★★★★ THE PARALLEL SPEEDUP, ON A CHECKED LAYERING.**  If every layer has exactly width `w`,
the program's length is `merges · w` — so `w`-wide layers cost `|p| / w` merges where the serial
architecture costs `|p|`.  Stated as a product, so no `Nat` division can truncate silently. -/
theorem merges_times_width {p : List α} {ls : List (List α)} {compat : α → α → Bool} {w : Nat}
    (h : layeringOK compat w p ls = true) (huniform : ∀ c ∈ ls, c.length = w) :
    p.length = merges ls * w := by
  rw [← layeringOK_flatten h, List.length_flatten, merges]
  exact sum_lengths_uniform ls huniform

/-- **★★★★★★ THE HEADLINE, END TO END ON A SCHEDULE.**  The same program costs `2j` merges serially
and `j` merges at the verified width `2` — and the first clause guarantees the two schedules run the
SAME measurements, which is exactly what a resource comparison must establish and what a cost column
alone cannot. -/
theorem verified_width_two_halves_merges {p : List α} {ls : List (List α)}
    {compat : α → α → Bool} {j : Nat}
    (h : layeringOK compat 2 p ls = true) (huniform : ∀ c ∈ ls, c.length = 2)
    (hp : p.length = 2 * j) :
    ls.flatten = p ∧ merges ls = j := by
  refine ⟨layeringOK_flatten h, ?_⟩
  have := merges_times_width h huniform
  omega

/-! ## §4. ★★ NON-VACUITY, AND NEGATIVE CONTROLS. -/

/-- A compatibility relation that permits everything. -/
def allCompat : Nat → Nat → Bool := fun _ _ => true
/-- ...and one that permits nothing. -/
def neverCompat : Nat → Nat → Bool := fun _ _ => false

/-- **★★ A GENUINE WIDTH-2 LAYERING PASSES.** -/
theorem good_layering : layeringOK allCompat 2 [0, 1, 2, 3] [[0, 1], [2, 3]] = true := by decide

/-- **⚠★★★ A LAYERING THAT DROPS A MEASUREMENT IS REJECTED.**  This is the failure mode that would
silently invalidate every downstream theorem, so it is the control that matters most. -/
theorem dropped_measurement_rejected :
    layeringOK allCompat 2 [0, 1, 2, 3] [[0, 1], [2]] = false := by decide

/-- **⚠★★ A LAYERING THAT REORDERS IS REJECTED** — outcome slots are positional, so order is not
free to change. -/
theorem reordered_rejected :
    layeringOK allCompat 2 [0, 1, 2, 3] [[2, 3], [0, 1]] = false := by decide

/-- **⚠★★ A LAYER WIDER THAN THE GADGET IS REJECTED.** -/
theorem overwide_rejected :
    layeringOK allCompat 2 [0, 1, 2, 3] [[0, 1, 2, 3]] = false := by decide

/-- **⚠★★★★★ THE DUPLICATE LAYER IS REJECTED.**  Five copies of one measurement passed as a single
merge before the `Nodup` clause; it is the regression control for the defect this file shipped with
and the reason the clause exists. -/
theorem duplicate_layer_rejected :
    layeringOK allCompat 5 [7, 7, 7, 7, 7] [[7, 7, 7, 7, 7]] = false := by decide

/-- ...while the honest SERIAL layering of the same repeated program is accepted, at five merges —
so the fix refuses the fake speedup without refusing the workload. -/
theorem duplicate_program_serialises :
    layeringOK allCompat 1 [7, 7, 7, 7, 7] [[7], [7], [7], [7], [7]] = true
    ∧ merges ([[7], [7], [7], [7], [7]] : List (List Nat)) = 5 := by
  refine ⟨by decide, rfl⟩

/-- **⚠★★★ AND AN INCOMPATIBLE PAIRING IS REJECTED** — so the compatibility clause is a real gate,
not a constant `true`. -/
theorem incompatible_rejected :
    layeringOK neverCompat 2 [0, 1, 2, 3] [[0, 1], [2, 3]] = false := by decide

/-- ...while the SERIAL layering of the same program is admissible even under `neverCompat`, because
singletons have no pairs.  The checker's verdict therefore tracks exactly the parallelism it is
licensing. -/
theorem serial_layering_always_ok :
    layeringOK neverCompat 1 [0, 1, 2, 3] [[0], [1], [2], [3]] = true := by decide

omit [DecidableEq α] in
/-- The serial layering runs exactly the program: nothing lost, nothing invented, order preserved. -/
theorem serial_flatten (p : List α) : (p.map (fun s => [s])).flatten = p := by
  induction p with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- **★★★★★ THE SERIAL LAYERING PASSES, FOR EVERY PROGRAM AND EVERY RELATION.**

⚠ `serial_layering_always_ok` above is a single closed `decide` on a four-element `Nat` program — it
is NOT a ∀-statement and must not be cited as one.  This is the ∀-statement.

`1 ≤ w` is the ONLY hypothesis.  Singleton layers are nonempty, `Nodup`, of length `1`, and offer
`admissible` no distinct pair to test.  In particular **no `p.Nodup` is needed** — a program that
repeats a measurement still serialises (`duplicate_program_serialises`).  This is what lets a caller
build a `layeringOK`-checked schedule over a program of thousands of statements, where `decide` is
both banned and infeasible. -/
theorem serial_layering_ok (compat : α → α → Bool) (w : Nat) (p : List α) (hw : 1 ≤ w) :
    layeringOK compat w p (p.map (fun s => [s])) = true := by
  simp [layeringOK, admissible, serial_flatten, hw]

/-- **★★★ AND THE TWO LAYERINGS RUN THE SAME PROGRAM** — so the trade is genuinely merges against
compatibility, not a change of workload. -/
theorem same_program_either_way :
    ([[0, 1], [2, 3]] : List (List Nat)).flatten
      = ([[0], [1], [2], [3]] : List (List Nat)).flatten := by decide

/-- **★★★★★ THE COMPARISON, COMPUTED.**  Four measurements: four merges serially, two in parallel. -/
theorem four_measurements_two_merges :
    merges ([[0], [1], [2], [3]] : List (List Nat)) = 4
    ∧ merges ([[0, 1], [2, 3]] : List (List Nat)) = 2 := by
  refine ⟨rfl, rfl⟩

/-! ## §4c. ★★★★★★ A VERIFIED WIDTH-2 SCHEDULER — AND WHY THE HEADER'S RULE IS AMENDED.

The header says the scheduler is deliberately not written, because the caller can exhibit the
certificate.  That reasoning holds **exactly as far as `decide` reaches**.  It does not reach the
object this development actually schedules: `Descent.groundPPM 2 3 2 2` is 4 998 statements and the
LP15 ledger counts 25 097 seams, where `decide` is banned on parameters (standing constraint) and
would not terminate anyway.

`serial_layering_ok` is the width-1 escape and it is not enough: it licenses **no parallelism at
all**.  So the scheduler is written here, once, and *proved* rather than trusted — which keeps the
trusted surface at zero exactly as before.  `layeringOK` is untouched; this produces certificates
for it.

⚠ **THE RELATION IS A PARAMETER AND THAT IS LOAD-BEARING.**  A scheduler must refuse a pair for
every reason at once.  For PPM that is anticommutation *and* patch contention — `System/PPMListing`
instantiates `r` with the conjunction and recovers the `ppmCompat`-only obligation through
`layeringOK_mono`.  Measured on the real program, the second constraint is the binding one: 72% of
adjacent pairs commute, only 44% are patch-disjoint. -/

/-- Two statements may share a layer under `r`: DISTINCT, and compatible BOTH WAYS.

⚠ Both directions are required because `admissible` quantifies over ORDERED pairs.  A one-directional
test here would build layerings `layeringOK` then rejects, and the failure would surface as an
unprovable goal rather than as a wrong schedule — but only if someone tried to prove it. -/
def pairable (r : α → α → Bool) (s t : α) : Bool := decide (s ≠ t) && r s t && r t s

/-- **THE GREEDY WIDTH-2 SCHEDULER.**  Walk the program left to right; emit a pair when the next two
statements pass, otherwise emit the head alone and retry from the next one.

⚠ Greedy and ADJACENT — the weakest useful strategy, chosen because it is the one the retraction in
`Audit/CainXu2026/VanillaShorOnLP15Parallel.lean` refutes for the teleport blocks.  It therefore
cannot flatter itself: on a program of forced-sequential pairs it degenerates to the serial layering
(`greedyLayers_never_is_serial`), and every layer it does merge is one the relation licensed. -/
def greedyLayers (r : α → α → Bool) : List α → List (List α)
  | [] => []
  | [s] => [[s]]
  | s :: t :: rest =>
      if pairable r s t then [s, t] :: greedyLayers r rest
      else [s] :: greedyLayers r (t :: rest)

/-- The scheduler pairs when the relation licenses it… -/
theorem greedyLayers_pair (r : α → α → Bool) (s t : α) (rest : List α)
    (h : pairable r s t = true) :
    greedyLayers r (s :: t :: rest) = [s, t] :: greedyLayers r rest := by
  simp [greedyLayers, h]

/-- …and emits the head alone when it does not.  ⚠ These two exist because rewriting the `ite` in
`greedyLayers` directly trips a `Decidable`-instance mismatch at every use site. -/
theorem greedyLayers_split (r : α → α → Bool) (s t : α) (rest : List α)
    (h : pairable r s t = false) :
    greedyLayers r (s :: t :: rest) = [s] :: greedyLayers r (t :: rest) := by
  simp [greedyLayers, h]

/-- The scheduler's output, as the five things a certificate needs.  One induction, not five. -/
theorem greedyLayers_spec (r : α → α → Bool) : ∀ p : List α,
    (greedyLayers r p).flatten = p
    ∧ ∀ c ∈ greedyLayers r p, c.length ≤ 2 ∧ c ≠ [] ∧ c.Nodup
        ∧ ∀ a ∈ c, ∀ b ∈ c, a ≠ b → r a b = true := by
  intro p
  induction p using greedyLayers.induct r with
  | case1 => exact ⟨rfl, by simp [greedyLayers]⟩
  | case2 s =>
      refine ⟨rfl, ?_⟩
      intro c hc
      simp only [greedyLayers, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; simp
  | case3 s t rest hp ih =>
      obtain ⟨hf, hall⟩ := ih
      have hd : s ≠ t := by simp [pairable] at hp; tauto
      have hst : r s t = true := by simp [pairable] at hp; tauto
      have hts : r t s = true := by simp [pairable] at hp; tauto
      rw [greedyLayers_pair r s t rest hp]
      refine ⟨by simp [hf], ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · refine ⟨by simp, by simp, by simp [hd], ?_⟩
        intro a ha b hb hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      · exact hall c hc
  | case4 s t rest hp ih =>
      obtain ⟨hf, hall⟩ := ih
      have hf' : pairable r s t = false := by simpa using hp
      rw [greedyLayers_split r s t rest hf']
      refine ⟨by simp [hf], ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨by simp, by simp, by simp, by simp⟩
      · exact hall c hc

/-- **★★★★★★ THE SCHEDULER EMITS A CHECKED LAYERING, FOR EVERY PROGRAM AND EVERY RELATION.**

This is the width-2 counterpart of `serial_layering_ok`, and it is what makes a *parallel* schedule
of a thousands-statement program constructible at all.  No hypothesis: whatever the relation refuses,
the scheduler serialises. -/
theorem greedy_layering_ok (r : α → α → Bool) (p : List α) :
    layeringOK r 2 p (greedyLayers r p) = true := by
  obtain ⟨hf, hall⟩ := greedyLayers_spec r p
  exact layeringOK_of hf (fun c hc => (hall c hc).1) (fun c hc => (hall c hc).2.1)
    (fun c hc => (hall c hc).2.2.1) (fun c hc => (hall c hc).2.2.2)

/-- **★★★★ IT NEVER COSTS MORE THAN THE SERIAL SCHEDULE**… -/
theorem greedyLayers_length_le (r : α → α → Bool) : ∀ p : List α,
    (greedyLayers r p).length ≤ p.length := by
  intro p
  induction p using greedyLayers.induct r with
  | case1 => simp [greedyLayers]
  | case2 s => simp [greedyLayers]
  | case3 s t rest hp ih =>
      rw [greedyLayers_pair r s t rest hp]
      simp only [List.length_cons] at *; omega
  | case4 s t rest hp ih =>
      rw [greedyLayers_split r s t rest (by simpa using hp)]
      simp only [List.length_cons] at *; omega

/-- **⚠★★★★★ …AND IT CANNOT BEAT HALVING.**  `2 · layers ≥ |p|` at width 2, unconditionally.

This is the anti-cheat.  A "scheduler" that dropped statements, or emitted an empty layer, or
reported one merge for five copies of the same measurement, would report a layer count below this
floor — those are precisely `dropped_measurement_rejected` and `duplicate_layer_rejected`.  Any
speedup figure taken from this scheduler is therefore bounded by 2× by construction, so a reported
1.53× is a measurement and not an artefact of a mis-count. -/
theorem greedyLayers_length_ge (r : α → α → Bool) : ∀ p : List α,
    p.length ≤ 2 * (greedyLayers r p).length := by
  intro p
  induction p using greedyLayers.induct r with
  | case1 => simp [greedyLayers]
  | case2 s => simp [greedyLayers]
  | case3 s t rest hp ih =>
      rw [greedyLayers_pair r s t rest hp]
      simp only [List.length_cons] at *; omega
  | case4 s t rest hp ih =>
      rw [greedyLayers_split r s t rest (by simpa using hp)]
      simp only [List.length_cons] at *; omega

/-! ### ⚠ THE NEGATIVE CONTROLS — the layer count must be ATTRIBUTABLE TO THE RELATION. -/

/-- **⚠★★★★★ UNDER A RELATION THAT PERMITS NOTHING, GREEDY *IS* THE SERIAL LAYERING.**

The control that matters: it rules out a scheduler that merges because of how it walks the list
rather than because the pairs are compatible.  Every layer this thing widens was licensed by `r`, so
the whole speedup is attributable to `r` — stated ∀-program, not on an instance. -/
theorem greedyLayers_of_never {r : α → α → Bool} (hr : ∀ a b, r a b = false) : ∀ p : List α,
    greedyLayers r p = p.map (fun s => [s]) := by
  intro p
  induction p using greedyLayers.induct r with
  | case1 => rfl
  | case2 s => rfl
  | case3 s t rest hp ih => simp [pairable, hr] at hp
  | case4 s t rest hp ih =>
      rw [greedyLayers_split r s t rest (by simpa using hp)]; simp [ih]

/-- The instance, on the relation `§4`'s controls use. -/
theorem greedyLayers_never_is_serial : ∀ p : List α,
    greedyLayers (fun _ _ => false) p = p.map (fun s => [s]) :=
  greedyLayers_of_never (fun _ _ => rfl)

/-- …so on the forced-sequential fragment the scheduler reports NO speedup at all. -/
theorem greedyLayers_never_length : ∀ p : List α,
    (greedyLayers (fun _ _ => false) p).length = p.length := by
  intro p; rw [greedyLayers_never_is_serial]; simp

/-- **★★★ AND IT DOES WIDEN WHEN THE RELATION ALLOWS** — four measurements, two merges, checked
against the relation rather than assumed. -/
theorem greedy_widens_under_allCompat :
    greedyLayers allCompat [0, 1, 2, 3] = [[0, 1], [2, 3]]
    ∧ layeringOK allCompat 2 [0, 1, 2, 3] (greedyLayers allCompat [0, 1, 2, 3]) = true := by
  refine ⟨by decide, greedy_layering_ok _ _⟩

/-- **⚠★★★ THE DISCRIMINATING PAIR, ON ONE PROGRAM.**  Same four measurements, two relations: the
permissive one halves, the forbidding one does not.  Both layerings pass the checker, so the checker
is not what changed — the licence is. -/
theorem greedy_layer_count_tracks_the_relation :
    (greedyLayers allCompat [0, 1, 2, 3]).length = 2
    ∧ (greedyLayers neverCompat [0, 1, 2, 3]).length = 4 := by
  refine ⟨by decide, by decide⟩

/-- ⚠ A repeated program is NOT falsely merged: `pairable` requires distinctness, so the five copies
of `7` that `duplicate_layer_rejected` refuses are serialised rather than collapsed. -/
theorem greedy_refuses_the_duplicate_merge :
    greedyLayers allCompat [7, 7, 7, 7, 7] = [[7], [7], [7], [7], [7]] := by decide

/-! ## §5. THE GATE. -/

#verify_clean layeringOK_parts
#verify_clean layeringOK_flatten
#verify_clean layeringOK_width
#verify_clean layeringOK_ne_nil
#verify_clean layeringOK_pairwise
#verify_clean layeringOK_nodup
#verify_clean layeringOK_sound
#verify_clean sum_lengths_uniform
#verify_clean merges_times_width
#verify_clean verified_width_two_halves_merges
#verify_clean good_layering
#verify_clean dropped_measurement_rejected
#verify_clean reordered_rejected
#verify_clean overwide_rejected
#verify_clean duplicate_layer_rejected
#verify_clean duplicate_program_serialises
#verify_clean incompatible_rejected
#verify_clean serial_layering_always_ok
#verify_clean serial_flatten
#verify_clean serial_layering_ok
#verify_clean layeringOK_of
#verify_clean layeringOK_mono
#verify_clean greedyLayers_pair
#verify_clean greedyLayers_split
#verify_clean greedyLayers_spec
#verify_clean greedy_layering_ok
#verify_clean greedyLayers_of_never
#verify_clean greedyLayers_length_le
#verify_clean greedyLayers_length_ge
#verify_clean greedyLayers_never_is_serial
#verify_clean greedyLayers_never_length
#verify_clean greedy_widens_under_allCompat
#verify_clean greedy_layer_count_tracks_the_relation
#verify_clean greedy_refuses_the_duplicate_merge
#verify_clean same_program_either_way
#verify_clean four_measurements_two_merges

end FormalRV.QEC.Semantics.Sched
