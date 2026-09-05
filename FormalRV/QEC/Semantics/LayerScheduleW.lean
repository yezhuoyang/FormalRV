/-
  FormalRV.QEC.Semantics.LayerScheduleW
  ─────────────────────────────────────
  **★★★★★ THE SAME SCHEDULER AT ARBITRARY WIDTH `w`.**

  `LayerSchedule.greedyLayers` is a *width-2* scheduler: it looks at two adjacent statements and
  either pairs them or emits the head alone.  Width 2 is not a fact about any architecture — it is
  the widest layering the tree happened to be able to certify.  A surface-code block that can host
  `w` simultaneous lattice-surgery merges, or an LP block that can host one merge per block, needs a
  layering of width `w`, and no amount of width-2 scheduling produces one.

  This module supplies it, with the same discipline as its width-2 twin:

  * the CHECKER is untouched — `layeringOK` still lives in `LayerSchedule` and is still the only
    thing downstream theorems trust; this file only *produces* certificates for it;
  * the output is proved, not asserted (`greedy_layering_okW`), ∀-program and ∀-relation;
  * the layer count is bounded on BOTH sides (`greedyLayersW_length_le` — never worse than serial;
    `greedyLayersW_length_ge` — it cannot beat `|p| / w`, so any speedup read off this scheduler is
    bounded by `w` BY CONSTRUCTION and is not an artefact of a mis-count);
  * the widening is ATTRIBUTABLE TO THE RELATION (`greedyLayersW_of_never`): under a relation that
    licenses nothing, the scheduler degenerates to the serial layering at every `w`.

  ## ⚠ `0 < w` IS A REAL HYPOTHESIS, NOT BOILERPLATE

  At `w = 0` NO layering of a nonempty program exists at all: `layeringOK` demands every layer be
  nonempty AND of length `≤ 0`.  So `greedy_layering_okW` carries `0 < w`, exactly as
  `serial_layering_ok` carries `1 ≤ w`, and so does the FLOOR `greedyLayersW_length_ge` — at `w = 0`
  the walk is still total but `0 * layers = 0`, so `|p| ≤ w · layers` is plainly false for a nonempty
  program.  `greedyLayersW_length_le` and `greedyLayersW_of_never` hold at every `w`, `0` included.

  ## ⚠ IT IS A CONSERVATIVE EXTENSION, NOT A REPLACEMENT

  `greedyLayersW_two_eq_greedyLayers` proves `greedyLayersW 2 r = greedyLayers r` on the nose, for
  every relation and every program.  So every measurement already taken with the width-2 scheduler
  transfers verbatim, and `greedyLayersW 1 r = serial` (`greedyLayersW_one_is_serial`) pins the other
  end.  Nothing here weakens the width-2 lane; it interpolates between it and the serial one.

  ## ⚠ WHAT THE GREEDY LAYER ACTUALLY CHECKS

  A width-2 layer needs ONE compatibility test.  A width-`w` layer needs the new statement to be
  compatible with EVERY statement already in the layer — `fitsLayer` tests exactly that
  (`cur.all (pairable r · s)`), in both directions, because `admissible` quantifies over ORDERED
  pairs.  That is the whole difference between this file and its twin, and it is why the proof is an
  induction with a carried invariant (`PartialLayerOK`) rather than the twin's case split.

  READS: nothing outside `LayerSchedule` (`layeringOK`, `layeringOK_of`, `pairable`, `greedyLayers`,
  `allCompat`).  No `.prog`/`.qppm` artifact is involved — this is the general rail.

  BUILD (this module is NOT reached from any aggregator; build it by name):
      LEAN_NUM_THREADS=1 lake build FormalRV.QEC.Semantics.LayerScheduleW

  No `sorry`, no `axiom`, no `native_decide`, no proof by enumeration.
-/
import FormalRV.QEC.Semantics.LayerSchedule

namespace FormalRV.QEC.Semantics.Sched

variable {α : Type*} [DecidableEq α]

/-! ## §1. ★★★ THE SCHEDULER. -/

/-- A statement `s` may JOIN the partially built layer `cur`: the layer is not yet full, and `s` is
`pairable` with every statement already in it.

⚠ `cur.all` — not "compatible with the last one".  A layer is a set of simultaneous merges; a
statement that clashes with the FIRST member of the layer cannot join it however compatible it is
with the most recent one.  Getting this wrong builds layerings that `layeringOK` then rejects. -/
def fitsLayer (r : α → α → Bool) (w : Nat) (cur : List α) (s : α) : Bool :=
  decide (cur.length < w) && cur.all (fun a => pairable r a s)

/-- **THE WIDTH-`w` GREEDY WALK, WITH THE CURRENT LAYER CARRIED.**  `layersFrom r w cur p` finishes
the partially built layer `cur` using the program `p`: each statement joins `cur` if `fitsLayer`
allows, otherwise `cur` is closed off and a fresh layer starts at that statement.

⚠ Structural recursion on `p` (the layer accumulator varies).  That is deliberate: a well-founded
definition here would not reduce in the kernel, and the `#guard`s below — and any `decide` a caller
writes — would stop working. -/
def layersFrom (r : α → α → Bool) (w : Nat) : List α → List α → List (List α)
  | cur, [] => if cur.isEmpty then [] else [cur]
  | cur, s :: p =>
      if fitsLayer r w cur s then layersFrom r w (cur ++ [s]) p
      else cur :: layersFrom r w [s] p

/-- **★★★★★ THE GREEDY WIDTH-`w` SCHEDULER.**  Walk the program left to right, keeping the current
layer open as long as the next statement fits it and it is not yet `w` wide.

At `w = 2` this IS `greedyLayers` (`greedyLayersW_two_eq_greedyLayers`); at `w = 1` it is the serial
layering (`greedyLayersW_one_is_serial`). -/
def greedyLayersW (w : Nat) (r : α → α → Bool) : List α → List (List α)
  | [] => []
  | s :: p => layersFrom r w [s] p

/-! ## §2. ★★ THE UNFOLDING LEMMAS.

⚠ These exist for the same reason `greedyLayers_pair`/`greedyLayers_split` do: rewriting the `ite`
in `layersFrom` directly trips a `Decidable`-instance mismatch at every use site. -/

/-- The empty program closes the current layer (and emits nothing if there is none). -/
theorem layersFrom_nil (r : α → α → Bool) (w : Nat) (cur : List α) :
    layersFrom r w cur [] = if cur.isEmpty then [] else [cur] := rfl

/-- The next statement JOINS the current layer when `fitsLayer` licenses it… -/
theorem layersFrom_grow (r : α → α → Bool) (w : Nat) (cur : List α) (s : α) (p : List α)
    (h : fitsLayer r w cur s = true) :
    layersFrom r w cur (s :: p) = layersFrom r w (cur ++ [s]) p := by
  simp [layersFrom, h]

/-- …and CLOSES it when it does not. -/
theorem layersFrom_close (r : α → α → Bool) (w : Nat) (cur : List α) (s : α) (p : List α)
    (h : fitsLayer r w cur s = false) :
    layersFrom r w cur (s :: p) = cur :: layersFrom r w [s] p := by
  simp [layersFrom, h]

/-- The empty program schedules to no layers. -/
theorem greedyLayersW_nil (w : Nat) (r : α → α → Bool) :
    greedyLayersW w r ([] : List α) = [] := rfl

/-- A nonempty program opens its first layer at its first statement. -/
theorem greedyLayersW_cons (w : Nat) (r : α → α → Bool) (s : α) (p : List α) :
    greedyLayersW w r (s :: p) = layersFrom r w [s] p := rfl

/-- The three things `pairable` asserts, peeled once. -/
theorem pairable_parts {r : α → α → Bool} {s t : α} (h : pairable r s t = true) :
    s ≠ t ∧ r s t = true ∧ r t s = true := by
  simp [pairable] at h
  tauto

/-- `fitsLayer`, peeled: room in the layer, and compatibility with every member. -/
theorem fitsLayer_parts {r : α → α → Bool} {w : Nat} {cur : List α} {s : α}
    (h : fitsLayer r w cur s = true) :
    cur.length < w ∧ ∀ a ∈ cur, pairable r a s = true := by
  have hand := (Bool.and_eq_true _ _).mp h
  exact ⟨of_decide_eq_true hand.1, fun a ha => (List.all_eq_true.mp hand.2) a ha⟩

/-! ## §3. ★★★★★ THE INVARIANT, AND SOUNDNESS. -/

/-- **THE CARRIED INVARIANT.**  Everything `layeringOK` demands of a layer, asserted of the layer
still under construction.  The scheduler's whole correctness argument is that `fitsLayer` preserves
this and that closing a layer that satisfies it emits a layer the checker accepts. -/
def PartialLayerOK (r : α → α → Bool) (w : Nat) (cur : List α) : Prop :=
  cur ≠ [] ∧ cur.length ≤ w ∧ cur.Nodup ∧ ∀ a ∈ cur, ∀ b ∈ cur, a ≠ b → r a b = true

omit [DecidableEq α] in
/-- A fresh layer holding one statement satisfies the invariant as soon as `w` admits it. -/
theorem partialLayerOK_singleton (r : α → α → Bool) {w : Nat} (hw : 0 < w) (s : α) :
    PartialLayerOK r w [s] := by
  refine ⟨by simp, by simpa using hw, by simp, ?_⟩
  intro a ha b hb hab
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  exact absurd (ha.trans hb.symm) hab

/-- **★★★★ `fitsLayer` PRESERVES THE INVARIANT.**  This is the step the width-2 scheduler never had
to take, and the reason the width-`w` proof is an induction with a carried state. -/
theorem partialLayerOK_grow {r : α → α → Bool} {w : Nat} {cur : List α} {s : α}
    (hinv : PartialLayerOK r w cur) (hfit : fitsLayer r w cur s = true) :
    PartialLayerOK r w (cur ++ [s]) := by
  obtain ⟨_, _, hnd, hpw⟩ := hinv
  obtain ⟨hroom, hall⟩ := fitsLayer_parts hfit
  have hnotmem : s ∉ cur := by
    intro hs
    exact (pairable_parts (hall s hs)).1 rfl
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    intro hEq
    exact hnotmem (hEq ▸ ha)
  · intro a ha b hb hab
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact hpw a ha b hb hab
      · exact hb ▸ (pairable_parts (hall a ha)).2.1
    · rcases hb with hb | hb
      · exact ha ▸ (pairable_parts (hall b hb)).2.2
      · exact absurd (ha.trans hb.symm) hab

/-- **★★★★★★ THE SCHEDULER'S OUTPUT, AS THE FIVE THINGS A CERTIFICATE NEEDS.**  One induction over
the program, carrying the partial layer.  `flatten = cur ++ p` is the clause that matters: nothing
lost, nothing invented, order preserved — including whatever was already in the open layer. -/
theorem layersFrom_spec (r : α → α → Bool) {w : Nat} (hw : 0 < w) : ∀ (p cur : List α),
    PartialLayerOK r w cur →
      (layersFrom r w cur p).flatten = cur ++ p
      ∧ ∀ c ∈ layersFrom r w cur p, c.length ≤ w ∧ c ≠ [] ∧ c.Nodup
          ∧ ∀ a ∈ c, ∀ b ∈ c, a ≠ b → r a b = true := by
  intro p
  induction p with
  | nil =>
      intro cur hinv
      obtain ⟨hne, hlen, hnd, hpw⟩ := hinv
      have hemp : cur.isEmpty = false := by
        cases cur with
        | nil => exact absurd rfl hne
        | cons a t => rfl
      have hstep : layersFrom r w cur ([] : List α) = [cur] := by
        rw [layersFrom_nil, hemp]; rfl
      rw [hstep]
      refine ⟨by simp, ?_⟩
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      exact ⟨hlen, hne, hnd, hpw⟩
  | cons s p ih =>
      intro cur hinv
      by_cases hfit : fitsLayer r w cur s = true
      · rw [layersFrom_grow r w cur s p hfit]
        obtain ⟨hf, hall⟩ := ih (cur ++ [s]) (partialLayerOK_grow hinv hfit)
        exact ⟨by rw [hf]; simp, hall⟩
      · have hfit' : fitsLayer r w cur s = false := by simpa using hfit
        obtain ⟨hne, hlen, hnd, hpw⟩ := hinv
        rw [layersFrom_close r w cur s p hfit']
        obtain ⟨hf, hall⟩ := ih [s] (partialLayerOK_singleton r hw s)
        refine ⟨by simp [hf], ?_⟩
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨hlen, hne, hnd, hpw⟩
        · exact hall c hc

/-- The same five clauses for the top-level scheduler. -/
theorem greedyLayersW_spec (w : Nat) (r : α → α → Bool) (hw : 0 < w) : ∀ p : List α,
    (greedyLayersW w r p).flatten = p
    ∧ ∀ c ∈ greedyLayersW w r p, c.length ≤ w ∧ c ≠ [] ∧ c.Nodup
        ∧ ∀ a ∈ c, ∀ b ∈ c, a ≠ b → r a b = true := by
  intro p
  cases p with
  | nil => exact ⟨rfl, by simp [greedyLayersW_nil]⟩
  | cons s p =>
      obtain ⟨hf, hall⟩ := layersFrom_spec r hw p [s] (partialLayerOK_singleton r hw s)
      rw [greedyLayersW_cons]
      exact ⟨by rw [hf]; rfl, hall⟩

/-- **★★★★★★ THE WIDTH-`w` SCHEDULER EMITS A CHECKED LAYERING, FOR EVERY PROGRAM AND EVERY
RELATION.**

This is `greedy_layering_ok` at arbitrary width, and it is what makes an architecture-faithful
schedule — one merge per surface-code routing slot, one merge per LP block — constructible at all.
The only hypothesis is `0 < w`: at `w = 0` no layering of a nonempty program exists (`layeringOK`
demands nonempty layers of length `≤ 0`), so no theorem could remove it. -/
theorem greedy_layering_okW (r : α → α → Bool) (w : Nat) (p : List α) (hw : 0 < w) :
    layeringOK r w p (greedyLayersW w r p) = true := by
  obtain ⟨hf, hall⟩ := greedyLayersW_spec w r hw p
  exact layeringOK_of hf (fun c hc => (hall c hc).1) (fun c hc => (hall c hc).2.1)
    (fun c hc => (hall c hc).2.2.1) (fun c hc => (hall c hc).2.2.2)

/-! ## §4. ★★★★ THE LAYER COUNT, BOUNDED ON BOTH SIDES. -/

/-- Closing the open layer costs at most one layer more than the remaining program. -/
theorem layersFrom_length_le (r : α → α → Bool) (w : Nat) : ∀ (p cur : List α),
    (layersFrom r w cur p).length ≤ p.length + 1 := by
  intro p
  induction p with
  | nil => intro cur; cases hc : cur.isEmpty <;> simp [layersFrom_nil, hc]
  | cons s p ih =>
      intro cur
      by_cases hfit : fitsLayer r w cur s = true
      · rw [layersFrom_grow r w cur s p hfit]
        have := ih (cur ++ [s])
        simp only [List.length_cons]
        omega
      · rw [layersFrom_close r w cur s p (by simpa using hfit)]
        have := ih [s]
        simp only [List.length_cons]
        omega

/-- **★★★★ IT NEVER COSTS MORE THAN THE SERIAL SCHEDULE** — at every width, under every relation. -/
theorem greedyLayersW_length_le (w : Nat) (r : α → α → Bool) : ∀ p : List α,
    (greedyLayersW w r p).length ≤ p.length := by
  intro p
  cases p with
  | nil => simp [greedyLayersW_nil]
  | cons s p =>
      rw [greedyLayersW_cons]
      have := layersFrom_length_le r w p [s]
      simp only [List.length_cons]
      omega

/-- The floor, with the open layer's contents accounted for.

⚠ `0 < w` is needed HERE, not only for `layeringOK`: at `w = 0` the walk is still total (it closes
every layer immediately) but `0 * layers = 0`, so the floor is simply false for a nonempty program.
-/
theorem layersFrom_length_ge (r : α → α → Bool) {w : Nat} (hw : 0 < w) : ∀ (p cur : List α),
    cur.length ≤ w → cur.length + p.length ≤ w * (layersFrom r w cur p).length := by
  intro p
  induction p with
  | nil =>
      intro cur hlen
      cases hc : cur.isEmpty with
      | true =>
          have hnil : cur = [] := by simpa [List.isEmpty_iff] using hc
          simp [layersFrom_nil, hnil]
      | false =>
          rw [layersFrom_nil, hc]
          simpa using hlen
  | cons s p ih =>
      intro cur hlen
      by_cases hfit : fitsLayer r w cur s = true
      · have hroom := (fitsLayer_parts hfit).1
        rw [layersFrom_grow r w cur s p hfit]
        have hih := ih (cur ++ [s]) (by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega)
        simp only [List.length_append, List.length_cons, List.length_nil] at hih
        simp only [List.length_cons]
        omega
      · rw [layersFrom_close r w cur s p (by simpa using hfit)]
        have hih := ih [s] (by simp only [List.length_cons, List.length_nil]; omega)
        simp only [List.length_cons, List.length_nil] at hih
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
        omega

/-- **⚠★★★★★ …AND IT CANNOT BEAT `|p| / w`.**  `w · layers ≥ |p|`, at every width `w ≥ 1`.

This is the anti-cheat, lifted from width 2.  A "scheduler" that dropped statements, or emitted an
empty layer, or reported one merge for five copies of the same measurement, would report a layer
count below this floor.  Any speedup figure taken from this scheduler is therefore bounded by `w` BY
CONSTRUCTION, so a reported ratio is a measurement and not an artefact of a mis-count. -/
theorem greedyLayersW_length_ge (w : Nat) (r : α → α → Bool) (hw : 0 < w) : ∀ p : List α,
    p.length ≤ w * (greedyLayersW w r p).length := by
  intro p
  cases p with
  | nil => simp [greedyLayersW_nil]
  | cons s p =>
      rw [greedyLayersW_cons]
      have hfloor := layersFrom_length_ge r hw p [s]
        (by simp only [List.length_cons, List.length_nil]; omega)
      simp only [List.length_cons, List.length_nil] at hfloor ⊢
      omega

/-! ## §5. ⚠★★★★★ THE NEGATIVE CONTROLS — the layer count must be ATTRIBUTABLE TO THE RELATION. -/

/-- Under a relation that licenses nothing, the open layer never grows. -/
theorem layersFrom_of_never {r : α → α → Bool} (hr : ∀ a b, r a b = false) (w : Nat) :
    ∀ (p : List α) (s : α), layersFrom r w [s] p = [s] :: p.map (fun x => [x]) := by
  intro p
  induction p with
  | nil => intro s; rfl
  | cons t p ih =>
      intro s
      have hfit : fitsLayer r w [s] t = false := by simp [fitsLayer, pairable, hr]
      rw [layersFrom_close r w [s] t p hfit, ih t]
      simp

/-- **⚠★★★★★ UNDER A RELATION THAT PERMITS NOTHING, THE WIDTH-`w` GREEDY WALK *IS* THE SERIAL
LAYERING — AT EVERY `w`.**

The control that matters: it rules out a scheduler that merges because of how it walks the list
rather than because the pairs are compatible.  Every layer this thing widens was licensed by `r`, so
the whole speedup is attributable to `r` — stated ∀-program and ∀-width, not on an instance. -/
theorem greedyLayersW_of_never {r : α → α → Bool} (hr : ∀ a b, r a b = false) (w : Nat) :
    ∀ p : List α, greedyLayersW w r p = p.map (fun s => [s]) := by
  intro p
  cases p with
  | nil => rfl
  | cons s p => rw [greedyLayersW_cons, layersFrom_of_never hr w p s]; simp

/-- **★★★★ WIDTH 1 IS THE SERIAL LAYERING, FOR EVERY RELATION.**  The other end of the interpolation:
however permissive `r` is, a width-1 machine gets no parallelism.  So the width parameter is a real
gate too, not just the relation. -/
theorem greedyLayersW_one_is_serial (r : α → α → Bool) : ∀ p : List α,
    greedyLayersW 1 r p = p.map (fun s => [s]) := by
  have hstep : ∀ (p : List α) (s : α), layersFrom r 1 [s] p = [s] :: p.map (fun x => [x]) := by
    intro p
    induction p with
    | nil => intro s; rfl
    | cons t p ih =>
        intro s
        have hfit : fitsLayer r 1 [s] t = false := by simp [fitsLayer]
        rw [layersFrom_close r 1 [s] t p hfit, ih t]
        simp
  intro p
  cases p with
  | nil => rfl
  | cons s p => rw [greedyLayersW_cons, hstep p s]; simp

/-! ## §6. ★★★★★ THE CONSERVATIVE-EXTENSION THEOREM. -/

/-- A FULL layer is closed at once, whatever comes next. -/
theorem layersFrom_of_full (r : α → α → Bool) {w : Nat} (hw : 0 < w) (cur : List α)
    (hfull : cur.length = w) : ∀ p : List α, layersFrom r w cur p = cur :: greedyLayersW w r p := by
  have hne : cur.isEmpty = false := by
    cases cur with
    | nil => simp at hfull; omega
    | cons a t => rfl
  intro p
  cases p with
  | nil => rw [layersFrom_nil, hne, greedyLayersW_nil]; rfl
  | cons s p =>
      have hfit : fitsLayer r w cur s = false := by simp [fitsLayer, hfull]
      rw [layersFrom_close r w cur s p hfit, greedyLayersW_cons]

/-- **★★★★★★ AT WIDTH 2 THIS IS EXACTLY THE TREE'S EXISTING SCHEDULER.**  Not "agrees on the examples
we tried" — equal as functions, for every relation and every program.

So every width-2 measurement (`greedySchedule`'s 68 961 layers on the witness `.qppm`, and every
theorem stated over `greedyLayers`) transfers to this file unchanged, and the general rail is a
conservative extension rather than a second, competing scheduler. -/
theorem greedyLayersW_two_eq_greedyLayers (r : α → α → Bool) : ∀ p : List α,
    greedyLayersW 2 r p = greedyLayers r p := by
  intro p
  induction p using greedyLayers.induct r with
  | case1 => rfl
  | case2 s => rfl
  | case3 s t rest hp ih =>
      rw [greedyLayers_pair r s t rest hp, greedyLayersW_cons]
      have hfit : fitsLayer r 2 [s] t = true := by simp [fitsLayer, hp]
      rw [layersFrom_grow r 2 [s] t rest hfit]
      have hfull : ([s] ++ [t]).length = 2 := by simp
      rw [layersFrom_of_full r (by omega) _ hfull rest, ih]
      simp
  | case4 s t rest hp ih =>
      have hp' : pairable r s t = false := by simpa using hp
      rw [greedyLayers_split r s t rest hp', greedyLayersW_cons]
      have hfit : fitsLayer r 2 [s] t = false := by simp [fitsLayer, hp']
      rw [layersFrom_close r 2 [s] t rest hfit, ← greedyLayersW_cons, ih]

/-! ## §7. ⚠★★★ NON-VACUITY — THE SCHEDULER DOES WIDEN, AND ONLY WHERE LICENSED. -/

/-- A relation that licenses exactly the pairs of DIFFERENT parity — nontrivial in both directions:
it refuses `(0,2)` and licenses `(0,1)`. -/
def parityCompat : Nat → Nat → Bool := fun a b => decide (a % 2 ≠ b % 2)

/-- **★★★★ AT WIDTH 3 THE SCHEDULER REALLY BUILDS WIDTH-3 LAYERS** — and the layering it builds
passes the checker (which is a different function: this is not the scheduler grading itself). -/
theorem greedyW_widens_to_three_under_allCompat :
    greedyLayersW 3 allCompat [0, 1, 2, 3, 4, 5] = [[0, 1, 2], [3, 4, 5]]
    ∧ layeringOK allCompat 3 [0, 1, 2, 3, 4, 5] (greedyLayersW 3 allCompat [0, 1, 2, 3, 4, 5])
        = true := by
  refine ⟨by decide, greedy_layering_okW _ _ _ (by omega)⟩

/-- **⚠★★★★ AND THE WIDTH BUDGET ALONE BUYS NOTHING.**  The same program at the same width `3` under
`parityCompat` gets width-2 layers, because the relation refuses `0` with `2`.  Two runs, one
scheduler, one program: the layer count tracks the RELATION. -/
theorem greedyW_layer_count_tracks_the_relation :
    (greedyLayersW 3 allCompat [0, 1, 2, 3, 4, 5]).length = 2
    ∧ (greedyLayersW 3 parityCompat [0, 1, 2, 3, 4, 5]).length = 3
    ∧ (greedyLayersW 3 neverCompat [0, 1, 2, 3, 4, 5]).length = 6 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **⚠★★★ AND THE WIDTH GATE IS REAL** — the same program, the same permissive relation, three
widths, three layer counts.  A scheduler that ignored `w` would report the same number three times. -/
theorem greedyW_layer_count_tracks_the_width :
    (greedyLayersW 1 allCompat [0, 1, 2, 3, 4, 5]).length = 6
    ∧ (greedyLayersW 2 allCompat [0, 1, 2, 3, 4, 5]).length = 3
    ∧ (greedyLayersW 3 allCompat [0, 1, 2, 3, 4, 5]).length = 2 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **⚠★★★ THE FLOOR IS NOT VACUOUS** — at width 3 on six statements the floor `|p| ≤ 3 · layers`
reads `6 ≤ 6`, i.e. it is TIGHT and therefore not satisfiable by an arbitrarily large layer count. -/
theorem greedyW_floor_is_tight_at_width_three :
    ([0, 1, 2, 3, 4, 5] : List Nat).length
      ≤ 3 * (greedyLayersW 3 allCompat [0, 1, 2, 3, 4, 5]).length
    ∧ 3 * (greedyLayersW 3 allCompat [0, 1, 2, 3, 4, 5]).length
        = ([0, 1, 2, 3, 4, 5] : List Nat).length := by
  refine ⟨greedyLayersW_length_ge 3 allCompat (by omega) _, by decide⟩

/-- **⚠★★★★ THE CHECKER STILL REFUSES A LAYER THE SCHEDULER WOULD NEVER BUILD** — so §7's positive
results are not "everything passes".  Width 3 does not license width 4. -/
theorem overwide_still_rejected_at_width_three :
    layeringOK allCompat 3 [0, 1, 2, 3] [[0, 1, 2, 3]] = false := by decide

#verify_clean fitsLayer_parts
#verify_clean pairable_parts
#verify_clean partialLayerOK_grow
#verify_clean layersFrom_spec
#verify_clean greedyLayersW_spec
#verify_clean greedy_layering_okW
#verify_clean greedyLayersW_length_le
#verify_clean greedyLayersW_length_ge
#verify_clean greedyLayersW_of_never
#verify_clean greedyLayersW_one_is_serial
#verify_clean greedyLayersW_two_eq_greedyLayers
#verify_clean greedyW_widens_to_three_under_allCompat
#verify_clean greedyW_layer_count_tracks_the_relation
#verify_clean greedyW_layer_count_tracks_the_width
#verify_clean greedyW_floor_is_tight_at_width_three
#verify_clean overwide_still_rejected_at_width_three

/-! ### COMPUTED, NOT VERIFIED

`#guard` is evaluation, not a kernel-checked theorem.  Each line below has a ∀-theorem above it
(`greedyLayersW_two_eq_greedyLayers`, `greedyLayersW_one_is_serial`) except where noted; they are
kept because they are the instances a reader can check by eye. -/

#guard greedyLayersW 2 allCompat [0, 1, 2, 3] = [[0, 1], [2, 3]]

#guard greedyLayersW 1 allCompat [0, 1, 2, 3] = [[0], [1], [2], [3]]

#guard greedyLayersW 1 allCompat [0, 1, 2, 3] = ([0, 1, 2, 3] : List Nat).map (fun s => [s])

#guard greedyLayersW 2 parityCompat [0, 2, 1, 3] = greedyLayers parityCompat [0, 2, 1, 3]

#guard greedyLayersW 2 parityCompat [0, 2, 1, 3] = [[0], [2, 1], [3]]

#guard greedyLayersW 3 parityCompat [0, 1, 2, 3] = [[0, 1], [2, 3]]

#guard greedyLayersW 4 allCompat [0, 1, 2, 3, 4, 5] = [[0, 1, 2, 3], [4, 5]]

#guard (greedyLayersW 8 allCompat (List.range 100)).length = 13

end FormalRV.QEC.Semantics.Sched
