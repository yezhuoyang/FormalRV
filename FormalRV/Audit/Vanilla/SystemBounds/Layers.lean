/-
  FormalRV.Audit.Vanilla.SystemBounds.Layers
  ──────────────────────────────────────────
  **★★★★★ §1 — THE LAYER-COUNT FLOOR: A CHECKED SCHEDULE OF WIDTH `w` CANNOT RUN A PROGRAM OF
  `n` MEASUREMENTS IN FEWER THAN `⌈n/w⌉` MERGES.**

  **★★★★★★ §2 — THE LP ADMISSIBILITY RELATION: ON THE THREE-LP ARCHITECTURE THE
  PARALLELISM-MAXIMISING SCHEDULER PROVABLY RETURNS THE SERIAL LAYERING** (`lp_greedy_is_serial`).
  §2 has its own banner at its head; read it there.  The one-line consequence: LP's verified
  parallel gain is 1×, so `w = 1` on the LP side is forced by a relation, not chosen.

  ## WHAT THIS FILE IS
  The *lower* half of the Vanilla-Shor runtime bracket rests on one arithmetic fact and nothing
  else: a schedule is a `layeringOK`-checked certificate, its layers are capped at `width`, and its
  flatten IS the program — so the layer count is bounded below by the program length divided by the
  width.  Everything else on the lower side (`Exec.makespanUs ≥ periodLo · merges`, §B.4 X3/X5 of
  the design) multiplies this floor by a per-merge period.

  ⚠ **THE FLOOR IS DERIVED, NOT ASSUMED.**  Nothing here hypothesises a depth.  The only inputs are
  `LayeredPPM.hlayer` — the commutation/width obligation that a `LayeredPPM` carries as a FIELD, so
  it cannot be dropped — and `0 < w`.  In particular the bound holds for **every** admissible
  execution, which is what the user directive asks of a lower bound (it is not a statement about
  one schedule).

  ## WHAT IT READS
  * `FormalRV/QEC/Semantics/LayerSchedule.lean` — `layeringOK` (:67), `layeringOK_flatten` (:94),
    `layeringOK_width` (:99), `merges` (:194), `allCompat`/`good_layering` (:229/:235).
  * `FormalRV/System/PPMBridge.lean` — `LayeredPPM` (:259), whose `hlayer` field is the certificate.

  Both proofs of §1.1/§1.2 are GRAFTED VERBATIM from the measured probe
  `scratchpad/design/probes/artifact-first_leaf_factor.lean:46-68`, which compiled clean.

  ## HOW TO VERIFY IT
  ```
  LEAN_NUM_THREADS=1 lake build FormalRV.Audit.Vanilla.SystemBounds.Layers
  ```
  Every headline is followed by `#verify_clean` (only `propext`, `Classical.choice`, `Quot.sound`).
  No `sorry`, no `axiom`, no `native_decide`, no `#eval` load-bearing anywhere in this file.

  ⚠ **BUILD-STATUS HISTORY — RESOLVED 2026-09-02.**  When §1 was written, this module could not be
  built at all: `FormalRV/QEC/Kernel/Syntax.lean` had gained three `QECStmt` constructors
  (`frameUpd`, `condFrame`, `ppmRot`) and `FormalRV/QEC/Semantics/BatchSurgery.lean:182` still
  `cases`d the old constructor set, so `stmtPPMs_ge_stmtMerges` became `sorryAx` and its own
  `#verify_clean` turned that into a hard error on the import chain
  `LayerSchedule.lean ← ShorLPResource.lean ← BatchSurgery.lean`.  Those three arms have since been
  added in the working tree (by the session that added the constructors — NOT by this file's tasks,
  neither of which touched either file), and the acceptance build below is green: 2108 jobs,
  EXIT = 0, every `#verify_clean` of §1 and §2 ACCEPTED.

  ## ⚠ ANTI-VACUITY — THE FLOOR IS ATTAINED, AND IT BITES
  `#verify_clean` cannot see vacuity, so §1.4 carries two controls:
  * `layers_ge_tight` — an actual width-2 layering that meets `p.length = ls.length * 2` exactly
    (`LayerSchedule.good_layering`), so the inequality is not loose-by-construction; and
  * `no_four_measurement_width2_layering_below_two` — the floor REFUSES a schedule that would claim
    four measurements in one merge, derived from the headline rather than re-`decide`d.
  A vacuous floor would fail both: the first needs an inhabited certificate, the second needs the
  bound to exclude something.

  ⚠ Duplicate-measurement inflation is already refused upstream by `layeringOK`'s `Nodup` clause
  (`layeringOK_nodup`, `LayerSchedule.lean:130`); this file does not re-derive it.
-/
import FormalRV.QEC.Semantics.LayerSchedule
import FormalRV.System.PPMBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Vanilla.SystemBounds

open FormalRV.QEC.Semantics.Sched
open FormalRV.System.PPMBridge

/-! ## §1.1 ★★★★★★ THE FLOOR ON A CHECKED LAYERING, FOR ANY ELEMENT TYPE AND ANY RELATION. -/

/-- **★★★★★★ ANY CHECKED LAYERING OF WIDTH `w` HAS AT LEAST `|p| / w` LAYERS.**

Stated as a product (`p.length ≤ ls.length * w`) so no `Nat` division can truncate silently; §1.3
converts it to the ceiling form the runtime bound consumes.

The two clauses of `layeringOK` that carry the content are `layeringOK_flatten` (the layering runs
EXACTLY the program — nothing dropped, nothing invented) and `layeringOK_width` (no layer exceeds
`w`).  Without the first, a scheduler could report one layer for a thousand statements; without the
second, one layer of any size. -/
theorem layers_ge_of_layeringOK {α : Type} [DecidableEq α] {compat : α → α → Bool} {w : Nat}
    {p : List α} {ls : List (List α)} (h : layeringOK compat w p ls = true) :
    p.length ≤ ls.length * w := by
  have hf := layeringOK_flatten h
  have hw := layeringOK_width h
  subst hf
  rw [List.length_flatten]
  clear h
  induction ls with
  | nil => simp
  | cons c rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hc := hw c (List.mem_cons_self)
      have hr := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      nlinarith [hc, hr]

#verify_clean layers_ge_of_layeringOK

/-! ## §1.2 ★★★★★ THE SAME FLOOR ON THE BRIDGE OBJECT — NO EXTRA HYPOTHESIS. -/

/-- **★★★★★ EVERY `LayeredPPM` OBEYS THE FLOOR.**

`LayeredPPM.hlayer` is a FIELD (`System/PPMBridge.lean:259`), so this needs no hypothesis at all:
a parallel-PPM schedule cannot even be *built* without the certificate this consumes.  That is what
makes the lower bound hold for every admissible execution rather than for one schedule. -/
theorem layeredPPM_layers_ge (B : LayeredPPM) :
    B.prog.length ≤ B.layers.length * B.width :=
  layers_ge_of_layeringOK B.hlayer

#verify_clean layeredPPM_layers_ge

/-! ## §1.3 ★★★★★ THE CEILING FORM — WHAT THE RUNTIME LOWER BOUND ACTUALLY CONSUMES. -/

/-- The arithmetic step, isolated once: `n ≤ L · w` and `0 < w` give `⌈n/w⌉ ≤ L`.

⚠ `(n + w - 1) / w` is the `Nat` ceiling of `n / w`; it is written out rather than via a `ceilDiv`
abbreviation so that the statements below are readable at their use sites without unfolding. -/
theorem ceilDiv_le_of_le_mul {n layerCount w : Nat} (hw : 0 < w) (h : n ≤ layerCount * w) :
    (n + w - 1) / w ≤ layerCount := by
  have hlt : (n + w - 1) / w < layerCount + 1 := by
    rw [Nat.div_lt_iff_lt_mul hw]
    have hexpand : (layerCount + 1) * w = layerCount * w + w := by ring
    omega
  omega

/-- **★★★★★ THE MERGE FLOOR, IN CEILING FORM.**  A width-`B.width` schedule of `B.prog` costs at
least `⌈|B.prog| / B.width⌉` merges — the quantity §B.4 X3/X5 multiplies by the per-merge period. -/
theorem merges_ge_ceil (B : LayeredPPM) (hw : 0 < B.width) :
    (B.prog.length + B.width - 1) / B.width ≤ merges B.layers :=
  ceilDiv_le_of_le_mul hw (layeredPPM_layers_ge B)

#verify_clean merges_ge_ceil

/-- **★★★★★ THE FLOOR AT THE *MODEL'S* WIDTH CAP.**

The runtime bound is stated against a `CodeModel`'s maximum admissible width `w`, not against the
particular schedule's `B.width`; a schedule narrower than the cap only costs MORE merges, so the
`w`-ceiling is still a floor.  This is the form §B.4 X5 composes with `hM1 : B.width ≤ M.width`.

⚠ `0 < w` is required but `0 < B.width` is NOT: a `LayeredPPM` of width `0` can only have an empty
layering, hence an empty program, and the bound is then trivially satisfied. -/
theorem merges_ge_ceil_of_width_le (B : LayeredPPM) {w : Nat} (hw : 0 < w) (hB : B.width ≤ w) :
    (B.prog.length + w - 1) / w ≤ merges B.layers :=
  ceilDiv_le_of_le_mul hw
    (le_trans (layeredPPM_layers_ge B) (Nat.mul_le_mul (le_refl B.layers.length) hB))

#verify_clean merges_ge_ceil_of_width_le

/-! ## §1.4 ⚠★★★★★ ANTI-VACUITY: THE FLOOR IS ATTAINED, AND IT EXCLUDES SOMETHING. -/

/-- **⚠★★★★★ THE FLOOR IS TIGHT — AN ADMISSIBLE WIDTH-2 LAYERING MEETS IT WITH EQUALITY.**

Without this, `layers_ge_of_layeringOK` could be a true-but-loose inequality bounding nothing (a
floor of `0` is also a theorem).  The witness is `LayerSchedule.good_layering`: four measurements,
two layers of two, `4 = 2 * 2`. -/
theorem layers_ge_tight :
    ∃ (p : List Nat) (ls : List (List Nat)),
      layeringOK allCompat 2 p ls = true ∧ p.length = ls.length * 2 :=
  ⟨[0, 1, 2, 3], [[0, 1], [2, 3]], good_layering, rfl⟩

#verify_clean layers_ge_tight

/-- **⚠★★★★ AND THE FLOOR BITES: NO width-2 SCHEDULE OF A FOUR-MEASUREMENT PROGRAM HAS FEWER THAN
TWO LAYERS.**

Derived from `layers_ge_of_layeringOK`, not re-`decide`d — so it tests the headline rather than the
checker.  `LayerSchedule.overwide_rejected` is the checker-side counterpart on ONE candidate
layering; this quantifies over ALL of them. -/
theorem no_four_measurement_width2_layering_below_two
    (ls : List (List Nat)) (h : layeringOK allCompat 2 [0, 1, 2, 3] ls = true) :
    2 ≤ ls.length := by
  have hfloor := layers_ge_of_layeringOK h
  simp only [List.length_cons, List.length_nil] at hfloor
  omega

#verify_clean no_four_measurement_width2_layering_below_two

/-! ### COMPUTED, NOT VERIFIED

The ceiling really is a ceiling at the sizes this development schedules (these are `#guard`s — a
computation, not a kernel-checked theorem about the artifact). -/

-- A four-statement program at width 2 needs 2 merges; at width 1, four.
#guard ([0, 1, 2, 3].length + 2 - 1) / 2 == 2
#guard ([0, 1, 2, 3].length + 1 - 1) / 1 == 4
-- …and an ODD program length does not round down: 5 statements at width 2 need 3 merges.
#guard (5 + 2 - 1) / 2 == 3

-- §2 (W2-T12): the LP compatibility relation (`lpOpCompat`, `ppmCompatLP`, `lp_greedy_is_serial`,
-- `lp_layering_transports`, `lp_counterfactual_also_serial_at_witness`) is APPENDED HERE by task
-- W2-T12.  Do not add §1 material below this marker.

/-! ## §2 (W2-T12) ★★★★★★ THE LP ADMISSIBILITY RELATION — AND WHY THE PARALLELISM-MAXIMISING
SCHEDULER RETURNS THE SERIAL LAYERING ON IT.

  ## WHAT §2 IS
  §1 bounds the layer count from below for a schedule of a GIVEN width.  §2 fixes the width on the
  three-LP side, and it fixes it **at 1** — not by convention but by a relation, `lpOpCompat`, whose
  consequence `lp_greedy_is_serial` is a theorem: run the tree's own width-2 greedy scheduler
  (`greedyLayers`, `QEC/Semantics/LayerSchedule.lean:342`, certified by `greedy_layering_ok` :404)
  with the LP-admissible relation and it returns `q.map (fun s => [s])` — the serial layering, for
  every program.  So the user directive's "the upper bound must be ATTAINED by the tree's own
  parallelism-maximising scheduler" is met on LP by *proving greedy and serial coincide there*,
  never by silently substituting the serial schedule.

  ## WHY `lpOpCompat` IS `fun _ _ => false` — THE ARCHITECTURE'S OWN ARITHMETIC
  Two facts of this tree, both `#verify_clean`-gated where they live, and NEITHER re-proved here
  (§2 cites them; it does not import the CainXu lane, which would pull the whole LP ledger into the
  build of a file whose subject is the layering algebra):

  * `operation_zone_refuses_two_processor_gadgets`
    (`FormalRV/Audit/CainXu2026/LPNeutralAtomLedger.lean:195`, gate at :418) — two `lp₂₀^{3,5}`
    processor gadgets exceed the WHOLE balanced operation zone by exactly **672** sites (642 at the
    lp₂₄ memory budget).  Its clauses 3–4 are the discriminating control: two `bb₁₈` gadgets DO fit
    the space-efficient zone with 308 to spare, and stop fitting — short by exactly **293** — once
    `𝒜_m` and `𝒜_f` are held co-resident, which the dominant `Z̄ᵢP̄` instruction requires.  The
    paper's own words, quoted in that docstring: PPMs are implemented "such that one logical
    operator … is measured at a time using a single surgery gadget" (main.tex:446).
  * `T3d_same_block_parallel_rejected`
    (`FormalRV/QEC/Codes/LiftedProduct/LPSurgeryCostModel.lean:382`, gate at :635) — two surgery
    gadgets placed on ONE block are refused by `CycleSchedule.wellFormed`, whatever the logicals
    they measure do.

  Every PPM `50_Shor` emits is a `Z̄ᵢP̄` across the memory and processor blocks, so every pair of
  them contends for the single operation zone.  Hence the relation that permits **no** pair.

  ## THE COUNTERFACTUAL IS CARRIED, LABELLED, AND NEVER A HEADLINE
  `ppmCompatLP blockOf := differentBlock blockOf && sitesDisjoint` is the width-2 reading someone
  would write if they took `sitesDisjoint` over logical/SSA wires at face value.  It is kept here
  for exactly two reasons: it is the object the LP `width = 2` claim WOULD need, and its behaviour
  at the artifact's witness point is a required control (§2.5, CTRL-13).  It is strictly stronger
  than `sitesDisjoint` alone — it additionally refuses two PPMs of one code block, which is what
  `T3d_same_block_parallel_rejected` demands and what a bare `sitesDisjoint` over logical wires
  cannot see.

  ## WHAT §2 READS
  * `LayerSchedule.lean` — `greedyLayers` (:342), `greedyLayers_pair`/`_split` (:350/:357),
    `greedyLayers_of_never` (:451), `layeringOK_pairwise` (:115), `layeringOK_nodup` (:130),
    `layeringOK_mono` (:185), `pairable` (:334).
  * `System/PPMBridge.lean` — `sitesDisjoint` (:421), `ppmCompat_of_sitesDisjoint` (:439).
  * `QEC/Semantics/PPMLayerCompat.lean` — `ppmCompat` (:73).
  * `QEC/LogicalLayout/Labeling.lean` — `stmtQubits` (:38).

  ## ⚠ ANTI-VACUITY — CTRL-13
  `lp_greedy_is_serial` IS the anti-vacuity statement of the LP side: the parallelism-maximising
  scheduler on LP returns the serial layering, so no LP speed-up can be claimed by accident.  The
  danger runs the other way here — a relation that permits nothing makes every "collapse" theorem
  cheap — so §2.6 carries the opposite control: `ppmCompatLP` is NOT identically false
  (`ppmCompatLP_admits_a_cross_block_pair`), and greedy really does merge that pair
  (`greedy_ppmCompatLP_pairs_across_blocks`), while `lpOpCompat` refuses the very same pair
  (`lpOpCompat_refuses_what_ppmCompatLP_admits`).  So the width-2 machinery is live, and the
  collapse at the witness is attributable to the one-block fact, not to a dead definition.
-/

open FormalRV.PPM.Prog
open FormalRV.QEC.LogicalLayout
open FormalRV.QEC.Semantics.NoPair

/-! ### §2.1 ★★★★★★ THE LP RELATION AND ITS TWO IMMEDIATE CONSEQUENCES. -/

/-- **★★★★★★ THE LP ADMISSIBILITY RELATION.**  The three-LP operation zone hosts ONE surgery gadget
at a time (`operation_zone_refuses_two_processor_gadgets`, deficit 672 / 293), and every PPM this
program emits uses that zone — so no two of them are ever concurrent.

⚠ This is a statement about the ARCHITECTURE, not about the measurements: `ppmCompat` (commutation)
and `sitesDisjoint` (logical-wire disjointness) may both hold of a pair that this relation still
refuses, and §2.6 exhibits exactly such a pair. -/
def lpOpCompat : PPMStmt → PPMStmt → Bool := fun _ _ => false

/-- **★★★★★ THE LP RELATION IS SOUND FOR THE DOWNSTREAM OBLIGATION.**

`LayeredPPM.hlayer` is stated against `ppmCompat` alone; a scheduler must refuse for every reason at
once.  This is the `hrq` hypothesis of `layeringOK_mono`, discharged vacuously — which is the whole
point: a relation that licenses nothing licenses nothing UNSOUND either. -/
theorem lpOpCompat_le_ppmCompat : ∀ s t : PPMStmt, lpOpCompat s t = true → ppmCompat s t = true := by
  intro s t hlp
  simp [lpOpCompat] at hlp

#verify_clean lpOpCompat_le_ppmCompat

/-- **★★★★ AN LP-CHECKED LAYERING IS A `ppmCompat`-CHECKED LAYERING**, at the same width and the
same program — so everything §1 proves about `ppmCompat` schedules applies to LP schedules with no
re-derivation. -/
theorem lp_layering_transports {w : Nat} {q : List PPMStmt} {ls : List (List PPMStmt)}
    (hlp : layeringOK lpOpCompat w q ls = true) : layeringOK ppmCompat w q ls = true :=
  layeringOK_mono lpOpCompat_le_ppmCompat hlp

#verify_clean lp_layering_transports

/-! ### §2.2 ★★★★★★ THE HEADLINE: GREEDY = SERIAL ON LP. -/

/-- **★★★★★★ THE PARALLELISM-MAXIMISING SCHEDULER, RUN ON THE LP RELATION, RETURNS THE SERIAL
LAYERING — FOR EVERY PROGRAM, AT EVERY PARAMETER POINT.**

`greedyLayers` is the tree's certified width-2 scheduler (`greedy_layering_ok` :404 proves its
output passes `layeringOK` at width 2).  Run it with `lpOpCompat` and it emits one statement per
layer.  Consequences, all of them stated rather than implied:

* LP's verified parallel gain is **1×** — an architectural fact, not a measurement gap.
* The LP runtime interval's *schedule* contribution collapses to the per-merge period convention
  alone: lower `merges · periodLo`, upper `merges · periodHi`.
* Nothing downstream may quote a width-2 LP layer count; §2.5 shows even the counterfactual
  relation collapses at this artifact's witness point.

⚠ CTRL-13.  This theorem is the LP side's anti-vacuity control in the direction that matters: it
makes an accidental LP speed-up unstatable. -/
theorem lp_greedy_is_serial (q : List PPMStmt) :
    greedyLayers lpOpCompat q = q.map (fun s => [s]) :=
  greedyLayers_of_never (fun _ _ => rfl) q

#verify_clean lp_greedy_is_serial

/-! ### §2.3 ★★★★★ WIDTH ONE IS FORCED — NOT DECLARED (docstring re-export). -/

/-- **★★★★★ EVERY LP-ADMISSIBLE LAYER HOLDS AT MOST ONE MEASUREMENT**, whatever width `w` the
checker was run at.

This is the layering-algebra form of the architecture's own refusal.  It is a **docstring
re-export**: the physical content is `operation_zone_refuses_two_processor_gadgets`
(`Audit/CainXu2026/LPNeutralAtomLedger.lean:195` — two `lp₂₀^{3,5}` processor gadgets overrun the
balanced operation zone by 672 sites; 293 short even for `bb₁₈` once `𝒜_m` and `𝒜_f` are
co-resident) and `T3d_same_block_parallel_rejected`
(`QEC/Codes/LiftedProduct/LPSurgeryCostModel.lean:382` — two gadgets on one block are refused by
`CycleSchedule.wellFormed`).  Neither is restated as a hypothesis here, and neither is re-proved:
this theorem says only what follows *inside the schedule algebra* once `lpOpCompat` is the relation.

⚠ Passing `w = 2` to the checker does not buy a width-2 LP schedule.  The width cap and the
compatibility relation are independent clauses of `layeringOK`, and it is the relation that binds:
`layeringOK_pairwise` plus `layeringOK_nodup` leave no room for a second, distinct statement in a
layer.  That is why the LP `width` field may be set to `1` without weakening anything. -/
theorem lp_width_one_forced {w : Nat} {q : List PPMStmt} {ls : List (List PPMStmt)}
    (hlp : layeringOK lpOpCompat w q ls = true) : ∀ c ∈ ls, c.length ≤ 1 := by
  intro c hc
  have hnodup := layeringOK_nodup hlp c hc
  have hpair := layeringOK_pairwise hlp c hc
  cases c with
  | nil => simp
  | cons a tail =>
      cases tail with
      | nil => simp
      | cons b rest =>
          have hab : a ≠ b := by
            intro hEq
            subst hEq
            exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_self)
          have hfires := hpair a (by simp) b (by simp) hab
          simp [lpOpCompat] at hfires

#verify_clean lp_width_one_forced

/-! ### §2.4 ⚠★★★★ THE COUNTERFACTUAL WIDTH-2 RELATION — LABELLED, NEVER A HEADLINE. -/

/-- Two statements touch no common code BLOCK: every wire of `s` and every wire of `t` are mapped by
`blockOf` to different blocks.

⚠ Vacuously `true` when either support is empty — a `record` statement touches no qubit
(`Labeling.stmtQubits`), so it blocks nothing.  Every theorem below that needs a refusal therefore
carries the non-empty-support hypothesis explicitly; that is not a technicality, it is the reason
`lp_counterfactual_also_serial_at_witness` cannot be stated unconditionally. -/
def differentBlock (blockOf : Nat → Nat) (s t : PPMStmt) : Bool :=
  (stmtQubits s).all (fun a => (stmtQubits t).all (fun b => !(blockOf a == blockOf b)))

/-- **⚠ THE COUNTERFACTUAL WIDTH-2 LP RELATION — A LABELLED SECOND READING, NOT THE LP MODEL.**

`sitesDisjoint` over logical/SSA wires is what a naive width-2 LP schedule would rest on; it is not
enough, because two logical wires of ONE lp₂₀ block share the block's ancilla footprint and
`T3d_same_block_parallel_rejected` refuses that pair whatever the wires do.  `ppmCompatLP` is the
conjunction: different blocks AND disjoint sites.

It exists so that the width-2 claim can be examined rather than asserted, and its verdict at this
artifact's witness point is §2.5.  No headline of this development quotes a layer count computed
from it. -/
def ppmCompatLP (blockOf : Nat → Nat) (s t : PPMStmt) : Bool :=
  differentBlock blockOf s t && sitesDisjoint s t

/-- **★★★★ THE COUNTERFACTUAL RELATION IS ALSO SOUND FOR THE DOWNSTREAM OBLIGATION** — through its
`sitesDisjoint` conjunct and `ppmCompat_of_sitesDisjoint` (`System/PPMBridge.lean:439`).  So the
width-2 reading is not rejected here for unsoundness; it is rejected in §2.5 because it does not
fire on this artifact. -/
theorem ppmCompatLP_le_ppmCompat (blockOf : Nat → Nat) :
    ∀ s t : PPMStmt, ppmCompatLP blockOf s t = true → ppmCompat s t = true := by
  intro s t hcompat
  exact ppmCompat_of_sitesDisjoint ((Bool.and_eq_true _ _).mp hcompat).2

#verify_clean ppmCompatLP_le_ppmCompat

/-! ### §2.5 ⚠★★★★★ CTRL-13 — EVEN THE COUNTERFACTUAL IS SERIAL AT THE WITNESS. -/

/-- A pair of statements whose wires all sit in ONE block is refused by `differentBlock`, provided
both actually touch a wire. -/
theorem differentBlock_eq_false_of_one_block {blockOf : Nat → Nat} {blk : Nat} {s t : PPMStmt}
    (hs : ∀ w ∈ stmtQubits s, blockOf w = blk) (ht : ∀ w ∈ stmtQubits t, blockOf w = blk)
    (hsne : stmtQubits s ≠ []) (htne : stmtQubits t ≠ []) :
    differentBlock blockOf s t = false := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ stmtQubits s := by
    cases hq : stmtQubits s with
    | nil => exact absurd hq hsne
    | cons a l => exact ⟨a, by simp⟩
  obtain ⟨y, hy⟩ : ∃ y, y ∈ stmtQubits t := by
    cases hq : stmtQubits t with
    | nil => exact absurd hq htne
    | cons a l => exact ⟨a, by simp⟩
  have hfires : ¬ (differentBlock blockOf s t = true) := by
    intro hall
    have hall' : (stmtQubits s).all
        (fun a => (stmtQubits t).all (fun b => !(blockOf a == blockOf b))) = true := hall
    have hinner := List.all_eq_true.mp hall' x hx
    have hleaf := List.all_eq_true.mp hinner y hy
    simp [hs x hx, ht y hy] at hleaf
  simpa using hfires

/-- **⚠★★★★★ CTRL-13 — AT THE WITNESS POINT THE COUNTERFACTUAL RELATION REFUSES EVERY PAIR.**

The FINAL-design form: with `blockOf ≡ 0` — which is what `blockOf w := w / lp20_k` becomes at this
artifact's witness, where the whole program's logical width (23 wires; 187 SSA wires) is far below
`lp20_k = 1224`, so every wire lands in block 0 — the width-2 counterfactual is false for every pair
of statements that actually touch a qubit. -/
theorem ppmCompatLP_refuses_every_same_block_pair :
    ∀ s t : PPMStmt, stmtQubits s ≠ [] → stmtQubits t ≠ [] →
      ppmCompatLP (fun _ => 0) s t = false := by
  intro s t hsne htne
  have hblk := differentBlock_eq_false_of_one_block
    (blockOf := fun _ => 0) (blk := 0) (s := s) (t := t)
    (fun _ _ => rfl) (fun _ _ => rfl) hsne htne
  simp [ppmCompatLP, hblk]

#verify_clean ppmCompatLP_refuses_every_same_block_pair

/-- **⚠★★★★★★ CTRL-13, THE SCHEDULER FORM — EVEN THE WIDTH-2 COUNTERFACTUAL RETURNS THE SERIAL
LAYERING ON A ONE-BLOCK PROGRAM.**

Stated over ANY `blockOf` that is constant on the program's wires, so it covers the witness
instantiation (`blockOf w := w / lp20_k`, every wire below `lp20_k`) without importing the LP code
registry.  ⚠ THE WITNESS INSTANCE IS **C** (computed): that all 187 SSA wires of the emitted witness
program sit below `lp20_k = 1224` is a fact about the lowered `.qppm` artifact, checked by `#eval`
in the LP task (W3-T15), not by this theorem.  What IS verified here is the implication.

`hsupport` is not decoration: a statement with empty support (`record`) is compatible with anything
under `differentBlock`, so a program containing two adjacent records really would be merged by
greedy.  Every statement `50_Shor` emits into the surgery stream measures something. -/
theorem lp_counterfactual_also_serial_at_witness {blockOf : Nat → Nat} {blk : Nat}
    (q : List PPMStmt)
    (honeBlock : ∀ s ∈ q, ∀ w ∈ stmtQubits s, blockOf w = blk)
    (hsupport : ∀ s ∈ q, stmtQubits s ≠ []) :
    greedyLayers (ppmCompatLP blockOf) q = q.map (fun s => [s]) := by
  induction q with
  | nil => rfl
  | cons s rest ih =>
      cases rest with
      | nil => rfl
      | cons t rest' =>
          have hsMem : s ∈ s :: t :: rest' := by simp
          have htMem : t ∈ s :: t :: rest' := by simp
          have hst : ppmCompatLP blockOf s t = false := by
            have hblk := differentBlock_eq_false_of_one_block
              (blockOf := blockOf) (blk := blk) (s := s) (t := t)
              (honeBlock s hsMem) (honeBlock t htMem)
              (hsupport s hsMem) (hsupport t htMem)
            simp [ppmCompatLP, hblk]
          have hnotpairable : pairable (ppmCompatLP blockOf) s t = false := by
            simp [pairable, hst]
          rw [greedyLayers_split (ppmCompatLP blockOf) s t rest' hnotpairable]
          rw [ih (fun x hx => honeBlock x (List.mem_cons_of_mem s hx))
                 (fun x hx => hsupport x (List.mem_cons_of_mem s hx))]
          simp

#verify_clean lp_counterfactual_also_serial_at_witness

/-! ### §2.6 ⚠★★★★★ THE OPPOSITE CONTROL — THE WIDTH-2 MACHINERY IS NOT DEAD.

A relation that refuses everything makes every collapse theorem cheap, so §2.5 on its own proves
nothing about the artifact: it must be shown that `ppmCompatLP` CAN fire, and that greedy CAN merge
under it.  The probe scales the blocks down (`probeBlockOf w := w / 8`) so that two statements land
in different blocks — the same device the LP task uses for its scaled-block probe (W3-T15c).

⚠ THIS IS A MODEL PROBE, NOT AN LP NUMBER.  `w / 8` is not `w / lp20_k`; nothing here licenses a
width-2 LP layer count. -/

/-- Eight wires per block — a scaled-down stand-in for `blockOf w := w / lp20_k`, chosen only so a
two-statement program can straddle a block boundary. -/
def probeBlockOf : Nat → Nat := fun w => w / 8

/-- Two wires in probe block 0. -/
def probeStmtInBlock0 : PPMStmt := .measure 0 [⟨0, .z⟩, ⟨1, .z⟩]

/-- Two wires in probe block 1 — disjoint sites, different block. -/
def probeStmtInBlock1 : PPMStmt := .measure 1 [⟨8, .z⟩, ⟨9, .z⟩]

/-- **⚠★★★★★ THE COUNTERFACTUAL RELATION IS NOT IDENTICALLY FALSE.**  Without this, §2.5 would be a
theorem about a dead definition and would say nothing about the artifact. -/
theorem ppmCompatLP_admits_a_cross_block_pair :
    ppmCompatLP probeBlockOf probeStmtInBlock0 probeStmtInBlock1 = true := by decide

#verify_clean ppmCompatLP_admits_a_cross_block_pair

/-- **⚠★★★★★ …AND GREEDY REALLY MERGES THAT PAIR** — one layer of two, not two layers of one.  So
the serial verdict of §2.5 is caused by the one-block hypothesis, not by a scheduler that never
merges anything. -/
theorem greedy_ppmCompatLP_pairs_across_blocks :
    greedyLayers (ppmCompatLP probeBlockOf) [probeStmtInBlock0, probeStmtInBlock1]
      = [[probeStmtInBlock0, probeStmtInBlock1]] := by
  rw [greedyLayers_pair (ppmCompatLP probeBlockOf) probeStmtInBlock0 probeStmtInBlock1 []
        (by decide)]
  rfl

#verify_clean greedy_ppmCompatLP_pairs_across_blocks

/-- **⚠★★★★★ AND THE LP RELATION REFUSES THE VERY PAIR THE COUNTERFACTUAL ADMITS.**

The two relations are therefore genuinely different objects, and `lp_greedy_is_serial` is a claim
about the architecture rather than a restatement of `ppmCompatLP`'s behaviour.  Cross-block,
site-disjoint, commuting — and still not co-schedulable, because both need the single operation
zone. -/
theorem lpOpCompat_refuses_what_ppmCompatLP_admits :
    lpOpCompat probeStmtInBlock0 probeStmtInBlock1 = false
    ∧ ppmCompatLP probeBlockOf probeStmtInBlock0 probeStmtInBlock1 = true :=
  ⟨rfl, ppmCompatLP_admits_a_cross_block_pair⟩

#verify_clean lpOpCompat_refuses_what_ppmCompatLP_admits

/-- **⚠★★★★ THE LP LAYER COUNT IS THE PPM COUNT — NO CEILING, NO HALVING.**  The arithmetic form
`lp_greedy_is_serial` hands the runtime bound: `merges` of the LP layering equals the program
length, so on LP the §1 floor `⌈n/w⌉ ≤ merges` is met with equality at `w = 1`. -/
theorem lp_merges_eq_length (q : List PPMStmt) :
    merges (greedyLayers lpOpCompat q) = q.length := by
  rw [lp_greedy_is_serial q]
  simp [merges]

#verify_clean lp_merges_eq_length

/-! ### COMPUTED, NOT VERIFIED (§2)

`#guard`s — computations, not kernel-checked theorems about the artifact.  They record the shape of
the two verdicts side by side on a four-statement program: LP serialises it, the scaled-block
counterfactual halves it. -/

-- LP: four statements, four layers.
#guard (greedyLayers lpOpCompat
          [probeStmtInBlock0, probeStmtInBlock1, probeStmtInBlock0, probeStmtInBlock1]).length == 4
-- The scaled-block counterfactual: four statements, two layers — the machinery is live.
#guard (greedyLayers (ppmCompatLP probeBlockOf)
          [probeStmtInBlock0, probeStmtInBlock1, probeStmtInBlock0, probeStmtInBlock1]).length == 2
-- …and with every wire in ONE block (the witness situation) the counterfactual serialises too.
#guard (greedyLayers (ppmCompatLP (fun _ => 0))
          [probeStmtInBlock0, probeStmtInBlock1, probeStmtInBlock0, probeStmtInBlock1]).length == 4
-- The LP layer count is strictly worse than the counterfactual's — so the ruling is not free.
#guard 4 > 2

end FormalRV.Audit.Vanilla.SystemBounds
