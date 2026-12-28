import FormalRV.QEC.Semantics.LayerSchedule
import FormalRV.System.PPMBridge
import FormalRV.Verifier.ProofGate

/-!
# Layer-count floor and the serial LP layering

This module proves two facts about checked PPM layerings. §1 is the layer-count floor: a
`layeringOK`-checked schedule of width `w` cannot run a program of `n` measurements in fewer than
`⌈n/w⌉` merges (`layers_ge_of_layeringOK`, `layeredPPM_layers_ge`, `merges_ge_ceil`,
`merges_ge_ceil_of_width_le`). §2 is the LP admissibility relation `lpOpCompat`: on the three-LP
architecture the tree's parallelism-maximising scheduler returns the serial layering
(`lp_greedy_is_serial`), so width one follows from the relation (`lp_width_one_forced`).

## The floor

The lower half of the runtime bracket of textbook Shor rests on one arithmetic fact: a schedule is a
`layeringOK`-checked certificate, its layers are capped at `width`, and its flatten is the program,
so the layer count is bounded below by the program length divided by the width. The rest of the
lower side multiplies this floor by a per-merge period. No depth is assumed. The only inputs are
`LayeredPPM.hlayer` (the commutation/width obligation a `LayeredPPM` carries as a field) and
`0 < w`, and the bound holds for every admissible execution.

## What it reads

`QEC/Semantics/LayerSchedule.lean`: `layeringOK`, `layeringOK_flatten`, `layeringOK_width`,
`merges`, `allCompat`/`good_layering`; `System/PPMBridge.lean`: `LayeredPPM`, whose `hlayer` field
is the certificate. Duplicate-measurement inflation is refused upstream by `layeringOK`'s `Nodup`
clause (`layeringOK_nodup`); this module does not re-derive it.

## Anti-vacuity (§1.4)

`layers_ge_tight` is an actual width-2 layering that meets `p.length = ls.length * 2` exactly, so
the inequality is not loose by construction, and `no_four_measurement_width2_layering_below_two`
shows the floor refuses a schedule claiming four measurements in one merge.
-/

namespace FormalRV.Audit.Textbook.SystemBounds

open FormalRV.QEC.Semantics.Sched
open FormalRV.System.PPMBridge

/-! ## §1.1 The floor on a checked layering, for any element type and any relation. -/

/-- **Any checked layering of width `w` has at least `|p| / w` layers.**

Stated as a product (`p.length ≤ ls.length * w`) so no `Nat` division truncates; §1.3
converts it to the ceiling form the runtime bound consumes.

The two clauses of `layeringOK` that carry the content are `layeringOK_flatten` (the layering runs
exactly the program — nothing dropped, nothing invented) and `layeringOK_width` (no layer exceeds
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

/-! ## §1.2 The same floor on the bridge object — no extra hypothesis. -/

/-- **Every `LayeredPPM` obeys the floor.**

`LayeredPPM.hlayer` is a field (`LayeredPPM` in `FormalRV/System/PPMBridge.lean`), so this needs no
hypothesis at all: a parallel-PPM schedule cannot even be *built* without the certificate this
consumes.  That is what makes the lower bound hold for every admissible execution rather than for
one schedule. -/
theorem layeredPPM_layers_ge (B : LayeredPPM) :
    B.prog.length ≤ B.layers.length * B.width :=
  layers_ge_of_layeringOK B.hlayer

#verify_clean layeredPPM_layers_ge

/-! ## §1.3 The ceiling form — what the runtime lower bound actually consumes. -/

/-- The arithmetic step, isolated once: `n ≤ L · w` and `0 < w` give `⌈n/w⌉ ≤ L`.

`(n + w - 1) / w` is the `Nat` ceiling of `n / w`; it is written out rather than via a `ceilDiv`
abbreviation so that the statements below are readable at their use sites without unfolding. -/
theorem ceilDiv_le_of_le_mul {n layerCount w : Nat} (hw : 0 < w) (h : n ≤ layerCount * w) :
    (n + w - 1) / w ≤ layerCount := by
  have hlt : (n + w - 1) / w < layerCount + 1 := by
    rw [Nat.div_lt_iff_lt_mul hw]
    have hexpand : (layerCount + 1) * w = layerCount * w + w := by ring
    omega
  omega

/-- **The merge floor, in ceiling form.**  A width-`B.width` schedule of `B.prog` costs at least
`⌈|B.prog| / B.width⌉` merges. A runtime lower bound multiplies this by the per-merge period. -/
theorem merges_ge_ceil (B : LayeredPPM) (hw : 0 < B.width) :
    (B.prog.length + B.width - 1) / B.width ≤ merges B.layers :=
  ceilDiv_le_of_le_mul hw (layeredPPM_layers_ge B)

#verify_clean merges_ge_ceil

/-- **The floor at the *model's* width cap.**

The runtime bound is stated against a `CodeModel`'s maximum admissible width `w`, not against the
particular schedule's `B.width`; a schedule narrower than the cap only costs more merges, so the
`w`-ceiling is still a floor.

`0 < w` is required but `0 < B.width` is not: a `LayeredPPM` of width `0` can only have an empty
layering, hence an empty program, and the bound is then trivially satisfied. -/
theorem merges_ge_ceil_of_width_le (B : LayeredPPM) {w : Nat} (hw : 0 < w) (hB : B.width ≤ w) :
    (B.prog.length + w - 1) / w ≤ merges B.layers :=
  ceilDiv_le_of_le_mul hw
    (le_trans (layeredPPM_layers_ge B) (Nat.mul_le_mul (le_refl B.layers.length) hB))

#verify_clean merges_ge_ceil_of_width_le

/-! ## §1.4 Anti-vacuity: the floor is attained, and it excludes something. -/

/-- **The floor is tight — an admissible width-2 layering meets it with equality.**

Without this, `layers_ge_of_layeringOK` could be a true-but-loose inequality bounding nothing (a
floor of `0` is also a theorem).  The witness is `LayerSchedule.good_layering`: four measurements,
two layers of two, `4 = 2 * 2`. -/
theorem layers_ge_tight :
    ∃ (p : List Nat) (ls : List (List Nat)),
      layeringOK allCompat 2 p ls = true ∧ p.length = ls.length * 2 :=
  ⟨[0, 1, 2, 3], [[0, 1], [2, 3]], good_layering, rfl⟩

#verify_clean layers_ge_tight

/-- **No width-2 schedule of a four-measurement program has fewer than
two layers.**

It is derived from `layers_ge_of_layeringOK`. `LayerSchedule.overwide_rejected` is the checker-side
counterpart on one candidate layering; this quantifies over all of them. -/
theorem no_four_measurement_width2_layering_below_two
    (ls : List (List Nat)) (h : layeringOK allCompat 2 [0, 1, 2, 3] ls = true) :
    2 ≤ ls.length := by
  have hfloor := layers_ge_of_layeringOK h
  simp only [List.length_cons, List.length_nil] at hfloor
  omega

#verify_clean no_four_measurement_width2_layering_below_two

/-! ### Computed, not verified

The ceiling really is a ceiling at the sizes this development schedules (these are `#guard`s — a
computation, not a kernel-checked theorem about the artifact). -/

-- A four-statement program at width 2 needs 2 merges; at width 1, four.
#guard ([0, 1, 2, 3].length + 2 - 1) / 2 == 2
#guard ([0, 1, 2, 3].length + 1 - 1) / 1 == 4
-- …and an odd program length does not round down: 5 statements at width 2 need 3 merges.
#guard (5 + 2 - 1) / 2 == 3

/-! ## §2 The LP admissibility relation and the serial layering

§1 bounds the layer count from below for a schedule of a given width. §2 fixes the width at 1 on the
three-LP side through a relation, `lpOpCompat`, that permits no pair of statements. With it the
width-2 greedy scheduler (`greedyLayers`, `FormalRV/QEC/Semantics/LayerSchedule.lean`, certified by
`greedy_layering_ok`) returns `q.map (fun s => [s])` for every program (`lp_greedy_is_serial`).

## Why `lpOpCompat` permits no pair

`lpOpCompat := fun _ _ => false` is an assumption about the architecture and not a theorem. Two
facts motivate it:

* Cain–Xu implement the PPMs "such that one logical operator … is measured at a time using a single
  surgery gadget" (`main.tex:446`), and every PPM that `Shor` emits is a `Z̄ᵢP̄` across the memory
  and processor blocks.
* `T3d_same_block_parallel_rejected` (`FormalRV/QEC/Codes/LiftedProduct/LPSurgeryCostModel.lean`):
  `CycleSchedule.wellFormed` refuses two surgery gadgets placed on one block, whatever logicals they
  measure.

## The width-2 relation

`ppmCompatLP blockOf` is `differentBlock blockOf` together with `sitesDisjoint`. It is the relation
that a width-2 LP claim would need. It is stronger than `sitesDisjoint` alone, because it also
refuses two PPMs of one code block. §2.5 shows that it gives the serial layering when all wires lie
in one block, and §2.6 that it admits a pair across blocks
(`ppmCompatLP_admits_a_cross_block_pair`), which greedy merges
(`greedy_ppmCompatLP_pairs_across_blocks`) and `lpOpCompat` refuses
(`lpOpCompat_refuses_what_ppmCompatLP_admits`). -/

open FormalRV.PPM.Prog
open FormalRV.QEC.LogicalLayout
open FormalRV.QEC.Semantics.NoPair

/-! ### §2.1 The LP relation and its two immediate consequences. -/

/-- **The LP admissibility relation.** It models a three-LP operation zone that hosts one surgery
gadget at a time. Every PPM of the program uses that zone, so no two run concurrently.

This is an assumption about the architecture and not about the measurements: `ppmCompat`
(commutation) and `sitesDisjoint` (logical-wire disjointness) may both hold of a pair that this
relation still refuses, and §2.6 exhibits exactly such a pair. -/
def lpOpCompat : PPMStmt → PPMStmt → Bool := fun _ _ => false

/-- **The LP relation is sound for the downstream obligation.**

`LayeredPPM.hlayer` is stated for `ppmCompat`. This is the `hrq` hypothesis of `layeringOK_mono`,
and it holds vacuously because `lpOpCompat` admits no pair. -/
theorem lpOpCompat_le_ppmCompat : ∀ s t : PPMStmt, lpOpCompat s t = true → ppmCompat s t =
    true := by
  intro s t hlp
  simp [lpOpCompat] at hlp

#verify_clean lpOpCompat_le_ppmCompat

/-- **An LP-checked layering is a `ppmCompat`-checked layering**, at the same width and the
same program — so everything §1 proves about `ppmCompat` schedules applies to LP schedules with no
re-derivation. -/
theorem lp_layering_transports {w : Nat} {q : List PPMStmt} {ls : List (List PPMStmt)}
    (hlp : layeringOK lpOpCompat w q ls = true) : layeringOK ppmCompat w q ls = true :=
  layeringOK_mono lpOpCompat_le_ppmCompat hlp

#verify_clean lp_layering_transports

/-! ### §2.2 Greedy equals serial on LP. -/

/-- **The parallelism-maximising scheduler, run on the LP relation, returns the serial
layering — for every program, at every parameter point.**

`greedyLayers` is the width-2 scheduler whose output passes `layeringOK` at width 2
(`greedy_layering_ok`). With `lpOpCompat` it emits one statement per layer, so under this relation a
width-2 schedule gives no speed-up. -/
theorem lp_greedy_is_serial (q : List PPMStmt) :
    greedyLayers lpOpCompat q = q.map (fun s => [s]) :=
  greedyLayers_of_never (fun _ _ => rfl) q

#verify_clean lp_greedy_is_serial

/-! ### §2.3 Width one follows from the relation. -/

/-- **Every LP-admissible layer holds at most one measurement**, whatever width `w` the
checker was run at.

The theorem says only what follows in the schedule algebra once `lpOpCompat` is the relation.

The width cap and the compatibility relation are independent clauses of `layeringOK`. Here the
relation binds: `layeringOK_pairwise` and `layeringOK_nodup` leave no room for a second, distinct
statement in a layer, so the LP `width` field may be set to `1`. -/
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

/-! ### §2.4 The width-2 relation, for comparison. -/

/-- Two statements touch no common code block: every wire of `s` and every wire of `t` are mapped by
`blockOf` to different blocks.

Vacuously `true` when either support is empty — a `record` statement touches no qubit
(`Labeling.stmtQubits`), so it blocks nothing.  Every theorem below that needs a refusal therefore
carries the non-empty-support hypothesis explicitly; that is not a technicality, it is the reason
`lp_counterfactual_also_serial_at_witness` cannot be stated unconditionally. -/
def differentBlock (blockOf : Nat → Nat) (s t : PPMStmt) : Bool :=
  (stmtQubits s).all (fun a => (stmtQubits t).all (fun b => !(blockOf a == blockOf b)))

/-- **A width-2 LP relation, for comparison only.** It is not the LP model. `sitesDisjoint` over
logical wires is not enough for a width-2 LP schedule, because two logical wires of one lp₂₀ block
share the block's ancilla footprint and `T3d_same_block_parallel_rejected` refuses that pair
whatever the wires do.  `ppmCompatLP` is the conjunction: different blocks and disjoint sites.

No bound of this development uses a layer count computed from it. -/
def ppmCompatLP (blockOf : Nat → Nat) (s t : PPMStmt) : Bool :=
  differentBlock blockOf s t && sitesDisjoint s t

/-- **The counterfactual relation is also sound for the downstream obligation** — through its
`sitesDisjoint` conjunct and `ppmCompat_of_sitesDisjoint` (`FormalRV/System/PPMBridge.lean`).  So
the width-2 relation is sound for `ppmCompat`, and §2.5 shows that it admits no pair on a one-block
program. -/
theorem ppmCompatLP_le_ppmCompat (blockOf : Nat → Nat) :
    ∀ s t : PPMStmt, ppmCompatLP blockOf s t = true → ppmCompat s t = true := by
  intro s t hcompat
  exact ppmCompat_of_sitesDisjoint ((Bool.and_eq_true _ _).mp hcompat).2

#verify_clean ppmCompatLP_le_ppmCompat

/-! ### §2.5 The width-2 relation is serial on a one-block program. -/

/-- A pair of statements whose wires all sit in one block is refused by `differentBlock`, provided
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

/-- **At the witness point the counterfactual relation refuses every pair.**

With `blockOf ≡ 0` — which is what `blockOf w := w / 1224` becomes at this
artifact's witness, where the whole program's logical width (23 wires; 187 SSA wires) is far below
`1224`, so every wire lands in block 0 — the width-2 counterfactual is false for every pair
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

/-- **The scheduler form: even the width-2 counterfactual returns the serial
layering on a one-block program.**

Stated over any `blockOf` that is constant on the program's wires, so it covers
`blockOf w := w / 1224`, the LP20 block of 1224 logical qubits, whenever every wire is below 1224.
That the 187 wires of the lowered witness program are below 1224 is a fact about the `.qppm`
artifact and is not proved here.

`hsupport` is needed: a statement with empty support (`record`) is compatible with anything under
`differentBlock`, so greedy would merge two adjacent records. -/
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

/-! ### §2.6 The width-2 relation admits a pair across blocks.

§2.5 would hold trivially for a relation that refuses everything, so this section shows that
`ppmCompatLP` admits a pair and that greedy merges it. The probe scales the blocks down
(`probeBlockOf w := w / 8`) so that two statements land in different blocks.

This is a model probe, not an LP number.  `w / 8` is not `w / 1224`; nothing here licenses a
width-2 LP layer count. -/

/-- Eight wires per block — a scaled-down stand-in for `blockOf w := w / 1224`, chosen only so a
two-statement program can straddle a block boundary. -/
def probeBlockOf : Nat → Nat := fun w => w / 8

/-- Two wires in probe block 0. -/
def probeStmtInBlock0 : PPMStmt := .measure 0 [⟨0, .z⟩, ⟨1, .z⟩]

/-- Two wires in probe block 1 — disjoint sites, different block. -/
def probeStmtInBlock1 : PPMStmt := .measure 1 [⟨8, .z⟩, ⟨9, .z⟩]

/-- The width-2 relation is not identically false. -/
theorem ppmCompatLP_admits_a_cross_block_pair :
    ppmCompatLP probeBlockOf probeStmtInBlock0 probeStmtInBlock1 = true := by decide

#verify_clean ppmCompatLP_admits_a_cross_block_pair

/-- **…and greedy really merges that pair** — one layer of two, not two layers of one.  So
the serial verdict of §2.5 is caused by the one-block hypothesis, not by a scheduler that never
merges anything. -/
theorem greedy_ppmCompatLP_pairs_across_blocks :
    greedyLayers (ppmCompatLP probeBlockOf) [probeStmtInBlock0, probeStmtInBlock1]
      = [[probeStmtInBlock0, probeStmtInBlock1]] := by
  rw [greedyLayers_pair (ppmCompatLP probeBlockOf) probeStmtInBlock0 probeStmtInBlock1 []
        (by decide)]
  rfl

#verify_clean greedy_ppmCompatLP_pairs_across_blocks

/-- **And the LP relation refuses the very pair the counterfactual admits.**

The pair is across blocks and site-disjoint, and `lpOpCompat` still refuses it, because both
statements need the single operation zone. -/
theorem lpOpCompat_refuses_what_ppmCompatLP_admits :
    lpOpCompat probeStmtInBlock0 probeStmtInBlock1 = false
    ∧ ppmCompatLP probeBlockOf probeStmtInBlock0 probeStmtInBlock1 = true :=
  ⟨rfl, ppmCompatLP_admits_a_cross_block_pair⟩

#verify_clean lpOpCompat_refuses_what_ppmCompatLP_admits

/-- **The LP layer count is the PPM count — no ceiling, no halving.**  The arithmetic form
`lp_greedy_is_serial` hands the runtime bound: `merges` of the LP layering equals the program
length, so on LP the §1 floor `⌈n/w⌉ ≤ merges` is met with equality at `w = 1`. -/
theorem lp_merges_eq_length (q : List PPMStmt) :
    merges (greedyLayers lpOpCompat q) = q.length := by
  rw [lp_greedy_is_serial q]
  simp [merges]

#verify_clean lp_merges_eq_length

/-! ### Computed, not verified (§2)

`#guard`s — computations, not kernel-checked theorems about the artifact.  They record the shape of
the two verdicts side by side on a four-statement program: LP serialises it, the scaled-block
counterfactual halves it. -/

-- LP: four statements, four layers.
#guard (greedyLayers lpOpCompat
          [probeStmtInBlock0, probeStmtInBlock1, probeStmtInBlock0, probeStmtInBlock1]).length == 4
-- The scaled-block counterfactual: four statements, two layers — the machinery is live.
#guard (greedyLayers (ppmCompatLP probeBlockOf)
          [probeStmtInBlock0, probeStmtInBlock1, probeStmtInBlock0, probeStmtInBlock1]).length == 2
-- …and with every wire in one block (the witness situation) the counterfactual serialises too.
#guard (greedyLayers (ppmCompatLP (fun _ => 0))
          [probeStmtInBlock0, probeStmtInBlock1, probeStmtInBlock0, probeStmtInBlock1]).length == 4
-- The LP layer count is strictly larger than that of the width-2 relation.
#guard 4 > 2

end FormalRV.Audit.Textbook.SystemBounds
