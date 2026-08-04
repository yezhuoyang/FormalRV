/-
  FormalRV.Descent.StageParametricN
  ─────────────────────────────────
  **THE ANNOTATED FOUR-STAGE PROGRAM, STAGE BY STAGE — the resource dual of
  `BandedC.norm_stage3_swap`.**

  ## §A ⚠ THE BRIEF'S PREMISE IS FALSE — READ THIS FIRST

  The brief for this module said:

  > "`StageParametric.StageSpec.prog` is HARDWIRED to `lowerFlatN`.  There is no `progN` — the
  > annotated (`PPMProgN`, with `useMagic` markers) program cannot be obtained from a `StageSpec`."

  **The first sentence is true; the second is not.**  The survey found the whole of items 2–4 of the
  brief already shipped, in `FormalRV/Descent/FrameViaStages.lean`:

  * `FrameViaStages.stagesProgN : StageSpec → Nat → PPMProgN` (`:237`) — the annotated program IS
    already a function of the stage spec;
  * `FrameViaStages.eraseMarks_stagesProgN` (`:263`) — the ERASURE theorem, in the only shape that
    typechecks (`eraseMarks` on BOTH sides, because the un-annotated program carries `useT` markers
    of its own that `ofPPMStmt` sends to `useMagic false ⟨3⟩`);
  * `FrameViaStages.progDenoteN_stagesProgN` (`:272`) — DENOTATION PRESERVATION;
  * `FrameViaStages.frameStages_progN` (`:389`) —
    `stagesProgN (frameStages …) (famWidth …) = FrameProgN.exactShorPPMFrameN …`, by `rfl`.  The
    factorisation the brief's item 4 asks for EXISTS and is definitional;
  * `BandedFrame.bandedFrameProgN` (`:303`) is literally
    `stagesProgN (bandedFrameStages …) (famWidth …)`, and `BandedFrame` §2 reads off `wfN`,
    `cwidthN`, `progDenoteN`, `ancAmpsOfProg`, `countMagicN`, `magicMarkCount` for it with **zero**
    new generic lemmas — the brief's item 5 acceptance criterion, already met.

  So nothing in items 2–5 was rebuilt here.  Rebuilding them would have been the repo's single most
  common defect (re-deriving an existing object), and the standing rule is explicit about it.

  ## §B WHAT IS ACTUALLY MISSING, AND IS BUILT HERE

  Every annotated readout of a `StageSpec` in the repo today is **MONOLITHIC**: a `countP` or a
  `sum` over `S.rots = S.prep ++ (S.oracle ++ S.meas)`, with no way to say which STAGE a number came
  from.  Compare the two sides of the same variant story:

  | quantity                                 | stage-decomposed? | where |
  |------------------------------------------|-------------------|-------|
  | the DENOTATION `denoteSeq n S.rots`       | **yes**  | `StageParametric.denoteSeq_rots` |
  | the ERROR `‖denoteSeq … − denoteSeq …‖`   | **yes**  | `BandedC.norm_stage3_swap` |
  | `countMagicN ⟨d⟩ (stagesProgN S n)`       | no       | `FrameViaStages.countMagicN_stagesProgN` |
  | `magicMarkCount (stagesProgN S n)`        | no       | `FrameViaStages.magicMarkCount_stagesProgN` |
  | `ancAmpsOfProg (stagesProgN S n)`         | no       | `FrameViaStages.ancAmpsOfProg_stagesProgN` |
  | `PPMProgN.cwidthN (stagesProgN S n)`      | no       | `FrameViaStages.cwidthN_stagesProgN` |
  | the PROGRAM `stagesProgN S n` itself      | no       | — |

  `BandedC` proves that banding costs error only in stage 3 (`norm_stage3_swap`, generic in all four
  lists).  Nothing anywhere proves that banding SAVES magic only in stage 3.  That asymmetry is what
  this file removes, and it is exactly what makes "a variant is an instantiation" pay off at the
  annotated layer: if you swap one stage, you should have to re-price one stage.

  * §1 the four per-stage COLUMNS (`ancColumn`, `slotColumn`, `magicColumn`, `totalColumn`), their
    append laws, and `magicColumn_ofRot_map_eq_zero` — nothing in the image of `AngleDepth.ofRot`
    contributes at any depth `≥ 4`.
  * §2 the two structural append laws that did not exist: **`ancAmpsN_append`** and
    **`lowerFlatNM_append`** (the annotated lowering of a concatenation is the concatenation of the
    annotated lowerings, at the shifted ancilla base and slot base).
  * §3 **`stagesProgN_stages`** — the annotated four-stage program IS the concatenation of four
    independently-addressable pieces, one per stage; and the four readouts decomposed
    (`cwidthN_stagesProgN_stages`, `ancAmpsOfProg_stagesProgN_stages`,
    `countMagicN_stagesProgN_stages`, `magicMarkCount_stagesProgN_stages`).
  * §4 **STAGE-3 LOCALITY, the resource dual of `norm_stage3_swap`**: swapping stage 3 moves each
    ledger by exactly stage 3's column (`countMagicN_stage3_swap`, `magicMarkCount_stage3_swap`,
    `ancAmpsOfProg_stage3_swap`), and above depth 3 the WHOLE ledger is stage 3's
    (`deep_ledger_is_stage3`).
  * §5 instantiation 1 — the certified vanilla program `FrameProgN.exactShorPPMFrameN`.
  * §6 instantiation 2 — the banded variant `BandedFrame.bandedFrameProgN`, and the payoff
    `banding_moves_only_stage3` / `banding_strictly_reduces_stage3`.
  * §7 non-vacuity (a PARAMETRIC positivity witness, `magicColumn_exactIQFTRots_pos`) and the
    free-variable dependency check, run.
  * §8 numeric validation with negative controls; §9 the gates.

  ## §C ⚠ HONEST SCOPE

  1. **NO new semantics, no new probability.**  Every denotational fact used is
     `FrameViaStages.progDenoteN_stagesProgN`'s or `StageParametric`'s; this file adds none and
     touches no Born statement.  The four-stage layer still proves no probability over an abstract
     stage 4 (`StageParametric` §C.3), and nothing here changes that.
  2. **STATE COUNTS, NOT A PRICE.**  `magicColumn d` at `d ≥ 4` counts consumed magic states at
     angle `π/2^d`.  Those are provably not T states
     (`ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT`) and NOTHING here produces, distils or
     prices them — that remains `LowerRotN.deepMagicDepths` / `DepthPrice.SynthesisPrice`,
     undischarged.  No T-count and no cost may be read off this file.
  3. **ONE-DIRECTIONAL.**  Everything prices the markers the compiler EMITS.  No magic-monotone
     lower bound is claimed or attempted.
  4. **THE STAGE COUNT AND ORDER ARE STILL FIXED** — three unitary stages then one readout
     (`StageParametric` §C.5).  §3's split is into exactly four pieces and inherits that shape.
  5. **`famWidth` remains pessimistic** (`PPMSuccessFam.lean:542`); no wire count may be read off
     §5–§6's instantiations.
  6. No `sorry`, no `axiom`, no `native_decide`, no `admit`, and no `by decide` in any theorem with
     a bound parameter.  ⚠ The token `decide` below occurs only inside `List.countP` predicates and
     in `decide_eq_true_eq`; neither is the tactic.

  ## §D REUSE (file:line) — nothing below is re-derived

  `StageParametric.lean:170` `StageSpec`, `:183` `.rots`, `:352` `SweepUniform`, `:361` `prog_cwidth`,
  `:385` `qpeStages`, `:449` `qpeStages_sweepUniform`.
  `FrameViaStages.lean:237` `stagesProgN`, `:278` `cwidthN_stagesProgN`, `:300`
  `ancAmpsOfProg_stagesProgN`, `:310` `countMagicN_stagesProgN`, `:322` `magicMarkCount_stagesProgN`,
  `:155` `frameStages`, `:193` `frameStages_sweepUniform`, `:389` `frameStages_progN`.
  `PPMProgN.lean:753` `lowerFlatNM`, `:864` `cwidthN_lowerFlatNM`, `:1095` `countMagicN_lowerFlatNM`.
  `ExactShorPPM.lean:163` `ancAmpsN`, `:128` `rotAmpsN`.
  `AngleDepth.lean:200` `ofRot`, `:303` `magicDepth_le_iff`, `:357` `magicDepth_ofRot_map`.
  `FrameProgN.lean:110` `exactShorPPMFrameN`, `:421` `magicMarkCount`, `:476` `perRotMagic`.
  `MagicLedger.lean:98` `magicMarkCount`, `:579` `frame_magicMarkCount_eq` (the generic home and the
  bridge; §1's `totalColumn` is stated in `FrameProgN`'s spelling only because
  `FrameViaStages.magicMarkCount_stagesProgN` is).
  `BandedC.lean:244` `bandedCRots`, `:348` `bandedCRots_magicDepth_le`, `:576`
  `exact_ledger_nonzero_at_band` (§7's parametric non-vacuity witness), `:950` `norm_stage3_swap`
  (the theorem §4 is the resource dual of).
  `BandedFrame.lean:196` `bandedFrameStages`, `:234` `bandedFrameStages_sweepUniform`, `:303`
  `bandedFrameProgN`.
-/
import FormalRV.Descent.BandedFrame
import FormalRV.Descent.MagicLedger
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 400000

namespace FormalRV.Descent.StageParametricN

open FormalRV.Framework FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.Descent FormalRV.Descent.ExactShorPPM
open FormalRV.Descent.StageParametric
open FormalRV.Descent.PPMProgN
open FormalRV.Descent.AngleDepth FormalRV.Descent.LowerRotN
open FormalRV.Descent.FrameProgN (exactShorPPMFrameN magicMarkCount perRotMagic)
open FormalRV.Descent.FrameViaStages (stagesProgN frameStages frameStages_sweepUniform
  cwidthN_stagesProgN ancAmpsOfProg_stagesProgN countMagicN_stagesProgN magicMarkCount_stagesProgN)
open FormalRV.Descent.BandedC (bandedCRots bandedCRots_magicDepth_le exact_ledger_nonzero_at_band)
open FormalRV.Descent.BandedFrame (bandedFrameStages bandedFrameStages_sweepUniform
  bandedFrameProgN)
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots)
open FormalRV.Descent.PPMSuccessFam (famWidth)
open FormalRV.Descent.FixedBridgeProof (framedOracleGate)

/-! ## §1. THE FOUR PER-STAGE COLUMNS.

Each is what ONE stage — an arbitrary `List RotN` — contributes to one readout of the annotated
program.  They are the units §3's decompositions are stated in and §4's locality theorems move. -/

/-- **The ancilla wires one stage allocates.**  The offset `lowerFlatNM` threads into the next
stage's ancilla base. -/
def ancColumn (L : List RotN) : Nat := (L.map rotAncN).sum

/-- **The outcome slots one stage binds.**  The offset `lowerFlatNM` threads into the next stage's
slot base, and the base at which stage 4 is finally placed. -/
def slotColumn (L : List RotN) : Nat := (L.map rotSlotsN).sum

/-- **The magic states one stage consumes at depth `d`.**  The summand of
`FrameViaStages.countMagicN_stagesProgN`'s `countP`, isolated to ONE stage. -/
def magicColumn (d : Nat) (L : List RotN) : Nat :=
  L.countP (fun r => decide ((r.angle.exp = 2 ∧ d = 2)
    ∨ (3 ≤ r.angle.exp ∧ 3 ≤ d ∧ d ≤ r.angle.exp)))

/-- **The magic states one stage consumes at every angle together.**  The summand of
`FrameViaStages.magicMarkCount_stagesProgN`'s `sum`, isolated to ONE stage. -/
def totalColumn (L : List RotN) : Nat := (L.map (fun r => perRotMagic r.angle.exp)).sum

/-! ### §1.1 The columns are additive — this is the whole reason they decompose. -/

theorem ancColumn_append (L M : List RotN) :
    ancColumn (L ++ M) = ancColumn L + ancColumn M := by
  simp only [ancColumn, List.map_append, List.sum_append]

theorem slotColumn_append (L M : List RotN) :
    slotColumn (L ++ M) = slotColumn L + slotColumn M := by
  simp only [slotColumn, List.map_append, List.sum_append]

theorem magicColumn_append (d : Nat) (L M : List RotN) :
    magicColumn d (L ++ M) = magicColumn d L + magicColumn d M := by
  simp only [magicColumn, List.countP_append]

theorem totalColumn_append (L M : List RotN) :
    totalColumn (L ++ M) = totalColumn L + totalColumn M := by
  simp only [totalColumn, List.map_append, List.sum_append]

/-! ### §1.2 The columns of a `StageSpec`'s rotation sequence. -/

theorem slotColumn_rots (S : StageSpec) :
    slotColumn S.rots = slotColumn S.prep + slotColumn S.oracle + slotColumn S.meas := by
  show slotColumn (S.prep ++ (S.oracle ++ S.meas)) = _
  rw [slotColumn_append, slotColumn_append]
  omega

theorem magicColumn_rots (d : Nat) (S : StageSpec) :
    magicColumn d S.rots
      = magicColumn d S.prep + magicColumn d S.oracle + magicColumn d S.meas := by
  show magicColumn d (S.prep ++ (S.oracle ++ S.meas)) = _
  rw [magicColumn_append, magicColumn_append]
  omega

theorem totalColumn_rots (S : StageSpec) :
    totalColumn S.rots = totalColumn S.prep + totalColumn S.oracle + totalColumn S.meas := by
  show totalColumn (S.prep ++ (S.oracle ++ S.meas)) = _
  rw [totalColumn_append, totalColumn_append]
  omega

/-! ### §1.3 ★ NOTHING IN THE IMAGE OF `ofRot` IS DEEP.

The old `Rot` alphabet tops out at `π/8` (`AngleDepth.ofRAngle_exp_le_three`), so an `ofRot`-image
stage contributes NOTHING at any depth `≥ 4`.  This is what makes §4's attribution bite: in every
`qpeStages`-shaped spec, stages 1 and 2 are `ofRot` images and stage 3 is the only stage that CAN
carry deep magic. -/

theorem magicColumn_ofRot_map_eq_zero (d : Nat) (hd : 4 ≤ d) (rs : List Rot) :
    magicColumn d (rs.map ofRot) = 0 := by
  refine List.countP_eq_zero.mpr (fun r hr => ?_)
  have hle : r.angle.exp ≤ 3 :=
    (magicDepth_le_iff _ _).mp (magicDepth_ofRot_map rs) r hr
  simp only [decide_eq_true_eq, not_or, not_and]
  omega

/-- The same fact for the BAND: `BandedC.bandedCRots_magicDepth_le` caps stage 3's depth at `c + 2`,
so the banded stage 3 contributes nothing above the band either. -/
theorem magicColumn_bandedCRots_eq_zero (m c d : Nat) (hd4 : 4 ≤ d) (hd : c + 3 ≤ d) :
    magicColumn d (bandedCRots m c) = 0 := by
  refine List.countP_eq_zero.mpr (fun r hr => ?_)
  have hle : r.angle.exp ≤ c + 2 :=
    (magicDepth_le_iff _ _).mp (bandedCRots_magicDepth_le m c) r hr
  simp only [decide_eq_true_eq, not_or, not_and]
  omega

/-! ## §2. THE TWO STRUCTURAL APPEND LAWS THAT DID NOT EXIST.

`ExactShorPPM.ancAmpsN` and `PPMProgN.lowerFlatNM` are both defined by structural recursion on the
rotation list, and neither had a concatenation law.  Without them no stage decomposition of the
ANNOTATED program is available at all, because `StageSpec.rots` is a concatenation. -/

/-- **THE AMPLITUDE WALK IS ADDITIVE.**  `ExactShorPPM.ancAmpsN` of a concatenation is the
concatenation of the walks — the ancilla register of a multi-stage program is its stages' registers
in stage order. -/
theorem ancAmpsN_append : ∀ (L M : List RotN),
    ancAmpsN (L ++ M) = ancAmpsN L ++ ancAmpsN M
  | [],     _ => rfl
  | r :: L, M => by
      show rotAmpsN r ++ ancAmpsN (L ++ M) = _
      rw [ancAmpsN_append L M]
      show _ = (rotAmpsN r ++ ancAmpsN L) ++ ancAmpsN M
      rw [List.append_assoc]

/-- **★★ THE ANNOTATED LOWERING IS ADDITIVE.**  `PPMProgN.lowerFlatNM` of a concatenation is the
concatenation of the annotated lowerings, the second one started at the ancilla base and slot base
the first leaves behind (§1's `ancColumn` / `slotColumn`).  This is the annotated twin of the
counter threading in `ExactShorPPM.lowerFlatN`'s own definition, promoted from ONE rotation to a
whole stage. -/
theorem lowerFlatNM_append (a c : Nat) : ∀ (L M : List RotN),
    lowerFlatNM a c (L ++ M)
      = lowerFlatNM a c L ++ lowerFlatNM (a + ancColumn L) (c + slotColumn L) M
  | [],     M => by
      show lowerFlatNM a c M = lowerFlatNM (a + ancColumn ([] : List RotN))
        (c + slotColumn ([] : List RotN)) M
      rw [show ancColumn ([] : List RotN) = 0 from rfl,
          show slotColumn ([] : List RotN) = 0 from rfl, Nat.add_zero, Nat.add_zero]
  | r :: L, M => by
      have hanc : a + ancColumn (r :: L) = a + rotAncN r + ancColumn L := by
        show a + (((r :: L).map rotAncN).sum) = _
        rw [List.map_cons, List.sum_cons]
        show a + (rotAncN r + ancColumn L) = _
        omega
      have hslot : c + slotColumn (r :: L) = c + rotSlotsN r + slotColumn L := by
        show c + (((r :: L).map rotSlotsN).sum) = _
        rw [List.map_cons, List.sum_cons]
        show c + (rotSlotsN r + slotColumn L) = _
        omega
      show lowerRotNM a c r ++ lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) (L ++ M)
          = (lowerRotNM a c r ++ lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) L)
            ++ lowerFlatNM (a + ancColumn (r :: L)) (c + slotColumn (r :: L)) M
      rw [lowerFlatNM_append (a + rotAncN r) (c + rotSlotsN r) L M, hanc, hslot,
          List.append_assoc (lowerRotNM a c r)]

/-- `PPMProgN.cwidthN_lowerFlatNM`, restated in §1's vocabulary so the rewrites in §3 fire. -/
theorem cwidthN_lowerFlatNM' (a c : Nat) (rs : List RotN) :
    PPMProgN.cwidthN (lowerFlatNM a c rs) = slotColumn rs :=
  cwidthN_lowerFlatNM a c rs

/-! ## §3. ★★★ THE ANNOTATED FOUR-STAGE PROGRAM, STAGE BY STAGE. -/

/-- **★★★ THE FOUR PIECES.**  `FrameViaStages.stagesProgN S n` IS the concatenation of four
independently-addressable programs — the annotated lowering of stage 1, then of stage 2 at the
ancilla/slot base stage 1 leaves, then of stage 3, then the embedded stage 4 at the slot base the
three unitary stages leave.  Every readout in §3.1 is a corollary of this line plus §1.1.

⚠ The bases are `ancColumn`/`slotColumn` OFFSETS, not fresh parameters: changing a stage changes
where the LATER stages sit.  §4's locality theorems are about the READOUTS, which are offset-blind,
not about the pieces being literally unchanged. -/
theorem stagesProgN_stages (S : StageSpec) (n : Nat) :
    stagesProgN S n
      = lowerFlatNM n 0 S.prep
        ++ (lowerFlatNM (n + ancColumn S.prep) (slotColumn S.prep) S.oracle
          ++ (lowerFlatNM (n + ancColumn S.prep + ancColumn S.oracle)
                (slotColumn S.prep + slotColumn S.oracle) S.meas
            ++ (S.sweep (slotColumn S.prep + (slotColumn S.oracle + slotColumn S.meas))).map
                  ofPPMStmt)) := by
  show lowerFlatNM n 0 (S.prep ++ (S.oracle ++ S.meas))
      ++ (S.sweep (PPMProgN.cwidthN
            (lowerFlatNM n 0 (S.prep ++ (S.oracle ++ S.meas))))).map ofPPMStmt = _
  rw [cwidthN_lowerFlatNM', slotColumn_append, slotColumn_append,
      lowerFlatNM_append, lowerFlatNM_append, Nat.zero_add,
      List.append_assoc, List.append_assoc]

/-! ### §3.1 The four readouts, decomposed.

Each is the existing monolithic statement (`FrameViaStages` §2.1–§2.2) composed with §1.1's
additivity.  ⚠ Every marker-sensitive one inherits `SweepUniform S.sweep c 0` — stage 4 consumes no
magic wherever it is placed — exactly as `FrameViaStages` does. -/

/-- **THE SLOT COLUMN, STAGE BY STAGE.** -/
theorem cwidthN_stagesProgN_stages {S : StageSpec} {c t : Nat} (hU : SweepUniform S.sweep c t)
    (n : Nat) :
    PPMProgN.cwidthN (stagesProgN S n)
      = slotColumn S.prep + slotColumn S.oracle + slotColumn S.meas + c := by
  rw [cwidthN_stagesProgN, prog_cwidth hU n]
  show slotColumn S.rots + c = _
  rw [slotColumn_rots]

/-- **★★ THE INPUT STATE, STAGE BY STAGE.**  The ancilla register the annotated program's own
markers name is stage 1's register, then stage 2's, then stage 3's, in stage order. -/
theorem ancAmpsOfProg_stagesProgN_stages {S : StageSpec} {c : Nat} (hU : SweepUniform S.sweep c 0)
    (n : Nat) :
    ancAmpsOfProg (stagesProgN S n)
      = ancAmpsN S.prep ++ (ancAmpsN S.oracle ++ ancAmpsN S.meas) := by
  rw [ancAmpsOfProg_stagesProgN hU n]
  show ancAmpsN (S.prep ++ (S.oracle ++ S.meas)) = _
  rw [ancAmpsN_append, ancAmpsN_append]

/-- **★★★ THE PER-DEPTH MAGIC LEDGER, STAGE BY STAGE.**  At every depth and every `StageSpec`: the
program's ledger entry is the SUM OF ITS THREE STAGES' columns.  This is the statement that lets a
variant re-price one stage instead of the whole program. -/
theorem countMagicN_stagesProgN_stages {S : StageSpec} {c : Nat} (hU : SweepUniform S.sweep c 0)
    (n d : Nat) :
    countMagicN ⟨d⟩ (stagesProgN S n)
      = magicColumn d S.prep + magicColumn d S.oracle + magicColumn d S.meas := by
  rw [countMagicN_stagesProgN hU n d]
  exact magicColumn_rots d S

/-- **THE TOTAL MAGIC BILL, STAGE BY STAGE.** -/
theorem magicMarkCount_stagesProgN_stages {S : StageSpec} {c : Nat} (hU : SweepUniform S.sweep c 0)
    (n : Nat) :
    magicMarkCount (stagesProgN S n)
      = totalColumn S.prep + totalColumn S.oracle + totalColumn S.meas := by
  rw [magicMarkCount_stagesProgN hU n]
  exact totalColumn_rots S

/-! ## §4. ★★★ STAGE-3 LOCALITY — THE RESOURCE DUAL OF `BandedC.norm_stage3_swap`.

`BandedC.norm_stage3_swap` (`BandedC.lean:950`) is: swapping stage 3 costs at most the stage-3
operator distance, because stages 1 and 2 are contractions and factor out.  Below is the same
statement for the three annotated readouts, and there it is an EQUALITY, not a bound: stages 1, 2
and 4 contribute the same column whatever stage 3 is, so the whole delta is stage 3's.

The balance is written additively (`X' + col(meas) = X + col(meas')`) rather than as a difference
because `Nat` subtraction truncates; the two are equivalent and the additive form is the one that
survives instantiation without side conditions. -/

/-- **★★★ SWAPPING STAGE 3 MOVES THE LEDGER BY EXACTLY STAGE 3'S COLUMN.**  At every depth, every
ambient width, every pair of stage specs agreeing on stages 1 and 2.  Stage 4 is free to differ as
long as both are magic-free (`SweepUniform … 0`), so this covers a variant that changes the readout
WIDTH too. -/
theorem countMagicN_stage3_swap {S S' : StageSpec} {c c' : Nat}
    (hU : SweepUniform S.sweep c 0) (hU' : SweepUniform S'.sweep c' 0)
    (hp : S'.prep = S.prep) (ho : S'.oracle = S.oracle) (n d : Nat) :
    countMagicN ⟨d⟩ (stagesProgN S' n) + magicColumn d S.meas
      = countMagicN ⟨d⟩ (stagesProgN S n) + magicColumn d S'.meas := by
  rw [countMagicN_stagesProgN_stages hU' n d, countMagicN_stagesProgN_stages hU n d, hp, ho]
  omega

/-- **THE TOTAL BILL LIKEWISE.** -/
theorem magicMarkCount_stage3_swap {S S' : StageSpec} {c c' : Nat}
    (hU : SweepUniform S.sweep c 0) (hU' : SweepUniform S'.sweep c' 0)
    (hp : S'.prep = S.prep) (ho : S'.oracle = S.oracle) (n : Nat) :
    magicMarkCount (stagesProgN S' n) + totalColumn S.meas
      = magicMarkCount (stagesProgN S n) + totalColumn S'.meas := by
  rw [magicMarkCount_stagesProgN_stages hU' n, magicMarkCount_stagesProgN_stages hU n, hp, ho]
  omega

/-- **AND THE INPUT STATE.**  Swapping stage 3 leaves stages 1 and 2's ancilla registers literally
unchanged — the amplitude list changes only in its stage-3 tail. -/
theorem ancAmpsOfProg_stage3_swap {S S' : StageSpec} {c' : Nat}
    (hU' : SweepUniform S'.sweep c' 0)
    (hp : S'.prep = S.prep) (ho : S'.oracle = S.oracle) (n : Nat) :
    ancAmpsOfProg (stagesProgN S' n)
      = ancAmpsN S.prep ++ (ancAmpsN S.oracle ++ ancAmpsN S'.meas) := by
  rw [ancAmpsOfProg_stagesProgN_stages hU' n, hp, ho]

/-- **★★★ ABOVE DEPTH 3 THE WHOLE LEDGER IS STAGE 3'S.**  Whenever stages 1 and 2 are `ofRot`
images — which is every `StageParametric.qpeStages`-shaped spec, hence every Shor instance in the
repo — the program's magic ledger at any depth `d ≥ 4` IS its stage-3 column, with stages 1, 2 and 4
contributing exactly nothing.  So every deep-magic statement about any of these programs is a
statement about stage 3, and §6 makes that attribution explicit for the band. -/
theorem deep_ledger_is_stage3 {S : StageSpec} {c : Nat} (hU : SweepUniform S.sweep c 0)
    (n d : Nat) (hd : 4 ≤ d)
    (hprep : ∃ ps : List Rot, S.prep = ps.map ofRot)
    (horacle : ∃ os : List Rot, S.oracle = os.map ofRot) :
    countMagicN ⟨d⟩ (stagesProgN S n) = magicColumn d S.meas := by
  obtain ⟨ps, hps⟩ := hprep
  obtain ⟨os, hos⟩ := horacle
  rw [countMagicN_stagesProgN_stages hU n d, hps, hos,
      magicColumn_ofRot_map_eq_zero d hd ps, magicColumn_ofRot_map_eq_zero d hd os]
  omega

/-! ## §5. INSTANTIATION 1 — THE CERTIFIED VANILLA PROGRAM.

`FrameViaStages.frameStages_progN` (`rfl`) says `stagesProgN (frameStages …) (famWidth …)` IS
`FrameProgN.exactShorPPMFrameN` — the object whose Born ratio is `≥ κ/(log₂ N)⁴`.  So §3–§4 apply to
it by instantiation, with no new generic lemma. -/

/-- **THE CERTIFIED PROGRAM'S LEDGER, STAGE BY STAGE.**  Stage 1 the H layer, stage 2 the framed
oracle, stage 3 the exact inverse-QFT ladder. -/
theorem countMagicN_exactShorPPMFrameN_stages (d k bits N a ainv anc : Nat) :
    countMagicN ⟨d⟩ (exactShorPPMFrameN k bits N a ainv anc)
      = magicColumn d ((hLayerRots (k + 1)).map ofRot)
        + magicColumn d ((gateRots (framedOracleGate k bits N a ainv)).map ofRot)
        + magicColumn d (exactIQFTRots (k + 1)) :=
  countMagicN_stagesProgN_stages (frameStages_sweepUniform k bits N a ainv anc)
    (famWidth k bits N a ainv) d

/-- **THE CERTIFIED PROGRAM'S TOTAL BILL, STAGE BY STAGE.** -/
theorem magicMarkCount_exactShorPPMFrameN_stages (k bits N a ainv anc : Nat) :
    magicMarkCount (exactShorPPMFrameN k bits N a ainv anc)
      = totalColumn ((hLayerRots (k + 1)).map ofRot)
        + totalColumn ((gateRots (framedOracleGate k bits N a ainv)).map ofRot)
        + totalColumn (exactIQFTRots (k + 1)) :=
  magicMarkCount_stagesProgN_stages (frameStages_sweepUniform k bits N a ainv anc)
    (famWidth k bits N a ainv)

/-- **THE CERTIFIED PROGRAM'S INPUT STATE, STAGE BY STAGE.** -/
theorem ancAmpsOfProg_exactShorPPMFrameN_stages (k bits N a ainv anc : Nat) :
    ancAmpsOfProg (exactShorPPMFrameN k bits N a ainv anc)
      = ancAmpsN ((hLayerRots (k + 1)).map ofRot)
        ++ (ancAmpsN ((gateRots (framedOracleGate k bits N a ainv)).map ofRot)
          ++ ancAmpsN (exactIQFTRots (k + 1))) :=
  ancAmpsOfProg_stagesProgN_stages (frameStages_sweepUniform k bits N a ainv anc)
    (famWidth k bits N a ainv)

/-- **★★ ALL OF THE CERTIFIED PROGRAM'S DEEP MAGIC IS THE INVERSE QFT'S.**  At every depth `d ≥ 4`
the H layer and the framed oracle contribute ZERO, so the whole ledger entry is stage 3's. -/
theorem deep_ledger_frame_is_stage3 (d k bits N a ainv anc : Nat) (hd : 4 ≤ d) :
    countMagicN ⟨d⟩ (exactShorPPMFrameN k bits N a ainv anc)
      = magicColumn d (exactIQFTRots (k + 1)) :=
  deep_ledger_is_stage3 (frameStages_sweepUniform k bits N a ainv anc)
    (famWidth k bits N a ainv) d hd ⟨hLayerRots (k + 1), rfl⟩
    ⟨gateRots (framedOracleGate k bits N a ainv), rfl⟩

/-! ## §6. INSTANTIATION 2 — THE BANDED VARIANT.  **NEW GENERIC LEMMAS: ZERO.**

`BandedFrame.bandedFrameProgN k bits N a ainv anc c` is DEFINITIONALLY
`stagesProgN (bandedFrameStages …) (famWidth …)` (`BandedFrame.lean:303`), and `bandedFrameStages`
differs from `frameStages` in stage 3 and in nothing else.  Every statement below is a §3–§4 lemma
applied; not one generic lemma was added, changed or specialised for it.  That is the milestone
acceptance criterion, and it is met on the nose. -/

theorem countMagicN_bandedFrameProgN_stages (d k bits N a ainv anc c : Nat) :
    countMagicN ⟨d⟩ (bandedFrameProgN k bits N a ainv anc c)
      = magicColumn d ((hLayerRots (k + 1)).map ofRot)
        + magicColumn d ((gateRots (framedOracleGate k bits N a ainv)).map ofRot)
        + magicColumn d (bandedCRots (k + 1) c) :=
  countMagicN_stagesProgN_stages (bandedFrameStages_sweepUniform k bits N a ainv anc c)
    (famWidth k bits N a ainv) d

theorem magicMarkCount_bandedFrameProgN_stages (k bits N a ainv anc c : Nat) :
    magicMarkCount (bandedFrameProgN k bits N a ainv anc c)
      = totalColumn ((hLayerRots (k + 1)).map ofRot)
        + totalColumn ((gateRots (framedOracleGate k bits N a ainv)).map ofRot)
        + totalColumn (bandedCRots (k + 1) c) :=
  magicMarkCount_stagesProgN_stages (bandedFrameStages_sweepUniform k bits N a ainv anc c)
    (famWidth k bits N a ainv)

theorem ancAmpsOfProg_bandedFrameProgN_stages (k bits N a ainv anc c : Nat) :
    ancAmpsOfProg (bandedFrameProgN k bits N a ainv anc c)
      = ancAmpsN ((hLayerRots (k + 1)).map ofRot)
        ++ (ancAmpsN ((gateRots (framedOracleGate k bits N a ainv)).map ofRot)
          ++ ancAmpsN (bandedCRots (k + 1) c)) :=
  ancAmpsOfProg_stagesProgN_stages (bandedFrameStages_sweepUniform k bits N a ainv anc c)
    (famWidth k bits N a ainv)

/-- **★★ ALL OF THE BANDED VARIANT'S DEEP MAGIC IS ITS BANDED STAGE 3'S.** -/
theorem deep_ledger_banded_is_stage3 (d k bits N a ainv anc c : Nat) (hd : 4 ≤ d) :
    countMagicN ⟨d⟩ (bandedFrameProgN k bits N a ainv anc c)
      = magicColumn d (bandedCRots (k + 1) c) :=
  deep_ledger_is_stage3 (bandedFrameStages_sweepUniform k bits N a ainv anc c)
    (famWidth k bits N a ainv) d hd ⟨hLayerRots (k + 1), rfl⟩
    ⟨gateRots (framedOracleGate k bits N a ainv), rfl⟩

/-! ### §6.1 ★★★ THE PAYOFF — banding moves the ledger in STAGE 3 AND NOWHERE ELSE. -/

/-- **★★★ THE RESOURCE DUAL OF `BandedC.norm_bandedCStages_error`.**  That theorem says the ERROR
banding introduces is at most stage 3's operator distance.  This one says the MAGIC banding saves is
exactly stage 3's column difference — an equality, at every depth, every band and every parameter
set, with no side condition at all. -/
theorem banding_moves_only_stage3 (d k bits N a ainv anc c : Nat) :
    countMagicN ⟨d⟩ (bandedFrameProgN k bits N a ainv anc c)
        + magicColumn d (exactIQFTRots (k + 1))
      = countMagicN ⟨d⟩ (exactShorPPMFrameN k bits N a ainv anc)
        + magicColumn d (bandedCRots (k + 1) c) :=
  countMagicN_stage3_swap (frameStages_sweepUniform k bits N a ainv anc)
    (bandedFrameStages_sweepUniform k bits N a ainv anc c) rfl rfl
    (famWidth k bits N a ainv) d

/-- The angle-blind version. -/
theorem banding_moves_only_stage3_total (k bits N a ainv anc c : Nat) :
    magicMarkCount (bandedFrameProgN k bits N a ainv anc c)
        + totalColumn (exactIQFTRots (k + 1))
      = magicMarkCount (exactShorPPMFrameN k bits N a ainv anc)
        + totalColumn (bandedCRots (k + 1) c) :=
  magicMarkCount_stage3_swap (frameStages_sweepUniform k bits N a ainv anc)
    (bandedFrameStages_sweepUniform k bits N a ainv anc c) rfl rfl
    (famWidth k bits N a ainv)

/-! ## §7. ⚠ NON-VACUITY AND THE DEPENDENCY CHECK.

`#verify_clean` cannot see vacuity, and this repo has shipped an axiom-clean capstone whose
hypotheses were jointly contradictory.  §7.1 gives a PARAMETRIC positivity witness (so §4's and
§6.1's equalities are not `0 = 0`), §7.2 the joint witness for the hypothesis bundle, §7.3 the
free-variable dependency check as run. -/

/-! ### §7.1 The stage-3 column of the EXACT ladder is positive at the band's depth — parametrically.

Reuses `BandedC.exact_ledger_nonzero_at_band` (`BandedC.lean:576`), whose whole content is exhibiting
the deepest kept rung.  Nothing is re-derived; what is new is only that §1.3 lets the witness be
ATTRIBUTED to stage 3. -/

theorem magicColumn_exactIQFTRots_pos (k c : Nat) (hc : 1 ≤ c) (hk : c + 2 ≤ k + 1) :
    0 < magicColumn (c + 3) (exactIQFTRots (k + 1)) := by
  have h := exact_ledger_nonzero_at_band 0 k 0 0 c Gate.I hc hk
  rw [countMagicN_lowerFlatNM] at h
  have hsplit : magicColumn (c + 3) (qpeStages k 0 0 Gate.I (exactIQFTRots (k + 1))).rots
      = magicColumn (c + 3) ((hLayerRots (k + 1)).map ofRot)
        + magicColumn (c + 3) ((gateRots Gate.I).map ofRot)
        + magicColumn (c + 3) (exactIQFTRots (k + 1)) :=
    magicColumn_rots (c + 3) (qpeStages k 0 0 Gate.I (exactIQFTRots (k + 1)))
  rw [magicColumn_ofRot_map_eq_zero (c + 3) (by omega) (hLayerRots (k + 1)),
      magicColumn_ofRot_map_eq_zero (c + 3) (by omega) (gateRots Gate.I)] at hsplit
  have h' : 0 < magicColumn (c + 3) (qpeStages k 0 0 Gate.I (exactIQFTRots (k + 1))).rots := h
  omega

/-- **★★ THE BAND STRICTLY SAVES, AND THE SAVING IS ENTIRELY STAGE 3'S.**  At the first depth the
band excludes: the banded program's ledger entry is `0`, the exact program's is `> 0`, and §6.1's
balance says the whole difference is the stage-3 column difference.  Non-degenerate on BOTH sides —
neither column is trivially zero, and neither equality is `0 = 0`. -/
theorem banding_strictly_reduces_stage3 (k bits N a ainv anc c : Nat) (hc : 1 ≤ c)
    (hk : c + 2 ≤ k + 1) :
    countMagicN ⟨c + 3⟩ (bandedFrameProgN k bits N a ainv anc c) = 0
    ∧ 0 < countMagicN ⟨c + 3⟩ (exactShorPPMFrameN k bits N a ainv anc)
    ∧ countMagicN ⟨c + 3⟩ (bandedFrameProgN k bits N a ainv anc c)
          + magicColumn (c + 3) (exactIQFTRots (k + 1))
        = countMagicN ⟨c + 3⟩ (exactShorPPMFrameN k bits N a ainv anc)
          + magicColumn (c + 3) (bandedCRots (k + 1) c) := by
  have hpos := magicColumn_exactIQFTRots_pos k c hc hk
  have hzero : magicColumn (c + 3) (bandedCRots (k + 1) c) = 0 :=
    magicColumn_bandedCRots_eq_zero (k + 1) c (c + 3) (by omega) (by omega)
  refine ⟨?_, ?_, banding_moves_only_stage3 (c + 3) k bits N a ainv anc c⟩
  · rw [deep_ledger_banded_is_stage3 (c + 3) k bits N a ainv anc c (by omega)]
    exact hzero
  · rw [deep_ledger_frame_is_stage3 (c + 3) k bits N a ainv anc (by omega)]
    exact hpos

/-! ### §7.2 THE JOINT WITNESS for §4's hypothesis bundle.

`deep_ledger_is_stage3` carries three hypotheses (`SweepUniform … 0` and two `ofRot`-image
existentials) and `countMagicN_stage3_swap` four.  All are satisfied SIMULTANEOUSLY at the vanilla
QPE spec, and non-degenerately: at `(k, c) = (7, 2)` the conclusion's two sides are `45` and `0`, so
the bundle is neither empty nor trivial. -/

theorem stage3_hypotheses_jointly_satisfiable :
    SweepUniform (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)).sweep 8 0
    ∧ (∃ ps : List Rot, (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)).prep = ps.map ofRot)
    ∧ (∃ os : List Rot,
        (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)).oracle = os.map ofRot)
    ∧ SweepUniform (qpeStages 7 8 0 (Gate.CCX 8 9 10) (bandedCRots 8 2)).sweep 8 0
    ∧ (qpeStages 7 8 0 (Gate.CCX 8 9 10) (bandedCRots 8 2)).prep
        = (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)).prep
    ∧ (qpeStages 7 8 0 (Gate.CCX 8 9 10) (bandedCRots 8 2)).oracle
        = (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)).oracle
    ∧ 0 < magicColumn 5 (exactIQFTRots 8)
    ∧ magicColumn 5 (bandedCRots 8 2) = 0 :=
  ⟨qpeStages_sweepUniform 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8),
   ⟨hLayerRots 8, rfl⟩, ⟨gateRots (Gate.CCX 8 9 10), rfl⟩,
   qpeStages_sweepUniform 7 8 0 (Gate.CCX 8 9 10) (bandedCRots 8 2), rfl, rfl,
   magicColumn_exactIQFTRots_pos 7 2 (by omega) (by omega),
   magicColumn_bandedCRots_eq_zero 8 2 5 (by omega) (by omega)⟩

/-! ### §7.3 ⚠ THE FREE-VARIABLE DEPENDENCY CHECK — RUN, then deleted.  Verbatim outcomes.

FIVE perturbations were run in scratch copies (`T1`–`T5`, since deleted).  All five were REJECTED.

**TEST 1 — perturb the BAND in one side of §6.1's balance.**  `banding_moves_only_stage3`'s
right-hand `magicColumn d (bandedCRots (k + 1) c)` was changed to
`magicColumn d (bandedCRots (k + 1) (c + 1))`, proof term untouched.  Verbatim:

    error: Type mismatch
      countMagicN_stage3_swap (frameStages_sweepUniform k bits N a ainv anc)
        (bandedFrameStages_sweepUniform k bits N a ainv anc c) rfl rfl (famWidth k bits N a ainv) d
    has type
      countMagicN { exp := d }
            (FrameViaStages.stagesProgN (BandedFrame.bandedFrameStages k bits N a ainv anc c)
              (famWidth k bits N a ainv)) +
          magicColumn d (FrameViaStages.frameStages k bits N a ainv anc).meas =
        countMagicN { exp := d }
            (FrameViaStages.stagesProgN (FrameViaStages.frameStages k bits N a ainv anc)
              (famWidth k bits N a ainv)) +
          magicColumn d (BandedFrame.bandedFrameStages k bits N a ainv anc c).meas
    but is expected to have type
      countMagicN { exp := d } (bandedFrameProgN k bits N a ainv anc c) +
          magicColumn d (exactIQFTRots (k + 1)) =
        countMagicN { exp := d } (exactShorPPMFrameN k bits N a ainv anc) +
          magicColumn d (bandedCRots (k + 1) (c + 1))

  — the balance's stage-3 column is tied to the SAME band as its program, and the two sides match
  only because `bandedFrameProgN` / `exactShorPPMFrameN` are `rfl`-equal to the two `stagesProgN`
  terms (`BandedFrame.lean:303`, `FrameViaStages.lean:389`).

**TEST 2 — drop the depth hypothesis from `deep_ledger_is_stage3`.**  `hd : 4 ≤ d` was deleted and
both `magicColumn_ofRot_map_eq_zero d hd _` replaced by `magicColumn_ofRot_map_eq_zero d (by omega)
_`.  Verbatim (twice, once per stage):

    error: omega could not prove the goal:
    a possible counterexample may satisfy the constraints
      0 ≤ a ≤ 3
    where
     a := ↑d

  — `4 ≤ d` is load-bearing and the attribution is a claim about DEEP magic specifically.  At
  `d ≤ 3` stages 1 and 2 DO contribute; §8's negative control measures `7` and `24`.

**TEST 3 — perturb the band `c` in CONJUNCT 1 ONLY of §7.1's capstone.**  Verbatim:

    error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
      countMagicN { exp := c + 3 } (bandedFrameProgN k bits N a ainv anc c)
    in the target expression
      countMagicN { exp := c + 3 } (bandedFrameProgN k bits N a ainv anc (c + 1)) = 0

**TEST 4 — drop the width hypothesis `hk : c + 2 ≤ k + 1`.**  Verbatim:

    error: omega could not prove the goal:
    a possible counterexample may satisfy the constraints
      d ≥ 0
      b ≥ 1
      b - d ≥ 0
    where
     b := ↑c
     d := ↑k

  — so `hk` is load-bearing: without a register wide enough to hold a distance-`(c+1)` rung the
  exact ladder need not have a depth-`(c+3)` rotation and conjunct 2 is not provable.

**TEST 5 — perturb `anc` in CONJUNCT 2 ONLY.**  Verbatim:

    error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
      countMagicN { exp := c + 3 } (exactShorPPMFrameN k bits N a ainv anc)
    in the target expression
      0 < countMagicN { exp := c + 3 } (exactShorPPMFrameN k bits N a ainv (anc + 1))

⚠ **PERTURBATIONS THAT ARE NOT TESTS, recorded so the check is not measuring nothing.**  `anc`,
`bits`, `N`, `a` and `ainv` enter §7.1's capstone only through `framedOracleGate`/`famWidth`, and the
capstone is TRUE for every value of each; perturbing any of them UNIFORMLY is α-renaming and stays
provable — correctly.  The linkage test for them is the per-conjunct perturbation, which is what
TESTS 3 and 5 are.

## §8. NUMERIC VALIDATION — the decomposition, RUN, with negative controls.

⚠ `#guard` is the compiled evaluator, an untrusted interpreter: corroboration, never a substitute.
⚠ The frame/banded instances are `noncomputable` (`framedOracleGate` is), so these run at the
vanilla QPE spec `StageParametric.qpeStages`, where §3–§4 are the same theorems. -/

/-! **THE DECOMPOSITION, MEASURED** at `(n, k, m) = (9, 7, 8)`.  The three columns sum to the
monolithic ledger `FrameViaStages` already guards (`63` at depth `4`, `313` in total). -/
#guard magicColumn 4 ((hLayerRots 8).map ofRot)
        + magicColumn 4 ((gateRots (Gate.CCX 8 9 10)).map ofRot)
        + magicColumn 4 (exactIQFTRots 8) == 63
#guard countMagicN ⟨4⟩ (stagesProgN (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)) 9) == 63
#guard totalColumn ((hLayerRots 8).map ofRot)
        + totalColumn ((gateRots (Gate.CCX 8 9 10)).map ofRot)
        + totalColumn (exactIQFTRots 8) == 313
#guard magicMarkCount (stagesProgN (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)) 9) == 313

/-! **THE ATTRIBUTION, MEASURED.**  At depth `4` stages 1 and 2 report ZERO and stage 3 reports the
whole `63` — `deep_ledger_is_stage3`, run. -/
#guard magicColumn 4 ((hLayerRots 8).map ofRot) == 0
#guard magicColumn 4 ((gateRots (Gate.CCX 8 9 10)).map ofRot) == 0
#guard magicColumn 4 (exactIQFTRots 8) == 63

/-! **NEGATIVE CONTROL — the attribution is about DEPTH, not about stages 1 and 2 being empty.**  At
depth `3` the oracle column is `7`, at depth `2` the H-layer column is `24`; both are invisible to
`deep_ledger_is_stage3` precisely because it assumes `4 ≤ d`.  A version of §4 without that
hypothesis would be FALSE, and these two numbers are why. -/
#guard magicColumn 3 ((gateRots (Gate.CCX 8 9 10)).map ofRot) == 7
#guard magicColumn 2 ((hLayerRots 8).map ofRot) == 24
#guard magicColumn 3 ((hLayerRots 8).map ofRot)
        + magicColumn 3 ((gateRots (Gate.CCX 8 9 10)).map ofRot)
        + magicColumn 3 (exactIQFTRots 8) == 91

/-! **THE STAGE-3 SWAP, MEASURED.**  Banding at `c = 2` empties the depth-`5` column (`45 → 0`) and
leaves stages 1 and 2 untouched (`0` and `0` on both sides) — §6.1's balance, run. -/
#guard magicColumn 5 (exactIQFTRots 8) == 45
#guard magicColumn 5 (bandedCRots 8 2) == 0
#guard magicColumn 5 (bandedCRots 8 3) == 15
#guard countMagicN ⟨5⟩ (stagesProgN (qpeStages 7 8 0 (Gate.CCX 8 9 10) (bandedCRots 8 2)) 9)
        + magicColumn 5 (exactIQFTRots 8)
      == countMagicN ⟨5⟩ (stagesProgN (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)) 9)
        + magicColumn 5 (bandedCRots 8 2)

/-! **NEGATIVE CONTROL — the balance is not an identity.**  The two ledgers it relates are genuinely
different numbers, so `banding_moves_only_stage3` is content, not bookkeeping. -/
#guard countMagicN ⟨5⟩ (stagesProgN (qpeStages 7 8 0 (Gate.CCX 8 9 10) (bandedCRots 8 2)) 9)
        != countMagicN ⟨5⟩ (stagesProgN (qpeStages 7 8 0 (Gate.CCX 8 9 10) (exactIQFTRots 8)) 9)

/-! **THE PROGRAM SPLIT (§3), MEASURED** — the four pieces really do concatenate to the program. -/
#guard stagesProgN (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)) 3
      == (lowerFlatNM 3 0 (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).prep
          ++ (lowerFlatNM (3 + ancColumn (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).prep)
                (slotColumn (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).prep)
                (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).oracle
            ++ (lowerFlatNM
                  (3 + ancColumn (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).prep
                     + ancColumn (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).oracle)
                  (slotColumn (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).prep
                     + slotColumn (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).oracle)
                  (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).meas
              ++ ((qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).sweep
                    (slotColumn (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).prep
                      + (slotColumn (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).oracle
                        + slotColumn (qpeStages 1 2 0 Gate.I (exactIQFTRots 2)).meas))).map
                  ofPPMStmt)))

/-! **THE SLOT AND ANCILLA COLUMNS, MEASURED** at `(9, 7, 8)`. -/
#guard slotColumn ((hLayerRots 8).map ofRot) == 48
#guard slotColumn ((gateRots (Gate.CCX 8 9 10)).map ofRot) == 26
#guard slotColumn (exactIQFTRots 8) == 552
#guard ancColumn ((hLayerRots 8).map ofRot) == 24
#guard ancColumn ((gateRots (Gate.CCX 8 9 10)).map ofRot) == 13
#guard ancColumn (exactIQFTRots 8) == 339

/-! ## §9. ⚠ THE LEDGER OF WHAT REMAINS.

1. **NOT CLOSED — stage 4 still has no Born layer.**  `StageParametric` §C.3 unchanged: nothing here
   says anything semantic about `S.sweep`, only that it is magic-free and slot-uniform.
2. **NOT CLOSED — the parametric layer still proves no probability.**  §5–§6's programs carry the
   `κ/(log₂ N)⁴` bound from `FixedBridgeProof`, transported by `FrameViaStages` §3; this file adds
   nothing to that and nothing here should be read as deriving it.
3. **NOT CLOSED — no price for the deep states.**  §C.2: `magicColumn d` at `d ≥ 4` is a STATE
   count; `LowerRotN.deepMagicDepths` / `DepthPrice.SynthesisPrice` remain undischarged, so
   `banding_strictly_reduces_stage3` says the banded program consumes FEWER deep states, not that it
   costs less.
4. **NOT CLOSED — stages 1 and 2 have no locality theorem.**  §4 is stated for stage-3 swaps because
   that is the axis every existing variant moves and the one `BandedC.norm_stage3_swap` covers.  The
   stage-1 and stage-2 analogues are immediate from §3.1 but were NOT written, because no object in
   the repo swaps those stages and an unused theorem is not evidence.
5. **THE STAGE COUNT AND ORDER ARE STILL FIXED** — §C.4, inherited verbatim.

## §10. GATES. -/

#verify_clean FormalRV.Descent.StageParametricN.ancColumn_append
#verify_clean FormalRV.Descent.StageParametricN.slotColumn_append
#verify_clean FormalRV.Descent.StageParametricN.magicColumn_append
#verify_clean FormalRV.Descent.StageParametricN.totalColumn_append
#verify_clean FormalRV.Descent.StageParametricN.slotColumn_rots
#verify_clean FormalRV.Descent.StageParametricN.magicColumn_rots
#verify_clean FormalRV.Descent.StageParametricN.totalColumn_rots
#verify_clean FormalRV.Descent.StageParametricN.magicColumn_ofRot_map_eq_zero
#verify_clean FormalRV.Descent.StageParametricN.magicColumn_bandedCRots_eq_zero
#verify_clean FormalRV.Descent.StageParametricN.ancAmpsN_append
#verify_clean FormalRV.Descent.StageParametricN.lowerFlatNM_append
#verify_clean FormalRV.Descent.StageParametricN.cwidthN_lowerFlatNM'
#verify_clean FormalRV.Descent.StageParametricN.stagesProgN_stages
#verify_clean FormalRV.Descent.StageParametricN.cwidthN_stagesProgN_stages
#verify_clean FormalRV.Descent.StageParametricN.ancAmpsOfProg_stagesProgN_stages
#verify_clean FormalRV.Descent.StageParametricN.countMagicN_stagesProgN_stages
#verify_clean FormalRV.Descent.StageParametricN.magicMarkCount_stagesProgN_stages
#verify_clean FormalRV.Descent.StageParametricN.countMagicN_stage3_swap
#verify_clean FormalRV.Descent.StageParametricN.magicMarkCount_stage3_swap
#verify_clean FormalRV.Descent.StageParametricN.ancAmpsOfProg_stage3_swap
#verify_clean FormalRV.Descent.StageParametricN.deep_ledger_is_stage3
#verify_clean FormalRV.Descent.StageParametricN.countMagicN_exactShorPPMFrameN_stages
#verify_clean FormalRV.Descent.StageParametricN.magicMarkCount_exactShorPPMFrameN_stages
#verify_clean FormalRV.Descent.StageParametricN.ancAmpsOfProg_exactShorPPMFrameN_stages
#verify_clean FormalRV.Descent.StageParametricN.deep_ledger_frame_is_stage3
#verify_clean FormalRV.Descent.StageParametricN.countMagicN_bandedFrameProgN_stages
#verify_clean FormalRV.Descent.StageParametricN.magicMarkCount_bandedFrameProgN_stages
#verify_clean FormalRV.Descent.StageParametricN.ancAmpsOfProg_bandedFrameProgN_stages
#verify_clean FormalRV.Descent.StageParametricN.deep_ledger_banded_is_stage3
#verify_clean FormalRV.Descent.StageParametricN.banding_moves_only_stage3
#verify_clean FormalRV.Descent.StageParametricN.banding_moves_only_stage3_total
#verify_clean FormalRV.Descent.StageParametricN.magicColumn_exactIQFTRots_pos
#verify_clean FormalRV.Descent.StageParametricN.banding_strictly_reduces_stage3
#verify_clean FormalRV.Descent.StageParametricN.stage3_hypotheses_jointly_satisfiable

end FormalRV.Descent.StageParametricN
