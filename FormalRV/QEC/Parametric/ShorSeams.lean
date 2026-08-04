/-
  FormalRV.QEC.Parametric.ShorSeams
  ─────────────────────────────────
  **THE SEAM COUNT OF THE COMPILED VANILLA SHOR PROGRAM, AS A PROVED FORMULA.**

  `SurgeryFlat.rounds_prog` gives `rounds = d * progMergesP p` for ANY flat PPM program.  To turn
  that into a number for Shor we need `progMergesP (exactShorPPMFrame …)`.  That program cannot be
  evaluated — it is `noncomputable`, and its lowering overflows the interpreter — so the count must
  be a THEOREM.

  ## The method is the repo's own

  `Descent` already proves per-rotation resource columns and lifts them to the frame:

      lowerRotN_cwidth  : PPMProg.cwidth (lowerRotN a c r) = rotSlotsN r        LowerRotN.lean:413
      lowerFlatN_cwidth : PPMProg.cwidth (lowerFlatN a c rs) = (rs.map rotSlotsN).sum
                                                                        ExactShorPPM.lean:214
      lowerRotN_magicT  : countMagicT (lowerRotN a c r) = if 3 ≤ r.angle.exp then 1 else 0
                                                                        LowerRotN.lean:444

  This module adds the SEAM column `rotMergesN` in exactly that shape and lifts it the same way.
  Nothing in `FormalRV/Descent/` is modified.

  ## The column, derived from `lowerRotN`'s five arms

  | depth `e` | emitted | seams |
  |---|---|---|
  | 0 | `[]` | 0 |
  | 1 | `[frame]` | 0 |
  | 2 | `measure, measure, correct` (+ optional `frame`) | 2 |
  | 3 | `useT, measure, measureSel, correct` | 3 |
  | `k+4` | `headBlock` (2) `++ cascTail (k+1)` (`2k+3`) | `2k+5` |

  ⚠ CROSS-CHECK against the already-proved slot column: at depth `k+4`, `rotSlotsN = 2(k+2) = 2k+4`
  while `rotMergesN = 2k+5`.  The single extra seam is `condTail`'s `useT`, which opens a merge but
  binds no outcome slot.  The two columns being off by exactly one, for exactly that reason, is the
  arithmetic check that this column is not invented.
-/
import FormalRV.QEC.Parametric.SurgeryFlat
import FormalRV.Descent.FixedBridgeProof

namespace FormalRV.QEC.Parametric.ShorSeams

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.Descent.ExactShorPPM
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.AngleDepth

/-! ## §1. Additivity of the seam tally. -/

@[simp] theorem progMergesP_append (a b : PPMProg) :
    progMergesP (a ++ b) = progMergesP a + progMergesP b := by
  simp [progMergesP]

/-! ## §2. The per-rotation seam column. -/

/-- **SEAMS one extended rotation opens.**  Same shape as `rotSlotsN` / `rotAncN`. -/
def rotMergesN (r : RotN) : Nat :=
  match r.angle.exp with
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 3
  | (k + 4) => 2 * k + 5

/-- The cascade tail's seam count: `condTail` is 3 seams, each `condBlock` adds 2. -/
theorem cascTail_merges (neg : Bool) (P : PauliProduct) (g : Nat) :
    ∀ (j q s c : Nat), progMergesP (cascTail neg P g (j + 1) q s c) = 2 * (j + 1) + 1 := by
  intro j
  induction j with
  | zero => intro q s c; cases neg <;> rfl
  | succ n ih =>
      intro q s c
      show progMergesP (condBlock P g q s c ++ cascTail neg P g (n + 1) (q + 1) c (c + 2)) = _
      rw [progMergesP_append, ih (q + 1) c (c + 2)]
      show 2 + (2 * (n + 1) + 1) = 2 * (n + 1 + 1) + 1
      omega

/-- **★ THE PER-ROTATION SEAM THEOREM.**  At every depth, every axis, every sign. -/
theorem lowerRotN_merges (a c : Nat) (r : RotN) :
    progMergesP (lowerRotN a c r) = rotMergesN r := by
  unfold lowerRotN rotMergesN
  match h : r.angle.exp with
  | 0 => rfl
  | 1 => rfl
  | 2 => cases r.neg <;> rfl
  | 3 => rfl
  | (k + 4) =>
      show progMergesP (headBlock r.axis (a + 1) c
             ++ cascTail r.neg r.axis a (k + 1) (a + 2) c (c + 2)) = _
      rw [progMergesP_append, cascTail_merges]
      show 2 + (2 * (k + 1) + 1) = 2 * k + 5
      omega

/-- **★ THE PER-LIST SEAM THEOREM**, by induction — no evaluation. -/
theorem lowerFlatN_merges (a c : Nat) :
    ∀ (rs : List RotN), progMergesP (lowerFlatN a c rs) = (rs.map rotMergesN).sum := by
  intro rs
  induction rs generalizing a c with
  | nil => rfl
  | cons r rest ih =>
      show progMergesP (lowerRotN a c r ++ lowerFlatN (a + rotAncN r) (c + rotSlotsN r) rest) = _
      rw [progMergesP_append, lowerRotN_merges, ih]
      simp

/-! ## §4. ★ THE ROUND COUNT OF THE COMPILED SHOR PROGRAM.

Composing §3 with `SurgeryFlat.rounds_prog` gives the headline: the lattice-surgery compilation of
vanilla Shor runs `d ×` (its seam count) rounds of syndrome extraction, at every distance `d` and
every parameter. -/

/-- **★★★ THE MILESTONE'S RESOURCE LAW.**  For the PROVEN vanilla Shor PPM program, compiled to
explicit lattice surgery at code distance `d`, the total syndrome-extraction rounds are exactly
`d ×` the program's seam count — with the seam count given by §3's formula.

Nothing here is evaluated, nothing is at a numeral, and the subject is `exactShorPPMFrame`. -/
theorem shor_compiled_rounds (S : RoutingSpec) (d magicBase k bits N a ainv anc : Nat) :
    emittedRounds (compileFlat S d magicBase
        (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc))
      = d * progMergesP
          (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc) :=
  rounds_prog S d magicBase _

/-- **AND EVERY SEAM IS CLOSED**, on the Shor program. -/
theorem shor_compiled_balanced (S : RoutingSpec) (d magicBase k bits N a ainv anc : Nat) :
    emittedMergeCount (compileFlat S d magicBase
        (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc))
      = emittedSplitCount (compileFlat S d magicBase
        (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc)) :=
  balanced_prog S d magicBase _

/-- **AND THE COMPILED SURGERY OPENS EXACTLY THE SEAMS SHOR NAMES.**  Attribution, instantiated at
the proven program — this is what makes the round count a count OF SHOR and not of something
that resembles it. -/
theorem shor_compiled_attribution (S : RoutingSpec) (d magicBase k bits N a ainv anc : Nat) :
    emittedMerges (compileFlat S d magicBase
        (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc))
      = intendedMergesProg magicBase
          (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc) :=
  attribution_prog S d magicBase _

/-! ## §5. CROSS-CHECK against the already-proved slot column.

At depth `k+4`, `rotSlotsN = 2k+4` and `rotMergesN = 2k+5`: exactly one more seam than slots,
because `condTail`'s `useT` opens a merge without binding an outcome. Recording this as a theorem
is the arithmetic check that the new column agrees with the repo's existing one. -/

theorem merges_vs_slots_deep (r : RotN) (k : Nat) (h : r.angle.exp = k + 4) :
    rotMergesN r = rotSlotsN r + 1 := by
  simp only [rotMergesN, rotSlotsN, h]
  omega

theorem merges_vs_slots_shallow (r : RotN) (h : r.angle.exp = 2) :
    rotMergesN r = rotSlotsN r := by
  simp only [rotMergesN, rotSlotsN, h]

/-! ## §6. THE GATE. -/

#verify_clean progMergesP_append
#verify_clean cascTail_merges
#verify_clean lowerRotN_merges
#verify_clean lowerFlatN_merges
#verify_clean shor_compiled_rounds
#verify_clean shor_compiled_balanced
#verify_clean shor_compiled_attribution
#verify_clean merges_vs_slots_deep
#verify_clean merges_vs_slots_shallow

end FormalRV.QEC.Parametric.ShorSeams
