/-
  FormalRV.QEC.Parametric.OracleSeams
  ───────────────────────────────────
  **THE ORACLE'S SEAM COUNT, IN CLOSED FORM.**

  `ShorSeams.lowerFlatN_merges` reduces the compiled Shor program's seam count to
  `(rs.map rotMergesN).sum` over its rotation list.  For the ladder

      exactQpeRotsN k oracle = (hLayerRots k).map ofRot ++ (oracle.map ofRot ++ exactIQFTRots k)
                                                              (ExactShorPPM.lean:782-783)

  the first two summands are the `ofRot` IMAGE, and `ofRot` embeds the four-valued `RAngle`
  (`pi | piHalf | piQuarter | piEighth`, PauliRotation/Syntax.lean:44-45), so every rotation there
  has depth `≤ 3` (`ofRAngle_exp_le_three`, AngleDepth.lean:113).  Depth `≤ 3` is exactly where
  `rotMergesN` is a four-case table — so those summands collapse to an ARITHMETIC expression in two
  `countP`s over the rotation list.

  **Result (§3):** the H layer's and the ORACLE's seam contribution is

      2 · #{π/4 rotations} + 3 · #{π/8 rotations}

  with no evaluation, at every parameter.  The `π/8` count is the oracle's T count, so this says:
  every T costs three seams, every `π/4` costs two, everything else is free.

  ⚠ SCOPE.  This closes the `ofRot` half of the ladder.  The remaining summand `exactIQFTRots k` is
  the DEEP half (rung at distance `d` has depth `d+2`, unbounded), and is NOT closed here — it needs
  a length/depth census of the exact-QFT ladder, which is a separate obligation.
-/
import FormalRV.QEC.Parametric.ShorSeams

namespace FormalRV.QEC.Parametric.OracleSeams

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.ShorSeams
open FormalRV.PauliRotation
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.ExactShorPPM

/-! ## §1. Seams of a SHALLOW rotation — a four-case table on the angle. -/

/-- Seams one four-valued rotation opens.  `π` and `π/2` are Clifford (frame-only, no surgery);
`π/4` is the two-merge teleport block; `π/8` is the three-merge T block. -/
def rotMergesShallow (r : Rot) : Nat :=
  match r.angle with
  | .pi => 0
  | .piHalf => 0
  | .piQuarter => 2
  | .piEighth => 3

/-- **THE EMBEDDING AGREES.**  A rotation lowered through `ofRot` opens exactly the seams its
four-valued angle dictates — so the deep column `rotMergesN` restricts to the shallow table. -/
theorem rotMergesN_ofRot (r : Rot) : rotMergesN (ofRot r) = rotMergesShallow r := by
  cases h : r.angle <;> simp [rotMergesN, rotMergesShallow, ofRot, ofRAngle, h]

/-! ## §2. Summing over a shallow list. -/

/-- Seams of an `ofRot`-image list, in terms of the shallow table. -/
theorem mapSum_ofRot (rs : List Rot) :
    ((rs.map ofRot).map rotMergesN).sum = (rs.map rotMergesShallow).sum := by
  induction rs with
  | nil => rfl
  | cons r t ih =>
      simp only [List.map_cons, List.sum_cons, rotMergesN_ofRot, ih]

/-! ## §3. ★ THE CLOSED FORM.

Two `countP`s decide the whole shallow contribution. -/

/-- `π/4` rotations. -/
def quarterCount (rs : List Rot) : Nat := rs.countP (fun r => r.angle == RAngle.piQuarter)

/-- `π/8` rotations — the T count of the rotation list. -/
def eighthCount (rs : List Rot) : Nat := rs.countP (fun r => r.angle == RAngle.piEighth)

/-- **★★ THE ORACLE SEAM FORMULA.**  Every `π/8` (T) rotation costs three lattice-surgery seams,
every `π/4` costs two, and `π`/`π/2` are free.  Arithmetic, at every rotation list. -/
theorem shallow_seams_closed (rs : List Rot) :
    (rs.map rotMergesShallow).sum = 2 * quarterCount rs + 3 * eighthCount rs := by
  induction rs with
  | nil => rfl
  | cons r t ih =>
      cases h : r.angle <;>
        simp only [List.map_cons, List.sum_cons, quarterCount, eighthCount, List.countP_cons,
                   rotMergesShallow, h, ih] <;>
        simp only [quarterCount, eighthCount] at ih <;>
        simp <;> omega

/-- **★★ AND THEREFORE, FOR ANY ORACLE GATE.**  The seam count contributed by an oracle's rotation
list, in closed form — no evaluation, at every gate. -/
theorem oracle_seams_closed (rs : List Rot) :
    ((rs.map ofRot).map rotMergesN).sum = 2 * quarterCount rs + 3 * eighthCount rs := by
  rw [mapSum_ofRot, shallow_seams_closed]

/-! ## §4. ★ THE LADDER SPLITS.

`exactQpeRotsN` is `H-layer ++ oracle ++ IQFT`, so the seam total splits into two closed summands
and one open one. -/

/-- **THE SPLIT.**  Stated over the ladder's SHAPE — `shallow ++ (shallow ++ deep)` — which is
exactly `exactQpeRotsN k oracle = (hLayerRots k).map ofRot ++ (oracle.map ofRot ++ exactIQFTRots k)`
(ExactShorPPM.lean:782-783).  Both shallow summands are closed by §3; only the deep one is left
symbolic.  Generic in the three lists, so it applies to any oracle and any QFT ladder. -/
theorem ladder_seams_split (hl orc : List Rot) (deep : List RotN) :
    (((hl.map ofRot) ++ (orc.map ofRot ++ deep)).map rotMergesN).sum
      = (2 * quarterCount hl + 3 * eighthCount hl)
        + ((2 * quarterCount orc + 3 * eighthCount orc) + (deep.map rotMergesN).sum) := by
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append,
      oracle_seams_closed, oracle_seams_closed]

/-! ## §5. ★★★ THE FULLY CLIFFORD+T PROGRAM CLOSES COMPLETELY.

The one open summand in §4 was `exactIQFTRots k` — and it is open for a REASON that is a property of
the program, not of the counting: the EXACT inverse QFT contains rotations of unbounded depth
(`cpRungRots d` is at angle `π/2^(d+2)`), which are NOT Clifford+T.  `RAngle`'s four values ARE the
Clifford+T alphabet (`π`, `π/2`, `π/4` = S, `π/8` = T), so a depth-`≥ 4` rotation is by definition
not decomposed.  The repo pins this with its own negative control:

    #guard (toRots? (exactIQFTRots 3)).isSome == false            -- exact ladder: NOT Clifford+T
    #guard (toRots? ((aqft2Rots 3).map ofRot)).isSome == true     -- banded ladder: IS Clifford+T
    #guard ((aqft2Rots 3).map ofRot).countP (fun r => decide (4 ≤ r.angle.exp)) == 0
                                                            (ExactShorPPM.lean:301-302, :311)

So the BANDED (approximate-QFT) program — every rotation synthesized to Clifford+T — has all THREE
ladder summands in the `ofRot` image, and §3 closes each.  Nothing is left symbolic. -/

/-- **★★★ THE CLIFFORD+T LADDER'S SEAM COUNT IS FULLY CLOSED.**  When the QFT ladder is the banded
one (`aqft2Rots`, no rotation deeper than `π/8`), all three summands are shallow and the whole
count is arithmetic in two `countP`s — no evaluation, at every parameter and every oracle. -/
theorem cliffordT_ladder_seams_closed (hl orc aq : List Rot) :
    (((hl.map ofRot) ++ (orc.map ofRot ++ aq.map ofRot)).map rotMergesN).sum
      = 2 * (quarterCount hl + quarterCount orc + quarterCount aq)
        + 3 * (eighthCount hl + eighthCount orc + eighthCount aq) := by
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append,
      oracle_seams_closed, oracle_seams_closed, oracle_seams_closed]
  omega

/-- **THE CRITERION, MADE EXPLICIT.**  A rotation list is fully costed by the shallow table exactly
when it has no undecomposed (depth-`≥ 4`) rotation.  Every list in the `ofRot` image satisfies this
by construction — which is what "all programs must be explicit Clifford+T" buys. -/
theorem ofRot_image_has_no_deep (rs : List Rot) :
    (rs.map ofRot).countP (fun r => decide (4 ≤ r.angle.exp)) = 0 := by
  induction rs with
  | nil => rfl
  | cons r t ih =>
      cases h : r.angle <;>
        simp [List.countP_cons, ofRot, ofRAngle, h, ih]

/-! ## §6. Sanity: the table is not constant.

A seam column indifferent to the angle would make §3 vacuous. -/

theorem shallow_table_separates (P : PauliProduct) :
    rotMergesShallow ⟨false, RAngle.piEighth, P⟩ = 3
      ∧ rotMergesShallow ⟨false, RAngle.piQuarter, P⟩ = 2
      ∧ rotMergesShallow ⟨false, RAngle.piHalf, P⟩ = 0
      ∧ rotMergesShallow ⟨false, RAngle.pi, P⟩ = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A T rotation costs strictly more seams than a `π/4`, which costs strictly more than a Clifford
one — the ordering a cost model must respect. -/
theorem seam_cost_strictly_ordered (P : PauliProduct) :
    rotMergesShallow ⟨false, RAngle.piHalf, P⟩
        < rotMergesShallow ⟨false, RAngle.piQuarter, P⟩
      ∧ rotMergesShallow ⟨false, RAngle.piQuarter, P⟩
        < rotMergesShallow ⟨false, RAngle.piEighth, P⟩ := by
  refine ⟨?_, ?_⟩ <;> simp [rotMergesShallow]

/-! ## §7. THE GATE. -/

#verify_clean rotMergesN_ofRot
#verify_clean mapSum_ofRot
#verify_clean shallow_seams_closed
#verify_clean oracle_seams_closed
#verify_clean ladder_seams_split
#verify_clean cliffordT_ladder_seams_closed
#verify_clean ofRot_image_has_no_deep
#verify_clean shallow_table_separates
#verify_clean seam_cost_strictly_ordered

end FormalRV.QEC.Parametric.OracleSeams
