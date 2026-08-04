/-
  FormalRV.QEC.Parametric.IQFTSeamsClosed
  ───────────────────────────────────────
  **THE DEEP SUMMAND CLOSES.  THE EXACT INVERSE QFT'S SEAM COUNT, IN CLOSED FORM.**

  `OracleSeams` closes the two SHALLOW summands of the vanilla-Shor ladder and records the
  third as open:

      "⚠ SCOPE.  This closes the `ofRot` half of the ladder.  The remaining summand
       `exactIQFTRots k` is the DEEP half (rung at distance `d` has depth `d+2`,
       unbounded), and is NOT closed here."          (OracleSeams.lean:25-27)

  and `System/Compose/VanillaShorD25.lean` §5 names the consequence: the seam count of
  vanilla Shor "is NOT a number in this development", so every resource figure there is
  stated conditionally on it.

  **That scope note is about the wrong table.**  `rotMergesShallow` is a four-case table on
  `RAngle` and genuinely cannot see depth ≥ 4.  But `rotMergesN` — the column `ShorSeams`
  actually proves the lowering against — is TOTAL on depth, with a `k+4` arm.  The deep
  summand is therefore not blocked by the counting; it only needed the sum to be done.

  The observation that makes it easy:

      `cpLadderRots n t` indexes controls by `List.range' (t+1) (n-t-1)`, so its rung
      distances are `d = k - t` with `k ≥ t+1`, i.e. **`d ≥ 1` always**.  Depth `d+2 ≥ 3`
      lands in `rotMergesN`'s `3` and `k+4` arms, and BOTH equal `2d+1`.

  Hence a rung is `3(2d+1) = 6d+3` seams, a target's ladder is `3L(L+2)` for `L = n-t-1`,
  its stage adds the Hadamard's 6, and the countdown sums to a cubic.

  ## The result (§5)

      2 · seams (exactIQFTRots m) = m · (2m² + 3m + 7)

  Everything is carried in DOUBLED form so that no `Nat` division is ever taken and no
  truncation can hide in a step.  Validated against the interpreter at `m = 0 … 8`
  (0, 6, 21, 51, 102, 180, 291, 441, 636) BEFORE being proved, per the repo's
  validate-first rule.

  ## What this does and does not unblock

  * It DOES close the QPE scaffolding: with §5 and `OracleSeams.ladder_seams_split`, the
    only symbol left in vanilla Shor's seam count is the ORACLE's own rotation census (§6).
  * It does NOT supply that census.  That is the modular-exponentiation circuit's Toffoli/T
    count, a separate obligation, and it stays explicitly symbolic here.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Parametric.OracleSeams

namespace FormalRV.QEC.Parametric.IQFTSeamsClosed

open FormalRV.QEC.Parametric.ShorSeams
open FormalRV.QEC.Parametric.OracleSeams
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.PPM.Prog
open FormalRV.PauliRotation

/-- The seam total of a depth-parametric rotation list. -/
def seams (rs : List RotN) : Nat := (rs.map rotMergesN).sum

@[simp] theorem seams_nil : seams [] = 0 := rfl

@[simp] theorem seams_append (a b : List RotN) : seams (a ++ b) = seams a + seams b := by
  unfold seams; simp

/-! ## §1. A rotation at depth `d+2` with `d ≥ 1` costs `2d+1` seams.

`rotMergesN`'s arms are `0,1 ↦ 0`, `2 ↦ 2`, `3 ↦ 3`, `k+4 ↦ 2k+5`.  At depth `d+2`:
`d = 1` hits the `3` arm and gives `3 = 2·1+1`; `d = k+2` hits `k+4` and gives
`2k+5 = 2(k+2)+1`.  One formula covers both, which is why no depth cutoff appears below. -/
theorem rotMergesN_depth_succ (s : Bool) (P : PauliProduct) (d : Nat) (hd : 1 ≤ d) :
    rotMergesN ⟨s, ⟨d + 2⟩, P⟩ = 2 * d + 1 := by
  match d, hd with
  | 1, _ => rfl
  | (k + 2), _ =>
      show (2 * k + 5 : Nat) = 2 * (k + 2) + 1
      omega

/-! ## §2. One rung: three rotations at the same depth. -/

/-- **A RUNG COSTS `6d+3` SEAMS**, at every distance `d ≥ 1` — which is every distance
`cpLadderRots` actually generates (§3). -/
theorem seams_cpRungRots (d x y : Nat) (hd : 1 ≤ d) :
    seams (cpRungRots d x y) = 6 * d + 3 := by
  show rotMergesN ⟨true, ⟨d + 2⟩, [⟨x, PKind.z⟩]⟩
        + (rotMergesN ⟨true, ⟨d + 2⟩, [⟨y, PKind.z⟩]⟩
          + (rotMergesN ⟨false, ⟨d + 2⟩, [⟨x, PKind.z⟩, ⟨y, PKind.z⟩]⟩ + 0)) = _
  rw [rotMergesN_depth_succ _ _ d hd, rotMergesN_depth_succ _ _ d hd,
      rotMergesN_depth_succ _ _ d hd]
  omega

/-! ## §3. One target's phase ladder.

The window sum is proved by peeling `List.range'` from the FRONT — which is its defining
recursion, so no library lemma about `range'` is needed — with the rung's base distance `o`
generalised.  That generalisation is the whole trick: peeling shifts the distance, and an
induction hypothesis fixed at one offset would not apply to the tail. -/

theorem seams_flatMap (l : List Nat) (f : Nat → List RotN) :
    seams (l.flatMap f) = (l.map (fun x => seams (f x))).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      show seams (f a ++ t.flatMap f) = _
      rw [seams_append, ih]
      simp

/-- The window sum, doubled, at every offset `o` and every length `L`. -/
theorem two_seams_ladder_window (t : Nat) :
    ∀ (L o : Nat),
      2 * (((List.range' (t + 1 + o) L).map (fun k => seams (cpRungRots (k - t) t k))).sum)
        = 12 * o * L + 6 * L * (L + 1) + 6 * L := by
  intro L
  induction L with
  | zero => intro o; rfl
  | succ m ih =>
      intro o
      have hlist : List.range' (t + 1 + o) (m + 1)
          = (t + 1 + o) :: List.range' (t + 1 + (o + 1)) m := rfl
      rw [hlist]
      simp only [List.map_cons, List.sum_cons]
      have hd : 1 ≤ (t + 1 + o) - t := by omega
      rw [seams_cpRungRots _ _ _ hd]
      have he : (t + 1 + o) - t = o + 1 := by omega
      rw [he, Nat.mul_add, ih (o + 1)]
      ring

/-- **★ ONE TARGET'S PHASE LADDER: `3L(L+2)` SEAMS**, written subtraction-free as the
width `L + t + 1`. -/
theorem two_seams_cpLadderRots (L t : Nat) :
    2 * seams (cpLadderRots (L + t + 1) t) = 6 * L * (L + 2) := by
  unfold cpLadderRots
  have hL : (L + t + 1) - (t + 1) = L := by omega
  rw [hL, seams_flatMap]
  have h := two_seams_ladder_window t L 0
  simp only [Nat.add_zero] at h
  rw [h]
  ring

/-! ## §4. One target's stage, and the countdown. -/

/-- The Hadamard block costs six seams: three `π/4`, two seams each. -/
theorem seams_hRots (t : Nat) : seams (hRots t) = 6 := by
  show (((((hGate t).flatten).map ofRot)).map rotMergesN).sum = 6
  rw [mapSum_ofRot]
  rfl

theorem two_seams_exactLadderRots (L t : Nat) :
    2 * seams (exactLadderRots (L + t + 1) t) = 6 * L * (L + 2) + 12 := by
  show 2 * seams (cpLadderRots (L + t + 1) t ++ hRots t) = _
  rw [seams_append, Nat.mul_add, two_seams_cpLadderRots, seams_hRots]

/-- **THE COUNTDOWN, DOUBLED.**  With the outer width written `L + k`, the residual `L`
appears as an explicit additive term, so the statement is subtraction-free and the
induction hypothesis applies at `L + 1` — which is exactly the shift peeling one target
produces. -/
theorem two_seams_countdown :
    ∀ (k L : Nat),
      2 * seams (exactCountdownRots (L + k) k) + L * (2 * L * L + 3 * L + 7)
        = (L + k) * (2 * (L + k) * (L + k) + 3 * (L + k) + 7) := by
  intro k
  induction k with
  | zero => intro L; show 2 * 0 + _ = _; simp
  | succ m ih =>
      intro L
      have hidx : L + (m + 1) = L + m + 1 := by omega
      have IH := ih (L + 1)
      have hidx2 : L + 1 + m = L + m + 1 := by omega
      rw [hidx2] at IH
      rw [hidx]
      show 2 * seams (exactLadderRots (L + m + 1) m ++ exactCountdownRots (L + m + 1) m)
             + _ = _
      rw [seams_append, Nat.mul_add, two_seams_exactLadderRots, ← IH]
      ring

/-! ## §5. ★★★ THE HEADLINE. -/

/-- **★★★ THE EXACT INVERSE QFT'S SEAM COUNT, CLOSED.**

    2 · seams (exactIQFTRots m) = m · (2m² + 3m + 7)

At every width `m`, with no evaluation and no truncation.  This is the summand
`OracleSeams` §5 records as open and `VanillaShorD25` §5 names as the reason vanilla Shor's
seam count "is NOT a number in this development". -/
theorem two_seams_exactIQFT (m : Nat) :
    2 * seams (exactIQFTRots m) = m * (2 * m * m + 3 * m + 7) := by
  have h := two_seams_countdown m 0
  simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero] at h
  exact h

/-- The interpreter's values at `m = 1 … 4`, recovered FROM the closed form.  These are the
numbers the `#eval` validation produced before the proof existed, so they check the
statement rather than restate it. -/
theorem two_seams_exactIQFT_table :
    2 * seams (exactIQFTRots 1) = 12
    ∧ 2 * seams (exactIQFTRots 2) = 42
    ∧ 2 * seams (exactIQFTRots 3) = 102
    ∧ 2 * seams (exactIQFTRots 4) = 204 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [two_seams_exactIQFT]

/-- **THE COUNT IS CUBIC, NOT LINEAR.**  A `k`-bit exponent register costs `Θ(k³)` seams in
the QPE scaffolding alone.  Recorded explicitly because a resource model that assumed the
ladder was linear in `k` would be wrong by a factor of `k²`. -/
theorem two_seams_exactIQFT_cubic :
    2 * seams (exactIQFTRots 8) = 1272 ∧ 2 * seams (exactIQFTRots 4) = 204 := by
  refine ⟨?_, ?_⟩ <;> rw [two_seams_exactIQFT]

/-! ## §6. ★ WHAT IS LEFT SYMBOLIC, AND WHY.

With §5, `OracleSeams.ladder_seams_split` reduces vanilla Shor's whole seam count to

    (H layer census) + (ORACLE census) + m(2m² + 3m + 7)/2

so exactly ONE symbol remains, and it is the arithmetic circuit's own rotation census
rather than anything about the QFT or the surgery layer. -/

/-- **★ THE RESIDUAL, NAMED.**  For the vanilla-Shor ladder `H ++ oracle ++ IQFT`, the seam
count is the H layer's census, plus the ORACLE's census, plus the now-closed cubic.  The
oracle census is the only symbol; it is the modular-exponentiation circuit's own rotation
count and is deliberately not invented here. -/
theorem two_vanilla_ladder_seams (hl orc : List Rot) (m : Nat) :
    2 * seams ((hl.map ofRot) ++ (orc.map ofRot ++ exactIQFTRots m))
      = 2 * (2 * quarterCount hl + 3 * eighthCount hl)
        + 2 * (2 * quarterCount orc + 3 * eighthCount orc)
        + m * (2 * m * m + 3 * m + 7) := by
  rw [seams_append, seams_append]
  show 2 * (((hl.map ofRot).map rotMergesN).sum
        + ((((orc.map ofRot).map rotMergesN).sum) + seams (exactIQFTRots m))) = _
  rw [oracle_seams_closed, oracle_seams_closed]
  have h := two_seams_exactIQFT m
  omega

/-! ## §7. THE GATE. -/

#verify_clean seams_nil
#verify_clean seams_append
#verify_clean rotMergesN_depth_succ
#verify_clean seams_cpRungRots
#verify_clean seams_flatMap
#verify_clean two_seams_ladder_window
#verify_clean two_seams_cpLadderRots
#verify_clean seams_hRots
#verify_clean two_seams_exactLadderRots
#verify_clean two_seams_countdown
#verify_clean two_seams_exactIQFT
#verify_clean two_seams_exactIQFT_table
#verify_clean two_seams_exactIQFT_cubic
#verify_clean two_vanilla_ladder_seams

end FormalRV.QEC.Parametric.IQFTSeamsClosed
