/-
  FormalRV.Descent.ExactQFTFull
  ─────────────────────────────
  **THE FULL (SWAP-INCLUSIVE) COMPILED INVERSE QFT: `denoteSeq m (exactIQFTRotsFull m)` IS
  `uc_eval (BaseUCom.QFTinv m)` TIMES ONE NONZERO SCALAR — WITH NO `revPerm`.**

  `ExactQFTInPPM.exactIQFTRots m` is the SWAP-FREE inverse QFT: the Hadamard + controlled-phase
  ladder with the final bit-reversal SWAP cascade deliberately omitted
  (`ExactQFTInPPM` §C: "`exactIQFTRots m` contains every ROTATION and every HADAMARD of the exact
  inverse QFT, and NO SWAPs").  Its headline therefore carries a residual permutation,

      exactIQFT_denote (m) (hm) :
        denoteSeq m (exactIQFTRots m)
          = (exactIQFTPhase m / (√2/2)^m) • (revPerm m * uc_eval (BaseUCom.QFTinv m))   -- ONE revPerm

  and that surviving `revPerm m` is a REAL DEFECT once the compiled program's oracle stage is
  calibrated for the FULL inverse QFT: the whole program then computes a bit-reversal-twisted QPE.
  `FamBridgeProof.bridge_iff_residual` / `no_scalar_repairs_the_insertion` show that no global
  scalar repairs it.

  This module removes it, by APPENDING the swap cascade to the rotation list.  Everything the fix
  needs already existed (`BitRevDict.bitRevG`, `Assembly.gateRots_denote_applyNat`,
  `Dictionary.revPerm_mul_self`); the one missing link — proved here in §3 — is that the cascade's
  Boolean action really IS bit reversal, i.e. `applyMat m (bitRevG m (m/2)) = revPerm m`.  That
  simultaneously closes the item `ExactQFTInPPM` §C listed as OPEN:

      "identifying `bitRevMat m m (m/2)` with `revPerm m` needs the left-nested/right-nested
       recursion bookkeeping that `DictionaryLeg`'s header already names as open, and it is NOT
       done here."

  It is now done, at every `n`, as `bitRevMat_eq_revPerm`.

  ## §A. THE ORDER — MEASURED FIRST, then proved (this is the likeliest way to reproduce the bug)

  `RotN.denoteSeq n (rs ++ ss) = denoteSeq n ss * denoteSeq n rs`: the FIRST list element is
  applied FIRST and sits RIGHTMOST in the matrix product.  The residual `revPerm m` in
  `exactIQFT_denote` is on the LEFT of `uc_eval (QFTinv m)`, so the cascade must be multiplied in
  on the LEFT, i.e. **APPENDED AT THE END OF THE LIST** (applied LAST).  Measured before proving,
  on the actual matrices, in `numpy` at `m = 1 … 6`:

      revPerm · Ladder = c · invDFT   TRUE  at every m (c = 1, |c − 1| < 1e-15)
      Ladder · revPerm = c · invDFT   FALSE at every m ≥ 2      ← the WRONG order
      Ladder          = c · invDFT   FALSE at every m ≥ 2      ← the defect itself

  and inside Lean, decidably, in §1: `gateRots (.seq g h) = gateRots g ++ gateRots h` together with
  `Gate.applyNat (.seq g h) f = applyNat h (applyNat g f)` on a NON-COMMUTING pair pins
  "first element applied first" without appealing to any docstring.

  ## §B. THE ACCEPTANCE TEST — the numbers, before and after

  Float model of the `m = 4`, `N = 15`, `a = 7` phase marginal (ord = 4, good set {0,4,8,12}),
  `#guard`ed in §1.3 and independently computed in `numpy`:

      IDEAL                       invDFT            support  4    mass(good) 1.0000
      OUR COMPILED SWAP-FREE LADDER  revPerm·invDFT  support  4    mass(good) 0.2500
      INPUT-SIDE residual         invDFT·revPerm     support 13    mass(good) 0.2500
      LADDER ++ CASCADE (THE FIX)    invDFT          support  4    mass(good) 1.0000

  and at `m = 8`, `a = 2` the input-side signature is support 193, mass 0.2500 (numpy).

  ⚠ **A CORRECTION TO THE DIAGNOSIS, worth recording.**  The lead's measured signature
  (support 13 at `m = 4`, support 193 at `m = 8`) is the INPUT-side placement `invDFT · revPerm`.
  The swap-free ladder's own denotation is the OUTPUT-side one: `exactIQFT_denote` puts `revPerm m`
  on the LEFT of `uc_eval (QFTinv m)`, and measured on the matrices, `Ladder = revPerm · invDFT`
  EXACTLY (and `Ladder ≠ invDFT · revPerm`, since `revPerm` and `invDFT` do NOT commute — checked,
  `m = 2 … 5`).  So the IQFT factor in isolation RELABELS outcomes (support stays 4) rather than
  smearing them; both placements lose exactly the same mass, 1.0000 → 0.2500, and both have
  `max |dP| = 0.25`.  Which of the two the FULL program exhibits depends on where the oracle
  stage's `revIndex` reversal lands relative to the IQFT factor — that is the program layer's
  business, not this file's.  **The fix is insensitive to the distinction**: after appending, the
  factor is EXACTLY `scalar • uc_eval (QFTinv m)`, with no `revPerm` on either side, so no residual
  can arise at either end.

  ## §C. ⚠ HONEST SCOPE — what this file does NOT say

  * **Ambient width `= m` only.**  Like `exactIQFT_denote`, the headline is at ambient width
    exactly `m`.  At ambient width `n > m` the cascade denotes the bit-reversal of the LOW `m`
    wires, which is NOT `revPerm n`; lifting the closed form to `n > m` is
    `WidthTransport`/`FamWidthTransport`'s job and is NOT done here.
  * **The scalar is NOT proved to have modulus 1.**  `exactIQFTFull_scalar_ne_zero` proves it is a
    unit of `ℂ`, which is what makes `uc_eval_QFTinv_eq_exactIQFTFull` a genuine inverse.  The
    Born-marginal reading of §B additionally wants `|scalar| = 1`; that is NOT proved here, and
    §1.3's Float model takes the ideal `invDFT` (scalar 1).  The `#guard`s of §1.3 are a FLOAT
    MODEL of the denotation, not the denotation: they validate WHICH matrix is the right target.
    The Lean statement that the target is reached is `exactIQFTFull_denote`, a theorem.
  * **No program-level claim.**  Nothing here rewrites `ExactShorPPM.exactQpeRotsN`, and no
    success-probability bound is re-derived.  §6 supplies exactly the side conditions
    (`AxisOK`, magic depth) a caller needs to substitute this list for `exactIQFTRots`.
  * **Not fault-tolerantly free.**  Inherited verbatim from `ExactQFTInPPM` §C: depth `≥ 4`
    rotations cost magic-state synthesis, a NAMED contract this file neither prices nor discharges.
    The cascade itself is Clifford (every rotation is `π/4`), so it adds `3` rotations per SWAP and
    NOTHING to the T-count of the ladder — `magicDepth_bitRevCascadeRots_le` is the syntactic
    statement of that, and it is not a cost model.
  * **`QFTinv` is not proved equal to `IQFT_matrix` here** (that is
    `SQIRPort.uc_eval_QFTinv_eq_IQFT_matrix`, a different theorem in a different file).
-/
import FormalRV.Descent.ExactShorPPM
import FormalRV.Descent.BitRevDict
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.ExactQFTFull

open FormalRV.PauliRotation
open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.RotN (denoteSeq denoteSeq_append denoteSeq_ofRot_map)
open FormalRV.Descent.Dictionary (revPerm revFin revPerm_apply revFin_testBit revPerm_mul_self)
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots exactIQFTPhase exactIQFT_denote
  exactIQFTPhase_ne_zero sqrt2_half_pow_ne_zero exactIQFT_magicDepth)
open FormalRV.Descent.BitRevDict (swapG bitRevG width_bitRevG opsOK_bitRevG applyMat_bitRevG)
open FormalRV.Descent.ExactShorPPM (AxisOK)
open Matrix

set_option maxHeartbeats 1000000

/-! ## §0. THE SYNTAX.

Defined before §1 so that §1 measures the actual objects. -/

/-- **THE SWAP CASCADE, AS ROTATIONS.**  `BitRevDict.bitRevG m (m/2)` is the cascade AS A `Gate`
(three CNOTs per SWAP, in the association `bitRevMat` uses); `gateRots` is the repo's Gate→rotation
compiler and `ofRot` the embedding into the depth-parametric IR.  Nothing new is built: every
rotation here is one of `cnotGate`'s three `π/4` rotations. -/
def bitRevCascadeRots (m : Nat) : List RotN := (gateRots (bitRevG m (m / 2))).map ofRot

/-- **★★★ THE FULL (SWAP-INCLUSIVE) EXACT INVERSE QFT ON `m` WIRES, AS A ROTATION LIST.**
The swap-free ladder FIRST, then the bit-reversal cascade — the order that cancels the `revPerm m`
of `exactIQFT_denote` (§A; the opposite order does NOT, measured). -/
def exactIQFTRotsFull (m : Nat) : List RotN := exactIQFTRots m ++ bitRevCascadeRots m

/-! ## §1. VALIDATION FIRST (before any proof).

Three groups: the ORDER convention (§1.1), the cascade's Boolean action (§1.2), and the
peaked-vs-smeared acceptance test in a Float model (§1.3). -/

/-! ### §1.1 THE ORDER CONVENTION, pinned decidably.

`gateRots (.seq g h) = gateRots g ++ gateRots h` (`GateBridge.lean:60`) and
`Gate.applyNat (.seq g h) f = applyNat h (applyNat g f)` (`Correctness.lean:195`).  On a
NON-COMMUTING pair the two orders give different answers, so "the first list element is applied
FIRST" is not a convention read off a docstring. -/
#guard Gate.applyNat (.seq (.X 0) (.CX 0 1)) (fun _ => false) 1 == true
#guard Gate.applyNat (.seq (.CX 0 1) (.X 0)) (fun _ => false) 1 == false
#guard gateRots (.seq (.X 0) (.CX 0 1)) == gateRots (.X 0) ++ gateRots (.CX 0 1)
/-! NEGATIVE CONTROL: the two orders are genuinely different rotation lists. -/
#guard gateRots (.seq (.X 0) (.CX 0 1)) != gateRots (.seq (.CX 0 1) (.X 0))

/-! ### §1.2 THE CASCADE'S BOOLEAN ACTION **IS** BIT REVERSAL.

Measured over ALL inputs at `m = 1 … 7`, on the actual `bitRevG`, before §3 proves it at every
`m`.  The odd widths (`1, 3, 5, 7`) are the ones that exercise the MIDDLE wire, which no swap
touches and where the invariant survives only because `m − 1 − p = p` there. -/
private def cascadeReversesAt (m : Nat) : Bool :=
  (List.range (2 ^ m)).all (fun x => (List.range m).all (fun p =>
    Gate.applyNat (bitRevG m (m / 2)) (fun b => x.testBit b) p == x.testBit (m - 1 - p)))

#guard cascadeReversesAt 1
#guard cascadeReversesAt 2
#guard cascadeReversesAt 3
#guard cascadeReversesAt 4
#guard cascadeReversesAt 5
#guard cascadeReversesAt 6
#guard cascadeReversesAt 7

/-! **NEGATIVE CONTROLS.**  (i) The IDENTITY gate does NOT reverse bits — so §1.2 is not passing
because the test is trivial.  (ii) A cascade STOPPED ONE SWAP SHORT does not reverse either — so
the `m/2` bound is the right one, not an off-by-one that happens to pass.  (iii) Running the
cascade for the WRONG width does not reverse. -/
private def gateReversesAt (m : Nat) (g : Gate) : Bool :=
  (List.range (2 ^ m)).all (fun x => (List.range m).all (fun p =>
    Gate.applyNat g (fun b => x.testBit b) p == x.testBit (m - 1 - p)))

#guard ! gateReversesAt 2 Gate.I
#guard ! gateReversesAt 4 Gate.I
#guard ! gateReversesAt 4 (bitRevG 4 (4 / 2 - 1))
#guard ! gateReversesAt 6 (bitRevG 6 (6 / 2 - 1))
#guard ! gateReversesAt 4 (bitRevG 3 (3 / 2))
#guard ! gateReversesAt 5 (bitRevG 4 (4 / 2))
/-! …and bit reversal is NOT the identity map from `m = 2` on, so the cascade is doing work: the
fix is not a no-op dressed up as one. -/
#guard (List.range 4).any (fun x => FormalRV.Framework.bitReverseVal 2 x != x)
#guard (List.range 16).any (fun x => FormalRV.Framework.bitReverseVal 4 x != x)

/-! ### §1.3 THE ACCEPTANCE TEST: the phase marginal, PEAKED vs SMEARED.

A **Float model** of the `m = 4`, `N = 15`, `a = 7` QPE phase marginal (ord = 4).  The state is
`(1/4) Σ_{x<16} |x⟩|7^x mod 15⟩`; the phase register is hit by `U[y,x] = (1/16)·ω^{ρ(y)·γ(x)}`,
`ω = e^{-2πi/16}`, and the marginal is `p(y) = Σ_w |Σ_{x : 7^x = w} U[y,x]|²`.  The three matrices
of §B are the three `(ρ, γ)` pairs — `revPerm · invDFT` is a ROW relabel (`ρ = bitReverseVal 4`),
`invDFT · revPerm` a COLUMN relabel (`γ = bitReverseVal 4`).

⚠ This is a FLOAT MODEL of the denotation (see §C), transcribed after the same computation was run
in `numpy`; it validates WHICH matrix is the right target.  That the fixed list HITS that target is
`exactIQFTFull_denote`, a theorem. -/
private def piF : Float := 3.14159265358979323846

/-- `ω^t = e^{-2πi t/16}` as a `(re, im)` pair. -/
private def w16 (t : Nat) : Float × Float :=
  let a : Float := -2.0 * piF * ((t % 16).toFloat) / 16.0
  (Float.cos a, Float.sin a)

/-- `7^x mod 15` — the modexp orbit, period 4. -/
private def orb (x : Nat) : Nat := 7 ^ x % 15

/-- `Σ_{x < 16, orb x = w} ω^{ρ(y)·γ(x)}`. -/
private def ampSum (rho gam : Nat → Nat) (y w : Nat) : Float × Float :=
  ((List.range 16).filter (fun x => orb x == w)).foldl
    (fun acc x => (acc.1 + (w16 (rho y * gam x)).1, acc.2 + (w16 (rho y * gam x)).2)) (0.0, 0.0)

/-- `p(y)`, with the `(1/16)²` pulled out of the amplitude sums. -/
private def probY (rho gam : Nat → Nat) (y : Nat) : Float :=
  (((List.range 15).map (fun w =>
      let c := ampSum rho gam y w; c.1 * c.1 + c.2 * c.2)).foldl (· + ·) 0.0) / 256.0

private def supportOf (rho gam : Nat → Nat) : Nat :=
  ((List.range 16).filter (fun y => probY rho gam y > 1e-9)).length

private def massGood (rho gam : Nat → Nat) : Float :=
  ([0, 4, 8, 12] : List Nat).foldl (fun acc y => acc + probY rho gam y) 0.0

private def totalMass (rho gam : Nat → Nat) : Float :=
  ((List.range 16).map (probY rho gam)).foldl (· + ·) 0.0

private def idN : Nat → Nat := fun x => x
private def brev4 : Nat → Nat := FormalRV.Framework.bitReverseVal 4

/-! **SANITY**: all three models are normalized, so a "lost mass" reading is meaningful. -/
#guard (totalMass idN idN - 1.0).abs < 1e-9
#guard (totalMass brev4 idN - 1.0).abs < 1e-9
#guard (totalMass idN brev4 - 1.0).abs < 1e-9

/-! **AFTER (the fix): PEAKED.**  `ladder ++ cascade` denotes `invDFT`: support 4, all the mass on
`{0,4,8,12}`. -/
#guard supportOf idN idN == 4
#guard (massGood idN idN - 1.0).abs < 1e-9

/-! **BEFORE (the defect), OUTPUT-side — what `exactIQFT_denote` literally states**
(`revPerm · invDFT`): support still 4, but only a QUARTER of the mass on the good set. -/
#guard supportOf brev4 idN == 4
#guard (massGood brev4 idN - 0.25).abs < 1e-9

/-! **BEFORE (the defect), INPUT-side — the lead's measured signature** (`invDFT · revPerm`):
support 13, mass 0.25.  Both placements lose the same mass; only the support distinguishes them
(§B). -/
#guard supportOf idN brev4 == 13
#guard (massGood idN brev4 - 0.25).abs < 1e-9

/-! **NEGATIVE CONTROL on the good set.**  The ADJACENT band `{1,5,9,13}` carries NO mass in the
ideal model, so `massGood = 1` is a statement about the RIGHT outcomes — a right count on a wrong
band cannot pass. -/
private def massBand (rho gam : Nat → Nat) (o : Nat) : Float :=
  ([0, 4, 8, 12] : List Nat).foldl (fun acc y => acc + probY rho gam (y + o)) 0.0
#guard massBand idN idN 1 < 1e-9
#guard massBand idN idN 2 < 1e-9
#guard massBand idN idN 3 < 1e-9
/-! …and the defect's mass really is somewhere ELSE, not merely missing: the two broken models are
normalized (above) yet put `0.75` outside the good set. -/
#guard (totalMass brev4 idN - massGood brev4 idN - 0.75).abs < 1e-9
#guard (totalMass idN brev4 - massGood idN brev4 - 0.75).abs < 1e-9

/-! ### §1.4 STRUCTURE of the fixed list: sizes and depths.

`3` rotations per CNOT, `3` CNOTs per SWAP, `m/2` SWAPs — so the cascade costs `9·(m/2)`
rotations and adds NOTHING above depth `2` (it is Clifford). -/
#guard (bitRevCascadeRots 1).length == 0
#guard (bitRevCascadeRots 2).length == 9
#guard (bitRevCascadeRots 4).length == 18
#guard (bitRevCascadeRots 5).length == 18
#guard (bitRevCascadeRots 8).length == 36
#guard (exactIQFTRotsFull 4).length == 30 + 18
#guard (exactIQFTRotsFull 8).length == 108 + 36

#guard magicDepth (bitRevCascadeRots 4) == 2
#guard magicDepth (bitRevCascadeRots 8) == 2
#guard magicDepth (exactIQFTRotsFull 2) == 3
#guard magicDepth (exactIQFTRotsFull 4) == 5
#guard magicDepth (exactIQFTRotsFull 8) == 9
/-! The cascade does NOT change the escape threshold (`ExactQFTInPPM.exactIQFT_in_RAngle_iff`):
`m ≤ 2` still converts into the four-angle IR, `m ≥ 3` still does not. -/
#guard (toRots? (exactIQFTRotsFull 2)).isSome == true
#guard (toRots? (exactIQFTRotsFull 3)).isSome == false
#guard (toRots? (exactIQFTRotsFull 4)).isSome == false

/-! ## §2. THE CASCADE'S BOOLEAN ACTION.

Everything in this section is about `Gate.applyNat`; no matrices yet. -/

/-- One CNOT, pointwise (`Gate.applyNat_CX` with `update` unfolded). -/
theorem cx_step (c t : Nat) (g : Nat → Bool) (p : Nat) :
    Gate.applyNat (Gate.CX c t) g p = if p = t then xor (g t) (g c) else g p := by
  rw [Gate.applyNat_CX, update_apply]

/-- **THE THREE-CNOT SWAP REALLY SWAPS.**  `BitRevDict.swapG a b` exchanges wires `a` and `b` and
touches nothing else. -/
theorem applyNat_swapG (a b : Nat) (hab : a ≠ b) (f : Nat → Bool) (p : Nat) :
    Gate.applyNat (swapG a b) f p
      = if p = a then f b else if p = b then f a else f p := by
  have hba : b ≠ a := Ne.symm hab
  show Gate.applyNat (Gate.CX a b)
      (Gate.applyNat (Gate.CX b a) (Gate.applyNat (Gate.CX a b) f)) p = _
  simp only [cx_step]
  by_cases hpa : p = a <;> by_cases hpb : p = b <;>
    simp only [hpa, hpb, hab, hba, if_true, if_false] <;>
    cases f a <;> cases f b <;> simp_all

/-- **THE CASCADE INVARIANT.**  After the first `i` swaps `(0,k−1), …, (i−1,k−i)`, exactly the
wires `p < i` and `k−i ≤ p < k` hold the reversed value `f (k−1−p)`; everything else is untouched.
Stated for every `i ≤ k/2`, which is what the induction needs — the endpoint `i = k/2` is
`applyNat_bitRevG_rev`. -/
theorem applyNat_bitRevG (k : Nat) (f : Nat → Bool) :
    ∀ i, i ≤ k / 2 → ∀ p,
      Gate.applyNat (bitRevG k i) f p
        = if p < i ∨ (k - i ≤ p ∧ p < k) then f (k - 1 - p) else f p := by
  intro i
  induction i with
  | zero =>
      intro _ p
      show f p = _
      rw [if_neg (by omega)]
  | succ i ih =>
      intro hi p
      have hne : i ≠ k - 1 - i := by omega
      have hA := ih (by omega) i
      have hB := ih (by omega) (k - 1 - i)
      rw [if_neg (show ¬ (i < i ∨ (k - i ≤ i ∧ i < k)) by omega)] at hA
      rw [if_neg (show ¬ (k - 1 - i < i ∨ (k - i ≤ k - 1 - i ∧ k - 1 - i < k)) by omega)] at hB
      show Gate.applyNat (swapG i (k - 1 - i)) (Gate.applyNat (bitRevG k i) f) p = _
      rw [applyNat_swapG i (k - 1 - i) hne _ p]
      by_cases hpi : p = i
      · rw [if_pos hpi, hB, if_pos (show p < i + 1 ∨ (k - (i + 1) ≤ p ∧ p < k) by omega)]
        congr 1
        omega
      · rw [if_neg hpi]
        by_cases hpj : p = k - 1 - i
        · rw [if_pos hpj, hA, if_pos (show p < i + 1 ∨ (k - (i + 1) ≤ p ∧ p < k) by omega)]
          congr 1
          omega
        · rw [if_neg hpj, ih (by omega) p]
          by_cases hc : p < i + 0 ∨ (k - i ≤ p ∧ p < k)
          · rw [if_pos (by omega : p < i ∨ (k - i ≤ p ∧ p < k)),
                if_pos (show p < i + 1 ∨ (k - (i + 1) ≤ p ∧ p < k) by omega)]
          · rw [if_neg (show ¬ (p < i ∨ (k - i ≤ p ∧ p < k)) by omega),
                if_neg (show ¬ (p < i + 1 ∨ (k - (i + 1) ≤ p ∧ p < k)) by omega)]

/-- **★★ THE FULL CASCADE REVERSES THE WIRES.**  `bitRevG n (n/2)` maps wire `p` to `f (n−1−p)`
for EVERY `p < n` — including the middle wire at odd `n`, which no swap touches and where
`n − 1 − p = p`.  (Measured at `n = 1 … 7` in §1.2.) -/
theorem applyNat_bitRevG_rev (n : Nat) (f : Nat → Bool) (p : Nat) (hp : p < n) :
    Gate.applyNat (bitRevG n (n / 2)) f p = f (n - 1 - p) := by
  rw [applyNat_bitRevG n f (n / 2) le_rfl p]
  by_cases hc : p < n / 2 ∨ (n - n / 2 ≤ p ∧ p < n)
  · rw [if_pos hc]
  · rw [if_neg hc]
    congr 1
    omega

/-! ## §3. THE CASCADE **IS** `revPerm` — closing `ExactQFTInPPM` §C's named-open item. -/

/-- **★★★ THE MISSING LINK.**  The cascade's permutation matrix in the rotation IR's own LSB
convention is EXACTLY the bit-reversal permutation `Dictionary.revPerm n` — no conjugation, no
scalar, no phase.  This is the matrix-level content of §2: wire reversal (`applyNat`) and index-bit
reversal (`revFin`) are the same permutation of basis states. -/
theorem applyMat_bitRevG_eq_revPerm (n : Nat) :
    applyMat n (bitRevG n (n / 2)) = revPerm n := by
  ext i j
  unfold applyMat
  rw [revPerm_apply]
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < n
    · rw [h b hb, applyNat_bitRevG_rev n _ b hb, revFin_testBit n j b hb]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le i.isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (revFin n j).isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · intro h b hb
    rw [h, applyNat_bitRevG_rev n _ b hb, revFin_testBit n j b hb]

/-- **★★ `bitRevMat n n (n/2) = revPerm n`.**  `ExactQFTInPPM` §C listed this identification as
OPEN ("needs the left-nested/right-nested recursion bookkeeping that `DictionaryLeg`'s header
already names as open, and it is NOT done here").  It is closed here, at every `n`, by routing
through `BitRevDict.applyMat_bitRevG` — the recursion bookkeeping is exactly what that theorem
already did, and §3's Boolean argument supplies the endpoint. -/
theorem bitRevMat_eq_revPerm (n : Nat) (hn : 0 < n) :
    FormalRV.PauliRotation.bitRevMat n n (n / 2) = revPerm n := by
  rw [← applyMat_bitRevG n n le_rfl hn (n / 2) le_rfl]
  exact applyMat_bitRevG_eq_revPerm n

/-! ## §4. THE CASCADE'S DENOTATION. -/

theorem opsOK_cascade (m : Nat) (hm : 0 < m) : opsOK (bitRevG m (m / 2)) = true :=
  opsOK_bitRevG m hm (m / 2) le_rfl

theorem width_cascade (m : Nat) (hm : 0 < m) :
    FormalRV.Resource.width (bitRevG m (m / 2)) ≤ m :=
  width_bitRevG m m le_rfl hm (m / 2) le_rfl

/-- **★★ THE CASCADE, AS ROTATIONS, DENOTES `revPerm m`** with the one explicit global phase
`gphase` the repo's Gate→rotation dictionary already carries. -/
theorem denoteSeq_bitRevCascadeRots (m : Nat) (hm : 0 < m) :
    denoteSeq m (bitRevCascadeRots m) = gphase (bitRevG m (m / 2)) • revPerm m := by
  rw [bitRevCascadeRots, denoteSeq_ofRot_map,
      gateRots_denote_applyNat m (bitRevG m (m / 2)) (opsOK_cascade m hm) (width_cascade m hm),
      applyMat_bitRevG_eq_revPerm m]

/-- `gphase` is a product of unit-modulus constants, hence never `0`. -/
theorem gphase_ne_zero : ∀ g : Gate, gphase g ≠ 0 := by
  intro g
  induction g with
  | I => exact one_ne_zero
  | X q => exact neg_ne_zero.mpr Complex.I_ne_zero
  | CX c t => exact Complex.exp_ne_zero _
  | CCX a b t => exact neg_ne_zero.mpr (Complex.exp_ne_zero _)
  | seq g h ihg ihh => exact mul_ne_zero ihg ihh

/-! ## §5. THE HEADLINE. -/

/-- The one scalar of the fixed program: the cascade's `gphase` times the ladder's own scalar. -/
noncomputable def exactIQFTFullPhase (m : Nat) : ℂ :=
  gphase (bitRevG m (m / 2)) * (exactIQFTPhase m / (Real.sqrt 2 / 2 : ℂ) ^ m)

/-- **NON-DEGENERACY.**  The scalar is a unit, so the headline and its solved-for-the-circuit form
are genuinely equivalent statements. -/
theorem exactIQFTFull_scalar_ne_zero (m : Nat) : exactIQFTFullPhase m ≠ 0 :=
  mul_ne_zero (gphase_ne_zero _)
    (div_ne_zero (exactIQFTPhase_ne_zero m) (sqrt2_half_pow_ne_zero m))

/-- **★★★★★ THE HEADLINE — THE FULL EXACT INVERSE QFT IN THE ROTATION IR, WITH NO `revPerm`.**

`exactIQFTRotsFull m` is the swap-free exact ladder `ExactQFTInPPM.exactIQFTRots m` FOLLOWED BY the
bit-reversal SWAP cascade, and its denotation is the repo's shipped inverse QFT
`uc_eval (BaseUCom.QFTinv m)` times ONE nonzero scalar — **no bit-reversal factor on either side**,
no ε, no dropped rung.

Contrast `ExactQFTInPPM.exactIQFT_denote`, whose right-hand side is
`scalar • (revPerm m * uc_eval (QFTinv m))`: that surviving `revPerm m` is the compiled program's
one-bit-reversal defect (§B), and it is gone here because the cascade contributes a SECOND
`revPerm m` (`denoteSeq_bitRevCascadeRots`) and `Dictionary.revPerm_mul_self` cancels the pair.

⚠ Ambient width `= m`, and the scalar is proved nonzero but NOT proved unit-modulus (§C). -/
theorem exactIQFTFull_denote (m : Nat) (hm : 0 < m) :
    denoteSeq m (exactIQFTRotsFull m)
      = exactIQFTFullPhase m • (uc_eval (BaseUCom.QFTinv m : BaseUCom m) : Square m) := by
  rw [exactIQFTRotsFull, denoteSeq_append, denoteSeq_bitRevCascadeRots m hm,
      exactIQFT_denote m hm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.mul_assoc, revPerm_mul_self, Matrix.one_mul, exactIQFTFullPhase]

/-- **★★★★ THE HEADLINE, SOLVED FOR THE CIRCUIT.**  The shipped inverse QFT IS the full compiled
rotation program (scaled) — the direction one wants when substituting the PPM object for the
circuit inside a larger proof.  **No `revPerm` appears**; contrast
`ExactQFTInPPM.uc_eval_QFTinv_eq_exactIQFT`, which must reinstate one. -/
theorem uc_eval_QFTinv_eq_exactIQFTFull (m : Nat) (hm : 0 < m) :
    (uc_eval (BaseUCom.QFTinv m : BaseUCom m) : Square m)
      = (exactIQFTFullPhase m)⁻¹ • denoteSeq m (exactIQFTRotsFull m) := by
  rw [exactIQFTFull_denote m hm, smul_smul, inv_mul_cancel₀ (exactIQFTFull_scalar_ne_zero m),
      one_smul]

/-- **★★ THE DIFFERENCE FROM THE SWAP-FREE OBJECT, EXPLICITLY.**  The two compiled lists differ by
exactly one `revPerm m`: appending the cascade multiplies the denotation by `revPerm m` (times the
cascade's phase).  This is the statement a caller should cite when justifying the swap of one list
for the other. -/
theorem exactIQFTFull_denote_eq_cascade_mul (m : Nat) (hm : 0 < m) :
    denoteSeq m (exactIQFTRotsFull m)
      = gphase (bitRevG m (m / 2)) • (revPerm m * denoteSeq m (exactIQFTRots m)) := by
  rw [exactIQFTRotsFull, denoteSeq_append, denoteSeq_bitRevCascadeRots m hm, Matrix.smul_mul]

/-! ## §6. WHAT THE PROGRAM NEEDS: side conditions and depth. -/

/-- **THE SIDE CONDITIONS.**  Every rotation of the fixed list is canonical, inside the register,
nonempty and `Z`/`X`-only — the `ExactShorPPM.AxisOK` predicate `exactQpeRotsN_axisOK` demands.
The ladder half is `ExactShorPPM.exactIQFTRots_axisOK`; the cascade half is
`ExactShorPPM.gateRots_axisOK` fed with §4's `opsOK`/`width` facts.  Nothing is `decide`d. -/
theorem exactIQFTRotsFull_axisOK (n m : Nat) (hm : m ≤ n) (hmpos : 0 < m) :
    ∀ r ∈ exactIQFTRotsFull m, AxisOK n r := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact FormalRV.Descent.ExactShorPPM.exactIQFTRots_axisOK n m hm r h
  · exact FormalRV.Descent.ExactShorPPM.gateRots_axisOK (bitRevG m (m / 2))
      (opsOK_cascade m hmpos) n (le_trans (width_cascade m hmpos) hm) r h

/-- Every rotation `gateRots` emits for an `X`/`CX`-only gate sits at exponent `≤ 2`: `cnotGate`'s
three rotations are all `π/4` (`GateDictionary.lean:68-71`) and `X`'s single one is `π/2`. -/
theorem magicDepth_gateRots_le_two : ∀ g : Gate,
    Gate.tcount g = 0 → magicDepth ((gateRots g).map ofRot) ≤ 2 := by
  intro g
  induction g with
  | I => intro _; simp [gateRots, magicDepth]
  | X q => intro _; simp [gateRots, magicDepth, ofRot, ofRAngle]
  | CX c t => intro _; simp [gateRots, magicDepth, ofRot, ofRAngle, cnotGate]
  | CCX a b t =>
      intro h
      rw [show Gate.tcount (Gate.CCX a b t) = 7 from rfl] at h
      omega
  | seq g h ihg ihh =>
      intro hz
      have hg : Gate.tcount g = 0 := by
        simp only [Gate.tcount] at hz; omega
      have hh : Gate.tcount h = 0 := by
        simp only [Gate.tcount] at hz; omega
      show magicDepth (((gateRots g) ++ (gateRots h)).map ofRot) ≤ 2
      rw [List.map_append, magicDepth_append]
      exact Nat.max_le.mpr ⟨ihg hg, ihh hh⟩

theorem tcount_swapG (a b : Nat) : Gate.tcount (swapG a b) = 0 := rfl

theorem tcount_bitRevG (k : Nat) : ∀ i, Gate.tcount (bitRevG k i) = 0 := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
      show Gate.tcount (bitRevG k i) + Gate.tcount (swapG i (k - 1 - i)) = 0
      rw [ih, tcount_swapG]

/-- **THE CASCADE IS CLIFFORD.**  Its magic depth is `≤ 2`, i.e. it adds nothing above the
Hadamard's own `π/4` level — so appending it cannot change the ladder's magic depth for `m ≥ 1`,
and in particular adds NO `π/8` (T) rotation.  (Measured `= 2` at `m = 4, 8` in §1.4.) -/
theorem magicDepth_bitRevCascadeRots_le (m : Nat) : magicDepth (bitRevCascadeRots m) ≤ 2 :=
  magicDepth_gateRots_le_two _ (tcount_bitRevG m (m / 2))

/-- **★★ THE DEPTH IS UNCHANGED.**  For `m ≥ 2` the FULL inverse QFT has the same rotation depth
`m + 1` as the swap-free one (`ExactQFTInPPM.exactIQFT_magicDepth`): the fix is free in depth.
(Measured at `m = 2, 4, 8` in §1.4.) -/
theorem exactIQFTRotsFull_magicDepth (m : Nat) (hm : 2 ≤ m) :
    magicDepth (exactIQFTRotsFull m) = m + 1 := by
  have h1 : magicDepth (bitRevCascadeRots m) ≤ 2 := magicDepth_bitRevCascadeRots_le m
  rw [exactIQFTRotsFull, magicDepth_append, exactIQFT_magicDepth m hm]
  omega

/-- The cascade's rotation count, exactly: `9` per swap pair, `m/2` pairs. -/
theorem length_bitRevCascadeRots (m : Nat) : (bitRevCascadeRots m).length = 9 * (m / 2) := by
  rw [bitRevCascadeRots, List.length_map]
  suffices h : ∀ i, (gateRots (bitRevG m i)).length = 9 * i from h (m / 2)
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
      show ((gateRots (bitRevG m i)) ++ (gateRots (swapG i (m - 1 - i)))).length = 9 * (i + 1)
      rw [List.length_append, ih]
      show 9 * i + 9 = 9 * (i + 1)
      omega

/-! ## §7. GATES. -/

#verify_clean FormalRV.Descent.ExactQFTFull.cx_step
#verify_clean FormalRV.Descent.ExactQFTFull.applyNat_swapG
#verify_clean FormalRV.Descent.ExactQFTFull.applyNat_bitRevG
#verify_clean FormalRV.Descent.ExactQFTFull.applyNat_bitRevG_rev
#verify_clean FormalRV.Descent.ExactQFTFull.applyMat_bitRevG_eq_revPerm
#verify_clean FormalRV.Descent.ExactQFTFull.bitRevMat_eq_revPerm
#verify_clean FormalRV.Descent.ExactQFTFull.opsOK_cascade
#verify_clean FormalRV.Descent.ExactQFTFull.width_cascade
#verify_clean FormalRV.Descent.ExactQFTFull.denoteSeq_bitRevCascadeRots
#verify_clean FormalRV.Descent.ExactQFTFull.gphase_ne_zero
#verify_clean FormalRV.Descent.ExactQFTFull.exactIQFTFull_scalar_ne_zero
#verify_clean FormalRV.Descent.ExactQFTFull.exactIQFTFull_denote
#verify_clean FormalRV.Descent.ExactQFTFull.uc_eval_QFTinv_eq_exactIQFTFull
#verify_clean FormalRV.Descent.ExactQFTFull.exactIQFTFull_denote_eq_cascade_mul
#verify_clean FormalRV.Descent.ExactQFTFull.exactIQFTRotsFull_axisOK
#verify_clean FormalRV.Descent.ExactQFTFull.magicDepth_gateRots_le_two
#verify_clean FormalRV.Descent.ExactQFTFull.tcount_swapG
#verify_clean FormalRV.Descent.ExactQFTFull.tcount_bitRevG
#verify_clean FormalRV.Descent.ExactQFTFull.magicDepth_bitRevCascadeRots_le
#verify_clean FormalRV.Descent.ExactQFTFull.exactIQFTRotsFull_magicDepth
#verify_clean FormalRV.Descent.ExactQFTFull.length_bitRevCascadeRots

end FormalRV.Descent.ExactQFTFull
