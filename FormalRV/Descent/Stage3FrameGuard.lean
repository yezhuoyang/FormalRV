/-
  FormalRV.Descent.Stage3FrameGuard
  ─────────────────────────────────
  **THE FRAME GUARD AS A PROPERTY OF THE (STAGE-3 ROTATION LIST, ORACLE GATE) PAIR.**

  ## §0.1 SURVEY — what already exists, and why it was not enough

  `FormalRV/Descent/FrameDiscipline.lean` (companion doc `FRAMES.md`) already carries the
  regression guard for the swap-free-inverse-QFT defect.  Its checker is

      FrameDiscipline.stageThreeFrameCorrect (f : StageFrame) (m : Nat) (rs : List RotN) : Bool

  and it is a good checker: `cascadeSide` reads a candidate stage-3 list against the repo's own
  `ExactQFTInPPM.exactIQFTRots` and `ExactQFTFull.bitRevCascadeRots`, it is fail-closed, and §2.3b
  pins the three real lists.  **Two structural facts stop it from firing on a new module:**

  1. **The FRAME IS AN ARGUMENT.**  `stageThreeFrameCorrect` asks "is `rs` correct IN THE FRAME YOU
     NAME".  The author supplies `StageFrame.widthM` or `StageFrame.program`.  A module that names
     neither is not checked at all, and a module that names the wrong one is checked against the
     wrong table.  The frame is not *derived* from anything the module builds.
  2. **THE ORACLE IS NOT AN INPUT.**  `FixedBridgeProof`'s repair does not live in stage 3: it is
     `framedOracleGate = famOracleGate ⨾ cascadeGate (k+1)`, i.e. the compensating cascade is
     composed onto the **stage-2 oracle gate**, leaving stage 3 the bare `exactIQFTRots (k+1)`.
     `stageThreeFrameCorrect StageFrame.program m (exactIQFTRots m)` is `false` — CORRECTLY, for a
     *bare* oracle, and MISLEADINGLY for the framed one, which is the pair the certified program
     actually runs.  A one-argument checker cannot tell those two apart, because the difference is
     not in its argument.

  Consequence, observed: `BandedC.lean` was written as a new module whose stage 3 is
  `bandedCRots (k+1) c` — a **swap-free** ladder — and no guard fired.  (`BandedC`'s own header now
  warns about this and `BandedFrame`/`FrameIdealDischarge` supply the framed oracle, so the tree is
  *correct*; what was missing is the mechanism that would have made it fail loudly.)

  ## §0.2 WHAT THIS FILE ADDS

  A decidable predicate on the PAIR `(Q, g)` — stage-3 rotation list, stage-2 oracle `Gate` — which
  are **exactly the two arguments of `StageParametric.qpeStages k m anc g Q`**.  Any module that
  builds a QPE stage spec has both in hand, so the guard has no missing input and no frame to
  choose: §3 *derives* the frame instead of consuming it.

  The content is one arithmetic fact (§2.4, `frameConsistent_iff_even_parity`):

  > **The pair is frame-consistent iff the TOTAL number of `revPerm` factors it carries is EVEN.**

  The swap-free ladder contributes ONE by itself (`ExactQFTInPPM.exactIQFT_denote`:
  `denoteSeq m (exactIQFTRots m) = c • (revPerm m * QFTinv)`).  Each compensating cascade — whether
  prepended to stage 3, appended to stage 3, or composed onto the oracle — contributes one more.
  So a bare swap-free stage 3 with a bare oracle carries `1`: ODD, uncompensated, **the historical
  defect**, and it is rejected at every width `≥ 2` without the caller naming a frame.

  ## §0.3 REUSE (nothing below re-derives an existing object)

  * `FrameDiscipline.FrameWord` / `wordTrivialAt` / `revIter` / `ladderWord` / `afterConj` /
    `StageFrame` — the word algebra and the two frames are taken verbatim.  §2.3 is the first
    *proof* that `wordTrivialAt` is exactly a parity test; `FrameDiscipline` only `#guard`s it at
    `m = 4, 5`.
  * `ExactQFTFull.bitRevCascadeRots` / `length_bitRevCascadeRots`, `ExactQFTInPPM.exactIQFTRots`,
    `ExactQFTFull.exactIQFTRotsFull`, `FixedBridgeProof.frameRots` / `cascadeGate` /
    `framedOracleGate`, `BitRevDict.bitRevG`, `BandedC.bandedCRots` /
    `bandedCRots_eq_exact_at_succ` / `countP_bandedCRots_mono`, `StageParametric.qpeStages`,
    `PauliRotation.gateRots`, `Framework.bitReverseVal_involutive` / `bitReverseVal_testBit`.
  * NO pre-existing file is edited.  `FormalRV.lean` is untouched.

  ## §0.4 WHAT THIS GUARD CANNOT CATCH — read before trusting it

  * **Width `m ≤ 1`.**  `bitRevCascadeRots 1 = []` and bit reversal at one wire IS the identity, so
    every pair passes.  `guard_is_vacuous_at_width_one` states this as a theorem rather than a
    caveat.  Every `#guard` and every parametric verdict below is at `2 ≤ m`.
  * **Amplitudes.**  This is an index/permutation-parity check, exactly like `FrameDiscipline` §1–2.
    A stage-3 list with the right swap parity and the WRONG ANGLES passes.  `BandedC`'s truncation
    error is a `norm` bound (`norm_bandedCRots_error`), not something a `Bool` can see.
  * **Stage 1 and stage 4.**  The H layer and the readout sweep are not inputs here.
  * **An oracle whose cascade is not the OUTERMOST `Gate.seq` right child.**
    `oracleCarriesCascade` inspects the AST head.  `oracleCarriesCascade_rots` proves the test is
    SOUND (`true` ⇒ the emitted rotation list really ends with `bitRevCascadeRots m`); it is not
    complete, and an incomplete answer is `false`, i.e. fail-closed into "uncompensated".
  * **An unrecognised stage-3 list is REJECTED, not certified** (`Verdict.unreadableStage3`).  The
    recognised cores are `exactIQFTRots m` and `bandedCRots m c` for `c ≤ m + 1`; a genuinely new
    stage-3 family must be added to `swapFreeCores` — deliberately, so that adding one is a visible
    edit rather than a silent pass.
  * **It does not prove the program correct.**  It refutes one specific class of composition error.
    The semantic chain is `FixedBridgeProof.frameSuccessProb_ge_kappa` and
    `FrameIdealDischarge.bandedFrame_success_ge_discharged`; nothing here is used by either.

  No `sorry`, no `axiom`, no `native_decide`, no `admit`, no `decide` tactic on a parametric goal.
-/
import FormalRV.Descent.FrameDiscipline
import FormalRV.Descent.BandedC
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.Stage3FrameGuard

open FormalRV.Framework
open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Descent
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots hRots cpLadderRots exactLadderRots
  exactCountdownRots)
open FormalRV.Descent.ExactQFTFull (bitRevCascadeRots exactIQFTRotsFull length_bitRevCascadeRots)
open FormalRV.Descent.BitRevDict (bitRevG swapG)
open FormalRV.Descent.BandedC (bandedCCountdownRots bandedCTargetRots bandedCLadderRots)
open FormalRV.Descent.FixedBridgeProof (frameRots cascadeGate framedOracleGate)
open FormalRV.Descent.BandedC (bandedCRots bandedCRots_eq_exact bandedCRots_eq_exact_at_succ
  countP_bandedCRots_mono)
open FormalRV.Descent.FrameDiscipline (FrameWord wordTrivialAt revIter ladderWord afterConj
  StageFrame)
open FormalRV.Descent.StageParametric (StageSpec qpeStages)

/-! ## §1. THE TWO HALVES OF THE PAIR.

`qpeStages k m anc g Q` puts `(gateRots g).map ofRot` in stage 2 and `Q` in stage 3.  Both anchors
below are `rfl`: the guard's inputs ARE the stage spec's fields, not a paraphrase of them. -/

/-- Stage 2 of `qpeStages`, as the rotation list the compiler actually emits. -/
def oracleRots (g : Gate) : List RotN := (gateRots g).map ofRot

/-- ANCHOR — the guard's oracle input is literally `StageSpec.oracle`. -/
theorem oracleRots_eq_stage2 (k m anc : Nat) (g : Gate) (Q : List RotN) :
    (qpeStages k m anc g Q).oracle = oracleRots g := rfl

/-- ANCHOR — the guard's stage-3 input is literally `StageSpec.meas`. -/
theorem stage3_eq_meas (k m anc : Nat) (g : Gate) (Q : List RotN) :
    (qpeStages k m anc g Q).meas = Q := rfl

/-! ### §1.1 The recognised SWAP-FREE stage-3 cores.

Deliberately a whitelist.  A stage-3 list outside it is reported `unreadableStage3` (§2.2), never
silently certified — so a new stage-3 family costs a visible edit here. -/

/-- The swap-free stage-3 lists this guard can read at width `m`: the exact ladder, and every
`BandedC` truncation of it.  (`bandedCRots m c = exactIQFTRots m` for `c ≥ m − 1`, so the range
`c ≤ m + 1` covers every distinct banded list.) -/
def swapFreeCores (m : Nat) : List (List RotN) :=
  exactIQFTRots m :: (List.range (m + 2)).map (fun c => bandedCRots m c)

/-- Is `rs` a recognised SWAP-FREE stage-3 list at width `m`? -/
def isSwapFreeCore (m : Nat) (rs : List RotN) : Bool :=
  (swapFreeCores m).any (fun b => rs == b)

/-- The compensating cascade's rotation count (`9` per swap pair). -/
def cascadeLen (m : Nat) : Nat := (bitRevCascadeRots m).length

/-- `rs` begins with the bit-reversal cascade — the PREPEND repair (`FixedBridgeProof.frameRots`).
The `isEmpty` guard is load-bearing: at `m ≤ 1` the cascade is `[]` and every list would "begin"
with it. -/
def startsWithCascade (m : Nat) (rs : List RotN) : Bool :=
  !(bitRevCascadeRots m).isEmpty && rs.take (cascadeLen m) == bitRevCascadeRots m

/-- `rs` ends with the bit-reversal cascade — the APPEND repair
(`ExactQFTFull.exactIQFTRotsFull`). -/
def endsWithCascade (m : Nat) (rs : List RotN) : Bool :=
  !(bitRevCascadeRots m).isEmpty
    && rs.drop (rs.length - cascadeLen m) == bitRevCascadeRots m

/-- **★ THE STAGE-3 READER.**  How many cascade factors the stage-3 list contributes, on the OUTPUT
side (append) and on the INPUT side (prepend) of the inverse-QFT factor.  `RotN.denoteSeq_append`
(`RotN.lean:162`) is the orientation: the FIRST list element is applied first, hence RIGHTMOST in the
matrix product, hence on the QFT's INPUT side.

**Fail-closed**: a list none of the three shapes matches is `none`. -/
def stage3Contrib (m : Nat) (rs : List RotN) : Option (Nat × Nat) :=
  if isSwapFreeCore m rs then some (0, 0)
  else if startsWithCascade m rs && isSwapFreeCore m (rs.drop (cascadeLen m)) then some (0, 1)
  else if endsWithCascade m rs && isSwapFreeCore m (rs.take (rs.length - cascadeLen m)) then
    some (1, 0)
  else none

/-- **★ THE ORACLE READER.**  Does the stage-2 gate carry the compensating cascade as its final
factor?  This is exactly the shape of `FixedBridgeProof.framedOracleGate`
(`= Gate.seq (famOracleGate …) (cascadeGate (k+1))`).

The test is on the `Gate` AST head, so it is CHEAP even on `famOracleGate` (which no evaluator can
unfold).  §4.1 proves it SOUND at the rotation level; it is not complete, and an incompleteness
reads as `false`, i.e. fail-closed into "uncompensated". -/
def oracleCarriesCascade (m : Nat) (g : Gate) : Bool :=
  match g with
  | .seq _ h => h == bitRevG m (m / 2)
  | _        => false

/-- The `FrameDiscipline.FrameWord` of the PAIR: the bare ladder's own `(out 1, in 0)`
(`ExactQFTInPPM.exactIQFT_denote`), plus stage 3's contributions, plus the oracle's — which lands on
the INPUT side because stage 2 runs BEFORE stage 3 and is therefore to the RIGHT of it in the matrix
product. -/
def pairWord (m : Nat) (Q : List RotN) (g : Gate) : Option FrameWord :=
  (stage3Contrib m Q).map (fun p =>
    ⟨ladderWord.outRev + p.1,
     ladderWord.inRev + p.2 + (if oracleCarriesCascade m g then 1 else 0)⟩)

/-! ## §2. THE GUARD. -/

/-- The guard's answer, with its REASON.  Reporting the reason is the whole point: this repo's
standing rule is that a negative control which fails for an unintended reason "passes" while testing
nothing (`negative-control-must-be-attributable`).  Every `#guard` in §3 pins the exact `Verdict`,
so a control that breaks the wrong clause is visible. -/
inductive Verdict
  /-- Frame-consistent, and THIS is the frame it is consistent in. -/
  | ok (f : StageFrame)
  /-- Fail-closed: stage 3 is not a shape this guard can read. -/
  | unreadableStage3
  /-- ★ THE HISTORICAL DEFECT: the swap-free ladder's `revPerm` is compensated NOWHERE. -/
  | uncompensated
  /-- Two compensating cascades — they cancel, and the residual `revPerm` is back. -/
  | overCompensated
deriving DecidableEq, Repr

/-- **★★★★ THE GUARD.**  Note there is NO frame argument: the frame is DERIVED. -/
def pairVerdict (m : Nat) (Q : List RotN) (g : Gate) : Verdict :=
  match pairWord m Q g with
  | none   => .unreadableStage3
  | some w =>
      if wordTrivialAt m w then .ok .widthM
      else if wordTrivialAt m (afterConj w) then .ok .program
      else if w.outRev + w.inRev ≤ 1 then .uncompensated
      else .overCompensated

/-- The `Bool` form, for `#guard`. -/
def frameConsistent (m : Nat) (Q : List RotN) (g : Gate) : Bool :=
  match pairVerdict m Q g with
  | .ok _ => true
  | _     => false

theorem frameConsistent_iff_ok (m : Nat) (Q : List RotN) (g : Gate) :
    frameConsistent m Q g = true ↔ ∃ f, pairVerdict m Q g = .ok f := by
  unfold frameConsistent
  cases h : pairVerdict m Q g with
  | ok f => exact ⟨fun _ => ⟨f, rfl⟩, fun _ => rfl⟩
  | unreadableStage3 => simp
  | uncompensated => simp
  | overCompensated => simp

/-! ## §2.3 ★★★★ `wordTrivialAt` IS EXACTLY A PARITY TEST.

`FrameDiscipline` `#guard`s its table at `m = 4` and `m = 5`.  Here is the reason it comes out that
way, at every width `≥ 2`, as a theorem: `revPerm` is an involution, so only the PARITY of the
factor count on each side can matter — and at `m ≥ 2` bit reversal is not the identity, so parity
really does matter.  This is what lets §2.4 replace the two-frame case split by one arithmetic
clause, and it is the first proof of the fact anywhere in the tree. -/

/-- Iterated bit reversal is the identity at EVEN exponents and one reversal at ODD ones, on the
whole index range.  (`Framework.bitReverseVal_involutive` is the only input.) -/
theorem revIter_eq (m x : Nat) (hx : x < 2 ^ m) :
    ∀ k, revIter m k x = if k % 2 = 0 then x else bitReverseVal m x
  | 0 => rfl
  | k + 1 => by
      have hstep : revIter m (k + 1) x = bitReverseVal m (revIter m k x) := rfl
      rw [hstep, revIter_eq m x hx k]
      rcases Nat.even_or_odd k with hk | hk
      · have h0 : k % 2 = 0 := Nat.even_iff.mp hk
        rw [if_pos h0, if_neg (by omega)]
      · have h1 : k % 2 = 1 := Nat.odd_iff.mp hk
        rw [if_neg (by omega), if_pos (by omega), bitReverseVal_involutive m x hx]

/-- **BIT REVERSAL IS NOT THE IDENTITY FROM WIDTH 2 ON**, witnessed at the index `1`: its bit `0` is
`1`'s bit `m − 1`, which is `0` once `m ≥ 2`.  (`FrameDiscipline.revFin_not_identity` is the same
fact at `m = 2` only, by `decide`; this is every width.) -/
theorem bitReverseVal_one_ne_one (m : Nat) (hm : 2 ≤ m) : bitReverseVal m 1 ≠ 1 := by
  intro h
  have h0 : (bitReverseVal m 1).testBit 0 = (1 : Nat).testBit (m - 1 - 0) :=
    bitReverseVal_testBit m 1 0 (by omega)
  rw [h] at h0
  have hone : (1 : Nat) < 2 ^ (m - 1 - 0) :=
    Nat.one_lt_two_pow (by omega)
  rw [Nat.testBit_lt_two_pow hone] at h0
  exact absurd h0 (by simp)

/-- The `revIter` sweep of `wordTrivialAt`, side by side, as a parity condition. -/
theorem revIter_all_iff (m : Nat) (hm : 2 ≤ m) (k : Nat) :
    ((List.range (2 ^ m)).all (fun x => revIter m k x == x)) = true ↔ k % 2 = 0 := by
  rw [List.all_eq_true]
  constructor
  · intro h
    by_contra hk
    have h1 : (1 : Nat) ∈ List.range (2 ^ m) :=
      List.mem_range.mpr (Nat.one_lt_two_pow (by omega))
    have h2 := h 1 h1
    rw [beq_iff_eq, revIter_eq m 1 (Nat.one_lt_two_pow (by omega)) k, if_neg hk] at h2
    exact bitReverseVal_one_ne_one m hm h2
  · intro hk x hx
    rw [beq_iff_eq, revIter_eq m x (List.mem_range.mp hx) k, if_pos hk]

/-- **★★★ `wordTrivialAt` IS "BOTH SIDES EVEN".**  At every width `≥ 2`. -/
theorem wordTrivialAt_iff (m : Nat) (hm : 2 ≤ m) (w : FrameWord) :
    wordTrivialAt m w = true ↔ (w.outRev % 2 = 0 ∧ w.inRev % 2 = 0) := by
  show ((List.range (2 ^ m)).all (fun x => revIter m w.outRev x == x)
      && (List.range (2 ^ m)).all (fun x => revIter m w.inRev x == x)) = true ↔ _
  rw [Bool.and_eq_true, revIter_all_iff m hm w.outRev, revIter_all_iff m hm w.inRev]

/-! ## §2.4 ★★★★★ THE GUARD IS A PARITY CHECK ON THE TOTAL `revPerm` COUNT.

This is the `valid_iff_clauseVec` of this file: an explicit, drift-proof characterisation of
`frameConsistent`, so that a control cannot pass for a reason other than the one it was written
for.  Add a branch to `pairVerdict` without extending §2.4 and these theorems stop elaborating. -/

/-- The total number of `revPerm` factors the pair carries: the swap-free ladder's own one, plus
every compensating cascade, wherever it sits. -/
def revCount (m : Nat) (Q : List RotN) (g : Gate) : Option Nat :=
  (pairWord m Q g).map (fun w => w.outRev + w.inRev)

/-- **★★★★★ FRAME-CONSISTENT ⟺ EVEN TOTAL BIT-REVERSAL PARITY.**  The two frames of
`FrameDiscipline` are the two even cases (`both even` = `widthM`, `both odd` = `program`); the
`widthM`/`program` distinction is *derived* from the pair, never named by the caller. -/
theorem frameConsistent_iff_even_parity (m : Nat) (hm : 2 ≤ m) (Q : List RotN) (g : Gate) :
    frameConsistent m Q g = true ↔ ∃ n, revCount m Q g = some n ∧ n % 2 = 0 := by
  unfold frameConsistent pairVerdict revCount
  cases hw : pairWord m Q g with
  | none => simp
  | some w =>
      dsimp only
      by_cases h1 : wordTrivialAt m w = true
      · obtain ⟨ho, hi⟩ := (wordTrivialAt_iff m hm w).mp h1
        rw [if_pos h1]
        exact ⟨fun _ => ⟨w.outRev + w.inRev, rfl, by omega⟩, fun _ => rfl⟩
      · rw [if_neg h1]
        have h1' : ¬ (w.outRev % 2 = 0 ∧ w.inRev % 2 = 0) :=
          fun hc => h1 ((wordTrivialAt_iff m hm w).mpr hc)
        by_cases h2 : wordTrivialAt m (afterConj w) = true
        · have h2' := (wordTrivialAt_iff m hm (afterConj w)).mp h2
          have ho : (w.outRev + 1) % 2 = 0 := h2'.1
          have hi : (w.inRev + 1) % 2 = 0 := h2'.2
          rw [if_pos h2]
          exact ⟨fun _ => ⟨w.outRev + w.inRev, rfl, by omega⟩, fun _ => rfl⟩
        · have h2' : ¬ ((w.outRev + 1) % 2 = 0 ∧ (w.inRev + 1) % 2 = 0) :=
            fun hc => h2 ((wordTrivialAt_iff m hm (afterConj w)).mpr hc)
          rw [if_neg h2]
          have hodd : (w.outRev + w.inRev) % 2 = 1 := by omega
          constructor
          · intro hc
            exfalso
            by_cases hle : w.outRev + w.inRev ≤ 1
            · rw [if_pos hle] at hc; simp at hc
            · rw [if_neg hle] at hc; simp at hc
          · rintro ⟨n, hn, hp⟩
            exfalso
            simp only [Option.map_some, Option.some.injEq] at hn
            omega

/-! ### §2.5 THE CLAUSE VECTOR — so a refutation is ATTRIBUTABLE.

Two clauses, in the order `pairVerdict` tests them.  `frameConsistent_iff_clauseVec` pins the vector
to the guard, so it cannot drift; `not_frameConsistent_of_false_mem` is the "one `false` entry
refutes" step. -/

/-- `frameConsistent` as a BOOLEAN VECTOR, one entry per clause.
* `C0` — stage 3 is a shape the reader can classify (fail-closed clause);
* `C1` — the total `revPerm` count is even (the parity clause). -/
def clauseVec (m : Nat) (Q : List RotN) (g : Gate) : List Bool :=
  [(stage3Contrib m Q).isSome, ((revCount m Q g).getD 1) % 2 == 0]

theorem frameConsistent_iff_clauseVec (m : Nat) (hm : 2 ≤ m) (Q : List RotN) (g : Gate) :
    frameConsistent m Q g = true ↔ ∀ b ∈ clauseVec m Q g, b = true := by
  rw [frameConsistent_iff_even_parity m hm Q g]
  unfold clauseVec revCount
  cases hw : pairWord m Q g with
  | none =>
      have hs : stage3Contrib m Q = none := by
        unfold pairWord at hw; cases h : stage3Contrib m Q with
        | none => rfl
        | some p => rw [h] at hw; exact absurd hw (by simp)
      simp [hs]
  | some w =>
      have hs : (stage3Contrib m Q).isSome = true := by
        unfold pairWord at hw; cases h : stage3Contrib m Q with
        | none => rw [h] at hw; exact absurd hw (by simp)
        | some p => rfl
      simp only [Option.map_some, Option.getD_some, hs, List.mem_cons, List.not_mem_nil]
      constructor
      · rintro ⟨n, hn, hp⟩
        rw [Option.some.injEq] at hn
        subst hn
        rintro b (rfl | rfl | h)
        · rfl
        · exact beq_iff_eq.mpr hp
        · exact absurd h (by simp)
      · intro h
        exact ⟨w.outRev + w.inRev, rfl, beq_iff_eq.mp (h _ (by simp))⟩

/-- ONE `false` ENTRY REFUTES THE GUARD. -/
theorem not_frameConsistent_of_false_mem (m : Nat) (hm : 2 ≤ m) (Q : List RotN) (g : Gate)
    (h : false ∈ clauseVec m Q g) : frameConsistent m Q g = false := by
  cases hf : frameConsistent m Q g with
  | false => rfl
  | true => exact absurd ((frameConsistent_iff_clauseVec m hm Q g).mp hf false h) (by simp)

/-! ## §3. ★★★★★ THE ATTRIBUTABLE GUARD TABLE.

Every line pins the EXACT `Verdict`, not merely `true`/`false`.  That is the repo's hard-won rule
(`negative-control-must-be-attributable`): a control that fails for an unintended reason reads as a
passing gate, and three guards in this tree certified the very defect they were written to catch.
With the reason pinned, a wrong control is visible.

### §3.0 THE TWO ORACLES, and the detector's own controls.

`bareToy` stands in for the arithmetic oracle: it is a `Gate.seq`, so the `.seq` arm of
`oracleCarriesCascade` — not the fallthrough — is what reports `false` on it.  `framedToy m` is the
SHAPE of `FixedBridgeProof.framedOracleGate`; §3.1 also runs the REAL `framedOracleGate`. -/

/-- A stand-in bare arithmetic oracle above the four phase wires. -/
def bareToy : Gate := .seq (.CX 0 5) (.CCX 0 1 6)

/-- The same oracle with the width-`m` compensating cascade composed on — the shape of
`FixedBridgeProof.framedOracleGate`. -/
def framedToy (m : Nat) : Gate := .seq bareToy (cascadeGate m)

/-- ANCHOR — `framedToy` really is the shape of the repo's framed gate (`rfl`). -/
theorem framedToy_shape (m : Nat) : framedToy m = Gate.seq bareToy (cascadeGate m) := rfl

/-- ANCHOR — and the repo's framed gate really is that shape (`rfl`, from
`FixedBridgeProof.framedOracleGate`). -/
theorem framedOracleGate_shape (k bits N a ainv : Nat) :
    framedOracleGate k bits N a ainv
      = Gate.seq (FormalRV.Descent.PPMSuccessFam.famOracleGate k bits N a ainv)
          (cascadeGate (k + 1)) := rfl

/-! The detector fires on the framed gate… -/
#guard oracleCarriesCascade 4 (framedToy 4)
/-! …on the REAL `framedOracleGate` at `k = 3` (phase width `m = k+1 = 4`)… -/
#guard oracleCarriesCascade 4 (framedOracleGate 3 5 15 7 13)
/-! …NOT on a bare `.seq` oracle (so the `false` comes from the CASCADE COMPARISON, not from the
match falling through)… -/
#guard ! oracleCarriesCascade 4 bareToy
/-! …NOT on a non-`.seq` oracle (the fallthrough arm)… -/
#guard ! oracleCarriesCascade 4 (Gate.CX 0 5)
/-! …★ and NOT at the WRONG WIDTH.  A cascade for a different phase register does not compensate
this one; without this control the detector would be "any trailing cascade will do". -/
#guard ! oracleCarriesCascade 5 (framedOracleGate 3 5 15 7 13)
#guard ! oracleCarriesCascade 5 (framedToy 4)
#guard ! oracleCarriesCascade 4 (framedToy 6)

/-! ### §3.1 ★★★★★ THE FIVE REQUIRED PAIRS, at `m = 4`. -/

/-! **1. THE HISTORICAL DEFECT** — swap-free `exactIQFTRots` with a BARE oracle.  REJECTED, and
rejected for the RIGHT reason: the ladder's `revPerm` is compensated nowhere. -/
#guard pairVerdict 4 (exactIQFTRots 4) bareToy == Verdict.uncompensated
#guard ! frameConsistent 4 (exactIQFTRots 4) bareToy

/-! **2. THE FIX** — the same stage 3 with `framedOracleGate`.  ACCEPTED, in the PROGRAM frame.
This is `FixedBridgeProof.exactShorPPMFrame` / `BandedFrame` / `FrameIdealDischarge`. -/
#guard pairVerdict 4 (exactIQFTRots 4) (framedOracleGate 3 5 15 7 13) == Verdict.ok StageFrame.program
#guard frameConsistent 4 (exactIQFTRots 4) (framedOracleGate 3 5 15 7 13)
#guard pairVerdict 4 (exactIQFTRots 4) (framedToy 4) == Verdict.ok StageFrame.program

/-! **3. `BandedC.bandedCRots` + BARE oracle** — the case the per-module guard did not see.
REJECTED, at a PROPER band (`c = 2 < m − 1`, so this is not the exact ladder in disguise). -/
#guard bandedCRots 4 2 != exactIQFTRots 4
#guard pairVerdict 4 (bandedCRots 4 2) bareToy == Verdict.uncompensated
#guard pairVerdict 4 (bandedCRots 4 1) bareToy == Verdict.uncompensated
#guard pairVerdict 4 (bandedCRots 4 0) bareToy == Verdict.uncompensated

/-! **4. `bandedCRots` + `framedOracleGate`** — this IS `BandedFrame.bandedFrameStages`.  ACCEPTED,
in the PROGRAM frame. -/
#guard pairVerdict 4 (bandedCRots 4 2) (framedOracleGate 3 5 15 7 13)
     == Verdict.ok StageFrame.program
#guard pairVerdict 4 (bandedCRots 4 0) (framedOracleGate 3 5 15 7 13)
     == Verdict.ok StageFrame.program
#guard frameConsistent 4 (bandedCRots 4 2) (framedOracleGate 3 5 15 7 13)

/-! **5. `ExactQFTFull.exactIQFTRotsFull` (swap-INCLUSIVE) + BARE oracle** — the APPEND repair,
which is `ExactShorPPMFixed.exactShorPPMFixed`.  ACCEPTED, in the ambient-width-`m` frame. -/
#guard pairVerdict 4 (exactIQFTRotsFull 4) bareToy == Verdict.ok StageFrame.widthM
#guard frameConsistent 4 (exactIQFTRotsFull 4) bareToy

/-! ### §3.2 ★★★★ THE CROSS TERMS — the controls the five required lines do NOT cover.

Each repair applied ON TOP OF the other is DOUBLE compensation, and the residual `revPerm` is back.
No pre-existing guard in this repo tests this: `FrameDiscipline` cannot, because the oracle is not
one of its arguments. -/
#guard pairVerdict 4 (exactIQFTRotsFull 4) (framedOracleGate 3 5 15 7 13)
     == Verdict.overCompensated
#guard pairVerdict 4 (frameRots 4) (framedOracleGate 3 5 15 7 13) == Verdict.overCompensated
#guard ! frameConsistent 4 (exactIQFTRotsFull 4) (framedToy 4)
#guard ! frameConsistent 4 (frameRots 4) (framedToy 4)

/-! `FixedBridgeProof.frameRots` (PREPEND, cascade in STAGE 3) with a BARE oracle is the SAME
composite as `exactIQFTRots` with the framed oracle — and the guard says so, in the same frame. -/
#guard pairVerdict 4 (frameRots 4) bareToy == Verdict.ok StageFrame.program
#guard pairVerdict 4 (frameRots 4) bareToy == pairVerdict 4 (exactIQFTRots 4) (framedToy 4)

/-! ### §3.3 FAIL-CLOSED — a stage-3 list the reader cannot classify is REJECTED. -/
#guard pairVerdict 4 (bitRevCascadeRots 4) bareToy == Verdict.unreadableStage3
#guard pairVerdict 4 ([] : List RotN) bareToy == Verdict.unreadableStage3
#guard pairVerdict 4 (exactIQFTRots 5) bareToy == Verdict.unreadableStage3
#guard pairVerdict 4 (exactIQFTRots 4 ++ exactIQFTRots 4) bareToy == Verdict.unreadableStage3
/-! …and being unreadable is NOT the same as being rejected on parity: the four `Verdict`s are
genuinely distinct answers. -/
#guard Verdict.unreadableStage3 != Verdict.uncompensated
#guard Verdict.uncompensated != Verdict.overCompensated
#guard Verdict.ok StageFrame.widthM != Verdict.ok StageFrame.program

/-! ### §3.4 THE SAME TABLE AT AN ODD WIDTH `m = 5` (the middle wire no swap touches). -/
#guard pairVerdict 5 (exactIQFTRots 5) (framedToy 5) == Verdict.ok StageFrame.program
#guard pairVerdict 5 (exactIQFTRots 5) bareToy == Verdict.uncompensated
#guard pairVerdict 5 (bandedCRots 5 2) bareToy == Verdict.uncompensated
#guard pairVerdict 5 (bandedCRots 5 2) (framedToy 5) == Verdict.ok StageFrame.program
#guard pairVerdict 5 (exactIQFTRotsFull 5) bareToy == Verdict.ok StageFrame.widthM
#guard pairVerdict 5 (exactIQFTRotsFull 5) (framedToy 5) == Verdict.overCompensated
#guard pairVerdict 5 (frameRots 5) bareToy == Verdict.ok StageFrame.program

/-! ### §3.5 ⚠ THE DEGENERATE WIDTHS, ON THE RECORD.

At `m ≤ 1` the cascade is empty and bit reversal IS the identity, so the guard cannot distinguish
anything.  §5.4 states this as a theorem; here it is measured, so nobody reads §3.1's `m = 4` lines
as covering every width. -/
#guard (bitRevCascadeRots 1).isEmpty
#guard (bitRevCascadeRots 0).isEmpty
#guard ! (bitRevCascadeRots 2).isEmpty
#guard pairVerdict 1 (exactIQFTRots 1) bareToy == Verdict.ok StageFrame.widthM
#guard pairVerdict 2 (exactIQFTRots 2) bareToy == Verdict.uncompensated

/-! ## §4. THE STRUCTURAL LEMMAS — the guard's readers, tied to the real objects. -/

/-! ### §4.1 The oracle reader is SOUND at the rotation level.

The test is on the `Gate` AST (that is what makes it cheap on `famOracleGate`); this is the theorem
that says a `true` answer is a fact about the ROTATIONS the compiler emits, which is what
`StageParametric.qpeStages` actually puts in stage 2. -/

theorem oracleCarriesCascade_rots (m : Nat) (g : Gate) (h : oracleCarriesCascade m g = true) :
    ∃ pre : List RotN, oracleRots g = pre ++ bitRevCascadeRots m := by
  cases g with
  | I => exact absurd h (by simp [oracleCarriesCascade])
  | X q => exact absurd h (by simp [oracleCarriesCascade])
  | CX c t => exact absurd h (by simp [oracleCarriesCascade])
  | CCX a b t => exact absurd h (by simp [oracleCarriesCascade])
  | seq a b =>
      have hb : b = bitRevG m (m / 2) := by
        have h' : (b == bitRevG m (m / 2)) = true := h
        exact eq_of_beq h'
      refine ⟨(gateRots a).map ofRot, ?_⟩
      show ((gateRots a ++ gateRots b).map ofRot) = _
      rw [List.map_append, hb]
      rfl

/-- **THE CERTIFIED FRAMED ORACLE CARRIES THE CASCADE**, at every parameter tuple.  Parametric — the
`#guard`s of §3.0 only see `k = 3`. -/
theorem framedOracleGate_carriesCascade (k bits N a ainv : Nat) :
    oracleCarriesCascade (k + 1) (framedOracleGate k bits N a ainv) = true := by
  show (cascadeGate (k + 1) == bitRevG (k + 1) ((k + 1) / 2)) = true
  exact beq_self_eq_true _

/-! ### §4.2 The stage-3 core reader, on the two real families. -/

theorem isSwapFreeCore_exactIQFTRots (m : Nat) : isSwapFreeCore m (exactIQFTRots m) = true := by
  unfold isSwapFreeCore
  refine List.any_eq_true.mpr ⟨exactIQFTRots m, ?_, beq_self_eq_true _⟩
  exact List.mem_cons_self

/-- **EVERY `BandedC` BAND IS READ**, at every `c` — including `c > m + 1`, where the banded ladder
IS the exact one (`bandedCRots_eq_exact`). -/
theorem isSwapFreeCore_bandedCRots (m c : Nat) : isSwapFreeCore m (bandedCRots m c) = true := by
  by_cases h : c < m + 2
  · unfold isSwapFreeCore
    refine List.any_eq_true.mpr ⟨bandedCRots m c, ?_, beq_self_eq_true _⟩
    refine List.mem_cons_of_mem _ ?_
    exact List.mem_map.mpr ⟨c, List.mem_range.mpr h, rfl⟩
  · rw [bandedCRots_eq_exact m c (by omega)]
    exact isSwapFreeCore_exactIQFTRots m

/-! ### §4.3 A recognised core carries NO cascade of its own. -/

theorem stage3Contrib_of_core (m : Nat) (rs : List RotN) (h : isSwapFreeCore m rs = true) :
    stage3Contrib m rs = some (0, 0) := by
  unfold stage3Contrib
  rw [if_pos h]

theorem pairWord_core_framed (m : Nat) (rs : List RotN) (g : Gate)
    (h : isSwapFreeCore m rs = true) (ho : oracleCarriesCascade m g = true) :
    pairWord m rs g = some ⟨1, 1⟩ := by
  unfold pairWord
  rw [stage3Contrib_of_core m rs h]
  simp [ho, ladderWord]

theorem pairWord_core_bare (m : Nat) (rs : List RotN) (g : Gate)
    (h : isSwapFreeCore m rs = true) (ho : oracleCarriesCascade m g = false) :
    pairWord m rs g = some ⟨1, 0⟩ := by
  unfold pairWord
  rw [stage3Contrib_of_core m rs h]
  simp [ho, ladderWord]

/-! ### §4.4 Two `wordTrivialAt` shorthands, from §2.3. -/

theorem wordTrivialAt_of_even (m : Nat) (hm : 2 ≤ m) (w : FrameWord)
    (ho : w.outRev % 2 = 0) (hi : w.inRev % 2 = 0) : wordTrivialAt m w = true :=
  (wordTrivialAt_iff m hm w).mpr ⟨ho, hi⟩

theorem wordTrivialAt_eq_false (m : Nat) (hm : 2 ≤ m) (w : FrameWord)
    (h : ¬ (w.outRev % 2 = 0 ∧ w.inRev % 2 = 0)) : wordTrivialAt m w = false := by
  cases hx : wordTrivialAt m w with
  | false => rfl
  | true => exact absurd ((wordTrivialAt_iff m hm w).mp hx) h

/-! ### §4.5 THE APPEND REPAIR IS READ AS AN APPEND — the two facts that need real work.

`stage3Contrib` tests `isSwapFreeCore` first and `startsWithCascade` second, so classifying
`ExactQFTFull.exactIQFTRotsFull m = exactIQFTRots m ++ bitRevCascadeRots m` as an APPEND requires
proving it is NOT a bare core (a LENGTH fact, §4.5.1) and does NOT begin with the cascade (a HEAD
fact, §4.5.2).  Neither is available anywhere in the tree. -/

/-! #### §4.5.1 Banding only DELETES, so no core is longer than the exact ladder. -/

theorem length_bandedCRots_le (m c : Nat) :
    (bandedCRots m c).length ≤ (exactIQFTRots m).length := by
  by_cases h : c ≤ m + 1
  · have hmono := countP_bandedCRots_mono (fun _ => true) m c (m + 1) h
    rw [bandedCRots_eq_exact_at_succ m] at hmono
    rwa [congrFun List.countP_true (bandedCRots m c),
      congrFun List.countP_true (exactIQFTRots m)] at hmono
  · rw [bandedCRots_eq_exact m c (by omega)]

theorem length_le_of_isSwapFreeCore (m : Nat) (rs : List RotN) (h : isSwapFreeCore m rs = true) :
    rs.length ≤ (exactIQFTRots m).length := by
  obtain ⟨b, hb, hrb⟩ := List.any_eq_true.mp h
  rw [eq_of_beq hrb]
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact Nat.le_refl _
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb'
    exact length_bandedCRots_le m c

/-- The cascade is nonempty from width `2` on — `9` rotations per swap pair
(`ExactQFTFull.length_bitRevCascadeRots`). -/
theorem cascadeLen_pos (m : Nat) (hm : 2 ≤ m) : 0 < cascadeLen m := by
  show 0 < (bitRevCascadeRots m).length
  rw [length_bitRevCascadeRots m]
  have : 1 ≤ m / 2 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by omega)
  omega

theorem cascade_ne_nil (m : Nat) (hm : 2 ≤ m) : bitRevCascadeRots m ≠ [] := by
  intro h
  have := cascadeLen_pos m hm
  rw [show cascadeLen m = (bitRevCascadeRots m).length from rfl, h] at this
  exact absurd this (by simp)

/-- **THE APPEND REPAIR IS NOT A CORE** — it is strictly longer than the exact ladder. -/
theorem isSwapFreeCore_exactIQFTRotsFull_eq_false (m : Nat) (hm : 2 ≤ m) :
    isSwapFreeCore m (exactIQFTRotsFull m) = false := by
  cases h : isSwapFreeCore m (exactIQFTRotsFull m) with
  | false => rfl
  | true =>
      have hlen := length_le_of_isSwapFreeCore m _ h
      rw [show exactIQFTRotsFull m = exactIQFTRots m ++ bitRevCascadeRots m from rfl,
        List.length_append] at hlen
      have := cascadeLen_pos m hm
      rw [show cascadeLen m = (bitRevCascadeRots m).length from rfl] at this
      omega

/-- …and neither is the PREPEND repair `FixedBridgeProof.frameRots`. -/
theorem isSwapFreeCore_frameRots_eq_false (m : Nat) (hm : 2 ≤ m) :
    isSwapFreeCore m (frameRots m) = false := by
  cases h : isSwapFreeCore m (frameRots m) with
  | false => rfl
  | true =>
      have hlen := length_le_of_isSwapFreeCore m _ h
      rw [show frameRots m = bitRevCascadeRots m ++ exactIQFTRots m from rfl,
        List.length_append] at hlen
      have := cascadeLen_pos m hm
      rw [show cascadeLen m = (bitRevCascadeRots m).length from rfl] at this
      omega

/-! #### §4.5.2 THE HEAD DISCRIMINATOR.

Every recognised core begins with the top target's HADAMARD — `GateDictionary.hGate`'s first
rotation, a SINGLE-qubit `Z` axis.  The cascade begins with a CNOT — `GateDictionary.cnotGate`'s
first rotation, a TWO-qubit `Z⊗X` axis (`mk2`).  So the axis width of the first rotation separates
them at every width `≥ 2`, and no core-headed list can be mistaken for a cascade-headed one. -/

/-- The number of qubits the FIRST rotation of a list acts on (`0` on the empty list). -/
def headAxisLen (rs : List RotN) : Nat :=
  match rs.head? with
  | none   => 0
  | some r => r.axis.length

theorem head?_take_succ (rs : List RotN) (n : Nat) : (rs.take (n + 1)).head? = rs.head? := by
  cases rs with
  | nil => rfl
  | cons a t => rfl

theorem headAxisLen_append_of_ne_nil (a b : List RotN) (h : a ≠ []) :
    headAxisLen (a ++ b) = headAxisLen a := by
  cases a with
  | nil => exact absurd rfl h
  | cons x t => rfl

/-- The exact ladder's top target contributes NO phase rungs (`range' m 0 = []`), so its stage opens
with the Hadamard. -/
theorem exactIQFTRots_succ (j : Nat) :
    exactIQFTRots (j + 1) = hRots j ++ exactCountdownRots (j + 1) j := by
  show exactLadderRots (j + 1) j ++ exactCountdownRots (j + 1) j = _
  have hcp : cpLadderRots (j + 1) j = [] := by
    show (List.range' (j + 1) ((j + 1) - (j + 1))).flatMap _ = []
    rw [Nat.sub_self]
    rfl
  show cpLadderRots (j + 1) j ++ hRots j ++ exactCountdownRots (j + 1) j = _
  rw [hcp]
  rfl

/-- The same for every band: banding deletes rungs and the top target had none. -/
theorem bandedCRots_succ (j c : Nat) :
    bandedCRots (j + 1) c = hRots j ++ bandedCCountdownRots (j + 1) c j := by
  show bandedCTargetRots (j + 1) j c ++ bandedCCountdownRots (j + 1) c j = _
  have hcp : bandedCLadderRots (j + 1) j c = [] := by
    show ((List.range' (j + 1) ((j + 1) - (j + 1))).filter _).flatMap _ = []
    rw [Nat.sub_self]
    rfl
  show bandedCLadderRots (j + 1) j c ++ hRots j ++ bandedCCountdownRots (j + 1) c j = _
  rw [hcp]
  rfl

theorem hRots_ne_nil (t : Nat) : hRots t ≠ [] := by
  intro h
  have h3 : (3 : Nat) = 0 := congrArg List.length h
  omega

theorem headAxisLen_hRots (t : Nat) : headAxisLen (hRots t) = 1 := rfl

theorem headAxisLen_exactIQFTRots (j : Nat) : headAxisLen (exactIQFTRots (j + 1)) = 1 := by
  rw [exactIQFTRots_succ j, headAxisLen_append_of_ne_nil _ _ (hRots_ne_nil j), headAxisLen_hRots]

theorem headAxisLen_bandedCRots (j c : Nat) : headAxisLen (bandedCRots (j + 1) c) = 1 := by
  rw [bandedCRots_succ j c, headAxisLen_append_of_ne_nil _ _ (hRots_ne_nil j), headAxisLen_hRots]

/-- **EVERY RECOGNISED CORE OPENS WITH A ONE-QUBIT AXIS.** -/
theorem headAxisLen_of_isSwapFreeCore (j : Nat) (rs : List RotN)
    (h : isSwapFreeCore (j + 1) rs = true) : headAxisLen rs = 1 := by
  obtain ⟨b, hb, hrb⟩ := List.any_eq_true.mp h
  rw [eq_of_beq hrb]
  rcases List.mem_cons.mp hb with rfl | hb'
  · exact headAxisLen_exactIQFTRots j
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb'
    exact headAxisLen_bandedCRots j c

/-- The cascade's first rotation is a CNOT's `Z⊗X`, hence a TWO-qubit axis, at every width `≥ 2`. -/
theorem gateRots_bitRevG_head? (m : Nat) :
    ∀ i, (gateRots (bitRevG m (i + 1))).head? = (gateRots (swapG 0 (m - 1))).head?
  | 0 => rfl
  | i + 1 => by
      show ((gateRots (bitRevG m (i + 1))) ++ gateRots (swapG (i + 1) (m - 1 - (i + 1)))).head? = _
      rw [List.head?_append, gateRots_bitRevG_head? m i]
      rfl

theorem headAxisLen_bitRevCascadeRots (m : Nat) (hm : 2 ≤ m) :
    headAxisLen (bitRevCascadeRots m) = 2 := by
  obtain ⟨i, hi⟩ : ∃ i, m / 2 = i + 1 := by
    refine ⟨m / 2 - 1, ?_⟩
    have : 1 ≤ m / 2 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by omega)
    omega
  show (match ((gateRots (bitRevG m (m / 2))).map ofRot).head? with
        | none => 0 | some r => r.axis.length) = 2
  rw [List.head?_map, hi, gateRots_bitRevG_head? m i]
  show ((mk2 0 PKind.z (m - 1) PKind.x).length) = 2
  unfold mk2
  split <;> rfl

/-- **★ A CORE-HEADED LIST CANNOT BE MISTAKEN FOR A CASCADE-HEADED ONE.** -/
theorem startsWithCascade_eq_false_of_headAxisLen_one (m : Nat) (hm : 2 ≤ m) (rs : List RotN)
    (h : headAxisLen rs = 1) : startsWithCascade m rs = false := by
  cases hs : startsWithCascade m rs with
  | false => rfl
  | true =>
      obtain ⟨_, htake⟩ := Bool.and_eq_true _ _ |>.mp hs
      obtain ⟨n, hn⟩ : ∃ n, cascadeLen m = n + 1 := ⟨cascadeLen m - 1, by
        have := cascadeLen_pos m hm; omega⟩
      have h2 : rs.take (cascadeLen m) = bitRevCascadeRots m := eq_of_beq htake
      have h3 : rs.head? = (bitRevCascadeRots m).head? := by
        rw [← h2, hn, head?_take_succ]
      have h4 : headAxisLen rs = headAxisLen (bitRevCascadeRots m) := by
        unfold headAxisLen; rw [h3]
      rw [h, headAxisLen_bitRevCascadeRots m hm] at h4
      exact absurd h4 (by omega)

/-! #### §4.5.3 THE APPEND CLASSIFICATION. -/

theorem endsWithCascade_exactIQFTRotsFull (m : Nat) (hm : 2 ≤ m) :
    endsWithCascade m (exactIQFTRotsFull m) = true := by
  have hlen : (exactIQFTRotsFull m).length - cascadeLen m = (exactIQFTRots m).length := by
    show ((exactIQFTRots m ++ bitRevCascadeRots m).length) - _ = _
    rw [List.length_append]
    show (exactIQFTRots m).length + (bitRevCascadeRots m).length - (bitRevCascadeRots m).length = _
    omega
  rw [endsWithCascade, hlen]
  have hd : (exactIQFTRotsFull m).drop (exactIQFTRots m).length = bitRevCascadeRots m := by
    show (exactIQFTRots m ++ bitRevCascadeRots m).drop (exactIQFTRots m).length = _
    exact List.drop_left
  rw [hd, beq_self_eq_true]
  simp [cascade_ne_nil m hm]

theorem take_exactIQFTRotsFull (m : Nat) :
    (exactIQFTRotsFull m).take ((exactIQFTRotsFull m).length - cascadeLen m) = exactIQFTRots m := by
  have hlen : (exactIQFTRotsFull m).length - cascadeLen m = (exactIQFTRots m).length := by
    show ((exactIQFTRots m ++ bitRevCascadeRots m).length) - _ = _
    rw [List.length_append]
    show (exactIQFTRots m).length + (bitRevCascadeRots m).length - (bitRevCascadeRots m).length = _
    omega
  rw [hlen]
  show (exactIQFTRots m ++ bitRevCascadeRots m).take (exactIQFTRots m).length = _
  exact List.take_left

/-- **★★★ THE APPEND REPAIR IS CLASSIFIED AS AN APPEND**, at every width `≥ 2`.  This is the fact
`FrameDiscipline`'s `cascadeSide` gets by `#guard` at `m = 4, 5` only. -/
theorem stage3Contrib_exactIQFTRotsFull (m : Nat) (hm : 2 ≤ m) :
    stage3Contrib m (exactIQFTRotsFull m) = some (1, 0) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hcore : isSwapFreeCore (j + 1) (exactIQFTRotsFull (j + 1)) = false :=
    isSwapFreeCore_exactIQFTRotsFull_eq_false (j + 1) hm
  have hhead : headAxisLen (exactIQFTRotsFull (j + 1)) = 1 := by
    rw [show exactIQFTRotsFull (j + 1) = exactIQFTRots (j + 1) ++ bitRevCascadeRots (j + 1) from rfl,
      exactIQFTRots_succ j, List.append_assoc,
      headAxisLen_append_of_ne_nil _ _ (hRots_ne_nil j), headAxisLen_hRots]
  have hstart : startsWithCascade (j + 1) (exactIQFTRotsFull (j + 1)) = false :=
    startsWithCascade_eq_false_of_headAxisLen_one (j + 1) hm _ hhead
  unfold stage3Contrib
  rw [if_neg (by rw [hcore]; simp), if_neg (by rw [hstart]; simp),
    if_pos (by rw [endsWithCascade_exactIQFTRotsFull (j + 1) hm, take_exactIQFTRotsFull (j + 1),
      isSwapFreeCore_exactIQFTRots (j + 1)]; rfl)]

/-! ## §5. ★★★★★ THE PARAMETRIC VERDICTS.

§3's table is decidable and concrete; this section is the same content at EVERY width `≥ 2`, every
band, and every oracle — which is what a guard "a new module cannot bypass" has to mean. -/

/-- **★★★★★ THE HISTORICAL DEFECT, REJECTED PARAMETRICALLY.**  ANY recognised swap-free stage 3 —
the exact ladder, any `BandedC` band, at any width `≥ 2` — paired with ANY oracle that does not
carry the compensating cascade is rejected, and rejected as `uncompensated`.

This is the general statement of the bug that survived 1410 gates.  Note it needs no frame argument
and no fact about the oracle beyond "it does not carry the cascade". -/
theorem swapFree_bare_uncompensated (m : Nat) (hm : 2 ≤ m) (rs : List RotN) (g : Gate)
    (h : isSwapFreeCore m rs = true) (ho : oracleCarriesCascade m g = false) :
    pairVerdict m rs g = Verdict.uncompensated := by
  unfold pairVerdict
  rw [pairWord_core_bare m rs g h ho]
  dsimp only
  rw [if_neg (by rw [wordTrivialAt_eq_false m hm ⟨1, 0⟩ (by simp)]; simp),
      if_neg (by rw [wordTrivialAt_eq_false m hm (afterConj ⟨1, 0⟩) (by simp [afterConj])]; simp),
      if_pos (by omega)]

/-- **★★★★★ THE CERTIFIED PAIR, ACCEPTED PARAMETRICALLY, IN THE PROGRAM FRAME.**  ANY recognised
swap-free stage 3 with ANY oracle carrying the cascade. -/
theorem swapFree_framed_ok (m : Nat) (hm : 2 ≤ m) (rs : List RotN) (g : Gate)
    (h : isSwapFreeCore m rs = true) (ho : oracleCarriesCascade m g = true) :
    pairVerdict m rs g = Verdict.ok StageFrame.program := by
  unfold pairVerdict
  rw [pairWord_core_framed m rs g h ho]
  dsimp only
  rw [if_neg (by rw [wordTrivialAt_eq_false m hm ⟨1, 1⟩ (by simp)]; simp),
      if_pos (wordTrivialAt_of_even m hm (afterConj ⟨1, 1⟩) (by rfl) (by rfl))]

/-! ### §5.1 THE CERTIFIED PROGRAMS, BY NAME. -/

/-- **`FixedBridgeProof.exactShorPPMFrame`'s pair passes.**  Stage 3 is the bare swap-free
`exactIQFTRots (k+1)`; the compensation is on the oracle.  `frameSuccessProb_ge_kappa` is about
exactly this pair. -/
theorem fixedBridge_pair_ok (k bits N a ainv : Nat) (hk : 1 ≤ k) :
    pairVerdict (k + 1) (exactIQFTRots (k + 1)) (framedOracleGate k bits N a ainv)
      = Verdict.ok StageFrame.program :=
  swapFree_framed_ok (k + 1) (by omega) _ _ (isSwapFreeCore_exactIQFTRots (k + 1))
    (framedOracleGate_carriesCascade k bits N a ainv)

/-- **`BandedFrame.bandedFrameStages`'s pair passes**, at EVERY band `c` — stated on the stage-3
field of the actual `StageParametric.qpeStages` spec that `BandedFrame` builds
(`bandedFrameStages k bits N a ainv anc c = qpeStages k (k+1) anc (framedOracleGate …)
(bandedCRots (k+1) c)`), so this is not a statement about a paraphrase. -/
theorem bandedFrame_pair_ok (k bits N a ainv anc c : Nat) (hk : 1 ≤ k) :
    pairVerdict (k + 1)
        (qpeStages k (k + 1) anc (framedOracleGate k bits N a ainv) (bandedCRots (k + 1) c)).meas
        (framedOracleGate k bits N a ainv)
      = Verdict.ok StageFrame.program :=
  swapFree_framed_ok (k + 1) (by omega) _ _ (isSwapFreeCore_bandedCRots (k + 1) c)
    (framedOracleGate_carriesCascade k bits N a ainv)

/-- **★ AND THE SAME BANDED STAGE 3 WITH THE *UNFRAMED* ORACLE IS REJECTED** — the counterfactual
`BandedC` would have produced, at every band and every width.  This is the guard firing on the
module that slipped past the per-module one. -/
theorem bandedC_bare_pair_rejected (k m anc c : Nat) (hk : 1 ≤ k) (g : Gate)
    (ho : oracleCarriesCascade (k + 1) g = false) :
    pairVerdict (k + 1) (qpeStages k m anc g (bandedCRots (k + 1) c)).meas g
      = Verdict.uncompensated :=
  swapFree_bare_uncompensated (k + 1) (by omega) _ _ (isSwapFreeCore_bandedCRots (k + 1) c) ho

/-- …and the two verdicts really are different answers, so `bandedFrame_pair_ok` and
`bandedC_bare_pair_rejected` are not two spellings of one fact. -/
theorem framed_and_bare_disagree (k bits N a ainv anc c : Nat) (hk : 1 ≤ k) (g : Gate)
    (ho : oracleCarriesCascade (k + 1) g = false) :
    pairVerdict (k + 1)
        (qpeStages k (k + 1) anc (framedOracleGate k bits N a ainv) (bandedCRots (k + 1) c)).meas
        (framedOracleGate k bits N a ainv)
      ≠ pairVerdict (k + 1) (qpeStages k (k + 1) anc g (bandedCRots (k + 1) c)).meas g := by
  rw [bandedFrame_pair_ok k bits N a ainv anc c hk,
      bandedC_bare_pair_rejected k (k + 1) anc c hk g ho]
  exact fun h => Verdict.noConfusion h

/-! ### §5.2 THE APPEND REPAIR — `ExactShorPPMFixed`'s pair, and its cross term. -/

/-- **★★★ THE APPEND REPAIR WITH A BARE ORACLE IS ACCEPTED, IN THE AMBIENT-WIDTH-`m` FRAME.**  This
is `ExactShorPPMFixed.exactShorPPMFixed`'s shape: stage 3 `exactIQFTRotsFull (k+1)`, oracle
uncomposed.  Parametric in the width AND in the oracle. -/
theorem appendRepair_bare_ok (m : Nat) (hm : 2 ≤ m) (g : Gate)
    (ho : oracleCarriesCascade m g = false) :
    pairVerdict m (exactIQFTRotsFull m) g = Verdict.ok StageFrame.widthM := by
  have hw : pairWord m (exactIQFTRotsFull m) g = some ⟨2, 0⟩ := by
    unfold pairWord
    rw [stage3Contrib_exactIQFTRotsFull m hm]
    simp [ho, ladderWord]
  unfold pairVerdict
  rw [hw]
  dsimp only
  rw [if_pos (wordTrivialAt_of_even m hm ⟨2, 0⟩ (by rfl) (by rfl))]

/-- **★ AND BOTH REPAIRS AT ONCE IS A DEFECT.**  Composing the cascade onto the oracle while stage 3
already appends it gives TWO factors, they cancel, and the residual `revPerm` is back.  No
pre-existing guard tests this — the oracle is not one of `FrameDiscipline`'s arguments. -/
theorem appendRepair_framed_overCompensated (m : Nat) (hm : 2 ≤ m) (g : Gate)
    (ho : oracleCarriesCascade m g = true) :
    pairVerdict m (exactIQFTRotsFull m) g = Verdict.overCompensated := by
  have hw : pairWord m (exactIQFTRotsFull m) g = some ⟨2, 1⟩ := by
    unfold pairWord
    rw [stage3Contrib_exactIQFTRotsFull m hm]
    simp [ho, ladderWord]
  unfold pairVerdict
  rw [hw]
  dsimp only
  rw [if_neg (by rw [wordTrivialAt_eq_false m hm ⟨2, 1⟩ (by simp)]; simp),
      if_neg (by rw [wordTrivialAt_eq_false m hm (afterConj ⟨2, 1⟩) (by simp [afterConj])]; simp),
      if_neg (by omega)]

/-! ### §5.2b THE PREPEND REPAIR — `FixedBridgeProof.frameRots` in STAGE 3, with a bare oracle.

The third shape, for completeness: `frameRots m = bitRevCascadeRots m ++ exactIQFTRots m` is the
SAME composite as a bare core with a framed oracle (`qpeRots_framed_eq_over`), and the guard gives
it the same verdict — which is the point of making the guard a property of the PAIR. -/

theorem stage3Contrib_frameRots (m : Nat) (hm : 2 ≤ m) :
    stage3Contrib m (frameRots m) = some (0, 1) := by
  have hstart : startsWithCascade m (frameRots m) = true := by
    unfold startsWithCascade
    rw [show (frameRots m).take (cascadeLen m) = bitRevCascadeRots m from List.take_left,
      beq_self_eq_true]
    simp [cascade_ne_nil m hm]
  have hdrop : (frameRots m).drop (cascadeLen m) = exactIQFTRots m := List.drop_left
  unfold stage3Contrib
  rw [if_neg (by rw [isSwapFreeCore_frameRots_eq_false m hm]; simp),
      if_pos (by rw [hstart, hdrop, isSwapFreeCore_exactIQFTRots m]; rfl)]

/-- **THE PREPEND REPAIR WITH A BARE ORACLE IS ACCEPTED, IN THE PROGRAM FRAME** — the same verdict
as the certified `exactIQFTRots` + `framedOracleGate` pair, as it must be. -/
theorem prependRepair_bare_ok (m : Nat) (hm : 2 ≤ m) (g : Gate)
    (ho : oracleCarriesCascade m g = false) :
    pairVerdict m (frameRots m) g = Verdict.ok StageFrame.program := by
  have hw : pairWord m (frameRots m) g = some ⟨1, 1⟩ := by
    unfold pairWord
    rw [stage3Contrib_frameRots m hm]
    simp [ho, ladderWord]
  unfold pairVerdict
  rw [hw]
  dsimp only
  rw [if_neg (by rw [wordTrivialAt_eq_false m hm ⟨1, 1⟩ (by simp)]; simp),
      if_pos (wordTrivialAt_of_even m hm (afterConj ⟨1, 1⟩) (by rfl) (by rfl))]

/-- …and the PREPEND repair PLUS a framed oracle is again double compensation. -/
theorem prependRepair_framed_overCompensated (m : Nat) (hm : 2 ≤ m) (g : Gate)
    (ho : oracleCarriesCascade m g = true) :
    pairVerdict m (frameRots m) g = Verdict.overCompensated := by
  have hw : pairWord m (frameRots m) g = some ⟨1, 2⟩ := by
    unfold pairWord
    rw [stage3Contrib_frameRots m hm]
    simp [ho, ladderWord]
  unfold pairVerdict
  rw [hw]
  dsimp only
  rw [if_neg (by rw [wordTrivialAt_eq_false m hm ⟨1, 2⟩ (by simp)]; simp),
      if_neg (by rw [wordTrivialAt_eq_false m hm (afterConj ⟨1, 2⟩) (by simp [afterConj])]; simp),
      if_neg (by omega)]

/-- **★★ THE TWO SPELLINGS OF THE SAME REPAIR AGREE**, at every width `≥ 2`: putting the cascade at
the FRONT of stage 3 and composing it onto the ORACLE give the same verdict in the same frame.  That
is exactly what a per-stage-3-only checker cannot say, because one of the two spellings does not
appear in its argument. -/
theorem prepend_and_framed_agree (m : Nat) (hm : 2 ≤ m) (gBare gFramed : Gate)
    (hb : oracleCarriesCascade m gBare = false) (hf : oracleCarriesCascade m gFramed = true) :
    pairVerdict m (frameRots m) gBare = pairVerdict m (exactIQFTRots m) gFramed := by
  rw [prependRepair_bare_ok m hm gBare hb,
    swapFree_framed_ok m hm _ _ (isSwapFreeCore_exactIQFTRots m) hf]

/-! ### §5.3 FAIL-CLOSED, PARAMETRICALLY.

That an unreadable stage 3 is REJECTED rather than certified is the property that makes the whitelist
safe.  Here it is at every width `≥ 2`, on the sharpest input: the cascade with no ladder at all,
which both `startsWithCascade` and `endsWithCascade` match. -/

theorem isSwapFreeCore_nil_eq_false (j : Nat) : isSwapFreeCore (j + 1) [] = false := by
  cases h : isSwapFreeCore (j + 1) ([] : List RotN) with
  | false => rfl
  | true => exact absurd (headAxisLen_of_isSwapFreeCore j [] h) (by simp [headAxisLen])

theorem isSwapFreeCore_bitRevCascadeRots_eq_false (j : Nat) (hm : 2 ≤ j + 1) :
    isSwapFreeCore (j + 1) (bitRevCascadeRots (j + 1)) = false := by
  cases h : isSwapFreeCore (j + 1) (bitRevCascadeRots (j + 1)) with
  | false => rfl
  | true =>
      have h1 := headAxisLen_of_isSwapFreeCore j _ h
      rw [headAxisLen_bitRevCascadeRots (j + 1) hm] at h1
      exact absurd h1 (by omega)

theorem stage3Contrib_cascade_alone (j : Nat) (hm : 2 ≤ j + 1) :
    stage3Contrib (j + 1) (bitRevCascadeRots (j + 1)) = none := by
  unfold stage3Contrib
  rw [if_neg (by rw [isSwapFreeCore_bitRevCascadeRots_eq_false j hm]; simp)]
  rw [if_neg (by
        rw [show (bitRevCascadeRots (j + 1)).drop (cascadeLen (j + 1)) = [] from
              List.drop_length, isSwapFreeCore_nil_eq_false j]
        simp)]
  rw [if_neg (by
        rw [show (bitRevCascadeRots (j + 1)).length - cascadeLen (j + 1) = 0 from by
              show _ - (bitRevCascadeRots (j + 1)).length = 0; omega,
          List.take_zero, isSwapFreeCore_nil_eq_false j]
        simp)]

theorem pairVerdict_of_stage3_none (m : Nat) (Q : List RotN) (g : Gate)
    (h : stage3Contrib m Q = none) : pairVerdict m Q g = Verdict.unreadableStage3 := by
  unfold pairVerdict pairWord
  rw [h]
  rfl

/-- **★★ FAIL-CLOSED AT EVERY WIDTH `≥ 2`.** -/
theorem cascade_alone_unreadable (j : Nat) (hm : 2 ≤ j + 1) (g : Gate) :
    pairVerdict (j + 1) (bitRevCascadeRots (j + 1)) g = Verdict.unreadableStage3 :=
  pairVerdict_of_stage3_none _ _ g (stage3Contrib_cascade_alone j hm)

/-! ## §6. ★★★★ NON-DEGENERACY, AND THE HONEST LIMITS — BOTH AS THEOREMS.

§6.1 refutes vacuity: every one of the guard's four answers is reached by a REAL object, so no
verdict is unreachable and no theorem of §5 is about an empty case.  §6.2–§6.3 state the two things
the guard provably CANNOT see, so neither is only a docstring claim. -/

/-! ### §6.1 ALL FOUR VERDICTS ARE REACHED, at one width, by repo objects.

Derived from §5 rather than by kernel evaluation, so this is the parametric machinery being
exercised — not a restatement of §3's `#guard`s. -/
theorem all_four_verdicts_reached :
    pairVerdict 4 (exactIQFTRots 4) (framedToy 4) = Verdict.ok StageFrame.program
    ∧ pairVerdict 4 (exactIQFTRotsFull 4) bareToy = Verdict.ok StageFrame.widthM
    ∧ pairVerdict 4 (exactIQFTRots 4) bareToy = Verdict.uncompensated
    ∧ pairVerdict 4 (exactIQFTRotsFull 4) (framedToy 4) = Verdict.overCompensated
    ∧ pairVerdict 4 (bitRevCascadeRots 4) bareToy = Verdict.unreadableStage3 :=
  ⟨swapFree_framed_ok 4 (by omega) _ _ (isSwapFreeCore_exactIQFTRots 4) rfl,
   appendRepair_bare_ok 4 (by omega) bareToy rfl,
   swapFree_bare_uncompensated 4 (by omega) _ _ (isSwapFreeCore_exactIQFTRots 4) rfl,
   appendRepair_framed_overCompensated 4 (by omega) (framedToy 4) rfl,
   cascade_alone_unreadable 3 (by omega) bareToy⟩

/-- ★ …and the four answers are pairwise distinct, so "all four reached" is four facts, not one. -/
theorem verdicts_pairwise_distinct :
    Verdict.ok StageFrame.program ≠ Verdict.ok StageFrame.widthM
    ∧ Verdict.ok StageFrame.widthM ≠ Verdict.uncompensated
    ∧ Verdict.uncompensated ≠ Verdict.overCompensated
    ∧ Verdict.overCompensated ≠ Verdict.unreadableStage3 :=
  ⟨by simp, by simp, by simp, by simp⟩

/-! ### §6.2 ⚠ THE GUARD IS BLIND BELOW WIDTH 2 — the honest floor. -/

/-- **THE HISTORICAL DEFECT IS *NOT* CAUGHT AT WIDTH 1**, because bit reversal on one wire IS the
identity.  Stated as a theorem so `2 ≤ m` in §5 is visibly load-bearing rather than decoration. -/
theorem guard_blind_at_width_one (g : Gate) (ho : oracleCarriesCascade 1 g = false) :
    pairVerdict 1 (exactIQFTRots 1) g = Verdict.ok StageFrame.widthM := by
  unfold pairVerdict
  rw [pairWord_core_bare 1 _ g (isSwapFreeCore_exactIQFTRots 1) ho]
  dsimp only
  rw [if_pos (show wordTrivialAt 1 ⟨1, 0⟩ = true from rfl)]

/-! ### §6.3 ⚠ THE GUARD IS BLIND TO THE BAND — it is a permutation check, not an accuracy check. -/

/-- Every band gets the SAME verdict, although the bands have genuinely different denotations
(`BandedC.norm_bandedCRots_error`, `BandedC.bandedCRots_ne_exact`).  So this guard is not, and must
not be mistaken for, an approximation-error check. -/
theorem guard_blind_to_band (m : Nat) (hm : 2 ≤ m) (g : Gate) (c c' : Nat) :
    pairVerdict m (bandedCRots m c) g = pairVerdict m (bandedCRots m c') g := by
  cases ho : oracleCarriesCascade m g with
  | true =>
      rw [swapFree_framed_ok m hm _ _ (isSwapFreeCore_bandedCRots m c) ho,
        swapFree_framed_ok m hm _ _ (isSwapFreeCore_bandedCRots m c') ho]
  | false =>
      rw [swapFree_bare_uncompensated m hm _ _ (isSwapFreeCore_bandedCRots m c) ho,
        swapFree_bare_uncompensated m hm _ _ (isSwapFreeCore_bandedCRots m c') ho]

/-! ## §7. THE VERIFIER GATES. -/

#verify_clean FormalRV.Descent.Stage3FrameGuard.oracleRots_eq_stage2
#verify_clean FormalRV.Descent.Stage3FrameGuard.stage3_eq_meas
#verify_clean FormalRV.Descent.Stage3FrameGuard.frameConsistent_iff_ok
#verify_clean FormalRV.Descent.Stage3FrameGuard.revIter_eq
#verify_clean FormalRV.Descent.Stage3FrameGuard.bitReverseVal_one_ne_one
#verify_clean FormalRV.Descent.Stage3FrameGuard.revIter_all_iff
#verify_clean FormalRV.Descent.Stage3FrameGuard.wordTrivialAt_iff
#verify_clean FormalRV.Descent.Stage3FrameGuard.frameConsistent_iff_even_parity
#verify_clean FormalRV.Descent.Stage3FrameGuard.frameConsistent_iff_clauseVec
#verify_clean FormalRV.Descent.Stage3FrameGuard.not_frameConsistent_of_false_mem
#verify_clean FormalRV.Descent.Stage3FrameGuard.framedToy_shape
#verify_clean FormalRV.Descent.Stage3FrameGuard.framedOracleGate_shape
#verify_clean FormalRV.Descent.Stage3FrameGuard.oracleCarriesCascade_rots
#verify_clean FormalRV.Descent.Stage3FrameGuard.framedOracleGate_carriesCascade
#verify_clean FormalRV.Descent.Stage3FrameGuard.isSwapFreeCore_exactIQFTRots
#verify_clean FormalRV.Descent.Stage3FrameGuard.isSwapFreeCore_bandedCRots
#verify_clean FormalRV.Descent.Stage3FrameGuard.stage3Contrib_of_core
#verify_clean FormalRV.Descent.Stage3FrameGuard.pairWord_core_framed
#verify_clean FormalRV.Descent.Stage3FrameGuard.pairWord_core_bare
#verify_clean FormalRV.Descent.Stage3FrameGuard.wordTrivialAt_of_even
#verify_clean FormalRV.Descent.Stage3FrameGuard.wordTrivialAt_eq_false
#verify_clean FormalRV.Descent.Stage3FrameGuard.length_bandedCRots_le
#verify_clean FormalRV.Descent.Stage3FrameGuard.length_le_of_isSwapFreeCore
#verify_clean FormalRV.Descent.Stage3FrameGuard.cascadeLen_pos
#verify_clean FormalRV.Descent.Stage3FrameGuard.cascade_ne_nil
#verify_clean FormalRV.Descent.Stage3FrameGuard.isSwapFreeCore_exactIQFTRotsFull_eq_false
#verify_clean FormalRV.Descent.Stage3FrameGuard.isSwapFreeCore_frameRots_eq_false
#verify_clean FormalRV.Descent.Stage3FrameGuard.head?_take_succ
#verify_clean FormalRV.Descent.Stage3FrameGuard.headAxisLen_append_of_ne_nil
#verify_clean FormalRV.Descent.Stage3FrameGuard.exactIQFTRots_succ
#verify_clean FormalRV.Descent.Stage3FrameGuard.bandedCRots_succ
#verify_clean FormalRV.Descent.Stage3FrameGuard.hRots_ne_nil
#verify_clean FormalRV.Descent.Stage3FrameGuard.headAxisLen_hRots
#verify_clean FormalRV.Descent.Stage3FrameGuard.headAxisLen_exactIQFTRots
#verify_clean FormalRV.Descent.Stage3FrameGuard.headAxisLen_bandedCRots
#verify_clean FormalRV.Descent.Stage3FrameGuard.headAxisLen_of_isSwapFreeCore
#verify_clean FormalRV.Descent.Stage3FrameGuard.gateRots_bitRevG_head?
#verify_clean FormalRV.Descent.Stage3FrameGuard.headAxisLen_bitRevCascadeRots
#verify_clean FormalRV.Descent.Stage3FrameGuard.startsWithCascade_eq_false_of_headAxisLen_one
#verify_clean FormalRV.Descent.Stage3FrameGuard.endsWithCascade_exactIQFTRotsFull
#verify_clean FormalRV.Descent.Stage3FrameGuard.take_exactIQFTRotsFull
#verify_clean FormalRV.Descent.Stage3FrameGuard.stage3Contrib_exactIQFTRotsFull
#verify_clean FormalRV.Descent.Stage3FrameGuard.swapFree_bare_uncompensated
#verify_clean FormalRV.Descent.Stage3FrameGuard.swapFree_framed_ok
#verify_clean FormalRV.Descent.Stage3FrameGuard.fixedBridge_pair_ok
#verify_clean FormalRV.Descent.Stage3FrameGuard.bandedFrame_pair_ok
#verify_clean FormalRV.Descent.Stage3FrameGuard.bandedC_bare_pair_rejected
#verify_clean FormalRV.Descent.Stage3FrameGuard.framed_and_bare_disagree
#verify_clean FormalRV.Descent.Stage3FrameGuard.appendRepair_bare_ok
#verify_clean FormalRV.Descent.Stage3FrameGuard.appendRepair_framed_overCompensated
#verify_clean FormalRV.Descent.Stage3FrameGuard.stage3Contrib_frameRots
#verify_clean FormalRV.Descent.Stage3FrameGuard.prependRepair_bare_ok
#verify_clean FormalRV.Descent.Stage3FrameGuard.prependRepair_framed_overCompensated
#verify_clean FormalRV.Descent.Stage3FrameGuard.prepend_and_framed_agree
#verify_clean FormalRV.Descent.Stage3FrameGuard.isSwapFreeCore_nil_eq_false
#verify_clean FormalRV.Descent.Stage3FrameGuard.isSwapFreeCore_bitRevCascadeRots_eq_false
#verify_clean FormalRV.Descent.Stage3FrameGuard.stage3Contrib_cascade_alone
#verify_clean FormalRV.Descent.Stage3FrameGuard.pairVerdict_of_stage3_none
#verify_clean FormalRV.Descent.Stage3FrameGuard.cascade_alone_unreadable
#verify_clean FormalRV.Descent.Stage3FrameGuard.all_four_verdicts_reached
#verify_clean FormalRV.Descent.Stage3FrameGuard.verdicts_pairwise_distinct
#verify_clean FormalRV.Descent.Stage3FrameGuard.guard_blind_at_width_one
#verify_clean FormalRV.Descent.Stage3FrameGuard.guard_blind_to_band

/-! ## §D1. ⚠ THE DETECTOR IS NOT PARITY-FAITHFUL — A PROVED LIMITATION, NOT A DOCSTRING.

An adversarial audit found a FALSE PASS in this guard, and this section states it as a theorem so it
cannot be lost. `oracleCarriesCascade` inspects only the RIGHTMOST factor of the oracle, so it reports
"carries the cascade" for an oracle carrying ANY number `>= 1` of trailing cascades. But `revPerm` is
an involution (`Dictionary.revPerm_mul_self`), so `n` trailing cascades contribute `n % 2` to the
frame word, not `1`.

Consequence, and it is the DANGEROUS direction: an oracle repaired TWICE is genuinely
`Verdict.uncompensated` — the two repairs cancel and the swap-free ladder's reversal is compensated
nowhere, which is EXACTLY the historical defect — yet `pairWord` adds 1 and the pair is certified
`Verdict.ok StageFrame.program`.

⚠ THIS CORRECTS TWO CLAIMS MADE ELSEWHERE IN THIS FILE:
  * §0.4's "an incomplete answer is false, fail-closed" is WRONG. The incompleteness is TWO-SIDED:
    there is a false PASS (above) as well as a false alarm (`exactIQFTRotsFull` + double cascade
    reports `overCompensated` when the true word is even, i.e. correct).
  * §5.2's "BOTH REPAIRS AT ONCE IS A DEFECT ... no pre-existing guard tests this" is only true when
    the two repairs land in DIFFERENT places (stage 3 + oracle). When both land on the ORACLE the
    guard silently certifies them.

WHAT WOULD CLOSE IT: replace the boolean by `trailingCascades m g % 2` throughout. That is sound in
the parametric theorems, but the concrete corollary `framedOracleGate_carriesCascade` then needs
`trailingCascades (k+1) (famOracleGate k bits N a ainv) = 0`, i.e. a TAIL LEMMA FOR `ctrlFold` —
`famOracleGate` is `(ctrlFold ...).1` and its last factor is not determined without one. No such lemma
exists in the repo (grep-checked). **That lemma is the named open item.** Until it exists, every
theorem below that concludes `Verdict.ok` from `oracleCarriesCascade _ g = true` is sound only for
oracles with an ODD number of trailing cascades, and this section is the statement of that gap.
-/

/-- The honest count the frame word actually needs: the length of the maximal run of trailing
bit-reversal cascades. -/
def trailingCascades (m : Nat) : Gate → Nat
  | .seq a h => if h == bitRevG m (m / 2) then trailingCascades m a + 1 else 0
  | _        => 0

/-- A doubly-repaired oracle has two more trailing cascades — hence the SAME parity as the bare one. -/
theorem trailingCascades_double (m : Nat) (g : Gate) :
    trailingCascades m (Gate.seq (Gate.seq g (bitRevG m (m / 2))) (bitRevG m (m / 2)))
      = trailingCascades m g + 2 := by
  show (if bitRevG m (m / 2) == bitRevG m (m / 2) then
          trailingCascades m (Gate.seq g (bitRevG m (m / 2))) + 1 else 0) = _
  rw [beq_self_eq_true, if_pos rfl]
  show (if bitRevG m (m / 2) == bitRevG m (m / 2) then trailingCascades m g + 1 else 0) + 1 = _
  rw [beq_self_eq_true, if_pos rfl]

/-- …but the DETECTOR still reports `true` on it. -/
theorem oracleCarriesCascade_double (m : Nat) (g : Gate) :
    oracleCarriesCascade m (Gate.seq (Gate.seq g (bitRevG m (m / 2))) (bitRevG m (m / 2))) = true := by
  show (bitRevG m (m / 2) == bitRevG m (m / 2)) = true
  rw [beq_self_eq_true]

/-- **★★★★ D1, AS A THEOREM.**  The term `pairWord` adds for the oracle is `1`, while the parity the
frame word actually needs is `0`.  So on a doubly-repaired oracle the guard's word is wrong by one,
in the direction that CERTIFIES the historical defect.

`Gate.X 0` stands for any oracle with no trailing cascade; the point is parametric in `m`. -/
theorem detector_disagrees_with_parity (m : Nat) :
    (if oracleCarriesCascade m
        (Gate.seq (Gate.seq (Gate.X 0) (bitRevG m (m / 2))) (bitRevG m (m / 2))) then 1 else 0) = 1
    ∧ trailingCascades m
        (Gate.seq (Gate.seq (Gate.X 0) (bitRevG m (m / 2))) (bitRevG m (m / 2))) % 2 = 0 := by
  refine ⟨by rw [oracleCarriesCascade_double]; rfl, ?_⟩
  rw [trailingCascades_double]
  show (trailingCascades m (Gate.X 0) + 2) % 2 = 0
  show (0 + 2) % 2 = 0
  rfl

/-- The gap is exactly "two or more trailing cascades": where `trailingCascades <= 1`, the detector
and the parity AGREE, so every theorem below is sound on that sector. -/
theorem detector_eq_parity_of_le_one (m : Nat) (g : Gate) (h : trailingCascades m g <= 1) :
    (if oracleCarriesCascade m g then 1 else 0) = trailingCascades m g % 2 := by
  cases g with
  | I => rfl
  | X q => rfl
  | CX c t => rfl
  | CCX a b t => rfl
  | seq a b =>
      show (if (b == bitRevG m (m / 2)) then 1 else 0) = _
      by_cases hb : (b == bitRevG m (m / 2)) = true
      · rw [if_pos hb]
        have ht : trailingCascades m (Gate.seq a b) = trailingCascades m a + 1 := by
          show (if b == bitRevG m (m / 2) then trailingCascades m a + 1 else 0) = _
          rw [if_pos hb]
        rw [ht] at h ⊢
        omega
      · rw [if_neg hb]
        have ht : trailingCascades m (Gate.seq a b) = 0 := by
          show (if b == bitRevG m (m / 2) then trailingCascades m a + 1 else 0) = _
          rw [if_neg hb]
        rw [ht]

#verify_clean FormalRV.Descent.Stage3FrameGuard.trailingCascades_double
#verify_clean FormalRV.Descent.Stage3FrameGuard.oracleCarriesCascade_double
#verify_clean FormalRV.Descent.Stage3FrameGuard.detector_disagrees_with_parity
#verify_clean FormalRV.Descent.Stage3FrameGuard.detector_eq_parity_of_le_one

end FormalRV.Descent.Stage3FrameGuard
