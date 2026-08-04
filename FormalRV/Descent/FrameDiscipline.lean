/-
  FormalRV.Descent.FrameDiscipline
  ────────────────────────────────
  **PER-STAGE FRAME-CONSISTENCY GUARDS, AND THE FIVE MISSING TRANSLATION LEMMAS.**

  Companion document: `FormalRV/Descent/FRAMES.md` — the canonical inventory, which states for every
  index/marginal spelling in the pipeline which frame it is in (MSB/LSB, HIGH/LOW block) and names
  the ONE translation lemma for each boundary, with `file:line`.  This file is the ENFORCEMENT: each
  row of that inventory becomes a decidable `#guard` at toy width, so that a frame mismatch fails
  **at the stage that introduced it**.

  ## §0.1 WHY — the defect this file exists to prevent recurring

  The swap-free inverse QFT survived **1410 gates** because every stage theorem was TRUE IN ITS OWN
  FRAME: pairwise correct, jointly inconsistent.  There were FOUR spellings of one index
  (`ApproxTransfer.jointIdx`, `kron_vec_combine`, `revPerm`/`revFin`, and `PPMSuccess.phaseMarg`'s
  LOW-bit convention versus `SQIRPort.prob_partial_meas`'s HIGH-bit convention), and every subsystem
  boundary cost a translation lemma that was found late, one at a time, by whoever hit it.

  §2 is the REGRESSION GUARD for that specific bug.  It is decidable, and it is arranged so that:

  * the bare swap-free ladder FAILS in **both** frames,
  * `ExactQFTFull.exactIQFTRotsFull` (APPEND) PASSES only in the ambient-width-`m` frame,
  * `FixedBridgeProof.frameRots` (PREPEND) PASSES only in the conjugated PROGRAM frame,

  with the two cross terms as NEGATIVE CONTROLS.  That last pair is the point: **both repairs are
  correct theorems and neither is correct in the other frame**, which is exactly the shape of the
  original defect and exactly what a single-frame check cannot see.

  §2.3b states that table on the ACTUAL `List RotN` objects, through `stageThreeFrameCorrect`, which
  is **fail-closed**: a list its detector cannot read is reported NOT frame-correct rather than
  silently certified.  §2.3b's first three guards pin that all three real lists ARE read, so each
  `false` verdict there is a FRAME verdict and not an "unrecognised".

  ## §0.2 WHAT A GUARD HERE DOES AND DOES NOT SEE

  Every `#guard` in §1–§2 is about the **index predicate** of a stage — which bit of the index a wire
  owns, which block a marginal reads, which side of a product a permutation lands on.  That is the
  whole content of a *frame*.  It is NOT the amplitudes: `phaseMarg`, `highMarg` and
  `prob_partial_meas` are noncomputable, so no `#guard` can evaluate them.  Where a claim needs
  amplitudes it is a THEOREM here (§3.4), not a guard.

  Per the repo's standing rule, **every positive guard is paired with a negative control on the
  adjacent frame**, because a right count on a wrong band is the failure mode these guards exist to
  catch.  §1.6 is the sharpest case: at `m = r = 2` the LOW fiber `{1,5,9,13}` and the HIGH fiber
  `{4,5,6,7}` both have size `4`, so a cardinality check passes on the wrong band.

  ## §0.3 THE FIVE (+1) MISSING TRANSLATION LEMMAS, PROVED IN §3

  Surveyed by grep against the whole tree before writing; each had NO lemma anywhere.

  1. `phaseMarg_eq_fiber_low` — the LOW-block fiber sum.  `HighMargFiber.highMarg_eq_fiber`
     (`HighMargFiber.lean:92`) existed for the HIGH block; there was no LOW analogue, so `phaseMarg`
     could not be brought into `kron_vec_combine` form at all.
  2. `sweepReadLSB_eq_lsbIdx` — the PPM outcome-slot reader IS the Gate-IR LSB reader
     `GateDictionary.lsbIdx` (`GateDictionary.lean:46`).
  3. `ppmReadout_eq_funbool_to_nat` — the PPM readout IS the SQIR MSB reader
     `Framework.funbool_to_nat` (`Core/QuantumLib.lean:34`).
  4. `ppmReadout_testBit_revIndex` — the readout convention IS `SQIRPort.revIndex`
     (`QuantumPrimitives.lean:169`).  This was **prose only**, at `PPMSuccess.lean:84`.
  5. `two_pow_div_congr_val` — the `2^(m+r)/2^m = 2^r` reindex used by
     `BornBitRevCancel.jointIdx_eq_combine` is value-preserving, i.e. inert against every
     `Nat`-level index predicate, exactly as `KronRebracket.wcast_val` is for the width reindex.
  6. `revPerm_cancel_output` / `revPerm_conj_cancel_input` — the two frame cancellations of §2's word
     algebra, at the matrix level, from `Dictionary.revPerm_mul_self` (`DictionaryLeg.lean:189`).

  ## §0.4 ⚠ AND ONE LEMMA THAT DOES NOT EXIST AND CANNOT

  `phaseMarg_ne_highMarg` / `phaseMarg_ne_prob_partial_meas` (§3.4) prove, as THEOREMS at `m = r = 2`,
  that the LOW-bit and HIGH-bit marginals are DIFFERENT FUNCTIONALS.  So the "obvious missing lemma"
  `phaseMarg = prob_partial_meas` is FALSE, and the only legal route is the two-hop chain
  `phaseMarg --phaseMarg_revPerm--> highMarg --prob_partial_meas_eq_highMarg--> prob_partial_meas`
  (`PhaseMargExchange.lean:103`, `BornBitRevCancel.lean:87`).  Recording the non-existence as a
  theorem is the point: it stops the next author looking for it.

  ## §0.5 HONEST SCOPE

  * This file proves **no new bridge in the semantic chain** and re-proves none of the existing ones.
    `FixedBridgeProof.frameSuccessProb_ge_kappa` is untouched.  The six lemmas of §3 are small and
    mechanical by design; the value here is the inventory + the guards, not new mathematics.
  * §2's `FrameWord` is a model of THREE cited theorem statements — `ExactQFTInPPM.exactIQFT_denote`
    (`:551`), `ExactQFTFull.denoteSeq_bitRevCascadeRots` (`:406`), `RotN.denoteSeq_append` (`:162`) —
    **not** of the matrices.  §2.0 `#check`s all three so the model cannot drift from statements that
    were renamed or removed, and §2.4 pairs the abstract table with a syntactic check on the ACTUAL
    repo lists.  It is not a substitute for those theorems, and it does not reprove them.
  * The float-model acceptance tables for the same defect already exist at `ExactQFTFull.lean:185–261`
    and `FixedBridgeProof.lean:206–246`.  They are deliberately NOT restated; §2 is the *structural*
    form of the same fact, which is the part a future edit can trip.
  * No pre-existing module is edited; `FormalRV.lean` is untouched (the lead wires imports).
  * No `sorry`, no `axiom`, no `native_decide`, no `admit`.  `by decide` appears only in §3.5's small
    concrete witness, never in a parameter-binding theorem.

  FALLBACK LEVEL ACHIEVED: **R1** — doc + per-stage guards + the missing translation lemmas.
-/
import FormalRV.Descent.FixedBridgeProof
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.FrameDiscipline

open FormalRV.Framework
open FormalRV.PauliRotation
open FormalRV.BQAlgo
open FormalRV.Descent
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.GateDictionary (lsbIdx lsbIdx_testBit lsbIdx_lt bitReverseVal_lsbIdx)
open FormalRV.Descent.PPMSuccess (phaseMarg sweepReadLSB sweepReadLSB_testBit sweepReadLSB_lt
  ppmReadout ppmReadout_testBit)
open FormalRV.Descent.BitRevCancel (highMarg)
open FormalRV.Descent.Dictionary (revPerm revFin revPerm_mul_self)
open FormalRV.Descent.ExactQFTInPPM (exactIQFTRots)
open FormalRV.Descent.ExactQFTFull (bitRevCascadeRots exactIQFTRotsFull)
open FormalRV.Descent.FixedBridgeProof (frameRots)
open FormalRV.SQIRPort (revIndex)
open FormalRV.SQIRPort.ApproxTransfer (jointIdx)

/-! ## §0. Toy-width helper.

`List.range` yields bare `Nat`s, so a guard that needs a `Fin (2^n)` clamps.  `fmk` is that clamp;
it is total and value-preserving on `x < 2^n`, which every guard below stays inside. -/

private def fmk (n x : Nat) : Fin (2 ^ n) := ⟨x % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-! ## §1. PER-STAGE FRAME GUARDS.

One block per stage of `FRAMES.md` §3, in pipeline order.  Each block asserts THAT STAGE'S
convention on the repo's OWN function, and is paired with a negative control naming the adjacent
frame — so a mismatch fails here rather than downstream. -/

/-! ### §1.1 STAGE A1/A2 — the `Gate` IR / `applyMat` is **LSB**: wire `i` owns index bit `i`.

`GateDictionary.lsbIdx` (`GateDictionary.lean:46`) is the reader.  Decoding `x`'s bits with
`testBit` and re-reading them in the LSB frame returns `x` itself. -/
#guard (List.range 32).all (fun x => lsbIdx 5 (fun b => x.testBit b) == x)
#guard (List.range 16).all (fun x => lsbIdx 4 (fun b => x.testBit b) == x)
/-! NEGATIVE CONTROL — the MSB reader on the same data is NOT the identity, so §1.1 is not passing
because the test is trivial. -/
#guard ! ((List.range 32).all (fun x => funbool_to_nat 5 (fun b => x.testBit b) == x))

/-! ### §1.2 STAGE A3 — SQIR `uc_eval` / `f_to_vec` is **MSB**: wire `i` owns index bit `n−1−i`.

`Framework.funbool_to_nat` (`Core/QuantumLib.lean:34`) is the reader; its own docstring is the
authority (`f 0` is the MSB). -/
#guard (List.range 32).all (fun x => funbool_to_nat 5 (fun b => x.testBit b) == bitReverseVal 5 x)
#guard (List.range 4).all (fun b =>
  (funbool_to_nat 4 (fun i => decide (i = 0))).testBit b == decide (b = 3))
/-! NEGATIVE CONTROL — wire `0` does NOT land in bit `0`. -/
#guard (funbool_to_nat 4 (fun i => decide (i = 0))).testBit 0 == false

/-! ### §1.3 BOUNDARY A2 ↔ A3 — the ONE canonical translation is bit reversal.

Index shadow of `GateDictionary.uc_eval_toUCom_eq_revPerm_conj` (`GateDictionary.lean:98`), which is
`bitReverseVal_lsbIdx` (`:57`) at the index level.  ⚠ The conjugation is not cosmetic:
`Dictionary.dictionary_needs_conjugation` (`DictionaryLeg.lean:324`) proves plain equality FALSE. -/
#guard (List.range 32).all (fun x =>
  bitReverseVal 5 (lsbIdx 5 (fun b => x.testBit b)) == funbool_to_nat 5 (fun b => x.testBit b))
/-! NEGATIVE CONTROL — DROPPING the reversal breaks it. -/
#guard ! ((List.range 32).all (fun x =>
  lsbIdx 5 (fun b => x.testBit b) == funbool_to_nat 5 (fun b => x.testBit b)))

/-! ### §1.4 STAGE A4 — `RotN.denoteSeq` at a wider width acts on the **LOW `m`** index bits.

Index shadow of `WidthTransport.denoteSeq_apply_pad` / `denoteSeq_width_transport`
(`WidthTransport.lean:240`, `:343`): the block-diagonality of the padded denotation.  What is checked
here is the index fact those theorems rest on — an `X`-type axis supported on wires `< m` moves an
index only inside its own `2^m` block, so `i / 2^m` is invariant.  ⚠ It is a check on the INDEX
MOVEMENT, not on the matrix: `Z`-type axes move no index at all, and the entrywise statement at every
axis and every angle is the theorem, not this guard. -/
#guard (List.range 32).all (fun i => (List.range 8).all (fun a => (i ^^^ a) / 8 == i / 8))
/-! NEGATIVE CONTROL — a wire `≥ m` DOES change the high block, so the guard is not vacuous. -/
#guard ! ((List.range 32).all (fun i => (i ^^^ 8) / 8 == i / 8))
#guard ! ((List.range 32).all (fun i => (i ^^^ 16) / 8 == i / 8))

/-! ### §1.5 STAGE A5 — `kronSq` / `kron_vec`: the **FIRST factor is the HIGH block**.

`kron_vec_combine j k = j·2^b + k` (`Core/QuantumLib.lean:229`); `kron_vec_high = /2^b`,
`kron_vec_low = %2^b` (`:187`, `:194`). -/
#guard (List.range 4).all (fun j => (List.range 8).all (fun k =>
  (kron_vec_combine (fmk 2 j) (fmk 3 k)).val == j * 8 + k))
#guard (List.range 32).all (fun i =>
  (kron_vec_high (a := 2) (b := 3) (fmk 5 i)).val == i / 8
  && (kron_vec_low (a := 2) (b := 3) (fmk 5 i)).val == i % 8)
/-! NEGATIVE CONTROL — the two factors are NOT interchangeable.  This is the index shadow of
`WidthTransport.naive_pad_high_is_false` (`WidthTransport.lean:537`), which is the matrix-level
proof of the same asymmetry. -/
#guard ! ((List.range 4).all (fun j => (List.range 8).all (fun k =>
  (kron_vec_combine (fmk 2 j) (fmk 3 k)).val == k * 4 + j)))

/-! ### §1.6 STAGES M1 vs M2/M3 — ★★★ THE LOW/HIGH MARGINAL COLLISION.

`PPMSuccess.phaseMarg m w v` sums the fiber `{j | j % 2^m = w}` (**LOW**, `PPMSuccess.lean:334`);
`BitRevCancel.highMarg m r w v` sums `{j | j / 2^r = w}` (**HIGH**, `BitRevCancel.lean:136`), and
`SQIRPort.prob_partial_meas` is the HIGH one (`QuantumPrimitives.lean:113`, own docstring).

⚠⚠ **THE TRAP, MADE VISIBLE:** at `m = r = 2, w = 1` the two fibers have the SAME CARDINALITY `4`
and are DIFFERENT SETS.  A count check passes on the wrong band; only the set comparison fails.
This is the guard-design rule ("pair every band assertion with a negative control on the adjacent
band") applied to the marginal boundary. -/
#guard ((List.range 16).filter (fun j => j % 4 == 1)).length == 4
#guard ((List.range 16).filter (fun j => j / 4 == 1)).length == 4
#guard ((List.range 16).filter (fun j => j % 4 == 1)) == [1, 5, 9, 13]
#guard ((List.range 16).filter (fun j => j / 4 == 1)) == [4, 5, 6, 7]
/-! …hence NOT the same functional.  (§3.4 upgrades this to a theorem on the actual marginals.) -/
#guard ((List.range 16).filter (fun j => j % 4 == 1))
     != ((List.range 16).filter (fun j => j / 4 == 1))

/-! ### §1.7 BOUNDARY M1 ↔ M2 — the LOW block of a reversal IS the reversal of the HIGH block.

Index shadow of `WidthTransport.bitReverseVal_mod_pow` (`:164`) and `bitReverseVal_div_pow` (`:180`),
which is what `PhaseMargExchange.phaseMarg_revPerm` (`:103`) runs on. -/
#guard (List.range 16).all (fun j => bitReverseVal 4 j % 4 == bitReverseVal 2 (j / 4))
#guard (List.range 32).all (fun j => bitReverseVal 5 j % 4 == bitReverseVal 2 (j / 8))
#guard (List.range 32).all (fun j => bitReverseVal 5 j / 4 == bitReverseVal 3 (j % 8))
/-! …so the reversed LOW fiber IS the HIGH fiber at the reversed outcome — the exchange, on the
actual index sets. -/
#guard ((List.range 16).filter (fun j => bitReverseVal 4 j % 4 == 1))
     == ((List.range 16).filter (fun j => j / 4 == bitReverseVal 2 1))
/-! NEGATIVE CONTROL — WITHOUT reversing the outcome the two fibers differ, so the `revFin m w` on
`phaseMarg_revPerm`'s right-hand side is load-bearing and not decoration. -/
#guard ((List.range 16).filter (fun j => bitReverseVal 4 j % 4 == 1))
     != ((List.range 16).filter (fun j => j / 4 == 1))

/-! ### §1.8 STAGE M4 — `jointIdx` and `kron_vec_combine` are the SAME index.

Index shadow of `BornBitRevCancel.jointIdx_eq_combine` (`BornBitRevCancel.lean:78`): both are
`x·K + y`, differing only in how `K` is spelled (`2^(m+r)/2^m` versus `2^r`). -/
private theorem hdvd_2_4 : (2 ^ 2 : Nat) ∣ 2 ^ 4 := by norm_num

#guard (List.range 4).all (fun x => (List.range 4).all (fun y =>
  (jointIdx hdvd_2_4 (fmk 2 x) ⟨y % 4, Nat.mod_lt _ (by norm_num)⟩).val
    == (kron_vec_combine (fmk 2 x) (fmk 2 y)).val))
/-! NEGATIVE CONTROL — the measured register is recovered by DIVISION (high bits), not by `%`. -/
#guard (List.range 4).all (fun x => (List.range 4).all (fun y =>
  (jointIdx hdvd_2_4 (fmk 2 x) ⟨y % 4, Nat.mod_lt _ (by norm_num)⟩).val / 4 == x))
#guard ! ((List.range 4).all (fun x => (List.range 4).all (fun y =>
  (jointIdx hdvd_2_4 (fmk 2 x) ⟨y % 4, Nat.mod_lt _ (by norm_num)⟩).val % 4 == x)))

/-! ### §1.9 STAGE A7 — the width rebracket `(m+r)+s ↔ m+(r+s)` is value-preserving.

Index shadow of `KronRebracket.idx_hi` / `idx_mid` / `idx_lo` (`KronRebracket.lean:94`, `:98`,
`:102`) at `r = s = 2`.  `wcast`/`scast` (`:110`, `:127`) carry no residue precisely because these
hold. -/
#guard (List.range 64).all (fun v => v / 4 / 4 == v / 16)
#guard (List.range 64).all (fun v => v / 4 % 4 == v % 16 / 4)
#guard (List.range 64).all (fun v => v % 4 == v % 16 % 4)
/-! NEGATIVE CONTROL — the divisors must FUSE; leaving them unfused is wrong.  (`KronRebracket`'s
`naive_unfused_high_is_false` (`:392`) is the theorem form.) -/
#guard ! ((List.range 64).all (fun v => v / 4 / 4 == v / 4))
#guard ! ((List.range 64).all (fun v => v / 4 % 4 == v % 4))

/-! ### §1.10 STAGE A8 — LIST ORDER: the FIRST element is applied FIRST, hence RIGHTMOST.

`RotN.denoteSeq (rs ++ ss) = denoteSeq ss * denoteSeq rs` (`RotN.lean:162`) and
`gateRots (.seq g h) = gateRots g ++ gateRots h` (`GateBridge.lean:60`); on a NON-COMMUTING pair the
two orders give different Boolean answers, so this is pinned rather than read off a docstring.  §2
depends on this orientation, which is why it is asserted here as its own stage. -/
#guard Gate.applyNat (.seq (.X 0) (.CX 0 1)) (fun _ => false) 1 == true
#guard Gate.applyNat (.seq (.CX 0 1) (.X 0)) (fun _ => false) 1 == false
#guard gateRots (.seq (.X 0) (.CX 0 1)) == gateRots (.X 0) ++ gateRots (.CX 0 1)
/-! NEGATIVE CONTROL — the two orders are genuinely different rotation lists. -/
#guard gateRots (.seq (.X 0) (.CX 0 1)) != gateRots (.seq (.CX 0 1) (.X 0))

/-! ### §1.11 STAGE R1 — the PPM outcome slots are **LSB**: slot `s+i` carries weight `2^i`.

`PPMSuccess.sweepReadLSB` (`:201`), `sweepReadLSB_testBit` (`:224`).  Slot base `s = 3` is chosen
nonzero so that a hidden `s = 0` assumption would fail. -/
#guard (List.range 16).all (fun x => sweepReadLSB (fun t => x.testBit (t - 3)) 3 4 == x)
#guard (List.range 16).all (fun x => (List.range 4).all (fun b =>
  (sweepReadLSB (fun t => x.testBit (t - 3)) 3 4).testBit b == x.testBit b))
/-! NEGATIVE CONTROL — the MSB assembly on the same slots is a DIFFERENT number. -/
#guard ! ((List.range 16).all (fun x => ppmReadout (fun t => x.testBit (t - 3)) 3 4 == x))

/-! ### §1.12 STAGE R2 — the PPM readout is **MSB**: wire `0` carries the TOP bit.

`PPMSuccess.ppmReadout = bitReverseVal m ∘ sweepReadLSB` (`:256`) — the endianness is EXPLICIT in the
definition rather than hidden in a bridge, and this guard pins it. -/
#guard (List.range 16).all (fun x =>
  ppmReadout (fun t => x.testBit (t - 3)) 3 4 == bitReverseVal 4 x)
/-! NEGATIVE CONTROL — the two readouts differ on real data, so the choice is a CHOICE.
⚠ `SQIRPort.r_found` (`ContinuedFractionBridgeAndOrderFinding.lean:162`) is a continued-fraction
test on `o/2^m` and is NOT bit-reversal invariant, so picking the wrong one changes the predicate. -/
#guard ! ((List.range 16).all (fun x =>
  ppmReadout (fun t => x.testBit (t - 3)) 3 4 == sweepReadLSB (fun t => x.testBit (t - 3)) 3 4))

/-! ### §1.13 STAGE R3 — the readout convention IS `SQIRPort.revIndex`.

`revIndex m j = m − 1 − j` (`QuantumPrimitives.lean:169`) is what
`WholeProgramExact.shorOracleStage` feeds wire `i`; `PPMSuccess.lean:84` asserted the match in PROSE
only.  §3.3 makes it a lemma; here it is the decidable form. -/
#guard (List.range 16).all (fun x => (List.range 4).all (fun b =>
  (ppmReadout (fun t => x.testBit (t - 3)) 3 4).testBit b == x.testBit (revIndex 4 b)))
/-! NEGATIVE CONTROL — the LSB assembly reads slot `s+b`, NOT slot `s + revIndex m b`. -/
#guard ! ((List.range 16).all (fun x => (List.range 4).all (fun b =>
  (sweepReadLSB (fun t => x.testBit (t - 3)) 3 4).testBit b == x.testBit (revIndex 4 b))))

/-! ## §2. ★★★★ THE REGRESSION GUARD: THE SWAP-FREE INVERSE QFT.

The stage-3 inverse-QFT factor is where frame discipline was actually violated, and the reason it
survived is that **each candidate list is right in one frame and wrong in the other**.  This section
makes that table decidable.

The algebra is one line.  `revPerm` is an involution (`Dictionary.revPerm_mul_self`,
`DictionaryLeg.lean:189`), so all that matters is the PARITY of `revPerm` factors on each side of the
inverse-QFT matrix.  Read off the three cited theorems (`#check`ed in §2.0 so the model cannot drift
from statements that no longer exist):

* `ExactQFTInPPM.exactIQFT_denote` (`:551`): `denoteSeq m (exactIQFTRots m) = c • (revPerm m * QFTinv)`
  ⇒ the bare ladder's word is (out 1, in 0).
* `ExactQFTFull.denoteSeq_bitRevCascadeRots` (`:406`): the cascade denotes `gphase • revPerm m`
  ⇒ it contributes exactly ONE `revPerm` factor.
* `RotN.denoteSeq_append` (`:162`): the FIRST list element is RIGHTMOST in the product (§1.10)
  ⇒ APPENDING the cascade multiplies on the LEFT (out + 1); PREPENDING on the RIGHT (in + 1).
* Conjugation by `revPerm W` — the PROGRAM's comparison, `FamWidthTransport.revPerm_conj_mul3` /
  `FixedBridgeProof.revPerm_conj_denoteSeq_frameRots` (`:524`) — adds one factor on EACH side. -/

/-! ### §2.0 The three cited theorems must exist, with these shapes. -/
#check @FormalRV.Descent.ExactQFTInPPM.exactIQFT_denote
#check @FormalRV.Descent.ExactQFTFull.denoteSeq_bitRevCascadeRots
#check @FormalRV.Descent.RotN.denoteSeq_append
#check @FormalRV.Descent.FamWidthTransport.revPerm_conj_denoteSeq_exactIQFT
#check @FormalRV.Descent.FixedBridgeProof.revPerm_conj_denoteSeq_frameRots
#check @FormalRV.Descent.ExactQFTFull.exactIQFTFull_denote

/-! ### §2.1 The word, and what it means for it to be trivial. -/

/-- Iterated bit reversal at width `m` — the index action of `revPerm m ^ k`. -/
def revIter (m : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => bitReverseVal m (revIter m k x)

/-- A residual permutation of a stage-3 factor, recorded as the NUMBER of `revPerm` factors on the
OUTPUT (row) side and on the INPUT (column) side.  Nothing else about the factor is modelled. -/
structure FrameWord where
  outRev : Nat
  inRev : Nat
deriving DecidableEq, Repr

/-- The word is TRIVIAL at width `m` iff both sides act as the identity on every index — i.e. iff the
stage-3 factor is the bare inverse QFT with no surviving relabelling on either side. -/
def wordTrivialAt (m : Nat) (w : FrameWord) : Bool :=
  (List.range (2 ^ m)).all (fun x => revIter m w.outRev x == x)
  && (List.range (2 ^ m)).all (fun x => revIter m w.inRev x == x)

/-- `exactIQFT_denote`: one `revPerm` on the LEFT of `uc_eval (QFTinv m)`, none on the right. -/
def ladderWord : FrameWord := ⟨1, 0⟩

/-- APPENDING the cascade multiplies on the LEFT (§1.10 + `denoteSeq_append`). -/
def afterAppend (w : FrameWord) : FrameWord := ⟨w.outRev + 1, w.inRev⟩

/-- PREPENDING the cascade multiplies on the RIGHT. -/
def afterPrepend (w : FrameWord) : FrameWord := ⟨w.outRev, w.inRev + 1⟩

/-- Conjugating by `revPerm W` — the PROGRAM's own comparison — adds one factor on EACH side. -/
def afterConj (w : FrameWord) : FrameWord := ⟨w.outRev + 1, w.inRev + 1⟩

/-! ### §2.1b THE CHECKER, DRIVEN BY THE ACTUAL LIST.

`cascadeSide` reads a candidate stage-3 list and reports where the SWAP cascade sits, by comparing
against the repo's own `ExactQFTInPPM.exactIQFTRots` and `ExactQFTFull.bitRevCascadeRots`.
`stageThreeFrameCorrect` then answers, for a NAMED frame, whether that list is frame-correct.

The default is **fail-closed**: a list the detector cannot read is reported NOT frame-correct, never
silently certified.  §2.3b's first three guards pin that the three real lists ARE read, so a `false`
there is a frame verdict and not an "unrecognised". -/

/-- Where the bit-reversal SWAP cascade sits in a candidate stage-3 list. -/
inductive CascadeSide
  /-- the bare swap-free ladder — **the defect** -/
  | absent
  /-- cascade FIRST, hence rightmost in the product, hence on the QFT's INPUT side (PREPEND) -/
  | input
  /-- cascade LAST, hence leftmost in the product, hence on the QFT's OUTPUT side (APPEND) -/
  | output
  /-- not one of the three shapes this checker knows about -/
  | unrecognised
deriving DecidableEq, Repr

def cascadeSide (m : Nat) (rs : List RotN) : CascadeSide :=
  let c := bitRevCascadeRots m
  let l := exactIQFTRots m
  if rs == l then .absent
  else if rs == c ++ l then .input
  else if rs == l ++ c then .output
  else .unrecognised

/-- The frame in which a stage-3 equation is being stated.

* `widthM` — ambient width exactly `m`: `denoteSeq m ? = scalar • uc_eval (QFTinv m)`
  (`ExactQFTFull.exactIQFTFull_denote`, `:447`).
* `program` — the compiled program's factor-by-factor comparison, conjugated by `revPerm W`:
  `revPerm W * denoteSeq W ? * revPerm W = scalar • uc_eval (QFTinv mm)`
  (`FixedBridgeProof.revPerm_conj_denoteSeq_frameRots`, `:524`). -/
inductive StageFrame
  | widthM
  | program
deriving DecidableEq, Repr

/-- The word a list carries, from `cascadeSide` and the three cited theorems (§2.0). -/
def stageWord (m : Nat) (rs : List RotN) : Option FrameWord :=
  match cascadeSide m rs with
  | .absent => some ladderWord
  | .input => some (afterPrepend ladderWord)
  | .output => some (afterAppend ladderWord)
  | .unrecognised => none

/-- **★★★★ THE REGRESSION CHECKER.**  Is this stage-3 rotation list frame-correct IN THIS FRAME?
Fail-closed on an unreadable list. -/
def stageThreeFrameCorrect (f : StageFrame) (m : Nat) (rs : List RotN) : Bool :=
  match stageWord m rs with
  | none => false
  | some w => match f with
      | .widthM => wordTrivialAt m w
      | .program => wordTrivialAt m (afterConj w)

/-! ### §2.2 SANITY: `revIter` is the real involution, and the checker is not degenerate.

Without these, `wordTrivialAt` could pass for a stupid reason. -/
#guard wordTrivialAt 4 ⟨0, 0⟩
#guard wordTrivialAt 1 ⟨1, 0⟩          -- at m = 1 bit reversal IS the identity: not a counterexample
#guard ! wordTrivialAt 2 ⟨1, 0⟩        -- …but from m = 2 on it is not
#guard ! wordTrivialAt 4 ⟨0, 1⟩
#guard wordTrivialAt 4 ⟨2, 2⟩          -- involution: two factors cancel
#guard (List.range 16).any (fun x => bitReverseVal 4 x != x)

/-! ### §2.3 ★★★★ THE TABLE.  Three lists × two frames.  NO list passes both.

FRAME I — ambient width exactly `m`, the equation `denoteSeq m ? = scalar • uc_eval (QFTinv m)`
(`ExactQFTFull.exactIQFTFull_denote`, `:447`): the word is the list's own word. -/
#guard ! wordTrivialAt 4 ladderWord                    -- BARE LADDER: the defect. FAILS.
#guard wordTrivialAt 4 (afterAppend ladderWord)        -- APPEND (exactIQFTRotsFull): PASSES.
#guard ! wordTrivialAt 4 (afterPrepend ladderWord)     -- PREPEND (frameRots): FAILS here.

/-! FRAME II — the PROGRAM's comparison, `revPerm W * denoteSeq W ? * revPerm W = scalar • uc_eval
(QFTinv mm)` (`FixedBridgeProof.revPerm_conj_denoteSeq_frameRots`, `:524`): conjugate the word. -/
#guard ! wordTrivialAt 4 (afterConj ladderWord)                 -- BARE LADDER: FAILS.
#guard ! wordTrivialAt 4 (afterConj (afterAppend ladderWord))   -- APPEND: FAILS here.
#guard wordTrivialAt 4 (afterConj (afterPrepend ladderWord))    -- PREPEND: PASSES.

/-! The same at `m = 5` — an ODD width, which exercises the middle wire no swap touches. -/
#guard ! wordTrivialAt 5 ladderWord
#guard wordTrivialAt 5 (afterAppend ladderWord)
#guard ! wordTrivialAt 5 (afterPrepend ladderWord)
#guard ! wordTrivialAt 5 (afterConj ladderWord)
#guard ! wordTrivialAt 5 (afterConj (afterAppend ladderWord))
#guard wordTrivialAt 5 (afterConj (afterPrepend ladderWord))

/-! ★ **THE JOINT STATEMENT — this is the defect's actual shape.**  Each repair is right in exactly
ONE frame, and no single frame check can distinguish a correct program from a broken one. -/
#guard wordTrivialAt 4 (afterAppend ladderWord)
     != wordTrivialAt 4 (afterConj (afterAppend ladderWord))
#guard wordTrivialAt 4 (afterPrepend ladderWord)
     != wordTrivialAt 4 (afterConj (afterPrepend ladderWord))
/-! …and the bare ladder is wrong in BOTH, so it is not merely mis-framed. -/
#guard (! wordTrivialAt 4 ladderWord) && (! wordTrivialAt 4 (afterConj ladderWord))

/-! ### §2.3b ★★★★★ THE REGRESSION GUARD, ON THE ACTUAL LISTS.

This is §2.3 restated with the repo's own `List RotN` objects as the arguments, so the guard that
catches the swap-free-IQFT defect consumes the real thing rather than an abstract word.  **A `#guard`
here fails the moment someone puts the cascade back on the wrong side of a frame.**

First: the detector really READS all three lists, so every `false` below is a FRAME verdict and not a
fail-closed "unrecognised". -/
#guard cascadeSide 4 (exactIQFTRots 4) == CascadeSide.absent
#guard cascadeSide 4 (exactIQFTRotsFull 4) == CascadeSide.output
#guard cascadeSide 4 (frameRots 4) == CascadeSide.input
/-! …and it does NOT read something it should not: fail-closed on an alien list. -/
#guard cascadeSide 4 (bitRevCascadeRots 4) == CascadeSide.unrecognised
#guard ! stageThreeFrameCorrect StageFrame.widthM 4 (bitRevCascadeRots 4)
#guard ! stageThreeFrameCorrect StageFrame.program 4 (bitRevCascadeRots 4)

/-! **FRAME I** (ambient width `m`): only APPEND is correct. -/
#guard ! stageThreeFrameCorrect StageFrame.widthM 4 (exactIQFTRots 4)      -- the DEFECT
#guard stageThreeFrameCorrect StageFrame.widthM 4 (exactIQFTRotsFull 4)    -- the FIX, here
#guard ! stageThreeFrameCorrect StageFrame.widthM 4 (frameRots 4)          -- right fix, WRONG frame

/-! **FRAME II** (the compiled program): only PREPEND is correct. -/
#guard ! stageThreeFrameCorrect StageFrame.program 4 (exactIQFTRots 4)     -- the DEFECT
#guard ! stageThreeFrameCorrect StageFrame.program 4 (exactIQFTRotsFull 4) -- right fix, WRONG frame
#guard stageThreeFrameCorrect StageFrame.program 4 (frameRots 4)           -- the FIX, here

/-! The same at an ODD width `m = 5` (the middle wire no swap touches). -/
#guard ! stageThreeFrameCorrect StageFrame.widthM 5 (exactIQFTRots 5)
#guard stageThreeFrameCorrect StageFrame.widthM 5 (exactIQFTRotsFull 5)
#guard ! stageThreeFrameCorrect StageFrame.program 5 (exactIQFTRotsFull 5)
#guard stageThreeFrameCorrect StageFrame.program 5 (frameRots 5)

/-! ★ **AND THE DEFECT IS WRONG IN BOTH FRAMES** — it is not merely mis-framed, which is why no
single-frame check could have caught it. -/
#guard (! stageThreeFrameCorrect StageFrame.widthM 4 (exactIQFTRots 4))
     && (! stageThreeFrameCorrect StageFrame.program 4 (exactIQFTRots 4))
#guard (! stageThreeFrameCorrect StageFrame.widthM 5 (exactIQFTRots 5))
     && (! stageThreeFrameCorrect StageFrame.program 5 (exactIQFTRots 5))
/-! ★ …while each REPAIR is correct in exactly one frame — the shape of the original bug. -/
#guard stageThreeFrameCorrect StageFrame.widthM 4 (exactIQFTRotsFull 4)
     != stageThreeFrameCorrect StageFrame.program 4 (exactIQFTRotsFull 4)
#guard stageThreeFrameCorrect StageFrame.widthM 4 (frameRots 4)
     != stageThreeFrameCorrect StageFrame.program 4 (frameRots 4)

/-! ### §2.4 The words are attached to the ACTUAL repo lists, not to prose.

§2.3 is word algebra; this block checks that the three lists really are the bare ladder, the ladder
with the cascade at the END, and the ladder with the cascade at the FRONT — on
`ExactQFTInPPM.exactIQFTRots`, `ExactQFTFull.exactIQFTRotsFull` and `FixedBridgeProof.frameRots`
themselves.  Together with §2.0's `#check`s this is what ties the table to the tree. -/
#guard (frameRots 4).take (bitRevCascadeRots 4).length == bitRevCascadeRots 4
#guard (frameRots 4).drop (bitRevCascadeRots 4).length == exactIQFTRots 4
#guard (exactIQFTRotsFull 4).take (exactIQFTRots 4).length == exactIQFTRots 4
#guard (exactIQFTRotsFull 4).drop (exactIQFTRots 4).length == bitRevCascadeRots 4
/-! NEGATIVE CONTROLS — the three are DISTINCT objects, and the two repairs are not each other
(a same-length check alone would not see it: they have the SAME length). -/
#guard exactIQFTRotsFull 4 != frameRots 4
#guard exactIQFTRots 4 != frameRots 4
#guard exactIQFTRots 4 != exactIQFTRotsFull 4
#guard (exactIQFTRotsFull 4).length == (frameRots 4).length
#guard (exactIQFTRotsFull 4).take 4 != (frameRots 4).take 4
/-! …and the cascade is genuinely nonempty from `m = 2` on, so "at the front"/"at the end" is a real
distinction rather than two spellings of the empty list. -/
#guard (bitRevCascadeRots 4).length == 18
#guard (bitRevCascadeRots 5).length == 18
#guard (bitRevCascadeRots 1).length == 0

/-! ## §3. THE MISSING TRANSLATION LEMMAS.

Grep-verified absent from the whole tree before writing (see §0.3). -/

/-! ### §3.1 M1 as a fiber sum — the LOW-block analogue of `HighMargFiber.highMarg_eq_fiber`. -/

/-- **★★★ THE LOW-BLOCK FIBER SUM — THE MISSING ANALOGUE.**
`HighMargFiber.highMarg_eq_fiber` (`HighMargFiber.lean:92`) put the HIGH-bit marginal in
`kron_vec_combine` form; there was no LOW-bit analogue anywhere, so `PPMSuccess.phaseMarg` could not
be brought into that form at all.  Here it is: the measured block is the SECOND `kron_vec` factor.

Note the split is `r + m` with the measured register LAST, mirroring `highMarg`'s `m + r` with it
FIRST — that asymmetry IS the frame difference and is why no direct `phaseMarg = highMarg` lemma
exists (§3.4). -/
theorem phaseMarg_eq_fiber_low (r m : Nat) (w : Fin (2 ^ m)) (v : Fin (2 ^ (r + m)) → ℂ) :
    phaseMarg m (w : Nat) v = ∑ x : Fin (2 ^ r), Complex.normSq (v (kron_vec_combine x w)) := by
  unfold phaseMarg
  rw [HighMargFiber.sum_split r m
    (fun j => if (j : Nat) % 2 ^ m = (w : Nat) then Complex.normSq (v j) else 0)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _) (fun b _ hb => ?_)]
  · have h1 : ((kron_vec_combine a w : Fin (2 ^ (r + m))) : Nat) % 2 ^ m = (w : Nat) :=
      congrArg Fin.val (kron_vec_low_combine a w)
    rw [if_pos h1]
  · have h1 : ((kron_vec_combine a b : Fin (2 ^ (r + m))) : Nat) % 2 ^ m = (b : Nat) :=
      congrArg Fin.val (kron_vec_low_combine a b)
    rw [if_neg (by rw [h1]; exact fun hc => hb (Fin.ext hc))]

/-! ### §3.2 R1/R2 ↔ A1/A3 — the PPM slot readers ARE the Gate-IR and SQIR readers. -/

/-- **★★ THE PPM SWEEP READER IS THE GATE-IR LSB READER.**  `PPMSuccess.sweepReadLSB` (`:201`) and
`GateDictionary.lsbIdx` (`:46`) were two spellings of one thing with no lemma between them. -/
theorem sweepReadLSB_eq_lsbIdx (ω : Nat → Bool) (s m : Nat) :
    sweepReadLSB ω s m = lsbIdx m (fun i => ω (s + i)) := by
  refine Nat.eq_of_testBit_eq (fun b => ?_)
  by_cases hb : b < m
  · rw [sweepReadLSB_testBit ω m s b hb, lsbIdx_testBit m _ b hb]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (sweepReadLSB_lt ω m s)
        (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (lsbIdx_lt m _)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- **★★ THE PPM READOUT IS THE SQIR MSB READER.**  `PPMSuccess.ppmReadout` (`:256`) and
`Framework.funbool_to_nat` (`Core/QuantumLib.lean:34`).  So the readout convention of the compiled
program is literally the convention `f_to_vec`/`uc_eval` are stated in — no bridge needed once this
is named. -/
theorem ppmReadout_eq_funbool_to_nat (ω : Nat → Bool) (s m : Nat) :
    ppmReadout ω s m = funbool_to_nat m (fun i => ω (s + i)) := by
  rw [ppmReadout, sweepReadLSB_eq_lsbIdx, bitReverseVal_lsbIdx]

/-- The two readers differ by exactly one bit reversal — the LSB↔MSB frame change, on the PPM slots.
Corollary of the two lemmas above; stated so a consumer need not re-derive it. -/
theorem ppmReadout_eq_bitReverseVal_sweepReadLSB (ω : Nat → Bool) (s m : Nat) :
    ppmReadout ω s m = bitReverseVal m (sweepReadLSB ω s m) := rfl

/-! ### §3.3 R2 ↔ R3 — the readout convention IS `SQIRPort.revIndex`. -/

/-- **★★ `revIndex` NAMED IN THE READOUT CONVENTION.**  `PPMSuccess.lean:84` asserted in PROSE that
`ppmReadout`'s MSB-first assembly is the convention `WholeProgramExact.shorOracleStage` imposes by
feeding wire `i` the family member `revIndex m i`.  This is that assertion as a lemma: bit `b` of the
readout is the outcome of the wire `SQIRPort.revIndex m b`.

⚠ It matters because `SQIRPort.r_found` (`ContinuedFractionBridgeAndOrderFinding.lean:162`) is a
continued-fraction test on `o/2^m` and is NOT bit-reversal invariant: with the other convention every
downstream statement would be about a DIFFERENT predicate. -/
theorem ppmReadout_testBit_revIndex (ω : Nat → Bool) (s m b : Nat) (hb : b < m) :
    (ppmReadout ω s m).testBit b = ω (s + revIndex m b) :=
  ppmReadout_testBit ω s m b hb

/-- The LSB reader, for contrast: bit `b` is slot `s + b`, with NO `revIndex`.  The pair of lemmas is
what makes the choice of convention checkable at the point of use. -/
theorem sweepReadLSB_testBit_no_revIndex (ω : Nat → Bool) (s m b : Nat) (hb : b < m) :
    (sweepReadLSB ω s m).testBit b = ω (s + b) :=
  sweepReadLSB_testBit ω m s b hb

/-! ### §3.4 ⚠ THE LEMMA THAT DOES NOT EXIST: M1 ≠ M2, M1 ≠ M3.

The obvious "missing bridge" `phaseMarg = highMarg` (equivalently `phaseMarg = prob_partial_meas`) is
FALSE — the LOW-bit and HIGH-bit marginals are different functionals.  Recorded as a theorem so the
next author does not go looking, and so that `PhaseMargExchange.phaseMarg_revPerm`'s `revPerm` is
visibly load-bearing rather than decoration. -/

/-- The probe: the indicator of index `1` at width `2 + 2`.  Index `1` is in the LOW fiber of
outcome `1` (`1 % 4 = 1`) and in the HIGH fiber of outcome `0` (`1 / 4 = 0`). -/
private noncomputable def probe : Fin (2 ^ (2 + 2)) → ℂ :=
  fun j => if (j : Nat) = 1 then 1 else 0

private noncomputable def probeState : FormalRV.SQIRPort.QState (2 ^ (2 + 2)) :=
  fun j _ => probe j

private theorem probe_eq_zero (j : Fin (2 ^ (2 + 2))) (h : (j : Nat) ≠ 1) : probe j = 0 := by
  rw [probe]; exact if_neg h

/-- The LOW-bit marginal of the probe at outcome `1` is `1`: index `1` IS in the fiber `{1,5,9,13}`. -/
theorem phaseMarg_probe : phaseMarg 2 1 probe = 1 := by
  unfold phaseMarg
  rw [Finset.sum_eq_single_of_mem (⟨1, by norm_num⟩ : Fin (2 ^ (2 + 2)))
    (Finset.mem_univ _) (fun b _ hb => ?_)]
  · show (if (1 : Nat) % 2 ^ 2 = 1 then Complex.normSq (probe ⟨1, by norm_num⟩) else 0) = 1
    rw [if_pos (by norm_num)]
    show Complex.normSq (if (1 : Nat) = 1 then (1 : ℂ) else 0) = 1
    rw [if_pos rfl, Complex.normSq_one]
  · have h1 : (b : Nat) ≠ 1 := fun hc => hb (Fin.ext hc)
    by_cases h : (b : Nat) % 2 ^ 2 = 1
    · rw [if_pos h, probe_eq_zero b h1, Complex.normSq_zero]
    · rw [if_neg h]

/-- The HIGH-bit marginal of the SAME probe at the SAME outcome `1` is `0`: the fiber is `{4,5,6,7}`,
which does not contain index `1`.  Same cardinality `4`, different band. -/
theorem highMarg_probe : highMarg 2 2 1 probe = 0 := by
  unfold highMarg
  refine Finset.sum_eq_zero (fun j _ => ?_)
  by_cases h : kron_vec_high (a := 2) (b := 2) j = 1
  · have hv : (j : Nat) / 2 ^ 2 = 1 := congrArg Fin.val h
    have h1 : (j : Nat) ≠ 1 := by omega
    rw [if_pos h, probe_eq_zero j h1, Complex.normSq_zero]
  · rw [if_neg h]

/-- **★★★ THE LOW AND HIGH MARGINALS ARE DIFFERENT FUNCTIONALS.**  So there is no direct
`phaseMarg = highMarg` lemma to find, and every composition across that boundary MUST route through
`PhaseMargExchange.phaseMarg_revPerm` (`PhaseMargExchange.lean:103`). -/
theorem phaseMarg_ne_highMarg :
    ∃ (v : Fin (2 ^ (2 + 2)) → ℂ) (w : Fin (2 ^ 2)),
      phaseMarg 2 (w : Nat) v ≠ highMarg 2 2 w v := by
  refine ⟨probe, 1, ?_⟩
  show phaseMarg 2 ((1 : Fin (2 ^ 2)) : Nat) probe ≠ highMarg 2 2 1 probe
  have h1 : ((1 : Fin (2 ^ 2)) : Nat) = 1 := rfl
  rw [h1, phaseMarg_probe, highMarg_probe]
  norm_num

/-- …and the same for the SQIR Born functional, through
`BornBitRevCancel.prob_partial_meas_eq_highMarg` (`BornBitRevCancel.lean:87`).  This is the form a
consumer of `SQIRPort.prob_partial_meas` will meet. -/
theorem phaseMarg_ne_prob_partial_meas :
    ∃ (Θ : FormalRV.SQIRPort.QState (2 ^ (2 + 2))) (w : Fin (2 ^ 2)),
      phaseMarg 2 (w : Nat) (fun j => Θ j 0)
        ≠ FormalRV.SQIRPort.prob_partial_meas
            (FormalRV.SQIRPort.basis_vector (2 ^ 2) (w : Nat)) Θ := by
  refine ⟨probeState, 1, ?_⟩
  rw [BornBitRevCancel.prob_partial_meas_eq_highMarg 2 2 probeState 1]
  show phaseMarg 2 ((1 : Fin (2 ^ 2)) : Nat) probe ≠ highMarg 2 2 1 probe
  have h1 : ((1 : Fin (2 ^ 2)) : Nat) = 1 := rfl
  rw [h1, phaseMarg_probe, highMarg_probe]
  norm_num

/-! ### §3.5 THE FRAME CANCELLATIONS — §2's word algebra, at the matrix level.

`Dictionary.revPerm_mul_self` (`DictionaryLeg.lean:189`) is the whole content; these two lemmas are
the two entries of §2.3's table that come out TRIVIAL, in the form a consumer of a stage-3 equation
actually needs. -/

/-- **FRAME I, APPEND.**  One `revPerm` on the OUTPUT side is killed by one more on the output side —
which is what appending the cascade does (`denoteSeq_append`, §1.10). -/
theorem revPerm_cancel_output (m : Nat) (Q : Square m) : revPerm m * (revPerm m * Q) = Q := by
  rw [← Matrix.mul_assoc, revPerm_mul_self, Matrix.one_mul]

/-- **FRAME II, PREPEND.**  `revPerm`-conjugation of a factor that already carries one `revPerm` on
each side leaves the bare factor — which is why the PROGRAM's frame wants the cascade PREPENDED
(`FixedBridgeProof.revPerm_conj_denoteSeq_frameRots`, `:524`). -/
theorem revPerm_conj_cancel_input (m : Nat) (Q : Square m) :
    revPerm m * (revPerm m * Q * revPerm m) * revPerm m = Q := by
  rw [Matrix.mul_assoc (revPerm m) _ (revPerm m), Matrix.mul_assoc (revPerm m * Q) _ _,
    revPerm_mul_self, Matrix.mul_one, ← Matrix.mul_assoc, revPerm_mul_self, Matrix.one_mul]

/-- **THE CANCELLATIONS ARE NOT VACUOUS.**  `revFin` is not the identity, so an ODD number of
`revPerm` factors really does survive — the negative half of §2.3, as a theorem.  (`by decide` here
is a small concrete witness, not a general proof.)  The matrix-level companion is
`WidthTransport.bitRevResidual_ne_one` (`WidthTransport.lean:416`). -/
theorem revFin_not_identity : ∃ i : Fin (2 ^ 2), revFin 2 i ≠ i := ⟨1, by decide⟩

/-! ### §3.6 A7 — the `2^(m+r)/2^m = 2^r` reindex is value-preserving.

`BornBitRevCancel.jointIdx_eq_combine` (`:78`) needs `finCongr (two_pow_div m r)`, while the width
step uses `KronRebracket.wcast` (`:110`).  They are different reindexes — one on dimensions, one on
exponents — and no lemma said the first is inert.  It is, for the same reason `wcast_val` is: every
`Nat`-level index predicate in this development (`phaseMarg`'s `j % 2^m`, `bitReverseVal`) sees only
the value. -/
theorem two_pow_div_congr_val (m r : Nat) (y : Fin (2 ^ (m + r) / 2 ^ m)) :
    ((finCongr (BornBitRevCancel.two_pow_div m r) y : Fin (2 ^ r)) : Nat) = (y : Nat) := rfl

/-- Hence the two spellings of the joint index agree ON VALUES, with no cast surviving — the form a
`Nat`-level predicate consumes. -/
theorem jointIdx_val_eq_combine_val (m r : Nat) (h : 2 ^ m ∣ 2 ^ (m + r))
    (x : Fin (2 ^ m)) (y : Fin (2 ^ (m + r) / 2 ^ m)) :
    ((jointIdx h x y : Fin (2 ^ (m + r))) : Nat) = (x : Nat) * 2 ^ r + (y : Nat) :=
  congrArg Fin.val (BornBitRevCancel.jointIdx_eq_combine m r h x y)

#verify_clean FormalRV.Descent.FrameDiscipline.hdvd_2_4
#verify_clean FormalRV.Descent.FrameDiscipline.probe_eq_zero
#verify_clean FormalRV.Descent.FrameDiscipline.phaseMarg_eq_fiber_low
#verify_clean FormalRV.Descent.FrameDiscipline.sweepReadLSB_eq_lsbIdx
#verify_clean FormalRV.Descent.FrameDiscipline.ppmReadout_eq_funbool_to_nat
#verify_clean FormalRV.Descent.FrameDiscipline.ppmReadout_eq_bitReverseVal_sweepReadLSB
#verify_clean FormalRV.Descent.FrameDiscipline.ppmReadout_testBit_revIndex
#verify_clean FormalRV.Descent.FrameDiscipline.sweepReadLSB_testBit_no_revIndex
#verify_clean FormalRV.Descent.FrameDiscipline.phaseMarg_probe
#verify_clean FormalRV.Descent.FrameDiscipline.highMarg_probe
#verify_clean FormalRV.Descent.FrameDiscipline.phaseMarg_ne_highMarg
#verify_clean FormalRV.Descent.FrameDiscipline.phaseMarg_ne_prob_partial_meas
#verify_clean FormalRV.Descent.FrameDiscipline.revPerm_cancel_output
#verify_clean FormalRV.Descent.FrameDiscipline.revPerm_conj_cancel_input
#verify_clean FormalRV.Descent.FrameDiscipline.revFin_not_identity
#verify_clean FormalRV.Descent.FrameDiscipline.two_pow_div_congr_val
#verify_clean FormalRV.Descent.FrameDiscipline.jointIdx_val_eq_combine_val

end FormalRV.Descent.FrameDiscipline
