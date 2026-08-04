/-
  FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RnsResidueFoldDisjoint
  ─────────────────────────────────────────────────────────────────
  ★★★★★ OPTION B of the correctness-closure plan: DISJOINT per-prime scratch.

  ## The gap this closes, and why by REUSE

  `RnsResidueFoldLive.rnsResidueFoldLive_resBit_unconditional` discharges the per-body residue
  read-off for the FIRST prime only.  Its own header states why:

    "For `j >= 1` the depth-`j` prefix has a NON-ZERO accumulated Q_dlog — the LIVE fold cleans the
     loop2/loop3 scratch but Q_dlog ACCUMULATES `sum_{j'<j} delta_{j'}` — so the single-body value at
     `j >= 1` needs `residueBody_srcRead` at that non-zero accumulator; the CONFIRMED
     `residueBody_srcRead` fixes `dlog0 = 0` (a fresh prime)."

  So the obstruction is NOT the number theory and NOT the framing (which is proven for every `j`).  It
  is that ONE shared `dlogBase` is reused by every prime, so prime `j` inherits `sum_{j'<j} delta_{j'}`.

  ★★★★★ THE FIX IS A LAYOUT CHANGE, NOT A NEW DERIVATION.  Give prime `j` its OWN scratch block at
  `dlogBase + j * stride`.  Then every body starts at `dlog0 = 0`, and the ALREADY-PROVEN
  `RnsResidueFold.residueBody_srcRead` — which fixes exactly that — applies at EVERY `j`.  No new
  number theory is introduced by this file.

  ⚠ THE PRICE, stated plainly: `numP ×` the scratch qubits.  Per the repo's standing methodology
  (`resource-counting-paper-faithful-circuit-only`), correctness may ride a proxy object while
  RESOURCE rides the paper's shared-scratch object, value-bridged — which is exactly the split the
  plan's option (B) proposes.  This file is the correctness proxy; it makes no resource claim, and the
  paper's shared-scratch fold (`rnsResidueFoldLive`) remains the resource object.

  ## What is in this file

  * `residueBandAt` / `dlogBaseAt` — the per-prime offsets.
  * `rnsResidueFoldDisjoint` — the offset-base fold, same body, `seqAllG` over the primes.
  * `rnsResidueFoldDisjoint_succ` — the peel, mirroring `rnsResidueFoldLive_succ` (`applyNat_seqAllG_range_succ`).
  * `rnsResidueFoldDisjoint_isGate` — it is a pure `Gate`.
  * `dlogBaseAt_strictMono` / `dlogBlocks_disjoint` — the disjointness the framing half will consume:
    distinct primes own disjoint scratch blocks, provided `stride` covers one block.

  NO new axioms, no `sorry`, and no value theorem is claimed here — the value step is the next
  increment and it is a REUSE of `residueBody_srcRead`, not a new derivation.
-/
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RnsResidueFoldLive

namespace FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Audit.Gidney2025.RnsResidueFold
open FormalRV.Audit.Gidney2025.RnsResidueFoldLive
open FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul (seqAllG applyNat_seqAllG_range_succ)

set_option autoImplicit false

/-! ## §1. The per-prime offsets

One `stride` per prime, applied to EVERY scratch base the body uses, so prime `j`'s body is a
translate of prime `0`'s. -/

/-- Prime `j`'s dlog scratch base. -/
def dlogBaseAt (dlogBase stride j : Nat) : Nat := dlogBase + j * stride

/-- Prime `j`'s live residue band. -/
def residBandAt (residBase W j : Nat) : Nat := residBase + j * W

/-- ★ The offsets are strictly increasing in `j` once the stride is positive — the shape every
disjointness argument below needs. -/
theorem dlogBaseAt_lt_succ (dlogBase stride j : Nat) (hs : 0 < stride) :
    dlogBaseAt dlogBase stride j < dlogBaseAt dlogBase stride (j + 1) := by
  simp only [dlogBaseAt, Nat.succ_mul]
  omega

/-- ★★ DISJOINT SCRATCH BLOCKS: if the stride covers a whole block of `blk` wires, then distinct
primes' blocks do not overlap.  This is the statement the cross-prime framing half consumes — and it
is the entire content of "each prime starts fresh". -/
theorem dlogBlocks_disjoint (dlogBase stride blk j j' : Nat)
    (hblk : blk ≤ stride) (hne : j < j') :
    dlogBaseAt dlogBase stride j + blk ≤ dlogBaseAt dlogBase stride j' := by
  simp only [dlogBaseAt]
  have hmul : (j + 1) * stride ≤ j' * stride := Nat.mul_le_mul_right _ (by omega)
  have hsucc : (j + 1) * stride = j * stride + stride := Nat.succ_mul j stride
  omega

/-- ★★ …and the residue bands are likewise disjoint at stride `W`. -/
theorem residBands_disjoint (residBase W j j' : Nat) (hne : j < j') :
    residBandAt residBase W j + W ≤ residBandAt residBase W j' := by
  simp only [residBandAt]
  have hmul : (j + 1) * W ≤ j' * W := Nat.mul_le_mul_right _ (by omega)
  have hsucc : (j + 1) * W = j * W + W := Nat.succ_mul j W
  omega

/-! ## §2. The offset-base fold

Same per-prime body as `rnsResidueFoldLive`; the ONLY change is that every scratch base is offset by
`j * stride`, so each prime's body is a translate and sees `dlog0 = 0`. -/

/-- **[OBJECT] — THE DISJOINT-SCRATCH RNS FOLD.**  `residueBodyLive` at prime `j`'s OWN scratch. -/
def rnsResidueFoldDisjoint
    (w bits dlogBase stride addOff ancOff addrOff yOff : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcOff : Nat) (residBase W : Nat)
    (w3 numP : Nat) : Gate :=
  seqAllG ((List.range numP).map
    (fun j =>
      residueBodyLive w bits
        (dlogBaseAt dlogBase stride j)
        (dlogBaseAt dlogBase stride j + addOff)
        (dlogBaseAt dlogBase stride j + ancOff)
        (dlogBaseAt dlogBase stride j + addrOff)
        (dlogBaseAt dlogBase stride j + yOff)
        Tfam numWin nlow
        (pFam j) (gFam j) (gInvFam j) bits3 numWin3 numExpWin3
        (dlogBaseAt dlogBase stride j + srcOff)
        (residBandAt residBase W j) W w3))

/-- **Fold peel** — the last prime's body applied to the `numP`-prefix fold.  Mirrors
`rnsResidueFoldLive_succ`; the proof is the same `applyNat_seqAllG_range_succ`. -/
theorem rnsResidueFoldDisjoint_succ
    (w bits dlogBase stride addOff ancOff addrOff yOff : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcOff : Nat) (residBase W : Nat)
    (w3 numP : Nat) (f0 : Nat → Bool) :
    Gate.applyNat (rnsResidueFoldDisjoint w bits dlogBase stride addOff ancOff addrOff yOff Tfam
        numWin nlow pFam gFam gInvFam bits3 numWin3 numExpWin3 srcOff residBase W w3 (numP + 1)) f0
      = Gate.applyNat
          (residueBodyLive w bits
            (dlogBaseAt dlogBase stride numP)
            (dlogBaseAt dlogBase stride numP + addOff)
            (dlogBaseAt dlogBase stride numP + ancOff)
            (dlogBaseAt dlogBase stride numP + addrOff)
            (dlogBaseAt dlogBase stride numP + yOff)
            Tfam numWin nlow
            (pFam numP) (gFam numP) (gInvFam numP) bits3 numWin3 numExpWin3
            (dlogBaseAt dlogBase stride numP + srcOff)
            (residBandAt residBase W numP) W w3)
          (Gate.applyNat (rnsResidueFoldDisjoint w bits dlogBase stride addOff ancOff addrOff yOff
            Tfam numWin nlow pFam gFam gInvFam bits3 numWin3 numExpWin3 srcOff residBase W w3 numP)
            f0) := by
  unfold rnsResidueFoldDisjoint
  exact applyNat_seqAllG_range_succ _ numP f0

/-- **[OBJECT] — the disjoint fold IS a pure `Gate`.** -/
theorem rnsResidueFoldDisjoint_isGate
    (w bits dlogBase stride addOff ancOff addrOff yOff : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcOff : Nat) (residBase W : Nat)
    (w3 numP : Nat) :
    ∃ g : Gate, rnsResidueFoldDisjoint w bits dlogBase stride addOff ancOff addrOff yOff Tfam
      numWin nlow pFam gFam gInvFam bits3 numWin3 numExpWin3 srcOff residBase W w3 numP = g :=
  ⟨_, rfl⟩

/-- ★ THE EMPTY FOLD IS THE IDENTITY — the base case the induction over primes starts from, and the
reason prime `0`'s body sees the clean canonical input unchanged. -/
theorem rnsResidueFoldDisjoint_zero
    (w bits dlogBase stride addOff ancOff addrOff yOff : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (pFam gFam gInvFam : Nat → Nat) (bits3 numWin3 numExpWin3 : Nat)
    (srcOff : Nat) (residBase W : Nat)
    (w3 : Nat) (f0 : Nat → Bool) :
    Gate.applyNat (rnsResidueFoldDisjoint w bits dlogBase stride addOff ancOff addrOff yOff Tfam
      numWin nlow pFam gFam gInvFam bits3 numWin3 numExpWin3 srcOff residBase W w3 0) f0 = f0 := by
  unfold rnsResidueFoldDisjoint
  simp only [List.range_zero, List.map_nil, seqAllG]
  rfl

/-- ★★★★★ **THE STRUCTURAL PAYOFF, as a statement about the layout rather than the values.**  At
stride `≥ blk` every prime owns a scratch block disjoint from every other prime's, and the residue
bands are disjoint at stride `W`.  That is exactly the hypothesis under which the ALREADY-PROVEN
fresh-prime read-off `RnsResidueFold.residueBody_srcRead` (which fixes `dlog0 = 0`) becomes available
at EVERY `j`, instead of only at `j = 0`.

★ Stated as a conjunction over an arbitrary pair `j < j'` so it is a property of the LAYOUT, usable by
the framing half without re-deriving anything. -/
theorem disjoint_layout (dlogBase stride blk residBase W j j' : Nat)
    (hblk : blk ≤ stride) (hne : j < j') :
    dlogBaseAt dlogBase stride j + blk ≤ dlogBaseAt dlogBase stride j' ∧
    residBandAt residBase W j + W ≤ residBandAt residBase W j' :=
  ⟨dlogBlocks_disjoint dlogBase stride blk j j' hblk hne,
   residBands_disjoint residBase W j j' hne⟩

/-! ## §3. ★★★★★ THE ENABLING HALF — the base-dependent hypotheses hold at EVERY prime

`RnsResidueFold.residueBody_srcRead` is the PROVEN fresh-prime residue read-off, and it is what
option B exists to make available at every `j`.  Of its ~16 hypotheses, only three mention a BASE:

    hL   : ∀ k, ContigLayout w bits dlogBase addBase ancBase addrBase yBase k
    hgap : dlogBase + bits ≤ addBase
    hEB  : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase

Every other hypothesis (`hw`, `hTb`, `hp`, `hpn`, `hnb`, `hDreg`, `hbits3`, `hexpwin`, `hp2`, `hg`, …)
is about widths, the table family and the primes — base-INDEPENDENT, so it transports to prime `j`
unchanged with no work at all.

★★★★★ AND THE THREE THAT DO MENTION A BASE ARE FREE, for structural reasons rather than by re-proof:

* `ContigLayout` is a structure whose five fields are all RELATIVE relations between the bases
  (`RealModexpLoop1Contig.lean:100-110`).  Because `rnsResidueFoldDisjoint` places prime `j`'s bases at
  FIXED OFFSETS from its own `dlogBaseAt`, each field reduces to an offset inequality with the `j *
  stride` cancelling — so one `j`-INDEPENDENT set of offset conditions gives `ContigLayout` at every
  prime.  `contigLayout_at_offsets` below.
* `hgap` is literally `ContigLayout`'s first field, so it comes with it.
* `EBaseOK` (`RealModexpLoop3EBase.lean:92-94`) is a CONJUNCTION OF LOWER BOUNDS on `eBase`, hence
  MONOTONE — and `dlogBase ≤ dlogBaseAt dlogBase stride j` always.  `EBaseOK_mono` below.

⇒ The layout side of the `j ≥ 1` gap costs no number theory and no new framing.  What remains after
this section is the VALUE step: feeding these into `residueBody_srcRead` at prime `j`, which is an
APPLICATION of a proven theorem rather than a derivation. -/

open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig (ContigLayout)
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase (EBaseOK)

/-- ★★★ `EBaseOK` IS MONOTONE in the exponent base: both conjuncts bound something strictly/weakly
BELOW `eBase`, so raising the base preserves it. -/
theorem EBaseOK_mono {wE wM bits numWin numExpWin e e' : Nat}
    (h : EBaseOK wE wM bits numWin numExpWin e) (hle : e ≤ e') :
    EBaseOK wE wM bits numWin numExpWin e' :=
  ⟨lt_of_lt_of_le h.1 hle, le_trans h.2 hle⟩

/-- ★ Every prime's base is at or above the first prime's. -/
theorem dlogBase_le_dlogBaseAt (dlogBase stride j : Nat) :
    dlogBase ≤ dlogBaseAt dlogBase stride j := by
  simp only [dlogBaseAt]; omega

/-- ★★★★ `EBaseOK` AT EVERY PRIME, from the `j = 0` instance alone. -/
theorem EBaseOK_at_every_prime {wE wM bits numWin numExpWin dlogBase stride : Nat}
    (h : EBaseOK wE wM bits numWin numExpWin dlogBase) (j : Nat) :
    EBaseOK wE wM bits numWin numExpWin (dlogBaseAt dlogBase stride j) :=
  EBaseOK_mono h (dlogBase_le_dlogBaseAt dlogBase stride j)

/-- ★★★★★ **`ContigLayout` AT EVERY PRIME AND EVERY WINDOW, from `j`-INDEPENDENT OFFSET CONDITIONS.**

This is the enabling lemma of option B.  The `j * stride` translation cancels in all four relative
fields, and the fifth (`0 < dlogBase`) only weakens.  Note `anc_lt_y` needs `ancOff + w ≤ yOff` alone:
its right-hand side is `yOff + k * w`, which only grows in the window index `k`. -/
theorem contigLayout_at_offsets
    (w bits dlogBase stride addOff ancOff addrOff yOff : Nat)
    (hdlog : 0 < dlogBase)
    (hadd : bits ≤ addOff)
    (haddr : addOff + bits < addrOff)
    (hanc : addrOff + w ≤ ancOff)
    (hy : ancOff + w ≤ yOff)
    (j k : Nat) :
    ContigLayout w bits
      (dlogBaseAt dlogBase stride j)
      (dlogBaseAt dlogBase stride j + addOff)
      (dlogBaseAt dlogBase stride j + ancOff)
      (dlogBaseAt dlogBase stride j + addrOff)
      (dlogBaseAt dlogBase stride j + yOff) k where
  dlog_lt_add := by simp only [dlogBaseAt]; omega
  add_lt_addr := by simp only [dlogBaseAt]; omega
  addr_lt_anc := by simp only [dlogBaseAt]; omega
  anc_lt_y := by simp only [dlogBaseAt]; omega
  ctrl_lt_dlog := by simp only [dlogBaseAt]; omega

/-- ★★★ …and the adder gap, which is `ContigLayout`'s first field, therefore also at every prime. -/
theorem gap_at_offsets (w bits dlogBase stride addOff ancOff addrOff yOff : Nat)
    (hdlog : 0 < dlogBase) (hadd : bits ≤ addOff)
    (haddr : addOff + bits < addrOff) (hanc : addrOff + w ≤ ancOff)
    (hy : ancOff + w ≤ yOff) (j : Nat) :
    dlogBaseAt dlogBase stride j + bits ≤ dlogBaseAt dlogBase stride j + addOff :=
  (contigLayout_at_offsets w bits dlogBase stride addOff ancOff addrOff yOff
    hdlog hadd haddr hanc hy j 0).dlog_lt_add

/-- ★★★★★ **THE ENABLING PACKAGE.**  Under `j`-independent offset conditions, ALL THREE base-dependent
hypotheses of `residueBody_srcRead` hold at EVERY prime `j` — simultaneously, and with the layout
disjointness of §1 alongside them.

★ This is the statement that turns the `j ≥ 1` gap from "needs the accumulated-dlog number theory" into
"apply the proven fresh-prime theorem at a translated base". -/
theorem srcRead_base_hypotheses_at_every_prime
    (w bits dlogBase stride addOff ancOff addrOff yOff : Nat)
    (w3 bits3 numWin3 numExpWin3 : Nat)
    (hdlog : 0 < dlogBase)
    (hadd : bits ≤ addOff)
    (haddr : addOff + bits < addrOff)
    (hanc : addrOff + w ≤ ancOff)
    (hy : ancOff + w ≤ yOff)
    (hEB0 : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (j : Nat) :
    (∀ k, ContigLayout w bits
        (dlogBaseAt dlogBase stride j) (dlogBaseAt dlogBase stride j + addOff)
        (dlogBaseAt dlogBase stride j + ancOff) (dlogBaseAt dlogBase stride j + addrOff)
        (dlogBaseAt dlogBase stride j + yOff) k)
    ∧ dlogBaseAt dlogBase stride j + bits ≤ dlogBaseAt dlogBase stride j + addOff
    ∧ EBaseOK w3 w3 bits3 numWin3 numExpWin3 (dlogBaseAt dlogBase stride j) :=
  ⟨fun k => contigLayout_at_offsets w bits dlogBase stride addOff ancOff addrOff yOff
      hdlog hadd haddr hanc hy j k,
   gap_at_offsets w bits dlogBase stride addOff ancOff addrOff yOff hdlog hadd haddr hanc hy j,
   EBaseOK_at_every_prime hEB0 j⟩

/-- ★★★★ **AND IT IS NOT VACUOUS** — the offset conditions are satisfiable, so the package above is not
an empty implication.  A concrete offset choice: `bits = 4`, `w = 2`, offsets `4 < 9`, `11`, `13`. -/
theorem offset_conditions_satisfiable :
    (0 < 1) ∧ (4 ≤ 4) ∧ (4 + 4 < 9) ∧ (9 + 2 ≤ 11) ∧ (11 + 2 ≤ 13) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- ★★★ …and the `ContigLayout` instance really is inhabited at those offsets, at every prime and
window — the joint witness, so no clause silently excludes the others. -/
theorem contigLayout_witness (stride j k : Nat) :
    ContigLayout 2 4 (dlogBaseAt 1 stride j) (dlogBaseAt 1 stride j + 4)
      (dlogBaseAt 1 stride j + 11) (dlogBaseAt 1 stride j + 9)
      (dlogBaseAt 1 stride j + 13) k :=
  contigLayout_at_offsets 2 4 1 stride 4 11 9 13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) j k


end FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint

#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.dlogBaseAt_lt_succ
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.dlogBlocks_disjoint
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.residBands_disjoint
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.rnsResidueFoldDisjoint_succ
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.rnsResidueFoldDisjoint_isGate
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.rnsResidueFoldDisjoint_zero
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.disjoint_layout
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.EBaseOK_mono
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.dlogBase_le_dlogBaseAt
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.EBaseOK_at_every_prime
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.contigLayout_at_offsets
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.gap_at_offsets
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.srcRead_base_hypotheses_at_every_prime
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.offset_conditions_satisfiable
#verify_clean FormalRV.Audit.Gidney2025.RnsResidueFoldDisjoint.contigLayout_witness
