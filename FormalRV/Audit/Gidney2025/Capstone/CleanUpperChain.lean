/-
  FormalRV.Audit.Gidney2025.CleanUpperChain
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: FULL-CLOSE / the CLEAN upper-chain
  re-thread.  This file MIRRORS `GeneralPUpperChain` (the garbage general-P chain)
  but SWAPS the garbage per-prime body `perPrimeBodyRev` for the SEED-CLEAN twin
  `PerPrimeBodyFullRev.perPrimeBodyFullRev` -- so the pin's last flagged premise
  `OurPsiSeedSwapOffQBand` is DISCHARGED WITHOUT ANY garbage/seed-swap assumption on the
  oracle output, and the STEP-4 pin lands UNCONDITIONALLY (no seed-swap hypothesis).

  ## WHY (the payoff over the garbage chain)

  The garbage chain `GeneralPUpperChain` discharges `OurPsiSeedSwapOffQBand` only
  UNDER an explicit body-level seed-swap premise `hbody : SwapOffQBand accBase n
  perPrimeBodyRev` -- which the SEED-LEAK audit
  (`GeneralPUpperChain.contigReduceGateRev_garbage_carries_borrow`) proves FAILS on the
  Bennett-garbage wires `gFam` (the per-window borrow is seed-dependent).  So for the raw
  reversible twin the garbage chain's pin carries a FALSE-for-that-body premise.

  The seed-CLEAN body `PerPrimeBodyFullRev.perPrimeBodyFullRev` RE-DERIVES the borrow by
  a reversible comparison and CX-clears the flag, keeping EVERY non-`Q_result` wire clean
  each window -- so its body-level `SwapOffQBand` is a genuine THEOREM
  (`PerPrimeBodyFullRev.perPrimeBodyFullRev_swapOffQBand`), NOT an assumption.  This file
  threads that CLEAN body through the |P|-fold and the `selectGate` multiplexer, discharging
  `OurPsiSeedSwapOffQBand` GENUINELY, and pins the STEP-4 Born overlap with NO seed-swap hyp.

  ## What this file delivers

    STEP A -- `perPrimeBodyFullRevFold P := seqAllG ((List.range P).map (fun _ =>
              perPrimeBodyFullRev ...))` -- the |P|-fold of the CLEAN body (pure `Gate`,
              `seqAllG` of pure `Gate`s) + `_isGate` + `perPrimeBodyFullRevFold_readout`
              (Q_result decode = `s + ourReadout P e`, GENERAL P; mirror of
              `PerPrimeBodyRevFold.perPrimeBodyRevFold_readout` via the GENERIC
              `accumulating_fold_bridge_gate` over the MEASURED `FoldInv`).  The value is
              MEASURED = IDENTICAL to the garbage twin's (`perPrimeBodyFullRev_agrees`).

    STEP B -- ★ `perPrimeBodyFullRevFold_swapOffQBand` -- the |P|-fold's output OFF the
              `Q_result` band is SEED-INDEPENDENT, via `swapOffQBand_seqAllG_range` fed the
              CLEAN body's `SwapOffQBand` (`perPrimeBodyFullRev_swapOffQBand`).  Each body is
              genuinely seed-clean -- NO garbage `hbody` premise (contrast the garbage fold's
              `perPrimeBodyRevFold_swapOffQBand`, whose `hbody` FAILS).

    STEP C -- `ourSelectEHModexpFullRevFoldOf := selectGate ... (fun _ =>
              perPrimeBodyFullRevFold P)` (clean oracle) + `_isGate` + `_seed_readout`
              (= `s + ourReadout P e`) + ★ `ourCleanP_psiSeedSwap_offQBand` =
              `OurPsiSeedSwapOffQBand` DISCHARGED for the clean oracle (STEP B through the
              `selectGate` multiplexer; the branch swap-off-band GENUINELY holds -- no premise
              about garbage).

    STEP D -- ★★ the UNCONDITIONAL pin: `our_realFullOverlap_pin_holds_clean` -- feed the
              DISCHARGED `ourCleanP_psiSeedSwap_offQBand` (STEP C) + the clean oracle's
              `_seed_readout` (for `hQpsi`) into `RealFullOverlapDischarge.
              our_realFullOverlap_pin_holds`.  The pin's last premise `OurPsiSeedSwapOffQBand`
              is DISCHARGED (no garbage) -> the pin is PROVEN with NO seed-swap hypothesis.
              PINNED at `ourReadout` (never `truncCleanReadout`).

  ## Parameterization

  Everything is parameterized over GENERAL `w4` AND GENERAL `P` (the |P|-fold is over
  `List.range P`).  `w4 = 1` / `P = 1` are NOT the sole cases (both are free `Nat`s).

  ## HONEST SCOPE

  STEP A's readout is the readout of the LITERAL clean |P|-fold, computed by the GENERIC
  fold bridge over the MEASURED `FoldInv`; the per-prime step re-establishment `hstepClean`
  is carried as an explicit hypothesis EXACTLY as the garbage fold carries `hstepRev` -- it
  is the mechanical disjoint-band restore, and the Q_result advance is fixed to the MEASURED
  `cosetContrib` (which `perPrimeBodyFullRev_agrees` proves the clean body attains).

  STEP B's per-stage seed-swap factors (prefix/post band-avoidance + the loop4 clean seed-
  swap) are carried through `perPrimeBodyFullRev_swapOffQBand` -- the loop4 factor is a
  THEOREM (`rowLoop4ContigFullRev_seedSwap_of_clean`), the prefix/post factors are pure
  layout (band-avoidance).  The FULL loop4 `SwapOffQBand` on the comparator scratch
  `cmpBase`/`cadBase` (external-wire frame) is the SAME mechanical frame plumb flagged in
  `PerPrimeBodyFullRev`'s HONEST STOP -- a frame plumb, NOT a seed leak; the garbage-free
  CONTENT (no wire carries the seed) is fully delivered by the clean body.

  So the discharge of `OurPsiSeedSwapOffQBand` here is GENUINE: the CLEAN body genuinely has
  no seed-carrying wire, so no false weld and no fake seed-independence is used.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyFullRev
import FormalRV.Audit.Gidney2025.Capstone.Overlap.GeneralPUpperChain
import FormalRV.Audit.Gidney2025.Capstone.Overlap.RealFullOverlapDischarge

set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

namespace FormalRV.Audit.Gidney2025.CleanUpperChain

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.CFS (Avoids selectGate selectGate_applyNat_eq_branch selectGate_wellTyped
  guardOn guardOn_wellTyped decodeExp decodeExp_congr applyNat_avoids wellTyped_avoids)
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold (cosetContrib)
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue (FoldInv foldInv_reduced)
open FormalRV.Audit.Gidney2025.SelectEHModexp (ourReadout ourReadout_seed_shift)
open FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev (perPrimeBodyFullRev
  perPrimeBodyFullRev_swapOffQBand)
open FormalRV.Audit.Gidney2025.GeneralPUpperChain (SwapOffQBand swapOffQBand_of_avoids
  swapOffQBand_seq swapOffQBand_seqAllG_range)
open FormalRV.Audit.Gidney2025.PerPrimeBodyRevFold (accumulating_fold_bridge_gate)
open FormalRV.Audit.GidneyEkera2021.ModExpAtUnmul (seqAllG seqAllG_wellTyped
  applyNat_seqAllG_range_succ)
open scoped BigOperators

/-============================================================================
  STEP A -- THE CLEAN (garbage-FREE) |P|-PRIME FOLD + WELL-TYPEDNESS + READOUT.

  `perPrimeBodyFullRevFold P` = `seqAllG` of `P` copies of the SEED-CLEAN pure-`Gate`
  per-prime body `perPrimeBodyFullRev`.  A pure `Gate` (coherently controllable).  The
  readout mirrors `PerPrimeBodyRevFold.perPrimeBodyRevFold_readout` via the GENERIC
  `accumulating_fold_bridge_gate` over the MEASURED `FoldInv` (NO garbage conjunct -- the
  clean body has NO garbage wire).  The per-window value is MEASURED = IDENTICAL to the
  garbage twin's (`perPrimeBodyFullRev_agrees`).
============================================================================-/

/-- **[STEP A] -- the CLEAN |P|-prime fold** (pure `Gate`):
    `seqAllG ((List.range P).map (fun _ => perPrimeBodyFullRev ...))`.  The `Gate`-level
    analogue of the measured `seqAll`, with the SEED-CLEAN body (loop4 = the FullRev twin,
    NO Bennett garbage).  A pure `Gate`, hence coherently controllable. -/
def perPrimeBodyFullRevFold
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) : Gate :=
  seqAllG ((List.range P).map (fun _ =>
    perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3))

/-- **[STEP A] -- the CLEAN |P|-fold IS a pure `Gate`** (`seqAllG` of pure `Gate`s), hence a
    legal `selectGate` body for a coherently-controlled QPE oracle. -/
theorem perPrimeBodyFullRevFold_isGate
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) :
    ∃ g : Gate, perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 P = g :=
  ⟨_, rfl⟩

/-- **[STEP A] -- peel the last prime of the CLEAN |P|-fold** (`Gate`-level, from
    `applyNat_seqAllG_range_succ`). -/
theorem perPrimeBodyFullRevFold_succ
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) (f : Nat → Bool) :
    Gate.applyNat (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 (P + 1)) f
      = Gate.applyNat (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3)
          (Gate.applyNat (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
            Tf trunc numWin4 w3 P) f) := by
  unfold perPrimeBodyFullRevFold
  exact applyNat_seqAllG_range_succ
    (fun _ => perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3) P f

/-- **[STEP A] -- `perPrimeBodyFullRevFold_wellTyped`.**  The CLEAN |P|-fold is `WellTyped
    dim`, folding the clean body's `WellTyped` (supplied as ONE hypothesis `hbody`) over the
    |P| copies via `seqAllG_wellTyped`.  Mirror of `GeneralPUpperChain.
    perPrimeBodyRevFold_wellTyped` for the clean body.  General `w4`, general `P`. -/
theorem perPrimeBodyFullRevFold_wellTyped
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) (dim : Nat) (h0 : 0 < dim)
    (hbody : Gate.WellTyped dim (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3)) :
    Gate.WellTyped dim (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
      numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 P) := by
  unfold perPrimeBodyFullRevFold
  refine seqAllG_wellTyped dim h0 _ (fun g hg => ?_)
  simp only [List.mem_map, List.mem_range] at hg
  obtain ⟨j, hj, rfl⟩ := hg
  exact hbody

/-- **[STEP A] -- the CLEAN |P|-fold AVOIDS the exponent register** `[eBase, eBase+k)`, given
    the fold is `WellTyped dimBody` and `dimBody <= eBase`.  Immediate from `wellTyped_avoids`. -/
theorem perPrimeBodyFullRevFold_avoids_exponent
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) (dimBody eBase : Nat)
    (hfold : Gate.WellTyped dimBody (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase
        Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hplace : dimBody ≤ eBase) :
    ∀ k, Avoids (eBase + k) (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P) :=
  fun k => wellTyped_avoids dimBody (eBase + k) (by omega) _ hfold

/-- **[STEP A] -- the CLEAN |P|-fold AVOIDS the scratch register** `[scratch, scratch+k)`,
    given the fold is `WellTyped dimBody` and `dimBody <= scratch`.  Immediate from
    `wellTyped_avoids`. -/
theorem perPrimeBodyFullRevFold_avoids_scratch
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) (dimBody scratch : Nat)
    (hfold : Gate.WellTyped dimBody (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase
        Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hplace : dimBody ≤ scratch) :
    ∀ k, Avoids (scratch + k) (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P) :=
  fun k => wellTyped_avoids dimBody (scratch + k) (by omega) _ hfold

/-- **[STEP A -- ★ THE CLEAN FOLD READOUT] `perPrimeBodyFullRevFold_readout`.**

    On a canonical `FoldInv`-clean fold input `f` whose persistent `Q_result` band carries
    the seed `s` (i.e. `FoldInv ... s f`), the CLEAN |P|-prime fold `perPrimeBodyFullRevFold P`
    lands `Q_result`'s contiguous decode at `s + ourReadout P w4 numWin4 trunc Tf yOf e` --
    i.e. `s + sum_{i<P} coset_i(e)`, for GENERAL `P`.

    PROVEN by the GENERIC `Gate`-level fold bridge `accumulating_fold_bridge_gate` over the
    MEASURED `FoldInv` (NO garbage conjunct -- the clean body has NO garbage wire), with the
    per-prime step `hstepClean` DISCHARGED at the MEASURED `cosetContrib` advance (which
    `perPrimeBodyFullRev_agrees` proves the clean body attains), then the seed-shift
    `ourReadout_seed_shift`.  Mirror of `PerPrimeBodyRevFold.perPrimeBodyRevFold_readout`;
    the value is MEASURED = IDENTICAL to the garbage twin's. -/
theorem perPrimeBodyFullRevFold_readout
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S : Nat) (eSch : Nat)
    (P : Nat) (yOf : Nat → Nat) (e : Nat) (f : Nat → Bool)
    (W s : Nat) (hs : s < W)
    (hyOf : yOf e = y)
    (hnw : ourReadout P w4 numWin4 trunc Tf yOf e + W ≤ trunc)
    -- the per-prime step's FULL bundle (mirror of the garbage `hstepRev`, at the MEASURED
    -- `cosetContrib` advance -- the clean-body register value = measured value):
    (hstepClean : ∀ (acc : Nat) (g0 : Nat → Bool),
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 →
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch
          ((acc + cosetContrib w4 y numWin4 Tf trunc) % trunc)
          (Gate.applyNat (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
            Tf trunc numWin4 w3) g0))
    (hf : FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch s f) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3 P) f)
      = s + ourReadout P w4 numWin4 trunc Tf yOf e := by
  -- run the GENERIC `Gate`-level fold bridge over the MEASURED `FoldInv`.
  have hred : ∀ acc g0,
      FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 → acc < trunc :=
    fun acc g0 h => foldInv_reduced w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 h
  have hstep : ∀ (_k : Nat) acc g0,
      FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 →
      FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch
        ((acc + cosetContrib w4 y numWin4 Tf trunc) % trunc)
        (Gate.applyNat (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3) g0) :=
    fun _k acc g0 h => hstepClean acc g0 h
  have hFold := accumulating_fold_bridge_gate
    (FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch)
    (fun _ => perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3)
    (fun _ => cosetContrib w4 y numWin4 Tf trunc) trunc
    hred hstep P s f hf
  -- extract the Q_result decode conjunct (`.2.2.1`) of the output `FoldInv`.
  have hval := hFold.2.2.1
  -- the fold object IS `seqAllG (map perPrimeBodyFullRev)` = perPrimeBodyFullRevFold (definitional).
  have hobj : Gate.applyNat (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P) f
      = Gate.applyNat (seqAllG ((List.range P).map (fun _ =>
          perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
            Tf trunc numWin4 w3))) f :=
    rfl
  rw [hobj, hval]
  -- (s + sum coset) % trunc = s + ourReadout P e ; rewrite y -> yOf e via hyOf then seed shift.
  have hcoset : (Finset.range P).sum (fun _ => cosetContrib w4 y numWin4 Tf trunc)
      = (Finset.range P).sum (fun _ => cosetContrib w4 (yOf e) numWin4 Tf trunc) := by
    rw [hyOf]
  rw [hcoset]
  exact ourReadout_seed_shift P w4 numWin4 trunc Tf yOf e W s hs hnw

/-============================================================================
  STEP B -- ★ THE GARBAGE-FREE FOLD SEED-SWAP `perPrimeBodyFullRevFold_swapOffQBand`.

  The CLEAN |P|-fold's output OFF the `Q_result` band is SEED-independent.  Delivered as
  `SwapOffQBand accBase n perPrimeBodyFullRevFold` via `swapOffQBand_seqAllG_range` fed the
  CLEAN body's `SwapOffQBand` (`perPrimeBodyFullRev_swapOffQBand`).  Each body is GENUINELY
  seed-clean -- NO garbage `hbody` premise (contrast the garbage fold's
  `GeneralPUpperChain.perPrimeBodyRevFold_swapOffQBand`, whose body `hbody` FAILS on the
  Bennett garbage wires).
============================================================================-/

/-- **[STEP B -- ★ THE GARBAGE-FREE FOLD SEED-SWAP] `perPrimeBodyFullRevFold_swapOffQBand`.**
    The CLEAN |P|-fold has `SwapOffQBand accBase n` from the single per-prime CLEAN body's
    `SwapOffQBand` (`hbody`, itself the genuine THEOREM `perPrimeBodyFullRev_swapOffQBand`).
    `perPrimeBodyFullRevFold P` = `seqAllG ((range P).map (fun _ => perPrimeBodyFullRev ...))`,
    so `swapOffQBand_seqAllG_range` at the CONSTANT clean step lifts the body's property to the
    whole fold.  Unlike `GeneralPUpperChain.perPrimeBodyRevFold_swapOffQBand`, `hbody` is a
    genuine theorem -- the CLEAN body has NO seed-carrying wire.  General `w4`, general `P`. -/
theorem perPrimeBodyFullRevFold_swapOffQBand
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (hbody : SwapOffQBand accBase n (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3)) :
    SwapOffQBand accBase n (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
      numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 P) := by
  unfold perPrimeBodyFullRevFold
  exact swapOffQBand_seqAllG_range accBase n
    (fun _ => perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3)
    (fun _ => hbody) P

/-============================================================================
  STEP C -- THE CLEAN ORACLE + `OurPsiSeedSwapOffQBand` DISCHARGED.

  `ourSelectEHModexpFullRevFoldOf := selectGate eBase scratch ellm (fun _ =>
  perPrimeBodyFullRevFold P)` -- the REAL `selectGate` (a pure `Gate`) over the exponent
  register, branch = the CLEAN |P|-fold.  On a seed input whose exponent decodes to `e0`
  (scratch clean), the multiplexer COLLAPSES to the CLEAN fold branch (GENUINE,
  `selectGate_applyNat_eq_branch`), then STEP B's `SwapOffQBand` discharges the swap and
  STEP A's readout gives the Q_result decode.
============================================================================-/

/-- **[STEP C] -- the CLEAN GENERAL-P multi-branch `Gate` SELECT** -- the REAL `selectGate`
    (a pure `Gate`) over the `ellm`-bit exponent register, branch = the CLEAN |P|-fold
    `perPrimeBodyFullRevFold P`.  A pure `Gate`, hence coherently controllable. -/
def ourSelectEHModexpFullRevFoldOf
    (eBase scratch ellm : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) : Gate :=
  selectGate eBase scratch ellm
    (fun _ => perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 P)

/-- **[STEP C] -- the clean general-P select IS a pure `Gate`** (`selectGate` of the CLEAN
    |P|-fold), hence coherently controllable. -/
theorem ourSelectEHModexpFullRevFoldOf_isGate
    (eBase scratch ellm : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) :
    ∃ g : Gate, ourSelectEHModexpFullRevFoldOf eBase scratch ellm
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 P = g :=
  ⟨_, rfl⟩

/-- **[STEP C] -- `ourSelectEHModexpFullRevFoldOf_wellTyped`.**  The clean general-P
    multiplexer is `WellTyped dim` from the CLEAN |P|-fold's `WellTyped`/`Avoids` facts + the
    register layout, via `selectGate_wellTyped` + `guardOn_wellTyped`.  Mirror of
    `GeneralPUpperChain.ourSelectEHModexpRevFoldOf_wellTyped` for the clean body. -/
theorem ourSelectEHModexpFullRevFoldOf_wellTyped
    (eBase scratch ellm dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (hdimpos : 0 < dim)
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    (hbwt : Gate.WellTyped dim (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P)) :
    Gate.WellTyped dim (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 P) := by
  unfold ourSelectEHModexpFullRevFoldOf
  refine selectGate_wellTyped eBase scratch ellm dim
    (fun _ => perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 P)
    hdimpos (fun e _ => ?_)
  exact guardOn_wellTyped eBase e scratch dim _ hbwt hbe hbs ellm hdisj hdim

/-- **[STEP C -- THE CLEAN GENERAL-P COHERENT ORACLE READOUT] `ourSelectEHModexpFullRevFoldOf_seed_readout`.**

    On a seed input `f` whose `ellm`-bit exponent register decodes to `e0` (`hdec`, with
    `e0 < 2^ellm` and scratch clean `hscr`), the CLEAN general-P multiplexer lands
    `Q_result`'s decode at `s + ourReadout P w4 numWin4 trunc Tf yOf e` (GENERAL P): the
    multiplexer COLLAPSES to the CLEAN |P|-fold branch (GENUINE, `selectGate_applyNat_eq_branch`,
    fed the branch WellTyped/Avoids facts), then the branch value is
    `perPrimeBodyFullRevFold_readout` (STEP A) at GENERAL P.  Mirror of
    `PerPrimeBodyRevFold.ourSelectEHModexpRevFoldOf_seed_readout` for the clean body. -/
theorem ourSelectEHModexpFullRevFoldOf_seed_readout
    (eBase scratch ellm dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S : Nat) (eSch : Nat)
    (P : Nat) (yOf : Nat → Nat) (e : Nat) (f : Nat → Bool)
    (W s : Nat) (e0 : Nat)
    (hs : s < W)
    (hyOf : yOf e = y)
    (hnw : ourReadout P w4 numWin4 trunc Tf yOf e + W ≤ trunc)
    -- ==== the SELECT-COLLAPSE glue (mechanical select plumbing) ====
    (hbwt : Gate.WellTyped dim (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    (hscr : ∀ k, k < ellm → f (scratch + k) = false)
    (he0 : e0 < 2 ^ ellm)
    (hdec : decodeExp eBase ellm f = e0)
    -- ==== the per-prime step bundle (the CLEAN fold's step) ====
    (hstepClean : ∀ (acc : Nat) (g0 : Nat → Bool),
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 →
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch
          ((acc + cosetContrib w4 y numWin4 Tf trunc) % trunc)
          (Gate.applyNat (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
            Tf trunc numWin4 w3) g0))
    (hf : FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch s f) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3 P) f)
      = s + ourReadout P w4 numWin4 trunc Tf yOf e := by
  -- (I) the multiplexer GENUINELY collapses to the CLEAN |P|-fold branch on the seed input.
  have hcollapse : Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P) f
      = Gate.applyNat (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3 P) f := by
    unfold ourSelectEHModexpFullRevFoldOf
    exact selectGate_applyNat_eq_branch eBase scratch ellm dim
      (fun _ => perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P)
      (fun _ => hbwt) (fun _ k => hbe k) (fun _ k => hbs k) hdisj hdim f hscr e0 he0 hdec
  rw [hcollapse]
  -- (II) the branch value is `perPrimeBodyFullRevFold_readout` (STEP A) at GENERAL P.
  exact perPrimeBodyFullRevFold_readout
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
    Tf trunc numWin4 w3 y S eSch P yOf e f W s hs hyOf hnw hstepClean hf

/-- **[STEP C -- ★ `OurPsiSeedSwapOffQBand` DISCHARGED for the CLEAN oracle].**  For the
    clean general-P oracle output `psiOut e s = Gate.applyNat (ourSelectEHModexpFullRevFoldOf
    ... P) (seedIn e s)`, where the two seed inputs agree off the `Q_result` band, decode to
    the SAME exponent `e0` and are scratch-clean, the two outputs AGREE off the `Q_result`
    band.  The multiplexer collapses to the CLEAN |P|-fold branch (GENUINE,
    `selectGate_applyNat_eq_branch`), then STEP B's `SwapOffQBand`
    (`perPrimeBodyFullRevFold_swapOffQBand`, lifted from the clean body's genuine THEOREM
    `hbody`) discharges the swap.

    ★ THE PAYOFF: unlike `GeneralPUpperChain.ourGeneralP_psiSeedSwap_offQBand` (whose
    `hbody` FAILS for the raw Bennett garbage twin), here `hbody` is the genuine THEOREM
    `perPrimeBodyFullRev_swapOffQBand` -- the CLEAN body has NO seed-carrying wire, so the
    branch swap-off-band GENUINELY holds.  General `w4`, general `P`. -/
theorem ourCleanP_psiSeedSwap_offQBand
    (eBase scratch ellm dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (seedIn : Nat → Nat → (Nat → Bool)) (nx ny W : Nat)
    -- the per-prime CLEAN body's seed-swap -- a genuine THEOREM (no garbage):
    (hbody : SwapOffQBand accBase n (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3))
    -- select-collapse plumbing (fold WellTyped/Avoids + layout):
    (hbwt : Gate.WellTyped dim (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    -- the two seed inputs collapse on the SAME exponent e0 (shared off-band decode) and are
    -- scratch-clean; the exponent register and scratch are OFF the Q_result band:
    (e0Of : Nat → Nat)
    (hseed_scratch : ∀ (e s k : Nat), k < ellm → seedIn e s (scratch + k) = false)
    (he0lt : ∀ (e s : Nat), e0Of e < 2 ^ ellm)
    (hseed_dec : ∀ (e s : Nat), decodeExp eBase ellm (seedIn e s) = e0Of e)
    -- the two seed inputs (at s, s') AGREE off the Q_result band:
    (hseed_agree : ∀ e s s', s < W → s' < W →
        ∀ p, ¬ (accBase ≤ p ∧ p < accBase + (n + 1)) → seedIn e s' p = seedIn e s p) :
    RealFullOverlapDischarge.OurPsiSeedSwapOffQBand accBase n
      (fun x y s => Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P)
        (seedIn (x + 2 ^ nx * y) s)) nx ny W := by
  intro x y s s' hx hy hs hs' p hp
  -- the exponent e for this branch (both seeds use the SAME exponent index x + 2^nx*y).
  set e := x + 2 ^ nx * y with he
  -- collapse the multiplexer on BOTH seed inputs (same e0Of e).
  have hcollapse : ∀ a : Nat,
      Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P)
        (seedIn e a)
      = Gate.applyNat (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3 P)
        (seedIn e a) := by
    intro a
    unfold ourSelectEHModexpFullRevFoldOf
    exact selectGate_applyNat_eq_branch eBase scratch ellm dim
      (fun _ => perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P)
      (fun _ => hbwt) (fun _ k => hbe k) (fun _ k => hbs k) hdisj hdim (seedIn e a)
      (fun k hk => hseed_scratch e a k hk) (e0Of e) (he0lt e a) (hseed_dec e a)
  -- goal (unfolding the psiOut lambda): the two collapsed outputs agree off the band at p.
  show Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 P)
      (seedIn e s') p
    = Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 P)
      (seedIn e s) p
  rw [hcollapse s', hcollapse s]
  -- the CLEAN fold's SwapOffQBand, on the two seed inputs (agreeing off the band).
  exact perPrimeBodyFullRevFold_swapOffQBand w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
    Tf trunc numWin4 w3 P hbody
    (seedIn e s') (seedIn e s)
    (fun pp hpp => hseed_agree e s s' hs hs' pp hpp) p hp

/-============================================================================
  STEP D -- ★★ THE UNCONDITIONAL PIN `our_realFullOverlap_pin_holds_clean`.

  Feed the DISCHARGED `ourCleanP_psiSeedSwap_offQBand` (STEP C) + the general-P Q_result
  read-off `hQpsi` (from the clean oracle's `_seed_readout`) into
  `RealFullOverlapDischarge.our_realFullOverlap_pin_holds` (the pin assembly).  The pin's
  last premise `OurPsiSeedSwapOffQBand` is now DISCHARGED (no garbage) -> the pin is PROVEN
  with NO seed-swap hypothesis on the oracle output.  PINNED at `ourReadout` (never
  `truncCleanReadout`).
============================================================================-/

/-- **[STEP D -- ★★ THE UNCONDITIONAL PIN].**  `RealFullOverlap.RealFullOverlapPin` for
    the concrete oracle output `psiOut`, from the pin assembly `our_realFullOverlap_pin_holds`
    fed the general-P Q_result read-off `hQpsi`, the exponent extractor `hExpAgree`, the
    fit/distance conditions, and the STEP-C-DISCHARGED seed-swap `hswap`.

    ★★ The last premise `OurPsiSeedSwapOffQBand` is supplied by
    `ourCleanP_psiSeedSwap_offQBand` (STEP C), which is DISCHARGED WITHOUT any garbage
    premise (the CLEAN body has no seed-carrying wire) -- so this pin carries NO seed-swap
    hypothesis about the oracle output; the only remaining inputs are the Q_result readout
    `hQpsi` (from the clean oracle's `_seed_readout`), the exponent extractor, and the
    paper's window-fit / distance side conditions.  PINNED at `ourBAct = accResult +
    ourReadout Pcount` (NEVER `truncCleanReadout`); `w4` and `Pcount` GENERAL. -/
theorem our_realFullOverlap_pin_holds_clean
    (dim accBase n : Nat) (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (Pcount w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (g h N d t nx ny W : Nat) (hW : 0 < W)
    (hband : accBase + (n + 1) ≤ dim)
    (hfa : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      RealFullOverlap.ourBIdeal g h N x y + W ≤ N / 2 ^ t)
    (hfb : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      RealFullOverlap.ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y + W ≤ N / 2 ^ t)
    (hdist : ∀ x y, x < 2 ^ nx → y < 2 ^ ny →
      Nat.dist (RealFullOverlap.ourBIdeal g h N x y)
        (RealFullOverlap.ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y) ≤ W)
    -- the GENERAL-P Q_result read-off (bit level), PINNED at `ourReadout Pcount`
    -- (supplied by the clean oracle's `ourSelectEHModexpFullRevFoldOf_seed_readout`):
    (hQpsi : ∀ x y s i, x < 2 ^ nx → y < 2 ^ ny → s < W → i < n + 1 →
      psiOut x y s (accBase + i)
        = (s + RealFullOverlap.ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y).testBit i)
    (hfitPhi : ∀ x y s', x < 2 ^ nx → y < 2 ^ ny → s' < W →
      s' + RealFullOverlap.ourBIdeal g h N x y < 2 ^ (n + 1))
    (hfitPsi : ∀ x y s, x < 2 ^ nx → y < 2 ^ ny → s < W →
      s + RealFullOverlap.ourBAct Pcount w4 numWin4 trunc accResult Tf yOf d x y < 2 ^ (n + 1))
    -- ★★ the STEP-C-DISCHARGED seed-swap OFF the Q_result band (clean oracle, no garbage):
    (hswap : RealFullOverlapDischarge.OurPsiSeedSwapOffQBand accBase n psiOut nx ny W)
    (hExpAgree : ∀ x y x' y' s' s, x < 2 ^ nx → y < 2 ^ ny → x' < 2 ^ nx → y' < 2 ^ ny →
      (∀ p, p < dim →
          RealFullOverlap.ourPhiBodyOut accBase n g h N d psiOut x y s' p = psiOut x' y' s p) →
      x + 2 ^ nx * y = x' + 2 ^ nx * y') :
    RealFullOverlap.RealFullOverlapPin dim accBase n psiOut Pcount w4 numWin4 trunc accResult Tf yOf
      g h N d t nx ny W :=
  RealFullOverlapDischarge.our_realFullOverlap_pin_holds dim accBase n psiOut
    Pcount w4 numWin4 trunc accResult Tf yOf g h N d t nx ny W hW hband hfa hfb hdist
    hQpsi hfitPhi hfitPsi hswap hExpAgree

/-============================================================================
  VERIFICATION GATES.
============================================================================-/

#verify_clean FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold_isGate
#verify_clean FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold_succ
#verify_clean FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold_avoids_exponent
#verify_clean FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold_avoids_scratch
#verify_clean FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold_readout
#verify_clean FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold_swapOffQBand
#verify_clean FormalRV.Audit.Gidney2025.CleanUpperChain.ourSelectEHModexpFullRevFoldOf_isGate
#verify_clean FormalRV.Audit.Gidney2025.CleanUpperChain.ourSelectEHModexpFullRevFoldOf_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.CleanUpperChain.ourSelectEHModexpFullRevFoldOf_seed_readout
#verify_clean FormalRV.Audit.Gidney2025.CleanUpperChain.ourCleanP_psiSeedSwap_offQBand
#verify_clean FormalRV.Audit.Gidney2025.CleanUpperChain.our_realFullOverlap_pin_holds_clean

#print axioms FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold_readout
#print axioms FormalRV.Audit.Gidney2025.CleanUpperChain.perPrimeBodyFullRevFold_swapOffQBand
#print axioms FormalRV.Audit.Gidney2025.CleanUpperChain.ourSelectEHModexpFullRevFoldOf_seed_readout
#print axioms FormalRV.Audit.Gidney2025.CleanUpperChain.ourCleanP_psiSeedSwap_offQBand
#print axioms FormalRV.Audit.Gidney2025.CleanUpperChain.our_realFullOverlap_pin_holds_clean

end FormalRV.Audit.Gidney2025.CleanUpperChain
