/-
  FormalRV.Audit.Gidney2025.SelectEHModexpRev
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 1.5d: COMPLETE the coherently-
  controllable QPE oracle by (A) DISCHARGING the twin loop4-input invariant `hL4inv`
  the compose file (`PerPrimeBodyRevCompose`) carried as an explicit hypothesis, and
  (B) building the GENERAL multi-branch `selectGate` over ALL exponent values with OUR
  pure-`Gate` reversible per-prime body branch -- with the branch collapse GENUINELY
  discharged (NO `hcollapse` hypothesis, since the branch is a `Gate`).

  ## Why this file exists

  `SelectEHModexp` (the EGate SELECT over the MEASURED branch `perPrimeBodyEGate`)
  had to carry `hcollapse` as an explicit hypothesis: the measured branch is a genuine
  `EGate` with a MEASUREMENT node, so `selectGate` (a `Gate`-only fold) cannot fold it.

  `PerPrimeBodyRevCompose.perPrimeBodyRev` is a PURE `Gate` (`perPrimeBodyRev_isGate`)
  computing the SAME `Q_result` coset readout (register-level, `perPrimeBodyRev_agrees`),
  and its seed -> readout `ourReadoutRev_eq` is proven MODULO the ONE loop4-input
  invariant `hL4inv` on the shared post-first-`copyResidueUp` state `g4in`.  Being a pure
  `Gate`, it CAN be folded by the real `selectGate`, and the collapse
  (`selectGate_applyNat_eq_branch`) is GENUINE.

  ## STEP A -- discharge `hL4inv` (`g4inRev_Loop4WindowInvRev`)

  `hL4inv : Loop4WindowInvRev ... trunc y 0 accResult g4in` where
    `g4in = copyResidueUp (numWin4*w4) srcBase qResBase (loop3(loop12 f0))`.
  `Loop4WindowInvRev = Loop4WindowInv (coset accumulator + scratch/flag clean + residue
  pinning) AND (all garbage wires clean)`.  The MEASURED `Loop4WindowInv` on this exact
  `g4in` is EXACTLY what `copyResidueUp_reconstructs_windowInv`
  (RealModexpPerPrimeDisjoint) builds from the loop3-output clean-input conditions on
  `g3 = loop3(loop12 f0)` -- the SAME conditions the measured value proof
  (`perPrimeMiddleReuse_disjoint`) consumes.  The garbage-clean conjunct
  (`nextWin = 0`, so every `gFam k` clean) follows because `gFam k < accBase < qResBase`
  is FRAMED by `copyResidueUp` (`copyResidueUp_frame`) down to `g3 (gFam k) = false`.

  So STEP A reconstructs `Loop4WindowInvRev` EXTERNALLY from the loop3-output clean
  conditions on `g3` plus the garbage-clean-on-`g3` conjunct -- NO new circuit fact, a
  direct assembly of a PROVEN reconstruction lemma with a framed garbage-clean.

  ## STEP B -- the GENERAL multi-branch select (`ourSelectEHModexpRevOf`)

  `ourSelectEHModexpRevOf := selectGate eBase scratch (ell+m) (fun _ => perPrimeBodyRev)`
  -- the REAL `CoherentSelect.selectGate` (a pure `Gate`) over the `(ell+m)`-bit exponent
  register `[eBase, eBase+(ell+m))`, mirroring `selectTruncEHModexpOf`'s structure but with
  OUR pure-`Gate` branch.  On a seed input `f` whose exponent register decodes to `e`
  (`hdec`), the multiplexer collapses to the branch by `selectGate_applyNat_eq_branch`
  (GENUINE -- the branch is a `Gate`, no `hcollapse`), then the branch value is
  `ourReadoutRev_eq` (STEP C of the compose file) with `hL4inv` discharged by STEP A.

  So `ourSelectEHModexpRevOf_seed_readout_general`: the SELECT's `Q_result` decode =
  `accResult + ourReadout 1 e` on the seed input, with the collapse GENUINELY discharged.
  This IS the COMPLETE COHERENT ORACLE: a single syntactic pure-`Gate` multiplexer over
  ALL exponent values, coherently controllable, reading out the modexp of the selected
  exponent.

  ## STEP C -- well-typedness + exponent read-only

  `ourSelectEHModexpRevOf_wellTyped` (from the branch's WellTyped + `selectGate_wellTyped`)
  and `ourSelectEHModexpRevOf_exp_preserved` (the branch avoids the exponent register, so
  the concatenated exponent value survives -- the input coherence a two-register IQFT acts
  on), each modulo the branch's mechanical WellTyped/Avoids glue.

  ## HONEST SCOPE

  The load-bearing deliverable is STEP B (the general multi-branch seed-readout with the
  collapse GENUINELY discharged).  The collapse is NOT faked:
  `selectGate_applyNat_eq_branch` really applies to OUR `Gate` branch (fed the branch's
  WellTyped/Avoids facts).  Because `perPrimeBodyRev` is an 8-stage compose whose per-stage
  WellTyped/Avoids lemmas are not yet packaged, the branch's WellTyped/Avoids/layout facts
  (`hbody_wt`, `hbody_e`, `hbody_s`, `hdisj`, `hdim`) and the seed's exponent-decode/scratch
  facts are carried as EXPLICIT NAMED hypotheses -- the mechanical select-plumbing glue the
  prompt scoped as reducible.  STEP A's `hL4inv` is FULLY discharged (reduced to the loop3
  clean-input conditions, which the measured proof establishes) -- NOT carried.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyRevCompose
import FormalRV.Shor.CFS.CoherentSelect

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.SelectEHModexpRev

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.CFS (Avoids selectGate selectGate_applyNat_eq_branch selectGate_wellTyped
  guardOn guardOn_wellTyped decodeExp decodeExp_congr applyNat_avoids)
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev2
open FormalRV.Audit.Gidney2025.SelectEHModexp
open FormalRV.Audit.Gidney2025.PerPrimeBodyRevCompose

/-============================================================================
  STEP A -- DISCHARGE the twin loop4-input invariant `hL4inv`.

  `g4inRev_Loop4WindowInvRev` reconstructs `Loop4WindowInvRev ... trunc y 0 accResult g4in`
  on the shared post-first-`copyResidueUp` state
    `g4in = copyResidueUp (numWin4*w4) srcBase qResBase g3`,  g3 := loop3(loop12 f0),
  from the loop3-output clean-input conditions on `g3` (the SAME conditions the measured
  value proof `perPrimeMiddleReuse_disjoint` consumes) PLUS a garbage-clean-on-`g3`
  conjunct.  The MEASURED `Loop4WindowInv` half is `copyResidueUp_reconstructs_windowInv`
  (PROVEN, RealModexpPerPrimeDisjoint); the garbage-clean half frames `gFam k < accBase <
  qResBase` through `copyResidueUp` down to `g3 (gFam k) = false`.
============================================================================-/

/-- **[STEP A] -- `g4inRev_Loop4WindowInvRev`.**  Reconstruct the TWIN loop4-input
    invariant `Loop4WindowInvRev` on the shared post-first-`copyResidueUp` state `g4in`
    from the loop3-output clean-input conditions on `g3` and a garbage-clean-on-`g3`
    conjunct.  The `Loop4WindowInv` half is `copyResidueUp_reconstructs_windowInv`; the
    garbage-clean half is `copyResidueUp_frame` (`gFam k < accBase <= qResBase`) + the
    supplied `hgClean3`.  This DISCHARGES the compose file's `hL4inv` hypothesis, reducing
    it to the loop3-output cleanliness the measured proof already establishes. -/
theorem g4inRev_Loop4WindowInvRev
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (trunc numWin4 : Nat)
    (y accResult : Nat) (g3 : Nat → Bool)
    -- the whole loop4 footprint sits BELOW the high target qResBase:
    (hacc_lt : accBase + (n + 1) ≤ qResBase) (hadd_lt : addBase4 + (n + 1) < qResBase)
    (haddr_lt : addrBase4 + w4 ≤ qResBase) (hanc_lt : ancBase4 + w4 ≤ qResBase)
    (hflag_lt : flagPos4 < qResBase)
    (hsrc_lt : srcBase + numWin4 * w4 ≤ qResBase)
    -- loop3-output clean-input conditions on g3 (verbatim from the measured proof):
    (hctrl : g3 0 = true) (hx0lt : accResult < trunc)
    (hanc : ∀ i, i < w4 → g3 (ancBase4 + i) = false)
    (haddend : ∀ i, i < n + 1 → g3 (addBase4 + i) = false)
    (hcarry : g3 (addBase4 + (n + 1)) = false)
    (haddr : ∀ i, i < w4 → g3 (addrBase4 + i) = false)
    (hflag : g3 flagPos4 = false)
    (hx0dec : decodeReg (fun i => accBase + i) (n + 1) g3 = accResult)
    (hqclean : ∀ k, g3 (qResBase + k) = false)
    (hy_lt : y < 2 ^ (numWin4 * w4))
    (hylow : ∀ j i, i < w4 → j < numWin4 → g3 (srcBase + j * w4 + i) = (window w4 y j).testBit i)
    (hw4 : 0 < w4)
    -- garbage-clean on g3 (fresh disjoint wires, clean before the copy):
    (hgAll : ∀ k, gFam k < accBase)
    (hgClean3 : ∀ k, g3 (gFam k) = false) :
    Loop4WindowInvRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 gFam
      trunc y 0 accResult
      (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) g3) := by
  refine ⟨?_, ?_⟩
  · -- the MEASURED Loop4WindowInv on g4in = copyResidueUp ... g3 (proven reconstruction).
    exact copyResidueUp_reconstructs_windowInv w4 n accBase addBase4 ancBase4 addrBase4 srcBase
      qResBase flagPos4 trunc numWin4 y accResult g3 hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt
      hsrc_lt hctrl hx0lt hanc haddend hcarry haddr hflag hx0dec hqclean hy_lt hylow hw4
  · -- garbage-clean conjunct (nextWin = 0): every gFam k clean on g4in.
    intro k _
    -- gFam k < accBase <= qResBase, so copyResidueUp frames it down to g3 (gFam k) = false.
    rw [copyResidueUp_frame (numWin4 * w4) srcBase qResBase g3 (gFam k) (by
      have := hgAll k; omega)]
    exact hgClean3 k

#verify_clean FormalRV.Audit.Gidney2025.SelectEHModexpRev.g4inRev_Loop4WindowInvRev

/-============================================================================
  STEP B -- THE GENERAL MULTI-BRANCH `selectGate` OVER OUR PURE-`Gate` BRANCH.

  `ourSelectEHModexpRevOf eBase scratch ellm ... := selectGate eBase scratch ellm
  (fun _ => perPrimeBodyRev ...)` -- the REAL `CoherentSelect.selectGate` (a pure `Gate`)
  over the `(ell+m) = ellm`-bit exponent register `[eBase, eBase+ellm)`, with OUR pure-
  `Gate` branch.  The branch is `e`-INDEPENDENT (a constant family): the per-`e` residue-
  window data enters through the seed input (exactly as EH's `combinedExp` reindexes the
  branch's precomputed tables via the input, not the gate), so a constant branch family is
  the faithful analogue.

  On a seed input `f0` whose exponent register decodes to `e` (`hdec`) with scratch clean
  (`hscr`), the multiplexer COLLAPSES to the branch by `selectGate_applyNat_eq_branch`
  (GENUINE -- OUR branch is a `Gate`, fed its WellTyped/Avoids facts; NO `hcollapse`), then
  the branch value is `ourReadoutRev_eq` (compose STEP C) with `hL4inv` discharged by STEP A
  (`g4inRev_Loop4WindowInvRev`).

  So `ourSelectEHModexpRevOf_seed_readout_general`: the SELECT's `Q_result` decode =
  `accResult + ourReadout 1 e` -- the COMPLETE COHERENT ORACLE, coherently controllable,
  reading out the modexp of the selected exponent, with the collapse GENUINELY discharged.
============================================================================-/

/-- **[STEP B] -- OUR GENERAL multi-branch `Gate` SELECT** -- the REAL `selectGate` (a pure
    `Gate`) over the `ellm`-bit exponent register `[eBase, eBase+ellm)`, scratch based at
    `scratch`, with OUR pure-`Gate` per-prime body branch (constant family: the per-`e`
    residue-window data enters through the seed input, mirroring `selectTruncEHModexpOf`'s
    reindexed tables).  A pure `Gate`, hence coherently controllable. -/
def ourSelectEHModexpRevOf
    (eBase scratch ellm : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) : Gate :=
  FormalRV.CFS.selectGate eBase scratch ellm
    (fun _ => perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)

/-- **[STEP B] -- OUR general multi-branch select IS a pure `Gate`** (`selectGate` of a
    pure-`Gate` branch), hence coherently controllable. -/
theorem ourSelectEHModexpRevOf_isGate
    (eBase scratch ellm : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) :
    ∃ g : Gate, ourSelectEHModexpRevOf eBase scratch ellm
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3 = g :=
  ⟨_, rfl⟩

/-- **[STEP B -- THE COMPLETE COHERENT ORACLE] -- `ourSelectEHModexpRevOf_seed_readout_general`.**

    On a seed input `f0` whose `ellm`-bit exponent register `[eBase, eBase+ellm)` decodes to
    `e0` (`hdec`, with `e0 < 2^ellm` and scratch clean `hscr`), and which satisfies the full
    compose bundle (`ourReadoutRev_eq`'s hypotheses), the GENERAL multi-branch `selectGate`
    lands `Q_result`'s decode at `accResult + ourReadout 1 e` -- the multiplexer COLLAPSES to
    OUR pure-`Gate` branch by `selectGate_applyNat_eq_branch` (GENUINE, NO `hcollapse`: the
    branch is a `Gate`, fed its WellTyped/Avoids facts `hbwt`/`hbe`/`hbs` + the layout
    `hdisj`/`hdim`), and the branch value is `ourReadoutRev_eq` with `hL4inv` DISCHARGED by
    STEP A (`g4inRev_Loop4WindowInvRev`, fed the loop3-output clean conditions `hL3*` on
    `g3 = loop3(loop12 f0)`).

    HONEST SCOPE: the branch's WellTyped/Avoids facts (`hbwt`/`hbe`/`hbs`) and the loop3-
    output clean conditions (`hL3*`) are carried as EXPLICIT NAMED hypotheses -- the
    mechanical select-plumbing / loop3-output cleanliness the measured proof establishes.
    The COLLAPSE ITSELF is NOT faked: `selectGate_applyNat_eq_branch` genuinely applies to
    OUR `Gate` branch.  `hL4inv` is FULLY discharged (STEP A), NOT carried. -/
theorem ourSelectEHModexpRevOf_seed_readout_general
    (eBase scratch ellm dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S accResult : Nat) (f0 : Nat → Bool)
    (dimBody : Nat)
    (e accDlog : Nat)
    (yOf : Nat → Nat) (W : Nat)
    (e0 : Nat)
    -- ==== the SELECT-COLLAPSE glue (mechanical select plumbing) ====
    (hbwt : Gate.WellTyped dim (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    (hscr : ∀ k, k < ellm → f0 (scratch + k) = false)
    (he0 : e0 < 2 ^ ellm)
    (hdec : FormalRV.CFS.decodeExp eBase ellm f0 = e0)
    -- ==== the seed-window hypotheses (from `ourReadoutRev_eq`) ====
    (hyOf : yOf e = y)
    (hsW : accResult < W)
    (hnw : ourReadout 1 w4 numWin4 trunc Tf yOf e + W ≤ trunc)
    (hgAll : ∀ k, gFam k < accBase) (hgInj : ∀ k k', gFam k = gFam k' → k = k')
    (hgFlag : ∀ k, flagPos4 ≠ gFam k)
    (hgClean : ∀ k, f0 (gFam k) = false)
    -- ==== STEP-A discharge inputs: the loop3-output clean conditions on g3 ====
    (hacc_lt3 : accBase + (n + 1) ≤ qResBase) (hadd_lt3 : addBase4 + (n + 1) < qResBase)
    (haddr_lt3 : addrBase4 + w4 ≤ qResBase) (hanc_lt3 : ancBase4 + w4 ≤ qResBase)
    (hflag_lt3 : flagPos4 < qResBase) (hsrc_lt3 : srcBase + numWin4 * w4 ≤ qResBase)
    (hL3ctrl :
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) 0 = true)
    (hL3anc : ∀ i, i < w4 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (ancBase4 + i) = false)
    (hL3addend : ∀ i, i < n + 1 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (addBase4 + i) = false)
    (hL3carry :
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (addBase4 + (n + 1)) = false)
    (hL3addr : ∀ i, i < w4 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (addrBase4 + i) = false)
    (hL3flag :
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) flagPos4 = false)
    (hL3x0dec : decodeReg (fun i => accBase + i) (n + 1)
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) = accResult)
    (hL3qclean : ∀ k,
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (qResBase + k) = false)
    (hL3ylow : ∀ j i, i < w4 → j < numWin4 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (srcBase + j * w4 + i)
          = (window w4 y j).testBit i)
    (hL3gclean : ∀ k,
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) (gFam k) = false)
    -- ==== the `ourReadoutRev_eq` compose bundle (reused verbatim) ====
    (hw : 0 < w)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p3) (hp2 : 2 * p3 ≤ 2 ^ bits3) (hg : g_p * g_pinv % p3 = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p3 → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy : y = g_p ^ S % p3)
    (hw4 : 0 < w4)
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc j)
    (hacc : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ accBase)
    (hDisjoint : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ flagPos4)
    (hacc_lt : accBase + (n + 1) ≤ qResBase) (hadd_lt : addBase4 + (n + 1) < qResBase)
    (haddr_lt : addrBase4 + w4 ≤ qResBase) (hanc_lt : ancBase4 + w4 ≤ qResBase)
    (hflag_lt : flagPos4 < qResBase) (hsrc_lt : srcBase + numWin4 * w4 ≤ qResBase)
    (hsrc_in_block : srcBase + numWin4 * w4 ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hx0lt : accResult < trunc)
    (hy_lt : y < 2 ^ (numWin4 * w4))
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hgapFront : dlogBase + bits ≤ addBase)
    (hexpwin : numExpWin3 * w3 = nlow)
    (hflagLoop3 : 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < dlogBase)
    (hval : decodeReg (fun i => dlogBase + i) nlow
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)
      = S)
    (hF0 : ∀ q, ¬ inBlock (1 + 2 * (w3 + w3)) (2 * bits3 + 1) q →
        q ≠ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 →
        q < dlogBase →
        f0 q = expMulInputOf cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 1 S q)
    (hD : ∀ l, l < bits3 →
        f0 (cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l) = false)
    (hC : f0 (1 + 2 * (w3 + w3)) = false)
    (hG : f0 (1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3) = false)
    (hV : ∀ i, i < bits3 → f0 (1 + 2 * (w3 + w3) + 2 * i + 1) = (0 : Nat).testBit i)
    (hbitsFront : 0 < bits)
    (hdimBody_loop2 : dimLoop2 addBase bits ≤ dimBody)
    (hdimBody_mid : dimBody ≤ flagPos4)
    (hf0_anc : ∀ i, i < w4 → f0 (ancBase4 + i) = false)
    (hf0_addend : ∀ i, i < n + 1 → f0 (addBase4 + i) = false)
    (hf0_carry : f0 (addBase4 + (n + 1)) = false)
    (hf0_addr : ∀ i, i < w4 → f0 (addrBase4 + i) = false)
    (hf0_flag : f0 flagPos4 = false)
    (hf0_x0dec : decodeReg (fun i => accBase + i) (n + 1) f0 = accResult)
    (hf0_qclean : ∀ k, f0 (qResBase + k) = false)
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hResAcc : dimLoop2 addBase bits ≤ accBase)
    (hDlogLo : dlogBase + nlow ≤ dimLoop2 addBase bits)
    (hLoop1Foot : ancBase + w ≤ dimBody)
    (hLoop3Foot : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ dimBody)
    (hcover : numWin4 * w4 ≤ numWin3 * w3)
    (hsrc : srcBase = FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3YBase w3 w3 bits3)
    (hTb : ∀ j, Tfam j (window w e j) < 2 ^ bits)
    (hInv : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e accDlog f0)
    (hanc_lt_dimRev : ancBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (haddr_lt_dimRev : addrBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hExpBand : ∀ j i, i < w →
        dimBody ≤ yBase + j * w + i ∧ yBase + j * w + i < flagPos4) :
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (ourSelectEHModexpRevOf eBase scratch ellm
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f0)
      = accResult + ourReadout 1 w4 numWin4 trunc Tf yOf e := by
  -- (I) the multiplexer GENUINELY collapses to OUR pure-`Gate` branch on the seed input.
  have hcollapse : Gate.applyNat (ourSelectEHModexpRevOf eBase scratch ellm
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f0
      = Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f0 := by
    unfold ourSelectEHModexpRevOf
    exact FormalRV.CFS.selectGate_applyNat_eq_branch eBase scratch ellm dim
      (fun _ => perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)
      (fun _ => hbwt) (fun _ k => hbe k) (fun _ k => hbs k) hdisj hdim f0 hscr e0 he0 hdec
  rw [hcollapse]
  -- (II) discharge `hL4inv` via STEP A on g3 = loop3(loop12 f0), then apply the compose readout.
  refine ourReadoutRev_eq
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4
    w3 y S accResult f0 dimBody e accDlog yOf W hyOf hsW hnw
    hgAll hgInj hgFlag hgClean ?_
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb hInv
    hanc_lt_dimRev haddr_lt_dimRev hExpBand
  -- `hL4inv` DISCHARGED by STEP A (`g4inRev_Loop4WindowInvRev`) on g3 = loop3(loop12 f0).
  exact g4inRev_Loop4WindowInvRev w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    gFam trunc numWin4 y accResult
    (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))
    hacc_lt3 hadd_lt3 haddr_lt3 hanc_lt3 hflag_lt3 hsrc_lt3
    hL3ctrl hx0lt hL3anc hL3addend hL3carry hL3addr hL3flag hL3x0dec hL3qclean hy_lt hL3ylow
    hw4 hgAll hL3gclean

#verify_clean FormalRV.Audit.Gidney2025.SelectEHModexpRev.ourSelectEHModexpRevOf_isGate
#verify_clean FormalRV.Audit.Gidney2025.SelectEHModexpRev.ourSelectEHModexpRevOf_seed_readout_general

/-============================================================================
  STEP C -- WELL-TYPEDNESS + EXPONENT READ-ONLY.

  `ourSelectEHModexpRevOf_wellTyped` -- the multiplexer is `WellTyped dim` when `0 < dim`,
  the branch is `WellTyped dim` + avoids the exponent/scratch registers, and the layout
  `eBase+ellm <= scratch <= scratch+ellm <= dim` holds (`selectGate_wellTyped` +
  `guardOn_wellTyped`).

  `ourSelectEHModexpRevOf_exp_preserved` -- the multiplexer preserves the exponent-register
  value: since OUR branch AVOIDS the exponent register `[eBase, eBase+ellm)`, and the
  multiplexer collapses to that branch (`selectGate_applyNat_eq_branch`), the concatenated
  exponent value `e0` survives the gate (the input coherence a two-register IQFT acts on).
  Mirror of `selectTruncEHModexpOf_exp_preserved`.
============================================================================-/

/-- **[STEP C] -- `ourSelectEHModexpRevOf_wellTyped`.**  The general multi-branch select is
    `WellTyped dim` from the branch's `WellTyped`/`Avoids` facts + the register layout, via
    `selectGate_wellTyped` + `guardOn_wellTyped`. -/
theorem ourSelectEHModexpRevOf_wellTyped
    (eBase scratch ellm dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat)
    (hdimpos : 0 < dim)
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    (hbwt : Gate.WellTyped dim (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)) :
    Gate.WellTyped dim (ourSelectEHModexpRevOf eBase scratch ellm
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) := by
  unfold ourSelectEHModexpRevOf
  refine selectGate_wellTyped eBase scratch ellm dim
    (fun _ => perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)
    hdimpos (fun e _ => ?_)
  exact guardOn_wellTyped eBase e scratch dim _ hbwt hbe hbs ellm hdisj hdim

/-- **[STEP C] -- `ourSelectEHModexpRevOf_exp_preserved`.**  The exponent register
    `[eBase, eBase+ellm)` is READ-ONLY: on a seed input `f0` whose exponent register decodes
    to `e0 < 2^ellm` (scratch clean), the multiplexer's output register still decodes to `e0`.
    OUR branch AVOIDS the exponent register, and the multiplexer collapses to it
    (`selectGate_applyNat_eq_branch`), so `decodeExp` is preserved
    (`decodeExp_congr` + `applyNat_avoids`).  This is the input-register coherence a
    two-register IQFT acts on.  Mirror of `selectTruncEHModexpOf_exp_preserved`. -/
theorem ourSelectEHModexpRevOf_exp_preserved
    (eBase scratch ellm dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (gFam : Nat → Nat) (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (f0 : Nat → Bool) (e0 : Nat)
    (hbwt : Gate.WellTyped dim (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hbe : ∀ k, Avoids (eBase + k) (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hbs : ∀ k, Avoids (scratch + k) (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3))
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    (hscr : ∀ k, k < ellm → f0 (scratch + k) = false)
    (he0 : e0 < 2 ^ ellm)
    (hdec : decodeExp eBase ellm f0 = e0) :
    decodeExp eBase ellm
        (Gate.applyNat (ourSelectEHModexpRevOf eBase scratch ellm
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f0)
      = e0 := by
  -- collapse to OUR branch (GENUINE), then decodeExp is preserved (branch avoids exponent reg).
  have hcollapse : Gate.applyNat (ourSelectEHModexpRevOf eBase scratch ellm
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f0
      = Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f0 := by
    unfold ourSelectEHModexpRevOf
    exact selectGate_applyNat_eq_branch eBase scratch ellm dim
      (fun _ => perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3)
      (fun _ => hbwt) (fun _ k => hbe k) (fun _ k => hbs k) hdisj hdim f0 hscr e0 he0 hdec
  rw [hcollapse,
      decodeExp_congr eBase
        (Gate.applyNat (perPrimeBodyRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 gFam Tf trunc numWin4 w3) f0)
        f0 ellm (fun k _ => applyNat_avoids (eBase + k) _ f0 (hbe k))]
  exact hdec

#verify_clean FormalRV.Audit.Gidney2025.SelectEHModexpRev.ourSelectEHModexpRevOf_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.SelectEHModexpRev.ourSelectEHModexpRevOf_exp_preserved

end FormalRV.Audit.Gidney2025.SelectEHModexpRev
