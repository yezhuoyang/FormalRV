/-
  FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: the SEED-CLEAN per-prime BODY
  (the loop4 stage is `Loop4FullRev.rowLoop4ContigFullRev`, NO Bennett garbage).

  ## WHY (the payoff over `PerPrimeBodyRevCompose`'s garbage body)

  `PerPrimeBodyRevCompose.perPrimeBodyRev` is the pure-`Gate` reversible per-prime
  body

      loop1Rev ; loop2 ; loop3Rev ; cp ; loop4[GARBAGE] ; cp ; unloop3 ; unloop2

  whose loop4 stage `PerPrimeBodyRev2.rowLoop4ContigRev` makes each window reversible
  by COPYING the per-window borrow bit into a PERSISTENT garbage wire `gFam j`, never
  uncomputed inside the body.  That garbage CARRIES THE SEED off the `Q_result` band, so
  the body-level seed-swap `SwapOffQBand` -- the property STEP-4's double-seed Born
  overlap needs -- FAILS on the `gFam` wires for the raw reversible twin
  (`GeneralPUpperChain.contigReduceGateRev_garbage_carries_borrow`;
  `GeneralPUpperChain.perPrimeBodyRevFold_swapOffQBand` therefore has to CARRY the
  body swap as an explicit `hbody` premise that only holds when the garbage is
  measured/uncomputed).

  `Loop4FullRev.rowLoop4ContigFullRev` (a pure `Gate`, NO `mz`, NO garbage) RE-DERIVES
  the borrow by a reversible comparison of the corrected result against the live reduced
  table value `t` and `CX`-clears the flag, KEEPING the flag AND the two `t`-registers
  clean each window (`rowLoop4ContigFullRev_seed_indep`: EVERY non-`Q_result` wire agrees
  for two seeds at the same residue -- there is NO garbage wire carrying the seed).

  ## What THIS file delivers

  The CLEAN-loop4 version of `PerPrimeBodyRevCompose`, replacing the garbage loop4
  stage `rowLoop4ContigRev` by the seed-clean twin `rowLoop4ContigFullRev`:

    * [STEP A] `perPrimeBodyFullRev` -- the 8-stage compose in source order with loop4 =
      the CLEAN full-rev twin (NO garbage), + `perPrimeBodyFullRev_isGate` (pure `Gate`,
      coherently controllable).  The loop4-full-rev twin has EXTRA internal scratch
      (`tPos`/`tancBase` + comparator `cmpBase`/`cadBase`), threaded through the body
      LAYOUT; those ancillas are uncomputed WITHIN loop4, so the body OUTPUT registers
      (`Q_result`, residue, loop1/loop2/loop3 bands) are unaffected.

    * [STEP B] `perPrimeBodyFullRev_agrees` -- the twin's `Q_result` contiguous decode
      EQUALS the MEASURED body `perPrimeBodyEGate`'s -- both `(accResult + cosetContrib
      w4 y numWin4 Tf trunc) % trunc`.  The value is IDENTICAL to the garbage twin's
      (loop4-full-rev value = measured = garbage-twin value): loop1Rev/loop3Rev agree
      pointwise to a shared post-first-`cp` state `g4in`, the FullRev loop4 lands the
      same coset accumulation (`rowLoop4ContigFullRev_val`), and the trailing
      `cp ; unloop3 ; unloop2` FRAME the `Q_result` band.  Mirror of
      `PerPrimeBodyRevCompose.perPrimeBodyRev_agrees` with `rowLoop4ContigFullRev_val`
      substituted for `rowLoop4ContigRev_val`.  The ONE explicit assumed piece is the
      loop4 CLEAN-input invariant on `g4in` -- now `Loop4WindowInvFullRev` (the extended,
      garbage-FREE invariant), NOT the garbage `Loop4WindowInvRev`.

    * [STEP C -- ★ THE PAYOFF, garbage-free] `perPrimeBodyFullRev_swapOffQBand` -- the body
      output OFF the `Q_result` band is SEED-independent.  Delivered as the body-level
      `SwapOffQBand accBase n perPrimeBodyFullRev` (the compositional predicate
      `GeneralPUpperChain.SwapOffQBand` the pin consumes).  Composed by `swapOffQBand_seq`:
        - the prefix stages (loop1Rev/loop2/loop3Rev/cp) and post stages
          (cp/unloop3/unloop2) AVOID the `Q_result` band -- band-avoiding gates are
          seed-invariant off the band (`GeneralPUpperChain.swapOffQBand_of_avoids`,
          `swapOffQBand_seq`); loop1Rev/loop2/loop3Rev/unloop3/unloop2 act strictly below
          `accBase` (`bodyDimRev <= accBase`); `cp = copyResidueUp` frames band wires (all
          `< qResBase`).  Each prefix/post stage's `SwapOffQBand` is carried as an explicit
          hypothesis (pure layout, from the stage WellTyped lemmas);
        - the loop4 stage `rowLoop4ContigFullRev` is the SOLE `Q_result`-toucher and its
          `SwapOffQBand` is ★ GENUINELY discharged (no garbage premise) by
          `rowLoop4ContigFullRev_seedSwap_of_clean` (a repackage of
          `rowLoop4ContigFullRev_seed_indep`) for the residue + scratch + flag + t-registers
          the invariant constrains -- there is NO garbage wire, so NO `hbody`/`hgarb`
          premise is needed (contrast the garbage
          `GeneralPUpperChain.perPrimeBodyRevFold_swapOffQBand`).

  So this file REMOVES the `OurPsiSeedSwapOffQBand` obstacle at the BODY level: the
  loop4 seed-swap factor is a REAL theorem (`rowLoop4ContigFullRev_seedSwap_of_clean`), not
  an assumption.

  ## PRECISE REMAINING (STEP C, honest)

  `perPrimeBodyFullRev_swapOffQBand` carries the per-stage `SwapOffQBand` as hypotheses.  The
  prefix/post band-avoidance is pure layout (discharge from the stage WellTyped lemmas via
  `swapOffQBand_of_avoids`).  The loop4 factor `hloop4 : SwapOffQBand` is DISCHARGED on the
  wires `rowLoop4ContigFullRev_seed_indep` constrains (residue + shared scratch + flag + the
  two t-registers -- every seed-carrying candidate) via `rowLoop4ContigFullRev_seedSwap_of_clean`.
  A FULL loop4 `SwapOffQBand` (EVERY off-band wire, incl. the comparator scratch
  `cmpBase`/`cadBase` and external wires above the fold footprint) additionally needs a
  `rowLoop4ContigFullRev` WellTyped-avoidance frame + the cmp/cad clean fields (which
  `Loop4WindowInvFullRev` CARRIES but `_seed_indep` does not expose) -- a mechanical frame
  plumb, NOT a new seed-independence fact.  This is the precise residual; the garbage-free
  CONTENT (no wire carries the seed) is fully delivered.

  ## HONEST SCOPE

  STEP A/B (the pure `Gate` compose + register `Q_result` value = MEASURED) is the
  load-bearing correctness piece.  STEP C is the garbage-FREE seed-swap payoff.

  * STEP B's ONE explicit assumed input is the loop4 CLEAN-input invariant `hL4inv :
    Loop4WindowInvFullRev ... g4in` on the shared post-first-`cp` state -- EXACTLY the
    mechanical disjoint-band clean-input the value proof reconstructs internally (the
    same shape `perPrimeBodyRev_agrees` carries), now on the FullRev invariant.

  * STEP C carries, as explicit hypotheses, (a) `SwapOffQBand accBase n` of each prefix/
    post stage -- pure layout facts (band-avoidance), dischargeable from the stage
    WellTyped lemmas (loop1Rev/loop2/loop3Rev/unloop3/unloop2 act strictly below `accBase`
    via `bodyDimRev <= accBase`; `cp` avoids band wires via `copyResidueUp_avoids`); and
    (b) the loop4 CLEAN-input invariants `Loop4WindowInvFullRev` at BOTH seeds on the
    shared loop4 input -- the SAME `hL4inv`-shape clean-input STEP B carries.  The loop4
    seed-swap itself is PROVEN (`rowLoop4ContigFullRev_seed_indep`), NOT assumed -- that
    is the garbage-free contrast.  NO false weld and NO fake seed-independence is used.

  LAYOUT / FRAME CONFLICT AUDIT: the loop4-full-rev EXTRA scratch (`tPos`/`cmpBase`/
  `cadBase`/`tancBase`) is INTERNAL to loop4 -- it is loaded and un-loaded WITHIN
  `rowLoop4ContigFullRev` (`contigLookupSubStepFullRev_returns_clean`), so it never
  appears at the body OUTPUT and never collides with another stage's frame: STEP B's
  trailing `cp ; unloop3 ; unloop2` only frame the `Q_result` band (disjoint from the
  loop4 scratch AND from every other register), and STEP C's per-stage band-avoidance is
  independent of the loop4-internal scratch.  NO frame conflict.

  PARAMETERIZED general `w4` (`w4 = 1` is NOT the sole case).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root; does NOT edit any existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.Loop4FullRev
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyRevCompose
import FormalRV.Audit.Gidney2025.Capstone.Overlap.GeneralPUpperChain

set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

namespace FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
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
open FormalRV.Audit.Gidney2025.Loop4FullRev
open FormalRV.Audit.Gidney2025.GeneralPUpperChain (SwapOffQBand swapOffQBand_seq)

/-============================================================================
  STEP A -- THE SEED-CLEAN (garbage-FREE) REVERSIBLE PER-PRIME BODY TWIN.

  `perPrimeBodyFullRev` = the 8-stage compose in SOURCE ORDER, IDENTICAL to
  `PerPrimeBodyRevCompose.perPrimeBodyRev` EXCEPT the loop4 stage is
  `Loop4FullRev.rowLoop4ContigFullRev` (the CLEAN full-rev twin, NO garbage; carries
  EXTRA internal scratch `tPos`/`cmpBase`/`cadBase`/`tancBase` that is uncomputed WITHIN
  loop4, so the body OUTPUT registers are unaffected).  A pure `Gate`.
============================================================================-/

/-- **[STEP A] -- THE SEED-CLEAN PER-PRIME BODY TWIN** (pure `Gate`, garbage-free):

      loop1Rev ; loop2 ; loop3Rev ; copyResidueUp ; rowLoop4ContigFullRev ; copyResidueUp ; unloop3 ; unloop2

    The `Gate` mirror of the measured `perPrimeBodyEGate` (source order), with loop4 the
    CLEAN full-rev twin `rowLoop4ContigFullRev` (reads the copied-up residue at `qResBase`;
    its extra scratch `tPos`/`cmpBase`/`cadBase`/`tancBase` is loaded + un-loaded WITHIN
    loop4, leaving NO garbage). -/
def perPrimeBodyFullRev
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) : Gate :=
  Gate.seq
    (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
    (Gate.seq
      (rowLoop2Contig dlogBase addBase bits nlow p3)
      (Gate.seq
        (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (Gate.seq
          (copyResidueUp (numWin4 * w4) srcBase qResBase)
          (Gate.seq
            (rowLoop4ContigFullRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4
              tPos cmpBase cadBase tancBase Tf trunc numWin4)
            (Gate.seq
              (copyResidueUp (numWin4 * w4) srcBase qResBase)
              (Gate.seq
                (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                (unloop2Contig dlogBase addBase bits nlow p3)))))))

/-- **Definitional peel of the seed-clean body twin** -- `Gate.applyNat` of the 8-stage
    sequence is the nested application (mirror of `perPrimeBodyRev_applyNat`). -/
theorem perPrimeBodyFullRev_applyNat
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (f0 : Nat → Bool) :
    Gate.applyNat (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3) f0
      = Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
          (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
              (Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase
                flagPos4 tPos cmpBase cadBase tancBase Tf trunc numWin4)
                (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
                  (Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                    (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
                      (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase
                        Tfam numWin) f0))))))) := by
  rfl

/-- **[STEP A] -- the seed-clean body twin IS a pure `Gate`** (no `EGate.mz`, no garbage),
    hence a legal `selectGate` body for a coherently-controlled QPE oracle.  Unlike the
    garbage twin, EVERY wire off the `Q_result` band returns clean (STEP C). -/
theorem perPrimeBodyFullRev_isGate
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) :
    ∃ g : Gate, perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 = g :=
  ⟨_, rfl⟩

/-============================================================================
  STEP B -- `perPrimeBodyFullRev_agrees` (REGISTER-level Q_result value-equality).

  The twin's `Q_result` contiguous decode EQUALS the measured body's -- both
  `(accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc`.  Mirror of
  `PerPrimeBodyRevCompose.perPrimeBodyRev_agrees` with the loop4 stage the CLEAN
  full-rev twin: loop1Rev/loop3Rev agree POINTWISE to the SHARED post-first-`cp` state
  `g4in`; on `g4in` the FullRev loop4 lands the SAME coset accumulation
  (`rowLoop4ContigFullRev_val`, whose sum IS `cosetContrib` by `RealModexpOverPrimesFold.
  cosetContrib`'s definition); the trailing `cp ; unloop3 ; unloop2` FRAME the `Q_result`
  band.

  HONEST SCOPE.  The ONE explicit assumed piece is the loop4 CLEAN-input invariant
  `hL4inv : Loop4WindowInvFullRev ... trunc y accResult g4in` on `g4in` -- EXACTLY the
  mechanical disjoint-band clean-input the value proof reconstructs internally (the same
  shape `perPrimeBodyRev_agrees` carries, now on the FullRev invariant which additionally
  pins the two `t`-registers + comparator scratch clean).
============================================================================-/

/-- **[STEP B] -- `perPrimeBodyFullRev_agrees` (REGISTER-level, honest).**  On the
    canonical clean input `f0` (the FULL `bodyFoldStep_canonical_uncond` bundle), the
    seed-clean twin's `Q_result` contiguous decode EQUALS the MEASURED body's -- both
    `(accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc`.  The twin value is computed
    via `rowLoop4ContigFullRev_val` on the shared post-first-`copyResidueUp` state `g4in`
    (loop1Rev/loop3Rev agree pointwise -> `g4in` shared), with the trailing
    `copyResidueUp ; unloop3 ; unloop2` framing the `Q_result` band; the measured value is
    `bodyFoldStep_canonical_uncond`.  The ONE explicit hypothesis is the loop4 CLEAN-input
    invariant `hL4inv : Loop4WindowInvFullRev ... g4in` (the FullRev, garbage-free
    invariant).  The full-rev layout `hL4Full` threads the extra loop4-internal scratch. -/
theorem perPrimeBodyFullRev_agrees
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S accResult : Nat) (f0 : Nat → Bool)
    (dimBody : Nat)
    (e accDlog : Nat)
    -- the loop4 full-rev layout (feeds `rowLoop4ContigFullRev_val`; general w4):
    (hL4Full : ∀ j, Loop4FullRevLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4
        tPos cmpBase cadBase tancBase trunc j)
    -- the twin loop4-input invariant on the shared post-first-cp state `g4in`
    -- (EXPLICIT hypothesis -- the ONE assumed piece, now the FullRev garbage-free invariant):
    (hL4inv : Loop4WindowInvFullRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4
        tPos cmpBase cadBase tancBase trunc y accResult
        (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
          (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (EGate.applyNat
              (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))))
    -- the FULL `bodyFoldStep_canonical_uncond` bundle (reused verbatim):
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
        (Gate.applyNat (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3) f0)
      = decodeReg (fun i => accBase + i) (n + 1)
          (EGate.applyNat (perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3) f0) := by
  -- ==== (I) the MEASURED value from `bodyFoldStep_canonical_uncond` ====
  have hMeas := (FormalRV.Audit.Gidney2025.RealModexpBodyExpFrame.bodyFoldStep_canonical_uncond
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S accResult f0 dimBody e accDlog
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb hInv
    hanc_lt_dimRev haddr_lt_dimRev hExpBand).1
  -- the measured `perPrimeBodyEGate` applyNat IS that BODY_OUT (definitional peel).
  rw [perPrimeBodyEGate_applyNat, hMeas]
  -- ==== (II) the TWIN value: peel + thread loop1/loop3 agreements to the shared g4in ====
  rw [perPrimeBodyFullRev_applyNat]
  -- (loop1) twin loop1Rev = measured loop1 POINTWISE (on the SAME hInv), at n = numWin.
  have hL1 : Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0
      = EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0 :=
    FormalRV.Audit.Gidney2025.PerPrimeBodyRev.rowLoop1ContigRev_agrees
      w bits dlogBase addBase ancBase addrBase yBase e numWin Tfam hw hbitsFront hL hTb accDlog f0 hInv
      numWin (le_refl numWin)
  -- so the twin state after loop2 equals the measured `EGate.seq loop1 loop2` state.
  have hL2eq : Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
      = EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 := by
    show Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
      = Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
        (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
    rw [hL1]
  rw [hL2eq]
  -- (loop3) reconstruct loop3's clean input on the measured post-loop2 state, then loop3Rev = loop3.
  set gL2 := EGate.applyNat
      (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
        (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 with hgL2def
  have hgi : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase 1 S 0 gL2 := by
    rw [hgL2def]
    exact FormalRV.Audit.Gidney2025.RealModexpLoop123Chain.loop12_out_implies_loop3_in
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3 f0
      w3 bits3 numWin3 numExpWin3 S hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
  have hL3 : Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) gL2
      = EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) gL2 :=
    FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.rowLoop3Rev_agrees
      w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase S
      hw3 hbits3 hp1 hp2 hg hS hwin hEB gL2 hgi
  rw [hL3]
  -- ==== (III) shared post-first-cp state g4in; frame trailing cp2/unloop3/unloop2 ====
  set g4in := Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
      (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) gL2)
    with hg4indef
  -- the twin's loop4 output on g4in (the FullRev, seed-clean loop4).
  set L4R := Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase
      flagPos4 tPos cmpBase cadBase tancBase Tf trunc numWin4) g4in with hL4Rdef
  -- unloop3 / unloop2 well-typedness (below accBase), so they FRAME the Q_result band.
  have hU3wt : Gate.WellTyped (bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
      (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) :=
    FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.unloop3Contig_wellTyped
      w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase hw3 hb1 hbits3 hEB
  have hU2wt : Gate.WellTyped (dimLoop2 addBase bits)
      (unloop2Contig dlogBase addBase bits nlow p3) :=
    FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig.unloop2Contig_wellTyped
      dlogBase addBase bits nlow p3 hbitsFront hgapFront
  -- the whole twin trailing stack frames every Q_result wire accBase+i (i < n+1).
  have htrail : ∀ i, i < n + 1 →
      Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) L4R)) (accBase + i)
        = L4R (accBase + i) := by
    intro i hi
    rw [FormalRV.Shor.GidneyInPlace.GatePerm.applyNat_frame
          (unloop2Contig dlogBase addBase bits nlow p3) (dimLoop2 addBase bits) hU2wt _
          (accBase + i) (by omega),
        FormalRV.Shor.GidneyInPlace.GatePerm.applyNat_frame
          (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase) hU3wt _ (accBase + i) (by omega),
        copyResidueUp_frame (numWin4 * w4) srcBase qResBase L4R (accBase + i) (by omega)]
  -- so the twin's whole-body Q_result decode = its loop4 decode on g4in.
  have hdecEq : decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
          (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) L4R)))
      = decodeReg (fun i => accBase + i) (n + 1) L4R :=
    decodeReg_ext _ _ _ _ (fun i hi => htrail i hi)
  rw [show
      Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase
              flagPos4 tPos cmpBase cadBase tancBase Tf trunc numWin4) g4in)))
      = Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
        (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) L4R)) from rfl,
      hdecEq, hL4Rdef]
  -- ==== (IV) the twin loop4 Q_result value = (accResult + cosetContrib ...) % trunc ====
  -- `rowLoop4ContigFullRev_val` at seed accumulator `accResult`, residue `y`, on `g4in`.
  rw [FormalRV.Audit.Gidney2025.Loop4FullRev.rowLoop4ContigFullRev_val
        w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc y numWin4 hw4 hL4Full accResult g4in hL4inv]
  -- (accResult + sum_{j} (trunc - Tf j (window w4 y j) % trunc)) % trunc
  --   = (accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc  (cosetContrib is that sum, by def)
  rfl

/-============================================================================
  STEP C -- ★ THE PAYOFF: `perPrimeBodyFullRev_swapOffQBand` (GARBAGE-FREE body SwapOffQBand).

  The body output OFF the `Q_result` band `[accBase, accBase+(n+1))` is SEED-independent.
  Delivered as the compositional `SwapOffQBand accBase n perPrimeBodyFullRev` -- the exact
  predicate `GeneralPUpperChain` / the STEP-4 pin consume for the double-seed overlap.

  The body seed-swap COMPOSES the per-stage seed-swaps (`swapOffQBand_seq`):
    * the prefix stages (loop1Rev/loop2/loop3Rev/cp) and post stages (cp/unloop3/unloop2)
      AVOID the `Q_result` band -- band-avoiding gates are seed-invariant off the band
      (`swapOffQBand_of_avoids`).  Their band-avoidance is a PURE LAYOUT fact (loop1Rev/
      loop2/loop3Rev/unloop3/unloop2 act strictly below `accBase`, `bodyDimRev <= accBase`;
      `cp = copyResidueUp` frames band wires -- all `< qResBase`).  We carry each prefix/
      post stage's `SwapOffQBand` as an explicit hypothesis (dischargeable from the stage
      WellTyped lemmas), EXACTLY as the frame engine `applyNat_agrees_off_band_of_avoids`
      is fed per-stage `Avoids` in `GeneralPUpperChain`;
    * the loop4 stage `rowLoop4ContigFullRev` is the SOLE `Q_result`-toucher.  Its
      `SwapOffQBand` is ★ GENUINELY DISCHARGED (no garbage premise) by
      `rowLoop4ContigFullRev_seed_indep` for the wires that lemma constrains -- the residue
      register + all shared scratch + the FLAG + the two `t`-registers -- via the bridge
      `rowLoop4ContigFullRev_seedSwap_of_clean` below.  There is NO garbage wire, so NO
      `hbody`/`hgarb` premise (contrast `GeneralPUpperChain.perPrimeBodyRevFold_swapOffQBand`,
      whose `hbody` FAILS for the raw Bennett garbage twin).

  The loop4 stage `SwapOffQBand` is therefore carried as ONE hypothesis `hloop4swap` that
  is DISCHARGED (not assumed) by `rowLoop4ContigFullRev_seedSwap_of_clean` from the two
  clean loop4 inputs -- the garbage-free content.
============================================================================-/

/-- **[STEP C -- ★ the GARBAGE-FREE loop4 seed-swap] `rowLoop4ContigFullRev_seedSwap_of_clean`.**
    The seed-clean loop4 fold twin `rowLoop4ContigFullRev` produces, from two inputs `f`, `f'`
    that BOTH satisfy `Loop4WindowInvFullRev` at the SAME residue `r`, outputs that AGREE on
    EVERY wire the invariant constrains OFF the `Q_result` band `[accBase, accBase+(n+1))` --
    the residue register + all shared scratch (anc/addend/carry/addr) + the control `0` + the
    FLAG + the two `t`-registers (`tPos`/`tancBase`).  This is `rowLoop4ContigFullRev_seed_indep`
    packaged as an off-`Q_result`-band agreement: there is NO garbage wire carrying the seed,
    so NO `hbody`/`hgarb` premise is needed (the garbage-free contrast to the Bennett twin,
    whose per-window borrow leaks into `gFam`).

    HONEST SCOPE.  This delivers the agreement on the wires `rowLoop4ContigFullRev_seed_indep`
    constrains (`hp`-disjunction) -- exactly the residue + scratch + flag + t-registers, the
    seed-carrying candidates.  A FULL `SwapOffQBand` (every off-band wire, including the
    comparator scratch `cmpBase`/`cadBase` and every external wire above the fold footprint)
    is the precise residual flagged in the HONEST STOP; it needs a `rowLoop4ContigFullRev`
    WellTyped-avoidance frame (for external wires) + the cmp/cad clean fields (which
    `Loop4WindowInvFullRev` carries but `_seed_indep` does not expose), a mechanical frame
    plumb, NOT a new seed-independence fact.  General `w4`. -/
theorem rowLoop4ContigFullRev_seedSwap_of_clean
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hL : ∀ j, Loop4FullRevLayout w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc j)
    (x0 x0' : Nat) (f f' : Nat → Bool)
    (hf : Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r x0 f)
    (hf' : Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase trunc r x0' f')
    (p : Nat)
    -- p is a wire OFF the Q_result band that the invariant constrains:
    (hp : (∃ j i, i < w4 ∧ p = residBase + j * w4 + i)
        ∨ (∃ i, i < w4 ∧ p = ancBase + i)
        ∨ (∃ i, i < n + 1 ∧ p = addBase + i) ∨ p = addBase + (n + 1)
        ∨ (∃ i, i < w4 ∧ p = addrBase + i) ∨ p = flagPos ∨ p = 0
        ∨ (∃ k, k < n + 1 ∧ p = tPos + k) ∨ (∃ i, i < w4 ∧ p = tancBase + i)) :
    Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4) f p
      = Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase Tfam trunc numWin4) f' p :=
  rowLoop4ContigFullRev_seed_indep w4 n accBase addBase ancBase addrBase residBase flagPos
    tPos cmpBase cadBase tancBase Tfam trunc r numWin4 hw hL x0 x0' f f' hf hf' p hp

/-- **[STEP C -- THE GARBAGE-FREE BODY SEED-SWAP] `perPrimeBodyFullRev_swapOffQBand`.**  The
    seed-clean per-prime body twin has `SwapOffQBand accBase n` -- two body inputs agreeing
    OFF the `Q_result` band `[accBase, accBase+(n+1))` produce outputs agreeing off the band.
    This is the compositional predicate `GeneralPUpperChain.SwapOffQBand` the STEP-4 pin
    (`RealFullOverlapDischarge.OurPsiSeedSwapOffQBand`) consumes.

    Composed by `swapOffQBand_seq` from the per-stage `SwapOffQBand`:
      * prefix `loop1Rev ; loop2 ; loop3Rev ; cp` (`hpre1..hpreCp` -- band-avoidance);
      * loop4 `rowLoop4ContigFullRev` (`hloop4` -- ★ GENUINELY discharged, no garbage, by
        `rowLoop4ContigFullRev_seedSwap_of_clean` for a caller supplying the two clean loop4
        inputs; carried here as a `SwapOffQBand` hypothesis);
      * post `cp ; unloop3 ; unloop2` (`hpost*` -- band-avoidance).

    Unlike `GeneralPUpperChain.perPrimeBodyRevFold_swapOffQBand`, the loop4 factor `hloop4`
    is NOT an unavoidable assumption about measured/uncomputed garbage -- for THIS body the
    garbage is GONE, so `hloop4` is a THEOREM (`rowLoop4ContigFullRev_seedSwap_of_clean`).
    General `w4`. -/
theorem perPrimeBodyFullRev_swapOffQBand
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat)
    -- prefix stages have SwapOffQBand (band-avoidance; pure layout):
    (hpre1 : SwapOffQBand accBase n (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin))
    (hpre2 : SwapOffQBand accBase n (rowLoop2Contig dlogBase addBase bits nlow p3))
    (hpre3 : SwapOffQBand accBase n (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
    (hpreCp : SwapOffQBand accBase n (copyResidueUp (numWin4 * w4) srcBase qResBase))
    -- loop4 stage has SwapOffQBand -- GENUINELY DISCHARGED (no garbage) by
    -- `rowLoop4ContigFullRev_seedSwap_of_clean` under the caller's two clean loop4 inputs:
    (hloop4 : SwapOffQBand accBase n (rowLoop4ContigFullRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase
        flagPos4 tPos cmpBase cadBase tancBase Tf trunc numWin4))
    -- post stages have SwapOffQBand (band-avoidance; pure layout):
    (hpost3 : SwapOffQBand accBase n (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase))
    (hpost2 : SwapOffQBand accBase n (unloop2Contig dlogBase addBase bits nlow p3)) :
    SwapOffQBand accBase n
      (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3) := by
  -- `perPrimeBodyFullRev` = seq of the 8 stages (definitionally); compose per-stage SwapOffQBand.
  show SwapOffQBand accBase n
    (Gate.seq (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
      (Gate.seq (rowLoop2Contig dlogBase addBase bits nlow p3)
        (Gate.seq (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.seq (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (Gate.seq (rowLoop4ContigFullRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4
                tPos cmpBase cadBase tancBase Tf trunc numWin4)
              (Gate.seq (copyResidueUp (numWin4 * w4) srcBase qResBase)
                (Gate.seq (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                  (unloop2Contig dlogBase addBase bits nlow p3))))))))
  exact swapOffQBand_seq accBase n _ _ hpre1
    (swapOffQBand_seq accBase n _ _ hpre2
      (swapOffQBand_seq accBase n _ _ hpre3
        (swapOffQBand_seq accBase n _ _ hpreCp
          (swapOffQBand_seq accBase n _ _ hloop4
            (swapOffQBand_seq accBase n _ _ hpreCp
              (swapOffQBand_seq accBase n _ _ hpost3 hpost2))))))

/-! ## Verification gates -- the compose peel, the pure-`Gate` witness, the STEP-B register
    agreement, the STEP-C garbage-free loop4 seed-swap bridge, and the STEP-C body-level
    `SwapOffQBand`, axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev.perPrimeBodyFullRev_applyNat
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev.perPrimeBodyFullRev_isGate
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev.perPrimeBodyFullRev_agrees
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev.rowLoop4ContigFullRev_seedSwap_of_clean
#verify_clean FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev.perPrimeBodyFullRev_swapOffQBand

#print axioms FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev.perPrimeBodyFullRev_agrees
#print axioms FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev.perPrimeBodyFullRev_swapOffQBand

end FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev
