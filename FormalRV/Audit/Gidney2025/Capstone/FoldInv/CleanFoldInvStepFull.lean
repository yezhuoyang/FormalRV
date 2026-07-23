/-
  FormalRV.Audit.Gidney2025.CleanFoldInvStepFull
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: CLOSING the CLEAN per-prime fold
  step `hstepClean` FURTHER, discharging the loop4-scratch part of the frame residual
  that `CleanFoldInvStep.perPrimeBodyFullRev_foldInv_step` carried as a blanket
  `hRest`.

  ## What this file delivers

  `perPrimeBodyFullRev_foldInv_step_full` -- the per-prime FoldInv step for the CLEAN
  Gate body, in the EXACT `hstepClean` shape (see
  `CleanUpperChain.perPrimeBodyFullRevFold_readout` lines ~274-285), with the loop4
  SCRATCH conjuncts of the previous partial's `hRest` GENUINELY DISCHARGED and NO
  blanket per-input output obligation for those wires.

  ## Route (vs the previous partial `perPrimeBodyFullRev_foldInv_step`)

  The previous partial carried the WHOLE clean-body-output residual `hRest` (INV +
  Q_result-band clean + loop4-scratch clean + loop3-block + loop12-decode) as one
  per-input hypothesis.  Here the loop4-SCRATCH block of that residual --

      * anc4 `[ancBase4, +w4)` clean,
      * addend4 `[addBase4, +(n+1))` clean, carry4 clean,
      * addr4 `[addrBase4, +w4)` clean,
      * flag4 `flagPos4` clean

  -- is GENUINELY PROVEN, NOT carried, using:

    * `Loop4FullRev.rowLoop4ContigFullRev_output_inv` -- the CLEAN loop4 fold twin
      returns its scratch CLEAN (there is NO garbage wire), applied to the shared
      post-first-`copyResidueUp` state `g4in` (this is `hL4invAll acc g0`, the ONE
      FullRev-only clean-input piece that `FoldInv` structurally cannot reach);
    * the trailing `copyResidueUp ; unloop3 ; unloop2` FRAMES those loop4-scratch wires
      (each sits at/above `bodyDimRev` and `< qResBase`, so `copyResidueUp_frame`
      (`< qResBase`) + the two `unloop*` WellTyped frames (`>= their footprint`) leave
      them untouched) -- the SAME frame pattern `perPrimeBodyFullRev_agrees`'s `htrail`
      uses to frame the `Q_result` band.

  The Q_result VALUE conjunct (RES) is GENUINELY discharged (as in the previous partial)
  via `perPrimeBodyFullRev_agrees` chained with the measured `foldInv_step`'s RES; and
  `accResult' < trunc` is `Nat.mod_lt`.

  ## HONEST SCOPE (precisely what is discharged vs carried)

  * GENUINELY discharged (NO extra assumption beyond the layout + `hL4invAll`):
      - `accResult' < trunc`;
      - the Q_result decode conjunct (RES);
      - the loop4-SCRATCH clean conjuncts (anc4/add4/carry4/addr4/flag4) of the previous
        `hRest` -- via `rowLoop4ContigFullRev_output_inv` framed through the trailing stack.

  * CARRIED as explicit hypotheses (the honest residual):
      - `hL4invAll` -- the FullRev loop4 clean-input invariant `Loop4WindowInvFullRev` on
        the shared `g4in`.  This is IRREDUCIBLE from `FoldInv` alone: its EXTRA fields
        (the FullRev-only ancillas `tPos`/`tancBase`/`cmpBase`/`cadBase` clean) live at
        wire positions the measured-body `FoldInv` does NOT constrain, so `FoldInv`
        cannot pin them (the genuine fresh-ancilla-clean residual flagged in
        `CleanReadout`'s HONEST STOP).  It is ALSO exactly what feeds the RES weld
        (`perPrimeBodyFullRev_agrees`), so it is needed regardless.
      - `hcleanhi` -- the measured body's clean-high re-establishment (the SAME
        `CleanHiReestablished` predicate the MEASURED `foldInv_step` itself carries;
        verbatim, unchanged -- the accepted mechanical ceiling, NOT a new gap).
      - `hRestLo` -- the BELOW-`accBase` / `qResBase`-band conjuncts of the previous
        `hRest` that remain the documented mechanical frame ceiling (the INV
        `ContigWindowInv` at the advanced Q_dlog, the all-`k` Q_residue clean, the
        loop12-decode = S, and the loop3-block clean fields).  Transferring THESE from
        the measured body output needs frame-BELOW-`accBase` plumbing for BOTH loop4
        variants (no `rowLoop4Contig_frame_below accBase` / `rowLoop4ContigFullRev_frame_low`
        lemma exists in-repo), which is beyond the scope of the loop4-scratch discharge.

  So this file STRICTLY IMPROVES the previous partial: the loop4-scratch block of the
  clean-body residual is now a THEOREM (backed by `rowLoop4ContigFullRev_output_inv`,
  which proves there is NO garbage wire), leaving `hL4invAll` + `hcleanhi` + the slimmer
  below-band `hRestLo`.  No `sorry`, no `native_decide`, no new `axiom`, no new resource
  counter, no false weld, no `ourReadout = truncCleanReadout`.  ASCII-only comments.
  General `w4`, general `P`.  NOT wired into any aggregate root; does NOT edit any
  existing verified theorem (reads + cites only).
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Capstone.FoldInv.CleanFoldInvStep
import FormalRV.Audit.Gidney2025.Capstone.CleanReadout

set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

namespace FormalRV.Audit.Gidney2025.CleanFoldInvStepFull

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
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint (copyResidueUp copyResidueUp_frame)
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold (cosetContrib)
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue
open FormalRV.Audit.Gidney2025.Loop4FullRev
open FormalRV.Audit.Gidney2025.PerPrimeBodyFullRev
open FormalRV.Audit.Gidney2025.CleanFoldInvStep
open FormalRV.Audit.Gidney2025.PerPrimeBodyRev (rowLoop1ContigRev)
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig (rowLoop3Rev unloop3Contig)
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig (unloop2Contig)

/-============================================================================
  THE TRAILING FRAME for a below-`qResBase`, above-`bodyDimRev` wire.

  The CLEAN body's trailing stack `copyResidueUp ; unloop3 ; unloop2` FRAMES every wire
  `p` with `bodyDimRev <= p < qResBase` -- exactly the band the loop4-scratch registers
  (`ancBase4`/`addBase4`/`addrBase4`/`flagPos4`) live in.  This is the SAME frame pattern
  `perPrimeBodyFullRev_agrees`'s `htrail` uses for the `Q_result` band.
============================================================================-/

/-- **The trailing `cp2 ; unloop3 ; unloop2` frames a wire in the loop4-scratch band.**
    For `p` with `bodyDimRev <= p` and `p < qResBase` (and `dimLoop2 <= bodyDimRev`), the
    whole trailing stack applied to the CLEAN loop4 output `L4R` leaves `p` at `L4R p`. -/
theorem cleanTrail_frame_mid
    (w bits dlogBase addBase : Nat)
    (nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 srcBase qResBase : Nat)
    (numWin4 : Nat)
    (w3 : Nat)
    (L4R : Nat → Bool)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hbitsFront : 0 < bits) (hgapFront : dlogBase + bits ≤ addBase)
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (p : Nat) (hp1 : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ p) (hp2 : p < qResBase) :
    Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
      (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) L4R)) p = L4R p := by
  have hU3wt : Gate.WellTyped (bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
      (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) :=
    FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig.unloop3Contig_wellTyped
      w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase hw3 hb1 hbits3 hEB
  have hU2wt : Gate.WellTyped (dimLoop2 addBase bits)
      (unloop2Contig dlogBase addBase bits nlow p3) :=
    FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig.unloop2Contig_wellTyped
      dlogBase addBase bits nlow p3 hbitsFront hgapFront
  rw [FormalRV.Shor.GidneyInPlace.GatePerm.applyNat_frame
        (unloop2Contig dlogBase addBase bits nlow p3) (dimLoop2 addBase bits) hU2wt _
        p (by omega),
      FormalRV.Shor.GidneyInPlace.GatePerm.applyNat_frame
        (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase) hU3wt _ p (by omega),
      copyResidueUp_frame (numWin4 * w4) srcBase qResBase L4R p (by omega)]

/-============================================================================
  THE SHARED PRE-loop4 STATE `g4in` (clean body = measured chain up to `cp1`).

  The CLEAN body's state after `loop1Rev ; loop2 ; loop3Rev ; cp1` EQUALS the MEASURED
  chain's `cp1 ; loop3 ; (loop1;loop2)` state `g4in` (the input `hL4invAll` references):
  loop1Rev = loop1 pointwise (on `hInv`), loop2/cp1 identical, loop3Rev = loop3
  pointwise (on the reconstructed loop3-input `hgi`).  Mirror of the first half of
  `perPrimeBodyFullRev_agrees`.
============================================================================-/

/-- **The clean body's pre-loop4 state equals the shared `g4in`.**  After
    `loop1Rev ; loop2 ; loop3Rev ; cp1`, the clean body sits at the SAME state
    `g4in := cp1 (loop3 (loop12 f0))` that `hL4invAll` pins `Loop4WindowInvFullRev` on. -/
theorem cleanBody_preloop4_eq_g4in
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 srcBase qResBase : Nat)
    (numWin4 : Nat)
    (w3 : Nat) (e S accDlog : Nat) (f0 : Nat → Bool)
    (hw : 0 < w) (hbitsFront : 0 < bits)
    (hw3 : 0 < w3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p3) (hp2 : 2 * p3 ≤ 2 ^ bits3) (hg : g_p * g_pinv % p3 = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p3 → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hgapFront : dlogBase + bits ≤ addBase)
    (hexpwin : numExpWin3 * w3 = nlow)
    (hflagLoop3 : 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < dlogBase)
    (hTb : ∀ j, Tfam j (window w e j) < 2 ^ bits)
    (hInv : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e accDlog f0)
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
    (hV : ∀ i, i < bits3 → f0 (1 + 2 * (w3 + w3) + 2 * i + 1) = (0 : Nat).testBit i) :
    Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
        (Gate.applyNat (rowLoop3Rev w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
            (Gate.applyNat (rowLoop1ContigRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)))
      = Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
          (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (EGate.applyNat
              (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) := by
  -- (loop1) loop1Rev = loop1 pointwise (on hInv), at n = numWin.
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

/-============================================================================
  THE loop4-SCRATCH DISCHARGE for the CLEAN body output.

  From `hL4inv : Loop4WindowInvFullRev ... g4in` (the FullRev clean-input on the shared
  pre-loop4 state `g4in`), the CLEAN body output re-establishes the loop4-scratch clean
  fields (anc4/add4/carry4/addr4/flag4): the CLEAN loop4 fold twin returns its scratch
  CLEAN (`rowLoop4ContigFullRev_output_inv` -- NO garbage), and the trailing
  `cp2 ; unloop3 ; unloop2` FRAMES those wires (each in `[bodyDimRev, qResBase)` via
  `cleanTrail_frame_mid`).
============================================================================-/

/-- **[loop4-SCRATCH clean on the CLEAN body output].**  Given the FullRev clean-input
    invariant on the shared `g4in`, the CLEAN body output has its loop4 scratch
    (anc4/add4/carry4/addr4/flag4) CLEAN -- GENUINELY (no garbage wire), via
    `rowLoop4ContigFullRev_output_inv` framed through the trailing stack. -/
theorem cleanBody_loop4scratch_clean
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S accResult accDlog e : Nat) (f0 : Nat → Bool)
    (hw : 0 < w) (hbitsFront : 0 < bits)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p3) (hp2 : 2 * p3 ≤ 2 ^ bits3) (hg : g_p * g_pinv % p3 = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p3 → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hw4 : 0 < w4)
    (hL4Full : ∀ j, Loop4FullRevLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4
        tPos cmpBase cadBase tancBase trunc j)
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc j)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hgapFront : dlogBase + bits ≤ addBase)
    (hexpwin : numExpWin3 * w3 = nlow)
    (hflagLoop3 : 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < dlogBase)
    (hDisjoint : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ flagPos4)
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hTb : ∀ j, Tfam j (window w e j) < 2 ^ bits)
    (hInv : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e accDlog f0)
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
    -- the FullRev clean-input invariant on the shared `g4in` (this file's `hL4invAll`):
    (hL4inv : Loop4WindowInvFullRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4
        tPos cmpBase cadBase tancBase trunc y accResult
        (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
          (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (EGate.applyNat
              (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)))) :
    let CLEAN := Gate.applyNat (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase
      Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3) f0
    (∀ i, i < w4 → CLEAN (ancBase4 + i) = false)
    ∧ (∀ i, i < n + 1 → CLEAN (addBase4 + i) = false)
    ∧ CLEAN (addBase4 + (n + 1)) = false
    ∧ (∀ i, i < w4 → CLEAN (addrBase4 + i) = false)
    ∧ CLEAN flagPos4 = false := by
  intro CLEAN
  -- name the shared pre-loop4 state `g4in`.
  set g4in := Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
      (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) with hg4in
  -- the clean loop4 output on `g4in`.
  set L4R := Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase
      flagPos4 tPos cmpBase cadBase tancBase Tf trunc numWin4) g4in with hL4R
  -- the CLEAN body output = trailing (cp2 (L4R)).  Rewrite via peel + g4in equality.
  have hCLEANeq : CLEAN = Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
      (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase) L4R)) := by
    show Gate.applyNat (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase
      Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3) f0 = _
    rw [perPrimeBodyFullRev_applyNat, hL4R, hg4in,
      cleanBody_preloop4_eq_g4in w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3 w4 srcBase qResBase numWin4 w3 e S accDlog f0
        hw hbitsFront hw3 hbits3 hp1 hp2 hg hS hwin hEB hL hgapFront hexpwin hflagLoop3 hTb hInv
        hval hF0 hD hC hG hV]
  -- the clean loop4 output invariant (scratch clean, NO garbage).
  have hOut := rowLoop4ContigFullRev_output_inv w4 n accBase addBase4 ancBase4 addrBase4 qResBase
    flagPos4 tPos cmpBase cadBase tancBase Tf trunc y numWin4 hw4 hL4Full accResult g4in hL4inv
  obtain ⟨⟨_, hOanc, hOaddend, hOcarry, hOaddr, hOflag, _, _, _⟩, _⟩ := hOut
  -- loop4-scratch ordering: bodyDimRev <= flagPos4 < accBase < addBase4 < addrBase4 < ancBase4 < qResBase.
  have hLC := hL4 0
  have hbase := hLC.base_layout
  have hflaglo : flagPos4 < accBase := hLC.flag_lo
  have hdlogadd : accBase + (n + 1) ≤ addBase4 := hbase.dlog_lt_add
  have haddaddr : addBase4 + (n + 1) < addrBase4 := hbase.add_lt_addr
  have haddranc : addrBase4 + w4 ≤ ancBase4 := hbase.addr_lt_anc
  have hancres : ancBase4 + w4 ≤ qResBase + 0 * w4 := hbase.anc_lt_y
  -- frame each loop4-scratch wire through the trailing stack (bodyDimRev <= wire < qResBase).
  have hframe : ∀ p, bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ p → p < qResBase →
      CLEAN p = L4R p := by
    intro p hp1 hp2
    rw [hCLEANeq]
    exact cleanTrail_frame_mid w bits dlogBase addBase nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 srcBase qResBase numWin4 w3 L4R hw3 hb1 hbits3 hEB hbitsFront hgapFront
      hdimLoop2_le_dimRev p hp1 hp2
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_, ?_⟩
  · rw [hframe _ (by omega) (by omega)]; exact hOanc i hi
  · rw [hframe _ (by omega) (by omega)]; exact hOaddend i hi
  · rw [hframe _ (by omega) (by omega)]; exact hOcarry
  · rw [hframe _ (by omega) (by omega)]; exact hOaddr i hi
  · rw [hframe _ (by omega) (by omega)]; exact hOflag

/-============================================================================
  THE HEADLINE -- `perPrimeBodyFullRev_foldInv_step_full`.

  The CLEAN per-prime FoldInv step in the EXACT `hstepClean` shape (see
  `CleanUpperChain.perPrimeBodyFullRevFold_readout`), with:
    * `accResult' < trunc`               -- GENUINELY (`Nat.mod_lt`);
    * the Q_result decode (RES)          -- GENUINELY (`perPrimeBodyFullRev_agrees` chained
                                            with the measured `foldInv_step` RES);
    * the loop4-SCRATCH clean conjuncts  -- GENUINELY (`cleanBody_loop4scratch_clean`,
                                            backed by `rowLoop4ContigFullRev_output_inv`);
    * `hcleanhi`                         -- CARRIED (the SAME predicate the measured
                                            `foldInv_step` carries -- accepted ceiling);
    * `hL4invAll`                        -- CARRIED (the FullRev clean-input `FoldInv`
                                            structurally cannot reach -- also the RES feed);
    * `hRestLo`                          -- CARRIED (the below-`accBase` / `qResBase`-band
                                            conjuncts: INV `ContigWindowInv`, all-`k`
                                            Q_residue clean, loop12-decode = S, loop3-block).
============================================================================-/

/-- **[THE CLEAN FoldInv STEP, loop4-scratch discharged] `perPrimeBodyFullRev_foldInv_step_full`.**

    The `hstepClean` premise of `perPrimeBodyFullRevFold_readout`, with the loop4-scratch
    block of the previous partial's `hRest` GENUINELY DISCHARGED (via
    `cleanBody_loop4scratch_clean`, which rests on `rowLoop4ContigFullRev_output_inv` --
    the CLEAN loop4 fold twin returns its scratch clean, NO garbage) rather than carried.

    Carried residual: `hL4invAll` (FullRev clean-input; also feeds RES), `hcleanhi` (the
    measured body's SAME `CleanHiReestablished`), and the slimmer `hRestLo` (the
    below-`accBase` / `qResBase`-band conjuncts only). -/
theorem perPrimeBodyFullRev_foldInv_step_full
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S : Nat)
    (dimBody : Nat) (eSch : Nat)
    (hw : 0 < w)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits3) (hbits3 : numWin3 * w3 = bits3)
    (hp1 : 1 < p3) (hp2 : 2 * p3 ≤ 2 ^ bits3) (hg : g_p * g_pinv % p3 = 1)
    (hS : S < (2 ^ w3) ^ numExpWin3)
    (hwin : ∀ z, z < p3 → z < (2 ^ w3) ^ numWin3)
    (hEB : EBaseOK w3 w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy : y = g_p ^ S % p3)
    (hw4 : 0 < w4)
    (hL4 : ∀ j, Loop4ContigLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc j)
    (hL4Full : ∀ j, Loop4FullRevLayout w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4
        tPos cmpBase cadBase tancBase trunc j)
    (hacc : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ accBase)
    (hDisjoint : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ flagPos4)
    (hacc_lt : accBase + (n + 1) ≤ qResBase) (hadd_lt : addBase4 + (n + 1) < qResBase)
    (haddr_lt : addrBase4 + w4 ≤ qResBase) (hanc_lt : ancBase4 + w4 ≤ qResBase)
    (hflag_lt : flagPos4 < qResBase) (hsrc_lt : srcBase + numWin4 * w4 ≤ qResBase)
    (hsrc_in_block : srcBase + numWin4 * w4 ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hy_lt : y < 2 ^ (numWin4 * w4))
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hgapFront : dlogBase + bits ≤ addBase)
    (hexpwin : numExpWin3 * w3 = nlow)
    (hflagLoop3 : 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 < dlogBase)
    (hbitsFront : 0 < bits)
    (hdimBody_loop2 : dimLoop2 addBase bits ≤ dimBody)
    (hdimBody_mid : dimBody ≤ flagPos4)
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hResAcc : dimLoop2 addBase bits ≤ accBase)
    (hDlogLo : dlogBase + nlow ≤ dimLoop2 addBase bits)
    (hLoop1Foot : ancBase + w ≤ dimBody)
    (hLoop3Foot : bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase ≤ dimBody)
    (hcover : numWin4 * w4 ≤ numWin3 * w3)
    (hsrc : srcBase = FormalRV.Audit.Gidney2025.RealModexpAssembly.loop3YBase w3 w3 bits3)
    (hTb : ∀ j, Tfam j (window w eSch j) < 2 ^ bits)
    (hanc_lt_dimRev : ancBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (haddr_lt_dimRev : addrBase + w ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hExpBand : ∀ j i, i < w →
        dimBody ≤ yBase + j * w + i ∧ yBase + j * w + i < flagPos4)
    -- ==== the per-input FullRev clean loop4-input invariant (feeds RES + loop4-scratch) ====
    (hL4invAll : ∀ (acc : Nat) (g0 : Nat → Bool),
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 →
        Loop4WindowInvFullRev w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4
          tPos cmpBase cadBase tancBase trunc y acc
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
              (EGate.applyNat
                (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                  (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) g0))))
    -- ==== the measured body's clean-high re-establishment (verbatim `foldInv_step` hyp) ====
    (hcleanhi : ∀ (acc : Nat) (g0 : Nat → Bool),
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 →
        CleanHiReestablished w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 S g0)
    -- ==== the SLIMMER below-band residual (loop4-SCRATCH conjuncts REMOVED -- now proven) ====
    (hRestLo : ∀ (acc : Nat) (g0 : Nat → Bool),
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 →
        let CLEAN := Gate.applyNat (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase
          Tfam numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
          Tf trunc numWin4 w3) g0
        (∃ accDlog : Nat,
            ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase eSch accDlog CLEAN)
        ∧ (∀ k, CLEAN (qResBase + k) = false)
        ∧ (decodeReg (fun i => dlogBase + i) nlow
              (EGate.applyNat
                (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                  (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) CLEAN)
            = S)
        ∧ (∀ q, ¬ inBlock (1 + 2 * (w3 + w3)) (2 * bits3 + 1) q →
              q ≠ 1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3 →
              q < dlogBase →
              CLEAN q = expMulInputOf cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 1 S q)
        ∧ (∀ l, l < bits3 →
              CLEAN (cuccaroAdder.addendIdx (1 + 2 * (w3 + w3)) l) = false)
        ∧ CLEAN (1 + 2 * (w3 + w3)) = false
        ∧ CLEAN (1 + 2 * (w3 + w3) + (2 * bits3 + 1) + numWin3 * w3 + numExpWin3 * w3) = false
        ∧ (∀ i, i < bits3 → CLEAN (1 + 2 * (w3 + w3) + 2 * i + 1) = (0 : Nat).testBit i)) :
    ∀ (acc : Nat) (g0 : Nat → Bool),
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
          Tf trunc numWin4 w3) g0) := by
  intro acc g0 hInv
  obtain ⟨hx0lt, ⟨accDlog, hInvC⟩, hf0_x0dec, hf0_qclean,
      hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag,
      hval, hF0, hD, hC, hG, hV⟩ := hInv
  -- ==== (RES) GENUINELY: clean Q_result decode = measured RES = (acc+coset)%trunc ====
  have hMeasStep := foldInv_step
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S dimBody eSch acc g0
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hy_lt
    hL hgapFront hexpwin hflagLoop3 hbitsFront hdimBody_loop2 hdimBody_mid
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb
    hanc_lt_dimRev haddr_lt_dimRev hExpBand (hcleanhi acc)
    ⟨hx0lt, ⟨accDlog, hInvC⟩, hf0_x0dec, hf0_qclean,
      hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag,
      hval, hF0, hD, hC, hG, hV⟩
  have hMeasRES : decodeReg (fun i => accBase + i) (n + 1)
      (EGate.applyNat (perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3) g0)
      = (acc + cosetContrib w4 y numWin4 Tf trunc) % trunc := hMeasStep.2.2.1
  have hAgree := perPrimeBodyFullRev_agrees
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
    Tf trunc numWin4 w3 y S acc g0 dimBody eSch accDlog
    hL4Full (hL4invAll acc g0
      ⟨hx0lt, ⟨accDlog, hInvC⟩, hf0_x0dec, hf0_qclean,
        hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag,
        hval, hF0, hD, hC, hG, hV⟩)
    hw hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc hTb hInvC
    hanc_lt_dimRev haddr_lt_dimRev hExpBand
  have hCleanRES : decodeReg (fun i => accBase + i) (n + 1)
      (Gate.applyNat (perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3) g0)
      = (acc + cosetContrib w4 y numWin4 Tf trunc) % trunc := by
    rw [hAgree, hMeasRES]
  -- ==== the loop4-SCRATCH clean conjuncts on the CLEAN output -- GENUINELY (no garbage) ====
  obtain ⟨hOanc, hOaddend, hOcarry, hOaddr, hOflag⟩ :=
    cleanBody_loop4scratch_clean w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
      Tf trunc numWin4 w3 y S acc accDlog eSch g0
      hw hbitsFront hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hw4 hL4Full hL4 hL hgapFront hexpwin
      hflagLoop3 hDisjoint hdimLoop2_le_dimRev hTb hInvC hval hF0 hD hC hG hV
      (hL4invAll acc g0
        ⟨hx0lt, ⟨accDlog, hInvC⟩, hf0_x0dec, hf0_qclean,
          hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag,
          hval, hF0, hD, hC, hG, hV⟩)
  -- ==== the slimmer below-band residual (INV + qResBase clean + loop12-decode + loop3-block) ====
  obtain ⟨hOInv, hOq, hOval, hOF0, hOD, hOC, hOG, hOV⟩ :=
    hRestLo acc g0
      ⟨hx0lt, ⟨accDlog, hInvC⟩, hf0_x0dec, hf0_qclean,
        hf0_anc, hf0_addend, hf0_carry, hf0_addr, hf0_flag,
        hval, hF0, hD, hC, hG, hV⟩
  -- ==== assemble the OUTPUT FoldInv on the CLEAN body output ====
  exact ⟨Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hx0lt), hOInv, hCleanRES,
    hOq, hOanc, hOaddend, hOcarry, hOaddr, hOflag, hOval, hOF0, hOD, hOC, hOG, hOV⟩

#verify_clean FormalRV.Audit.Gidney2025.CleanFoldInvStepFull.cleanTrail_frame_mid
#verify_clean FormalRV.Audit.Gidney2025.CleanFoldInvStepFull.cleanBody_preloop4_eq_g4in
#verify_clean FormalRV.Audit.Gidney2025.CleanFoldInvStepFull.cleanBody_loop4scratch_clean
#verify_clean FormalRV.Audit.Gidney2025.CleanFoldInvStepFull.perPrimeBodyFullRev_foldInv_step_full

#print axioms FormalRV.Audit.Gidney2025.CleanFoldInvStepFull.perPrimeBodyFullRev_foldInv_step_full

end FormalRV.Audit.Gidney2025.CleanFoldInvStepFull
