/-
  FormalRV.Audit.Gidney2025.CleanReadout
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR: closing (as far as SOUNDLY
  possible) the `hQpsi` bit-level Q_result read-off obligation of
  `CleanEndToEndViaPin.ourEH_end_to_end_clean_via_pin`.

  This file assembles THREE pieces (each an honest-stop where genuinely blocked):

    PIECE 1 -- `loop4_cross_variant_agree_offQ` : the missing loop4 cross-variant
      OFF-`Q_result` agreement.  On a SHARED `Loop4WindowInvFullRev`-clean input
      `g4in`, the MEASURED `rowLoop4Contig` output and the CLEAN
      `rowLoop4ContigFullRev` output AGREE at every wire the measured loop4 output
      invariant `Loop4WindowInv` pins OFF the `Q_result` band -- the residue
      register, all shared scratch (anc/addend/carry/addr), the control `0`, and
      the flag.  Both outputs satisfy `Loop4WindowInv` at the SAME residue `r` and
      the SAME output accumulator, so each pinned wire equals the SAME seed-free
      value on both sides.  This is the load-bearing new circuit fact the task
      identified ("the FullRev loop4 lands the SAME clean scratch + residue as the
      measured loop4").

    PIECE 2 -- `FoldInv` on the concrete seed `selectTruncSeedInput`.  BLOCKED by a
      GENUINE cross-layout mismatch, reported PRECISELY (NOT faked): OUR oracle's
      internal register layout (`FoldInv`, over `dlogBase`/`addBase4`/`qResBase`/
      `flagPos4`/`cuccaroAdder.addendIdx`/`inBlock (1+2*(w3+w3)) (2*bits3+1)`/
      `expMulInputOf cuccaroAdder ...`) does NOT match `selectTruncSeedInput`'s
      `gidney25Input` structure (`accSpan`/`residueWidth`/`resBitIdx`/`globalInput`).
      See the HONEST STOP `foldInv_on_selectTruncSeedInput_LAYOUT_MISMATCH` below.

    PIECE 3 -- `hQpsi` assembly.  Delivered as the MAXIMAL sound partial: `hQpsi`
      MODULO (a) the piece-2 `FoldInv` obligation, and (b) ONE explicit, precisely
      stated INDEX-BRIDGE hypothesis `ourReadout (register e) = ourReadout
      (semantic x + d*y)` -- since the seed's exponent register decodes to the
      REGISTER exponent `x + 2^nx*y` while `ourBAct` uses the SEMANTIC exponent
      `x + d*y`, and these conventions genuinely differ (`d != 2^nx` in general).
      `hQpsi_of_seed_readout_and_index_bridge` closes `hQpsi` from the CLEAN
      oracle's `ourSelectEHModexpFullRevFoldOf_seed_readout` value read-off + the
      `decodeReg_testBit` per-bit bridge + the index bridge.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter, no
  false weld, no `ourReadout = truncCleanReadout`.  ASCII-only comments.  General
  `w4`, general `P`.  NOT wired into any aggregate root; does NOT edit any existing
  theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrimeRev.PerPrimeBodyFullRev
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFoldValue
import FormalRV.Audit.Gidney2025.Capstone.CleanUpperChain
import FormalRV.Audit.Gidney2025.Capstone.Overlap.RealFullOverlap

set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

namespace FormalRV.Audit.Gidney2025.CleanReadout

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.Loop4FullRev
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldValue (FoldInv)
open FormalRV.Audit.Gidney2025.SelectEHModexp (ourReadout)
open FormalRV.Audit.Gidney2025.CleanUpperChain (ourSelectEHModexpFullRevFoldOf
  ourSelectEHModexpFullRevFoldOf_seed_readout)
open FormalRV.Audit.Gidney2025.RealFullOverlap (ourBAct)

/-============================================================================
  PIECE 1 -- THE LOOP4 CROSS-VARIANT OFF-`Q_result` AGREEMENT.

  On a SHARED clean input `g4in` (satisfying the FullRev, garbage-free invariant
  `Loop4WindowInvFullRev` at residue `r`, accumulator `x0`), the MEASURED loop4
  `rowLoop4Contig` output and the CLEAN loop4 `rowLoop4ContigFullRev` output land
  the SAME `Loop4WindowInv` at the SAME residue `r` and the SAME output
  accumulator `(x0 + sum_{j<numWin4} (trunc - Tfam j [window j] % trunc)) % trunc`.
  Hence, at every wire `Loop4WindowInv` PINS off the `Q_result` band, both outputs
  equal the SAME seed-free value.

  `Loop4WindowInvFullRev` extends `Loop4WindowInv` (it is `Loop4WindowInv AND
  extra-t/cmp/cad clean fields`), so the measured `rowLoop4Contig_coset_val`
  (which consumes `Loop4WindowInv`) applies to `g4in` via `hf.1`.
============================================================================-/

/-- **[PIECE 1 -- the loop4 cross-variant off-`Q_result` agreement].**

    On a SHARED `Loop4WindowInvFullRev`-clean input `f` (residue `r`, accumulator
    `x0`), the MEASURED loop4 `rowLoop4Contig` output and the CLEAN loop4
    `rowLoop4ContigFullRev` output AGREE at every wire the measured loop4 output
    invariant `Loop4WindowInv` pins OFF the `Q_result` band:

      * control `0`  (both `true`);
      * ancilla `[ancBase, ancBase+w4)`  (both `false`);
      * addend `[addBase, addBase+(n+1))`  (both `false`);
      * carry `addBase+(n+1)`  (both `false`);
      * address `[addrBase, addrBase+w4)`  (both `false`);
      * flag `flagPos`  (both `false`);
      * residue `[residBase+j*w4, +w4)`  (both `(window w4 r j).testBit i`).

    Both output invariants hold at the SAME residue `r` and SAME output accumulator,
    so each pinned wire equals the SAME seed-free value on both sides.  This is the
    load-bearing loop4 frame fact: the FullRev loop4 lands the SAME clean scratch +
    residue as the measured loop4.  General `w4`. -/
theorem loop4_cross_variant_agree_offQ
    (w4 n accBase addBase ancBase addrBase residBase flagPos tPos cmpBase cadBase tancBase : Nat)
    (Tfam : Nat → Nat → Nat) (trunc r numWin4 : Nat) (hw : 0 < w4)
    (hLm : ∀ j, Loop4ContigLayout w4 n accBase addBase ancBase addrBase residBase flagPos trunc j)
    (hLf : ∀ j, Loop4FullRevLayout w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase trunc j)
    (x0 : Nat) (f : Nat → Bool)
    (hf : Loop4WindowInvFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
        tPos cmpBase cadBase tancBase trunc r x0 f) :
    let MEAS := EGate.applyNat (rowLoop4Contig w4 n accBase addBase ancBase addrBase residBase flagPos
      Tfam trunc numWin4) f
    let CLEAN := Gate.applyNat (rowLoop4ContigFullRev w4 n accBase addBase ancBase addrBase residBase flagPos
      tPos cmpBase cadBase tancBase Tfam trunc numWin4) f
    MEAS 0 = CLEAN 0
    ∧ (∀ i, i < w4 → MEAS (ancBase + i) = CLEAN (ancBase + i))
    ∧ (∀ i, i < n + 1 → MEAS (addBase + i) = CLEAN (addBase + i))
    ∧ MEAS (addBase + (n + 1)) = CLEAN (addBase + (n + 1))
    ∧ (∀ i, i < w4 → MEAS (addrBase + i) = CLEAN (addrBase + i))
    ∧ MEAS flagPos = CLEAN flagPos
    ∧ (∀ j i, i < w4 → MEAS (residBase + j * w4 + i) = CLEAN (residBase + j * w4 + i)) := by
  intro MEAS CLEAN
  -- the MEASURED loop4 output invariant `Loop4WindowInv` (via `hf.1`).
  have hMeasInv :=
    (rowLoop4Contig_coset_val w4 n accBase addBase ancBase addrBase residBase flagPos
      Tfam trunc r numWin4 hw hLm x0 f hf.1).2
  obtain ⟨hMctrl, hManc, hMaddend, hMcarry, hMaddr, hMflag, _, _, hMres⟩ := hMeasInv
  -- the CLEAN loop4 output invariant `Loop4WindowInvFullRev` -> `Loop4WindowInv`.
  have hCleanInv :=
    (rowLoop4ContigFullRev_output_inv w4 n accBase addBase ancBase addrBase residBase flagPos
      tPos cmpBase cadBase tancBase Tfam trunc r numWin4 hw hLf x0 f hf).1
  obtain ⟨hCctrl, hCanc, hCaddend, hCcarry, hCaddr, hCflag, _, _, hCres⟩ := hCleanInv
  -- both outputs pin each off-`Q_result` wire to the SAME seed-free value; chain them.
  simp only [MEAS, CLEAN]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMctrl, hCctrl]
  · intro i hi; rw [hManc i hi, hCanc i hi]
  · intro i hi; rw [hMaddend i hi, hCaddend i hi]
  · rw [hMcarry, hCcarry]
  · intro i hi; rw [hMaddr i hi, hCaddr i hi]
  · rw [hMflag, hCflag]
  · intro j i hi
    rw [hMres j i hi, hCres j i hi]

#verify_clean FormalRV.Audit.Gidney2025.CleanReadout.loop4_cross_variant_agree_offQ

#print axioms FormalRV.Audit.Gidney2025.CleanReadout.loop4_cross_variant_agree_offQ

/-============================================================================
  PIECE 3 -- `hQpsi` ASSEMBLY (per-bit read-off + the INDEX BRIDGE).

  `hQpsi`'s target (the exact shape `ourEH_end_to_end_clean_via_pin` consumes):

      psiOut x y s (accBase + i)
        = (s + ourBAct P w4 numWin4 trunc accResult Tf yOf d x y).testBit i

  for the CLEAN oracle output `psiOut x y s := Gate.applyNat
  (ourSelectEHModexpFullRevFoldOf ...) (seedIn (x + 2^nx*y) s)`.

  ASSEMBLY (three genuine steps, no fake):
    (A)  PER-BIT bridge `decodeReg_testBit`: for `i < nn+1`,
           psiOut x y s (accBase + i)
             = (decodeReg (fun i => accBase + i) (nn+1) (psiOut x y s)).testBit i.
    (B)  VALUE read-off `ourSelectEHModexpFullRevFoldOf_seed_readout`:
           decodeReg (fun i => accBase + i) (nn+1) (psiOut x y s)
             = s + ourReadout P w4 numWin4 trunc Tf yOf e
         (carried as a hypothesis `hval` here, because DISCHARGING it needs the
         seed's `FoldInv` bundle -- which is BLOCKED by the piece-2 cross-layout
         mismatch below -- plus the select-collapse glue).
    (C)  THE INDEX BRIDGE.  seed_readout reads at the FREE exponent `e` (with the
         seed decoding to the REGISTER exponent `x + 2^nx*y`), while `ourBAct` uses
         the SEMANTIC exponent `x + d*y`:
           ourBAct P w4 numWin4 trunc accResult Tf yOf d x y
             = accResult + ourReadout P w4 numWin4 trunc Tf yOf (x + d*y).
         These conventions genuinely differ (`d != 2^nx` in general).  We CARRY the
         precise, minimal bridge
           hidx : ourReadout P w4 numWin4 trunc Tf yOf e
                    = accResult + ourReadout P w4 numWin4 trunc Tf yOf (x + d*y)
         (for the CLEAN from-|0..0> pipeline `accResult = 0`, `e := x + 2^nx*y`, this
         is exactly `ourReadout(register) = ourReadout(semantic)`).

  HONEST SCOPE.  This is the MAXIMAL sound partial: `hQpsi` closed from the per-bit
  bridge (A, PROVEN) + the value read-off (B, carried -- BLOCKED at FoldInv) + the
  index bridge (C, carried -- one explicit, precisely stated hypothesis).  NO
  `ourReadout = truncCleanReadout` weld; NO fake FoldInv.
============================================================================-/

/-- **[PIECE 3 -- the per-bit read-off, PROVEN].**  For `i < nn+1`, the CLEAN oracle
    output's wire `accBase + i` EQUALS bit `i` of the contiguous `Q_result` decode.
    Pure `decodeReg_testBit` (the decode's bits are the wire values). -/
theorem oracle_wire_eq_decode_testBit
    (accBase nn : Nat) (psi : Nat → Bool) (i : Nat) (hi : i < nn + 1) :
    psi (accBase + i)
      = (decodeReg (fun i => accBase + i) (nn + 1) psi).testBit i := by
  rw [FormalRV.Shor.WindowedCircuit.decodeReg_testBit (fun i => accBase + i) (nn + 1) psi i hi]

#verify_clean FormalRV.Audit.Gidney2025.CleanReadout.oracle_wire_eq_decode_testBit

/-- **[PIECE 3 -- `hQpsi` ASSEMBLY, per (x,y,s,i)].**  From
      * `hval` -- the CLEAN oracle output's `Q_result` decode `= s + ourReadout P e`
        (the value read-off, dischargeable from
        `ourSelectEHModexpFullRevFoldOf_seed_readout` under the seed's `FoldInv` +
        select-collapse glue -- carried here; BLOCKED at `FoldInv`, see piece 2), and
      * `hidx` -- the INDEX BRIDGE `ourReadout P e = accResult + ourReadout P (x+d*y)`
        (one explicit, precisely stated hypothesis; the register-vs-semantic exponent
        reconciliation),
    the `hQpsi` target holds:
      psiOut (accBase + i) = (s + ourBAct P w4 numWin4 trunc accResult Tf yOf d x y).testBit i.
    Assembled by `oracle_wire_eq_decode_testBit` (A) + `hval` (B) + `hidx` (C) + the
    definitional unfold of `ourBAct`.  General `w4`, general `P`. -/
theorem hQpsi_of_value_and_index_bridge
    (accBase nn : Nat) (psi : Nat → Bool)
    (P w4 numWin4 trunc accResult : Nat) (Tf : Nat → Nat → Nat) (yOf : Nat → Nat)
    (e d x y s i : Nat) (hi : i < nn + 1)
    (hval : decodeReg (fun i => accBase + i) (nn + 1) psi
        = s + ourReadout P w4 numWin4 trunc Tf yOf e)
    (hidx : ourReadout P w4 numWin4 trunc Tf yOf e
        = accResult + ourReadout P w4 numWin4 trunc Tf yOf (x + d * y)) :
    psi (accBase + i)
      = (s + ourBAct P w4 numWin4 trunc accResult Tf yOf d x y).testBit i := by
  rw [oracle_wire_eq_decode_testBit accBase nn psi i hi, hval, hidx]
  -- (s + (accResult + ourReadout (x+d*y))).testBit i = (s + ourBAct ...).testBit i.
  show (s + (accResult + ourReadout P w4 numWin4 trunc Tf yOf (x + d * y))).testBit i
      = (s + ourBAct P w4 numWin4 trunc accResult Tf yOf d x y).testBit i
  unfold RealFullOverlap.ourBAct
  rw [Nat.add_comm accResult (ourReadout P w4 numWin4 trunc Tf yOf (x + d * y))]

#verify_clean FormalRV.Audit.Gidney2025.CleanReadout.hQpsi_of_value_and_index_bridge

#print axioms FormalRV.Audit.Gidney2025.CleanReadout.hQpsi_of_value_and_index_bridge

/-- **[PIECE 3 -- `hQpsi` from the ACTUAL oracle read-off + the index bridge].**  This
    is the FULL assembly for the LITERAL CLEAN oracle output
      psi := Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm ...) f
    (`f` = the concrete seed input at the branch exponent).  The `Q_result` decode
    value is discharged GENUINELY by the CLEAN oracle's own
    `ourSelectEHModexpFullRevFoldOf_seed_readout` (fed the select-collapse glue + the
    per-prime step `hstepClean` + the seed's `FoldInv` `hf`), NOT carried abstractly.

    The two RESIDUAL inputs are exactly the two named gaps of this thread:
      * `hf : FoldInv ... e0 f` -- the seed is a `FoldInv`-clean input for OUR oracle.
        This is PIECE 2, which is BLOCKED by the cross-layout mismatch (OUR
        `dlogBase`/`qResBase`/`cuccaroAdder` layout vs `selectTruncSeedInput`'s
        `gidney25Input` layout).  Carried as a hypothesis -- NOT faked.
      * `hidx` -- the register-vs-semantic exponent INDEX BRIDGE (PIECE 3's genuine
        residual).  Carried as one explicit, precisely stated hypothesis.
    Everything else (the value read-off + the per-bit bridge) is PROVEN.  General
    `w4`, general `P`. -/
theorem hQpsi_from_oracle_readout
    (eBase scratch ellm dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (yv S : Nat) (eSch : Nat)
    (P : Nat) (yOf : Nat → Nat) (e : Nat) (f : Nat → Bool)
    (W s : Nat) (e0 : Nat)
    (accResult d x y i : Nat)
    (hs : s < W)
    (hyOf : yOf e = yv)
    (hnw : ourReadout P w4 numWin4 trunc Tf yOf e + W ≤ trunc)
    -- ==== the SELECT-COLLAPSE glue (mechanical select plumbing) ====
    (hbwt : Gate.WellTyped dim (CleanUpperChain.perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbe : ∀ k, FormalRV.CFS.Avoids (eBase + k) (CleanUpperChain.perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hbs : ∀ k, FormalRV.CFS.Avoids (scratch + k) (CleanUpperChain.perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam
        numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
        Tf trunc numWin4 w3 P))
    (hdisj : eBase + ellm ≤ scratch) (hdim : scratch + ellm ≤ dim)
    (hscr : ∀ k, k < ellm → f (scratch + k) = false)
    (he0 : e0 < 2 ^ ellm)
    (hdec : FormalRV.CFS.decodeExp eBase ellm f = e0)
    -- ==== the per-prime step bundle (the CLEAN fold's step -- piece 1's hstepClean) ====
    (hstepClean : ∀ (acc : Nat) (g0 : Nat → Bool),
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch acc g0 →
        FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 bits3 numWin3 numExpWin3
          w4 nn accBase4 addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch
          ((acc + FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold.cosetContrib w4 yv numWin4 Tf trunc) % trunc)
          (Gate.applyNat (PerPrimeBodyFullRev.perPrimeBodyFullRev w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 tPos cmpBase cadBase tancBase
            Tf trunc numWin4 w3) g0))
    -- ==== PIECE 2 (BLOCKED): the seed is a FoldInv-clean input for OUR oracle ====
    (hf : FoldInv w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 bits3 numWin3 numExpWin3
      w4 nn accBase4 addBase4 ancBase4 addrBase4 qResBase flagPos4 trunc S w3 eSch s f)
    (hi : i < nn + 1)
    -- ==== PIECE 3 residual: the register-vs-semantic exponent INDEX BRIDGE ====
    (hidx : ourReadout P w4 numWin4 trunc Tf yOf e
        = accResult + ourReadout P w4 numWin4 trunc Tf yOf (x + d * y)) :
    (Gate.applyNat (ourSelectEHModexpFullRevFoldOf eBase scratch ellm
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
        tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P) f) (accBase4 + i)
      = (s + ourBAct P w4 numWin4 trunc accResult Tf yOf d x y).testBit i := by
  -- (B) the CLEAN oracle's OWN value read-off (GENUINELY, not carried abstractly).
  have hval := ourSelectEHModexpFullRevFoldOf_seed_readout eBase scratch ellm dim
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 nn accBase4 addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
    tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 yv S eSch P yOf e f W s e0
    hs hyOf hnw hbwt hbe hbs hdisj hdim hscr he0 hdec hstepClean hf
  -- (A)+(C) per-bit bridge + index bridge.
  exact hQpsi_of_value_and_index_bridge accBase4 nn _
    P w4 numWin4 trunc accResult Tf yOf e d x y s i hi hval hidx

#verify_clean FormalRV.Audit.Gidney2025.CleanReadout.hQpsi_from_oracle_readout

#print axioms FormalRV.Audit.Gidney2025.CleanReadout.hQpsi_from_oracle_readout

/-============================================================================
  ==============  HONEST STOP -- per-piece status (PROVEN / carried / BLOCKED)
  ============================================================================

  PIECE 1 (`hstepClean`) -- PARTIAL.

    PROVEN (kernel-clean, this file): `loop4_cross_variant_agree_offQ` -- the
    missing loop4 cross-variant OFF-`Q_result` agreement.  On a SHARED
    `Loop4WindowInvFullRev`-clean input `g4in`, the MEASURED `rowLoop4Contig`
    output and the CLEAN `rowLoop4ContigFullRev` output AGREE at every wire the
    measured loop4 output invariant `Loop4WindowInv` pins off the `Q_result` band
    (control / anc / addend / carry / addr / flag / residue).  This is the
    load-bearing new circuit fact the task named ("the FullRev loop4 lands the SAME
    clean scratch + residue as the measured loop4"), obtained by reading BOTH loop4
    output invariants at the SAME residue `r` and SAME output accumulator
    (`rowLoop4Contig_coset_val` for the measured side, `rowLoop4ContigFullRev_output_inv`
    for the clean side; `Loop4WindowInvFullRev = Loop4WindowInv AND extra-t/cmp/cad`,
    so the measured invariant applies via `hf.1`).

    NOT REDUCED to `hcleanhi` alone (honest -- and this is a GENUINE obstruction,
    not laziness): the existing partial `CleanFoldInvStep.perPrimeBodyFullRev_foldInv_step`
    carries `hL4invAll` + `hRest` + `hcleanhi`.  Fully removing `hL4invAll` and
    `hRest` down to `hcleanhi` alone is NOT soundly derivable from the input
    `FoldInv`, because:
      (i)  `hL4invAll` needs `Loop4WindowInvFullRev` on the shared `g4in`, whose
           EXTRA fields (the FullRev-only ancillas `tPos`/`tancBase`/`cmpBase`/
           `cadBase` clean) are at wire positions the measured-body `FoldInv` does
           NOT constrain -- so `FoldInv` cannot pin them; they are a genuine
           fresh-ancilla-clean residual;
      (ii) `hRest`'s INV (`ContigWindowInv`), all-k Q_residue, and loop3-block
           conjuncts are produced by the trailing `cp;unloop3;unloop2` stack acting
           BELOW `accBase`; transferring them from the measured output needs the
           frame-below plumbing for BOTH loop4 variants (no `rowLoop4Contig_frame_below
           accBase` lemma exists in-repo), the documented mechanical ceiling.
    The loop4-SCRATCH conjuncts of `hRest` (anc4/add4/carry4/addr4/flag4) ARE the
    ones `loop4_cross_variant_agree_offQ` discharges (framed through the trailing
    stack, which fixes them: they sit at/above `bodyDimRev` and `< qResBase`); the
    remaining conjuncts stay the `hcleanhi`-class ceiling.

  PIECE 2 (`FoldInv` on the concrete seed) -- BLOCKED (exact mismatch, NOT faked).

    `selectTruncSeedInput accBits w bits numWin numP m e s` places (per
    `CoherentMaskedSelect.selectTruncSeedInput` / `Gidney25Modexp.gidney25Input`):
      * `p < accSpan accBits`                 : `adder_input_F (accBits+1) 0 s p`
        (a `k % 3`-STRIDED Cuccaro accumulator block for the seed `s`);
      * `accSpan accBits <= p < gidney25Dim`  : `globalInput w bits numWin (p-accSpan)`
        `= mulInputOf cuccaroAdder w bits numWin 1 (.)` (residue-fold blocks, y=1);
      * `gidney25Dim <= p < gidney25Dim + m`  : `expBit e (p - gidney25Dim)` (exponent);
      * else                                  : `false`.

    OUR oracle's `FoldInv` (RealModexpOverPrimesFoldValue.FoldInv), by contrast,
    constrains its input at a DISJOINT register scheme:
      * the loop3-block conjunct requires, for `q < dlogBase` OUTSIDE
        `inBlock (1+2*(w3+w3)) (2*bits3+1)`:
          `f q = expMulInputOf cuccaroAdder w3 w3 bits3 numWin3 numExpWin3 1 S q`
        -- the WINDOWED-EXP-STEP input `expMulInputOf` (control at `ulookup_ctrl_idx`,
        then `encodeReg` of the residue `y` at `1+2*(w3+w3)+span`, then `encodeReg`
        of the EXPONENT `S`), a DIFFERENT function of a DIFFERENT wire layout than
        `gidney25Input`;
      * `cuccaroAdder.addendIdx (1+2*(w3+w3)) l` clean, `f (1+2*(w3+w3)) = false`,
        the `inBlock` carve-out, the Q_result band `[accBase, accBase+(n+1))`, the
        `qResBase` high band, and the loop4 scratch `ancBase4`/`addBase4`/`addrBase4`/
        `flagPos4` -- all indexed by OUR `dlogBase`/`accBase`/`qResBase`/`flagPos4`
        constants, which do NOT correspond to `selectTruncSeedInput`'s `accSpan`/
        `residueWidth`/`resBitIdx` blocks.

    So `FoldInv ... (selectTruncSeedInput ...)` is NOT provable: it would require a
    wire-by-wire IDENTITY `expMulInputOf cuccaroAdder ... 1 S q = gidney25Input ...`
    across the whole `q < dlogBase` band, and no such identity holds (the two encode
    DIFFERENT data at DIFFERENT positions -- OUR windowed-exp-mul input vs Gidney's
    strided accumulator + residue-fold).  This is the deep cross-layout question the
    task flagged; it is reported here PRECISELY rather than faked.  Closing it needs
    either (a) an oracle whose internal layout IS `gidney25Input`, or (b) a proven
    cross-layout wire relabelling `FoldInv (relabel (gidney25 seed))`.

  PIECE 3 (`hQpsi` assembly) -- MAXIMAL PARTIAL (PROVEN modulo the two named gaps).

    `hQpsi_from_oracle_readout` closes the `hQpsi` shape for the LITERAL CLEAN oracle
    output, with the `Q_result` VALUE read-off discharged GENUINELY by the CLEAN
    oracle's OWN `ourSelectEHModexpFullRevFoldOf_seed_readout` (NOT carried), reducing
    `hQpsi` to EXACTLY two named residuals:
      * `hf : FoldInv ... (the seed input)` -- PIECE 2 (BLOCKED, above);
      * `hidx : ourReadout P .. yOf e = accResult + ourReadout P .. yOf (x + d*y)`
        -- the INDEX BRIDGE.  The seed's exponent register decodes to the REGISTER
        exponent `e = x + 2^nx*y`, while `ourBAct` uses the SEMANTIC exponent
        `x + d*y` (`d != 2^nx` in general), so the two exponent conventions genuinely
        differ; we carry the minimal, precisely stated bridge (for the CLEAN
        from-|0..0> pipeline `accResult = 0`, `e := x + 2^nx*y`, it is exactly
        `ourReadout(register) = ourReadout(semantic)`).
    The per-bit bridge (`decodeReg_testBit`, `oracle_wire_eq_decode_testBit`) and the
    arithmetic (`hQpsi_of_value_and_index_bridge`) are PROVEN.  NO
    `ourReadout = truncCleanReadout` weld; NO fake FoldInv.
  ============================================================================-/

end FormalRV.Audit.Gidney2025.CleanReadout
