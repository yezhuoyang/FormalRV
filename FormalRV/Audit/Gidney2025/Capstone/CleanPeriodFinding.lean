/-
  FormalRV.Audit.Gidney2025.CleanPeriodFinding
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- REBUILD-SHOR STEP 2 (CLEAN oracle re-thread):
  the TWO-REGISTER Ekera-Hastad period-finding QPE circuit wrapped around OUR
  SEED-CLEAN general-|P| coherent oracle
  `CleanUpperChain.ourSelectEHModexpFullRevFoldOf` INSTEAD of the degenerate
  garbage twin `SelectEHModexpRev.ourSelectEHModexpRevOf`.

  This file is an EXACT MIRROR of `FormalRV.Audit.Gidney2025.PeriodFinding`:
  the ONLY difference is STAGE 1, the oracle.  Where the template welds
  `ourSelectEHModexpRevOf eBase scratch (nx+ny) ...` (the garbage body carrying a
  Bennett-borrow `gFam` wire), we weld the CLEAN |P|-fold oracle
  `ourSelectEHModexpFullRevFoldOf eBase scratch (nx+ny) ... P`, whose per-prime
  body `perPrimeBodyFullRev` RE-DERIVES its borrow reversibly (extra scratch
  `tPos cmpBase cadBase tancBase` in place of the garbage `gFam`) and threads an
  extra trailing prime-count argument `P` over the |P|-fold.

  ## What is NEW vs what is REUSED

  Stages 2-4 (bit reversals + two-register IQFT) are OUTPUT-REGISTER-AGNOSTIC
  readout unitaries acting ONLY on the exponent window `[eBase, eBase+(nx+ny))`.
  They do NOT depend on the oracle at all, so we REUSE them UNCHANGED from the
  template: `PeriodFinding.ourExpBitReverseX` / `ourExpBitReverseY` /
  `ourTwoRegIQFTmid` (and their well-typedness lemmas).  We do NOT redefine them.

  Only STAGE 1 differs, and it is welded with the SAME `Gate.toUCom` lowering.
  The oracle's `Gate.WellTyped dim` comes from
  `CleanUpperChain.ourSelectEHModexpFullRevFoldOf_wellTyped`, whose hypotheses
  are `hdimpos`, `hdisj`, `hdim`, and the FOLD-LEVEL WellTyped/Avoids bundle
  `hbwt`/`hbe`/`hbs` on `perPrimeBodyFullRevFold ... P`.  We carry exactly those
  as hypotheses (the clean mirror of how the template carries the single-body
  `perPrimeBodyRev` WellTyped/Avoids facts).

  ## Contents (each name is the template name with a `_clean` suffix)

    * `ourPeriodFindingCircuitBR_clean` -- **[STEP A]** the welded `BaseUCom`:
      OUR CLEAN oracle lowered via `Gate.toUCom`, then the three REUSED stages
      (`PeriodFinding.ourExpBitReverseX/Y`, `ourTwoRegIQFTmid`).
    * `ourPeriodFindingCircuitBR_clean_wellTyped` -- **[STEP A]** the whole
      circuit is a well-typed `BaseUCom`, from
      `ourSelectEHModexpFullRevFoldOf_wellTyped` (via
      `wellTyped_toUCom_of_Gate_WellTyped`) + the three REUSED stages'
      well-typedness (`PeriodFinding.ourExpBitReverse{X,Y}_wellTyped`,
      `ourTwoRegIQFTmid_wellTyped`).
    * `ourWeldedUniformState_clean` -- **[STEP B]** `uc_eval(circuit)` applied to
      OUR seed-swept uniform input (a general per-basis amplitude family) -- an
      EXACT mirror of `PeriodFinding.ourWeldedUniformState`.
    * `ourWeldedUniformState_clean_normSq_one` -- **[STEP C]** the post-circuit
      state is a UNIT vector, REUSING the generic unitarity
      `FormalRV.CFS.sum_normSq_uc_eval_preserved` fed our circuit's
      well-typedness; the input-Parseval `hnorm` is carried as a hypothesis
      EXACTLY as the template does (deferred, NOT faked).

  ## HONEST SCOPE

  Identical to `PeriodFinding`: STEP A (circuit defined + well-typed) is the
  load-bearing deliverable and is UNCONDITIONAL modulo the CLEAN oracle's own
  `Gate.WellTyped`/`Avoids` fold bundle + the exponent-window fit
  `eBase + (nx+ny) <= dim`.  STEP B/C carry the input norm as a hypothesis
  (the Parseval derivation is deferred, NOT faked); what is proven is the genuine
  unitarity content: the whole welded circuit is norm-preserving.

  Everything is parameterized over GENERAL `w4` AND GENERAL `P`.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
  ASCII-only comments.  NOT wired into any aggregate root; does NOT edit any
  existing theorem.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Capstone.CleanUpperChain
import FormalRV.Audit.Gidney2025.Capstone.Overlap.PeriodFinding
import FormalRV.Shor.CFS.EHPeriodFinding
import FormalRV.Shor.CFS.CoherentMaskedQPESuccess

set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.Gidney2025.CleanPeriodFinding

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Audit.Gidney2025.CleanUpperChain (ourSelectEHModexpFullRevFoldOf
  ourSelectEHModexpFullRevFoldOf_wellTyped perPrimeBodyFullRevFold)
open FormalRV.Audit.Gidney2025.PeriodFinding (ourExpBitReverseX ourExpBitReverseY
  ourTwoRegIQFTmid ourExpBitReverseX_wellTyped ourExpBitReverseY_wellTyped
  ourTwoRegIQFTmid_wellTyped)
open scoped BigOperators

/-! ## §1. STEP A -- the welded two-register period-finding circuit around OUR CLEAN oracle.

  The three post-oracle stages are the REUSED `PeriodFinding.ourExpBitReverseX` /
  `ourExpBitReverseY` / `ourTwoRegIQFTmid` (oracle-independent readout unitaries anchored at
  `eBase`).  Only the oracle differs: OUR CLEAN |P|-fold oracle
  `ourSelectEHModexpFullRevFoldOf` in place of the garbage `ourSelectEHModexpRevOf`. -/

/-- **[STEP A] -- The welded two-register masked EH period-finding circuit on OUR CLEAN oracle.**
    OUR SEED-CLEAN general-|P| coherent oracle `ourSelectEHModexpFullRevFoldOf` (lowered to
    `BaseUCom` by the SAME `Gate.toUCom` the EH thread uses) ; `x`-bit-reversal ; `y`-bit-reversal
    ; two-register IQFT.  The exponent register is `[eBase, eBase+(nx+ny))` (so the oracle's
    `ellm = nx + ny`); the last three stages are the REUSED readout unitaries anchored at `eBase`
    (`PeriodFinding.ourExpBitReverseX/Y`, `ourTwoRegIQFTmid`, UNCHANGED).  General `w4`, `P`. -/
noncomputable def ourPeriodFindingCircuitBR_clean
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat) :
    FormalRV.Framework.BaseUCom dim :=
  UCom.seq
    (UCom.seq
      (UCom.seq
        (Gate.toUCom dim
          (ourSelectEHModexpFullRevFoldOf eBase scratch (nx + ny)
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
        (ourExpBitReverseX eBase nx ny dim))
      (ourExpBitReverseY eBase nx ny dim))
    (ourTwoRegIQFTmid eBase nx ny dim)

/-- **[STEP A] -- The welded two-register period-finding circuit around OUR CLEAN oracle is a
    well-typed `BaseUCom`.**  From `ourSelectEHModexpFullRevFoldOf_wellTyped` (via
    `wellTyped_toUCom_of_Gate_WellTyped`) and the three REUSED stages' well-typedness.
    The CLEAN oracle's `Gate.WellTyped dim` is supplied through its FOLD-LEVEL layout bundle
    (`hdimpos`/`hdisj_e`/`hdim_e`/`hbwt`/`hbe`/`hbs` on `perPrimeBodyFullRevFold ... P`);
    the stages need only the exponent-window fit `eBase + (nx+ny) <= dim`. -/
theorem ourPeriodFindingCircuitBR_clean_wellTyped
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (hnx : 0 < nx) (hny : 0 < ny) (hfit : eBase + (nx + ny) ≤ dim)
    (hdimpos : 0 < dim)
    (hdisj_e : eBase + (nx + ny) ≤ scratch) (hdim_e : scratch + (nx + ny) ≤ dim)
    (hbwt : Gate.WellTyped dim
        (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbe : ∀ k, FormalRV.CFS.Avoids (eBase + k)
        (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbs : ∀ k, FormalRV.CFS.Avoids (scratch + k)
        (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)) :
    UCom.WellTyped dim
      (ourPeriodFindingCircuitBR_clean eBase scratch nx ny dim
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
        tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P) := by
  unfold ourPeriodFindingCircuitBR_clean
  refine UCom.WellTyped.seq (UCom.WellTyped.seq (UCom.WellTyped.seq ?_ ?_) ?_) ?_
  · exact wellTyped_toUCom_of_Gate_WellTyped _ _
      (ourSelectEHModexpFullRevFoldOf_wellTyped eBase scratch (nx + ny) dim
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
        tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P
        hdimpos hdisj_e hdim_e hbwt hbe hbs)
  · exact ourExpBitReverseX_wellTyped eBase nx ny dim hnx hfit
  · exact ourExpBitReverseY_wellTyped eBase nx ny dim hny hfit
  · exact ourTwoRegIQFTmid_wellTyped eBase nx ny dim hnx hny hfit

/-! ## §2. STEP B -- OUR welded uniform post-circuit state (CLEAN oracle). -/

/-- **[STEP B] -- OUR welded post-circuit state (CLEAN oracle).**  `uc_eval` of the STEP-A CLEAN
    welded circuit applied to OUR seed-swept uniform input: a general per-basis exponent amplitude
    `amp (x + 2^nx * y)` with the uniform `1/sqrt W` mask-seed superposition over `s < W`, on the
    per-basis seed input `seedIn`.  EXACT mirror of `PeriodFinding.ourWeldedUniformState`, with
    OUR CLEAN circuit and a GENERAL seed-input family
    `seedIn : Nat -> Nat -> (Nat -> Bool)` (`seedIn e s` is the input funbool for exponent `e`,
    seed `s`) -- the concrete accumulator structure is NOT baked in (see HONEST SCOPE). -/
noncomputable def ourWeldedUniformState_clean
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (amp : Nat → ℂ) (W : Nat) (seedIn : Nat → Nat → (Nat → Bool)) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  uc_eval (ourPeriodFindingCircuitBR_clean eBase scratch nx ny dim
      w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
      p3 g_p g_pinv bits3 numWin3 numExpWin3
      w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
    * (∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
        (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
          • f_to_vec dim (seedIn (x.val + 2 ^ nx * y.val) s))

/-! ## §3. STEP C -- the welded post-circuit state is a unit vector (REUSED unitarity). -/

/-- **[STEP C] -- OUR welded post-circuit state (CLEAN oracle) is normalized (unit vector).**
    REUSES the generic unitarity `sum_normSq_uc_eval_preserved`: OUR whole CLEAN welded circuit is
    a well-typed `BaseUCom` (`ourPeriodFindingCircuitBR_clean_wellTyped` -- the CLEAN oracle is a
    `Gate.WellTyped` permutation, the two bit reversals + two-register IQFT are well-typed
    unitaries), so its `uc_eval` PRESERVES the total squared norm.  Hence the post-circuit state's
    squared norm equals the input's, which is `1` under the input-normalization hypothesis `hnorm`.

    HONEST SCOPE: `hnorm` (the input two-register `(x,y,s)` state has squared norm `1`) is carried
    as a hypothesis rather than derived from a concrete accumulator-seed injectivity (deferred,
    NOT faked -- EXACTLY as the template `PeriodFinding.ourWeldedUniformState_normSq_one`).
    What is proven UNCONDITIONALLY (modulo the CLEAN oracle's `Gate.WellTyped`/`Avoids` fold bundle
    + fit) is the genuine content: the whole welded circuit is norm-preserving. -/
theorem ourWeldedUniformState_clean_normSq_one
    (eBase scratch nx ny dim : Nat)
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
      tPos cmpBase cadBase tancBase : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (P : Nat)
    (amp : Nat → ℂ) (W : Nat) (seedIn : Nat → Nat → (Nat → Bool))
    (hnx : 0 < nx) (hny : 0 < ny) (hfit : eBase + (nx + ny) ≤ dim)
    (hdimpos : 0 < dim)
    (hdisj_e : eBase + (nx + ny) ≤ scratch) (hdim_e : scratch + (nx + ny) ≤ dim)
    (hbwt : Gate.WellTyped dim
        (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbe : ∀ k, FormalRV.CFS.Avoids (eBase + k)
        (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    (hbs : ∀ k, FormalRV.CFS.Avoids (scratch + k)
        (perPrimeBodyFullRevFold w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P))
    -- input-state normalization (deferred Parseval; carried, NOT faked):
    (hnorm : ∑ i : Fin (2 ^ dim),
        Complex.normSq
          ((∑ x : Fin (2 ^ nx), ∑ y : Fin (2 ^ ny), ∑ s ∈ Finset.range W,
              (amp (x.val + 2 ^ nx * y.val) * (Real.sqrt (W : ℝ) : ℂ)⁻¹)
                • f_to_vec dim (seedIn (x.val + 2 ^ nx * y.val) s)) i 0) = 1) :
    ∑ i : Fin (2 ^ dim),
        Complex.normSq
          (ourWeldedUniformState_clean eBase scratch nx ny dim
            w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P
            amp W seedIn i 0) = 1 := by
  unfold ourWeldedUniformState_clean
  rw [FormalRV.CFS.sum_normSq_uc_eval_preserved
        (ourPeriodFindingCircuitBR_clean eBase scratch nx ny dim
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P)
        (ourPeriodFindingCircuitBR_clean_wellTyped eBase scratch nx ny dim
          w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
          p3 g_p g_pinv bits3 numWin3 numExpWin3
          w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
          tPos cmpBase cadBase tancBase Tf trunc numWin4 w3 P
          hnx hny hfit hdimpos hdisj_e hdim_e hbwt hbe hbs)]
  exact hnorm

#verify_clean FormalRV.Audit.Gidney2025.CleanPeriodFinding.ourPeriodFindingCircuitBR_clean_wellTyped
#verify_clean FormalRV.Audit.Gidney2025.CleanPeriodFinding.ourWeldedUniformState_clean_normSq_one

#print axioms FormalRV.Audit.Gidney2025.CleanPeriodFinding.ourPeriodFindingCircuitBR_clean_wellTyped
#print axioms FormalRV.Audit.Gidney2025.CleanPeriodFinding.ourWeldedUniformState_clean_normSq_one

end FormalRV.Audit.Gidney2025.CleanPeriodFinding
