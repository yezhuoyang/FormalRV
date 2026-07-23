/-
  FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBody
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- ASSEMBLING THE FULL DISJOINT PER-PRIME BODY.

  We WRAP the PROVEN reusable disjoint middle

      RealModexpPerPrimeDisjoint.perPrimeMiddleReuse_disjoint
        (= copyResidueUp ; loop4 ; copyResidueUp ; unloop3   on g3 = loop3 g1)

  with the FRONT `loop1 ; loop2 ; loop3` (via `RealModexpLoop123Chain`) and the
  BACK `unloop2` (via `RealModexpPerPrimeBody.perPrimeBody_unloop2_wrap`), giving
  the FULL per-prime body

      loop1 ; loop2 ; loop3 ; copyResidueUp ; loop4 ; copyResidueUp ; unloop3 ; unloop2

  landing `Q_result += coset(g_p^S mod p)`, `Q_residue -> 0` (REUSE), and (BACK
  wrap) `Q_dlog` uncompressed.

  ## THE STRUCTURAL INSIGHT (why the wrap frames compose)

  loop1, loop2, loop3 all act BELOW a body-covering dimension:
    * loop3's covering dim is `dimRev = dlogBase + numExpWin3*w3 + 1` (its whole
      footprint, incl. the SHARED `Q_dlog` exponent register, sits `< dimRev`);
    * loop1/loop2's covering dim is `dimLoop2 = addBase + bits + 1`.
  In the loop123 chain layout `Q_dlog` is HIGH at `dlogBase` with addend scratch
  ABOVE it (`addBase >= dlogBase + bits`), so loop1/loop2's whole footprint sits
  below `dimLoop2`.  Placing a free `dimBody` above BOTH covering dims, and forcing
  the disjoint middle's HIGH band (`accBase = Q_result`, loop4's `flagPos4`,
  `qResBase = Q_residue`) at/above `dimBody`, the front `loop1;loop2;loop3` FRAMES
  every wire `>= dimBody` -- so the middle's clean-high-band input hyps
  (`hanc`/`haddend`/`hcarry`/`haddr`/`hflag` at loop4-scratch positions,
  `hx0dec` on `Q_result`, `hqclean` on `Q_residue`) transport UNCHANGED from a
  clean-high-band initial `f0` through the front.

  ## WHAT IS CLOSED here vs CARRIED as named hypotheses (HONEST)

  STEP A -- `rowLoop123_frames_high`: the front frames every wire `>= dimBody`.
    * loop2's frame-high is GENUINELY PROVEN (`rowLoop2Contig_wellTyped` +
      `applyNat_frame`, with `dimLoop2 <= dimBody`).
    * loop1's and loop3's frame-high are CARRIED as the two named hypotheses
      `hLoop1FramesHigh` / `hLoop3FramesHigh`.  (Genuine proofs would need
      `EGate.WellTypedAt dimBody` for the MEASURED `rowLoop1Contig` / measured
      `rowLoop3QuantumModPE` -- heavy `WellTypedAt` re-threads mirroring
      `measWindowedExpModPERev_wellTyped`; deferred as an honest residue, clearly
      flagged.)  Loop2's is the "must be proven" easy one, and it IS proven.

  STEP B -- `perPrimeBodyFront_disjoint`: the FRONT wrap.  Sets `g1 = loop12 f0`,
    `g3 = loop3 g1`, supplies the middle's `hgi`/`hg3eq` from
    `loop12_out_implies_loop3_in`, and DISCHARGES the middle's clean-high-band
    clean-input hyps (`hanc`/`haddend`/`hcarry`/`haddr`/`hflag`/`hx0dec`/`hqclean`)
    by FRAMING a clean-high-band `f0` through STEP A.  The residue-in-block hyp
    `hylow` (loop3's y-register residue at `srcBase` LOW, `< dimRev`) is CARRIED as
    the named `hylow` hypothesis (it is loop3's OUTPUT y-register content, which
    `perPrimeMiddleReuse_disjoint` reads at `srcBase`; connecting loop3's
    `ExpModNStepInvE` y-register to the `window`-bit form is the isolated bridge,
    flagged).  Conclusion = the middle's three conjuncts (VAL / CLEAN / REUSE).

  STEP C -- `rowPerPrimeBody_disjoint_val`: the BACK wrap.  Appends `unloop2` and
    uses `perPrimeBody_unloop2_wrap` on STEP B's CLEAN conjunct (restored wires
    `< dimRev`, hence `< dimLoop2` since `dimLoop2 <= dimRev`) to UNCOMPRESS
    `Q_dlog` while PRESERVING `Q_result`.  Headline: the full 8-stage body lands
    `Q_result` = coset accumulation AND `Q_dlog` uncompressed to loop1's value.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.PerPrime.RealModexpPerPrimeDisjoint

namespace FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBody

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop123Chain
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.RealModexpUnloop3Contig
open FormalRV.Audit.Gidney2025.RealModexpUnloop2Contig
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeBody
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjoint
open FormalRV.Shor.GidneyInPlace.GatePerm (applyNat_frame)

/-============================================================================
  STEP A -- THE FRONT `loop1 ; loop2 ; loop3` FRAMES EVERY WIRE `>= dimBody`.

  `rowLoop123 = EGate.seq (EGate.seq loop1 (EGate.base loop2)) loop3` (the object of
  `RealModexpLoop123Chain.rowLoop123_residue_val`).  We frame each stage above the
  body dim:
    * loop2 -- PROVEN via `rowLoop2Contig_wellTyped` (at `dimLoop2`) + `applyNat_frame`
      with `dimLoop2 <= dimBody`;
    * loop1 -- CARRIED (`hLoop1FramesHigh`);
    * loop3 -- CARRIED (`hLoop3FramesHigh`).
============================================================================-/

/-- **[STEP A] -- the front frames every wire `>= dimBody`.**  `dimLoop2 addBase bits
    <= dimBody` (loop1/loop2's footprint sits below `dimBody`), `0 < bits`, and
    `dlogBase + bits <= addBase` give loop2's frame-high genuinely; loop1's and
    loop3's frame-high are the two carried hypotheses. -/
theorem rowLoop123_frames_high
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow p : Nat)
    (w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (dimBody : Nat) (f0 : Nat → Bool)
    (hbits : 0 < bits) (hgap : dlogBase + bits ≤ addBase)
    (hdimBody : dimLoop2 addBase bits ≤ dimBody)
    -- CARRIED: loop1 frames every wire `>= dimBody`
    (hLoop1FramesHigh : ∀ q, dimBody ≤ q →
        EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0 q
          = f0 q)
    -- CARRIED: loop3 frames every wire `>= dimBody` (on the loop12 output)
    (hLoop3FramesHigh : ∀ q, dimBody ≤ q →
        EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p))) f0) q
          = EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p))) f0 q)
    (q : Nat) (hq : dimBody ≤ q) :
    EGate.applyNat
        (EGate.seq
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p)))
          (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)) f0 q
      = f0 q := by
  -- unfold the outer seq: loop3 applied to (loop12 f0)
  show EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
      (EGate.applyNat
        (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
          (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p))) f0) q = f0 q
  -- STEP A.3: loop3 frames the high wire (carried)
  rw [hLoop3FramesHigh q hq]
  -- now: EGate.applyNat (seq loop1 (base loop2)) f0 q = f0 q, i.e. loop2 (loop1 f0) q
  show Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p)
      (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
      q = f0 q
  -- STEP A.2: loop2 frames every wire >= dimLoop2 (PROVEN: well-typed at dimLoop2)
  rw [applyNat_frame (rowLoop2Contig dlogBase addBase bits nlow p) (dimLoop2 addBase bits)
        (rowLoop2Contig_wellTyped dlogBase addBase bits nlow p hbits hgap)
        _ q (by omega)]
  -- STEP A.1: loop1 frames the high wire (carried)
  exact hLoop1FramesHigh q hq

/-============================================================================
  STEP B -- THE FRONT WRAP `perPrimeBodyFront_disjoint`.

  Run `loop1 ; loop2 ; loop3` on a clean-high-band `f0` (that also initializes
  loop123's clean input per `rowLoop123_residue_val`/`loop12_out_implies_loop3_in`),
  then the disjoint middle.  We set `g1 = loop12 f0`, `g3 = loop3 g1`, and feed
  `perPrimeMiddleReuse_disjoint`:
    * `hgi` / `hg3eq` -- from `loop12_out_implies_loop3_in` (its
      `ExpModNStepInvE ... 1 S 0 g1`) and `g3 = loop3 g1` definitionally;
    * `hanc`/`haddend`/`hcarry`/`haddr`/`hflag` (loop4-scratch positions at/above
      `dimBody`), `hx0dec` (`Q_result` at `accBase >= dimBody`), `hqclean`
      (`Q_residue` at `qResBase >= dimBody`) -- DISCHARGED by FRAMING a
      clean-high-band `f0` through STEP A (`rowLoop123_frames_high`);
    * `hylow` (residue at `srcBase` LOW, `< dimRev`) -- CARRIED (loop3 OUTPUT).
============================================================================-/

/-- **[STEP B] -- the FRONT wrap of the disjoint middle.**

    `f0` is the clean-high-band initial state.  Its high-band conditions are given as
    the clean-high-band hyps on `f0` (`hf0_anc`/`hf0_addend`/`hf0_carry`/`hf0_addr`/
    `hf0_flag`/`hf0_x0dec`/`hf0_qclean`), all at positions `>= dimBody`; loop123's
    clean input is given exactly as in `loop12_out_implies_loop3_in` (`hval`/`hF0`/`hD`/
    `hC`/`hG`/`hV`).  We supply the middle's clean-input hyps on `g3 = loop3 (loop12 f0)`
    by FRAMING through STEP A, and CARRY `hylow` (loop3's y-register residue).

    Conclusion (identical to `perPrimeMiddleReuse_disjoint`): running the FULL front +
    disjoint middle from `f0`,
      (VAL)   `Q_result` decodes to the coset accumulation;
      (CLEAN) loop3's block (`< dimRev`) restored to `g1 = loop12 f0`;
      (REUSE) the HIGH `Q_residue` register returns to |0>. -/
theorem perPrimeBodyFront_disjoint
    -- loop123 (front) parameters:
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    -- loop3 parameters (p3 = the prime for loop3; shared bits3/numWin3/numExpWin3):
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    -- disjoint middle (loop4 / copy-up) parameters:
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S x0 : Nat) (f0 : Nat → Bool)
    -- name for the body-covering dim and the loop12/loop3-input exponent S:
    (dimBody : Nat)
    -- loop3-side numeric/layout hyps (verbatim from perPrimeMiddleReuse_disjoint):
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
    (hx0lt : x0 < trunc)
    (hy_lt : y < 2 ^ (numWin4 * w4))
    -- ==== front bridge inputs (verbatim from loop12_out_implies_loop3_in) ====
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
    -- ==== STEP A carried frames + dimBody placement ====
    (hbitsFront : 0 < bits)
    (hdimBody_loop2 : dimLoop2 addBase bits ≤ dimBody)
    (hdimBody_mid : dimBody ≤ flagPos4)
    (hLoop1FramesHigh : ∀ q, dimBody ≤ q →
        EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0 q
          = f0 q)
    (hLoop3FramesHigh : ∀ q, dimBody ≤ q →
        EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0) q
          = EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 q)
    -- ==== clean-high-band conditions ON f0 (at positions >= dimBody) ====
    (hf0_anc : ∀ i, i < w4 → f0 (ancBase4 + i) = false)
    (hf0_addend : ∀ i, i < n + 1 → f0 (addBase4 + i) = false)
    (hf0_carry : f0 (addBase4 + (n + 1)) = false)
    (hf0_addr : ∀ i, i < w4 → f0 (addrBase4 + i) = false)
    (hf0_flag : f0 flagPos4 = false)
    (hf0_x0dec : decodeReg (fun i => accBase + i) (n + 1) f0 = x0)
    (hf0_qclean : ∀ k, f0 (qResBase + k) = false)
    (hf0_ctrl : (EGate.applyNat
        (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) 0 = true)
    -- ==== CARRIED: loop3's y-register residue (the middle reads at srcBase, < dimRev) ====
    (hylow : ∀ j i, i < w4 → j < numWin4 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))
          (srcBase + j * w4 + i) = (window w4 y j).testBit i) :
    -- (VAL): Q_result decodes to the coset accumulation
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
              flagPos4 Tf trunc numWin4)
              (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
                (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                  (EGate.applyNat
                    (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                      (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))))))
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tf j (window w4 y j) % trunc)) % trunc
    -- (CLEAN): loop3's block (< dimRev) restored to g1 = loop12 f0
    ∧ (∀ q, q < bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase →
        Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
              flagPos4 Tf trunc numWin4)
              (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
                (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                  (EGate.applyNat
                    (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                      (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))))) q
          = EGate.applyNat
              (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 q)
    -- (REUSE): the HIGH Q_residue register returns to |0>
    ∧ (∀ j i, i < w4 → j < numWin4 →
        Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
              flagPos4 Tf trunc numWin4)
              (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
                (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                  (EGate.applyNat
                    (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                      (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)))))
          (qResBase + j * w4 + i) = false) := by
  -- name the loop12 output g1 and the loop3 output g3
  set g1 := EGate.applyNat
      (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
        (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 with hg1def
  set g3 := EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) g1
    with hg3def
  -- (hgi): loop12 output is loop3's clean input at eBase = dlogBase
  have hgi : ExpModNStepInvE w3 w3 bits3 numWin3 numExpWin3 dlogBase 1 S 0 g1 := by
    rw [hg1def]
    exact loop12_out_implies_loop3_in w bits dlogBase addBase ancBase addrBase yBase Tfam
      numWin nlow p3 f0 w3 bits3 numWin3 numExpWin3 S hL hgapFront hexpwin hflagLoop3 hval
      hF0 hD hC hG hV
  -- (hg3eq): g3 = loop3 g1  (definitional)
  have hg3eq : g3 = EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase) g1 :=
    rfl
  -- FRAME: the front frames every wire >= dimBody, so g3 = f0 there.
  have hfront : ∀ q, dimBody ≤ q → g3 q = f0 q := by
    intro q hqd
    rw [hg3def, hg1def]
    exact rowLoop123_frames_high w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow p3
      w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dimBody f0 hbitsFront hgapFront hdimBody_loop2
      hLoop1FramesHigh hLoop3FramesHigh q hqd
  -- GEOMETRY: extract loop4's contiguous ordering (flagPos4 < accBase < addBase4 <
  -- addrBase4 < ancBase4 <= qResBase) from the layout at window 0.  With dimBody <=
  -- flagPos4, every loop4-scratch position sits at/above dimBody.
  have hL40 := hL4 0
  have hflag_lo : flagPos4 < accBase := hL40.flag_lo
  obtain ⟨hgap4, hadd_addr4, haddr_anc4, hanc_y4, hctrl4⟩ := hL40.base_layout
  -- hgap4 : accBase + (n+1) <= addBase4 ; hadd_addr4 : addBase4 + (n+1) < addrBase4 ;
  -- haddr_anc4 : addrBase4 + w4 <= ancBase4 ; hanc_y4 : ancBase4 + w4 <= qResBase + 0*w4
  have hanc_y4' : ancBase4 + w4 ≤ qResBase := by
    have : qResBase + 0 * w4 = qResBase := by ring
    omega
  -- discharge the middle's clean-high-band clean-input hyps by FRAMING f0 through the front.
  -- (hctrl): the shared QROM root control at wire 0 -- carried (loop3 keeps it set):
  have hctrl : g3 0 = true := by rw [hg3def, hg1def]; exact hf0_ctrl
  -- (hanc): loop4 AND-ancillas clean (ancBase4 + i >= ancBase4 >= addrBase4 > addBase4 >
  -- accBase > flagPos4 >= dimBody):
  have hanc : ∀ i, i < w4 → g3 (ancBase4 + i) = false := by
    intro i hi
    rw [hfront (ancBase4 + i) (by omega)]
    exact hf0_anc i hi
  -- (haddend): loop4 addend register clean:
  have haddend : ∀ i, i < n + 1 → g3 (addBase4 + i) = false := by
    intro i hi
    rw [hfront (addBase4 + i) (by omega)]
    exact hf0_addend i hi
  -- (hcarry): loop4 addend carry clean:
  have hcarry : g3 (addBase4 + (n + 1)) = false := by
    rw [hfront (addBase4 + (n + 1)) (by omega)]
    exact hf0_carry
  -- (haddr): loop4 address register clean:
  have haddr : ∀ i, i < w4 → g3 (addrBase4 + i) = false := by
    intro i hi
    rw [hfront (addrBase4 + i) (by omega)]
    exact hf0_addr i hi
  -- (hflag): loop4 flag clean (flagPos4 >= dimBody):
  have hflag : g3 flagPos4 = false := by
    rw [hfront flagPos4 hdimBody_mid]
    exact hf0_flag
  -- (hx0dec): Q_result decodes to x0 (accBase + i >= accBase > flagPos4 >= dimBody):
  have hx0dec : decodeReg (fun i => accBase + i) (n + 1) g3 = x0 := by
    rw [← hf0_x0dec]
    exact decodeReg_ext (fun i => accBase + i) (n + 1) g3 f0
      (fun i _ => hfront (accBase + i) (by omega))
  -- (hqclean): Q_residue clean (qResBase + k >= qResBase >= ancBase4 + w4 > ... >= dimBody):
  have hqclean : ∀ k, g3 (qResBase + k) = false := by
    intro k
    rw [hfront (qResBase + k) (by omega)]
    exact hf0_qclean k
  -- APPLY the PROVEN reusable disjoint middle on g := g1, g3 := g3.
  exact perPrimeMiddleReuse_disjoint w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    y S x0 g1 g3
    hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hgi hg3eq hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block
    hctrl hx0lt hanc haddend hcarry haddr hflag hx0dec hqclean hy_lt hylow

/-============================================================================
  STEP C -- THE BACK WRAP `rowPerPrimeBody_disjoint_val`.

  Append `unloop2` to STEP B's output.  Set `f1 = loop1 f0`, so `g1 = loop12 f0 =
  Gate.applyNat (rowLoop2Contig ...) f1` (definitionally, since loop12 = loop1 ; loop2).
  STEP B's VAL/CLEAN give `perPrimeBody_unloop2_wrap`'s `hval`/`hres` (the latter
  via `dimLoop2 <= dimRev`).  `perPrimeBody_unloop2_wrap` then PRESERVES `Q_result`
  and UNCOMPRESSES `Q_dlog` to `decodeReg dlog f1` -- loop1's accumulated dlog.

  The final circuit is
      loop1 ; loop2 ; loop3 ; copyResidueUp ; loop4 ; copyResidueUp ; unloop3 ; unloop2
  reading `mid` (STEP B's output) then `unloop2`.
============================================================================-/

/-- **[STEP C] -- the FULL DISJOINT per-prime body VALUE (headline).**  Wraps STEP B's
    front + disjoint middle with the BACK `unloop2`.  Same hypotheses as
    `perPrimeBodyFront_disjoint` PLUS the unloop2 placement side-conditions:
      * `hdimLoop2_le_dimRev : dimLoop2 addBase bits <= bodyDimRev ...` (so STEP B's
        CLEAN, which restores wires `< dimRev`, covers wires `< dimLoop2`);
      * `hResAcc : dimLoop2 addBase bits <= accBase` (unloop2 frames `Q_result`);
      * `hDlogLo : dlogBase + nlow <= dimLoop2 addBase bits` (Q_dlog low bits below
        dimLoop2).
    Then applying `unloop2` to STEP B's output `mid`:
      (VAL)  `Q_result` still decodes to the coset accumulation
             `(x0 + sum_j (trunc - Tf j [window j y] % trunc)) % trunc`;
      (DLOG) `Q_dlog` (low `nlow` bits) uncompresses to `decodeReg dlog (loop1 f0)` --
             loop1's accumulated windowed-dlog value. -/
theorem rowPerPrimeBody_disjoint_val
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S x0 : Nat) (f0 : Nat → Bool)
    (dimBody : Nat)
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
    (hx0lt : x0 < trunc)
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
    (hLoop1FramesHigh : ∀ q, dimBody ≤ q →
        EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0 q
          = f0 q)
    (hLoop3FramesHigh : ∀ q, dimBody ≤ q →
        EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0) q
          = EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0 q)
    (hf0_anc : ∀ i, i < w4 → f0 (ancBase4 + i) = false)
    (hf0_addend : ∀ i, i < n + 1 → f0 (addBase4 + i) = false)
    (hf0_carry : f0 (addBase4 + (n + 1)) = false)
    (hf0_addr : ∀ i, i < w4 → f0 (addrBase4 + i) = false)
    (hf0_flag : f0 flagPos4 = false)
    (hf0_x0dec : decodeReg (fun i => accBase + i) (n + 1) f0 = x0)
    (hf0_qclean : ∀ k, f0 (qResBase + k) = false)
    (hf0_ctrl : (EGate.applyNat
        (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (EGate.applyNat
          (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
            (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)) 0 = true)
    (hylow : ∀ j i, i < w4 → j < numWin4 →
        (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
          (EGate.applyNat
            (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
              (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))
          (srcBase + j * w4 + i) = (window w4 y j).testBit i)
    -- ==== unloop2 back-wrap placement side-conditions ====
    (hdimLoop2_le_dimRev : dimLoop2 addBase bits ≤ bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase)
    (hResAcc : dimLoop2 addBase bits ≤ accBase)
    (hDlogLo : dlogBase + nlow ≤ dimLoop2 addBase bits) :
    -- (VAL): Q_result STILL decodes to the coset accumulation after unloop2
    decodeReg (fun i => accBase + i) (n + 1)
        (Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
          (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
              (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
                flagPos4 Tf trunc numWin4)
                (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
                  (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                    (EGate.applyNat
                      (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                        (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)))))))
      = (x0 + (Finset.range numWin4).sum (fun j => trunc - Tf j (window w4 y j) % trunc)) % trunc
    -- (DLOG): Q_dlog (low nlow bits) uncompresses to loop1's accumulated value
    ∧ decodeReg (fun i => dlogBase + i) nlow
        (Gate.applyNat (unloop2Contig dlogBase addBase bits nlow p3)
          (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
            (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
              (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
                flagPos4 Tf trunc numWin4)
                (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
                  (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                    (EGate.applyNat
                      (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                        (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0)))))))
      = decodeReg (fun i => dlogBase + i) nlow
          (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0) := by
  -- STEP B: run the front + disjoint middle from f0.
  have hB := perPrimeBodyFront_disjoint w bits dlogBase addBase ancBase addrBase yBase Tfam
    numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S x0 f0 dimBody
    hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid hLoop1FramesHigh hLoop3FramesHigh
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean hf0_ctrl hylow
  obtain ⟨hBval, hBclean, _hBreuse⟩ := hB
  -- f1 = loop1 f0 (loop2's input); the middle output is the `mid` of the unloop2 wrap.
  -- (hres): mid agrees with `loop2 f1` below dimLoop2.  STEP B CLEAN gives mid q =
  -- (loop12 f0) q for q < dimRev; (loop12 f0) q = loop2 (loop1 f0) q = loop2 f1 q by
  -- definition of EGate.applyNat on `seq loop1 (base loop2)`; dimLoop2 <= dimRev extends
  -- it below dimLoop2.
  have hres : ∀ q, q < dimLoop2 addBase bits →
      Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
        (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
          (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
            flagPos4 Tf trunc numWin4)
            (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
              (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
                (EGate.applyNat
                  (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                    (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))))) q
        = Gate.applyNat (rowLoop2Contig dlogBase addBase bits nlow p3)
            (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0) q := by
    intro q hq
    have hqR : q < bodyDimRev w3 bits3 numWin3 numExpWin3 dlogBase := by omega
    -- STEP B CLEAN + the definitional (loop12 f0) = loop2 (loop1 f0).
    exact hBclean q hqR
  -- BACK WRAP: apply the PROVEN unloop2 wrap frame with
  --   f1 := loop1 f0,  mid := STEP B's output.
  exact perPrimeBody_unloop2_wrap dlogBase addBase bits nlow p3 accBase n
    ((x0 + (Finset.range numWin4).sum (fun j => trunc - Tf j (window w4 y j) % trunc)) % trunc)
    (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
    (Gate.applyNat (unloop3Contig w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
      (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
        (EGate.applyNat (rowLoop4Contig w4 n accBase addBase4 ancBase4 addrBase4 qResBase
          flagPos4 Tf trunc numWin4)
          (Gate.applyNat (copyResidueUp (numWin4 * w4) srcBase qResBase)
            (EGate.applyNat (rowLoop3QuantumModPE w3 p3 g_p g_pinv bits3 numWin3 numExpWin3 dlogBase)
              (EGate.applyNat
                (EGate.seq (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin)
                  (EGate.base (rowLoop2Contig dlogBase addBase bits nlow p3))) f0))))))
    hbitsFront hgapFront hres hResAcc hBval hDlogLo

/-! ## Verification gates -- STEP A / STEP B / STEP C headlines axiom-clean
    {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBody.rowLoop123_frames_high
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBody.perPrimeBodyFront_disjoint
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBody.rowPerPrimeBody_disjoint_val

end FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBody
