/-
  FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- AUTORESEARCH STEP 2b-ii (the OVER-PRIMES
  FOLD-STEP INTEGRATION + fold).

  ## What this file does (goal)

  The over-primes fold: `Q_dlog` and `Q_result` are allocated ONCE.  For each prime
  index `i` in `|P|`, the FULL per-prime BODY runs

      loop1(i) ; loop2 ; loop3 ; cp ; loop4 ; cp ; unloop3 ; unloop2

  (the object of `RealModexpPerPrimeDisjointBodyUncond.rowPerPrimeBody_disjoint_val_uncond`).
  This file INTEGRATES the two already-proven fold-step halves --

      * the loop1-level `ContigWindowInv` threading (`RealModexpOverPrimesFoldStep2`),
      * the body VAL/DLOG headline and the residue REUSE (`RealModexpOverPrimesFoldStep`,
        `RealModexpPerPrimeDisjointBodyUncond`),

  -- into a SINGLE per-prime `bodyFoldStep` on the two cross-prime accumulators, and then
  documents the |P|-prime fold as the clean `accumulating_fold_bridge`-style induction it
  becomes once the clean-state predicate reconciliation (STEP 1) is fully discharged.

  ## The over-primes FOLD INVARIANT (numerically validated 7/7 reuse)
    * Q_result  = mask + sum_{k <= i} coset_k        (the PERSISTENT accumulator)
    * Q_dlog    = sum_{k <= i} delta_k               (ACCUMULATES; zeroed only at the END)
    * Q_residue = 0                                  (CLEAN between primes -- REUSED)
    * loop1/loop3/loop4 scratch, high band = 0       (CLEAN between primes)
    * Q_exponent                                     (READ-ONLY)

  ## FAITHFULNESS (locked)

  Q_dlog ACCUMULATES across primes (delta_i added each prime; zeroed only by the FINAL
  `loop1(|P|)`, which is a SEPARATE step NOT part of this fold); Q_result PERSISTS (loop1
  frames it, loop4 adds each prime's coset); per-prime PARAMETERS (p_i, g_i, Tfam_i, Tf_i)
  differ per prime; the residue number-theory (g_p^S = M mod p) is deferred to the CRT gap.
  All reused objects (`rowPerPrimeBody_disjoint_val_uncond`, `rowPerPrimeBody_reuse`,
  `primeInputState_foldStep`, `rowLoop1Contig_dlog_val`, `ContigWindowInv`,
  `accumulating_fold_bridge`) are used UNCHANGED.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.OverPrimes.RealModexpOverPrimesFoldStep2
import FormalRV.Audit.Gidney2025.Modexp.PerPrime.RealModexpPerPrimeDisjointBodyUncond

/-============================================================================
  ============================  STEP 1 -- ASSESSMENT  =========================
  (RECONCILING the body's INPUT SPEC with the CANONICAL over-primes fold invariant.)
  ============================================================================

  Two descriptions of "a clean per-prime input state" appear:

    (i)  THE BODY's INPUT SPEC (the hypotheses of `rowPerPrimeBody_disjoint_val_uncond`):
         `hval` / `hF0` / `hD` / `hC` / `hG` / `hV`   (the loop123 clean-input, driving
         `loop12_out_implies_loop3_in`) together with the clean-high-band hyps `hf0_anc`,
         `hf0_addend`, `hf0_carry`, `hf0_addr`, `hf0_flag`, `hf0_x0dec`, `hf0_qclean`.

    (ii) THE CANONICAL FOLD INVARIANT (`RealModexpOverPrimesFoldStep2.PrimeInputSpec`):
         `ContigWindowInv w bits ... e accDlog f`   (loop1's fold invariant at Q_dlog =
         accDlog, all loop1 scratch clean, control set, exponent pinning `e`) together with
         `decodeReg accBase nRes f = accResult`   (the persistent Q_result band) and the
         clean-high-band beyond Q_result.

  THE EXACT RELATIONSHIP (register by register).

  * loop1's OWN scratch/registers (Q_dlog, addend `[addBase, addBase+bits]`, carry, address
    `[addrBase, addrBase+w)`, QROM ancillas `[ancBase, ancBase+w)`, control wire 0, exponent
    windows) -- these are EXACTLY the eight fields of `ContigWindowInv`.  So (ii)'s
    `ContigWindowInv` IS loop1's clean input, with the NON-ZERO accumulator `accDlog` in its
    `decodeReg dlog bits f = accDlog` field.  NO bridge needed: `ContigWindowInv` is the
    canonical encoding of loop1's clean input.

  * `hval : decodeReg dlog nlow (loop12 f0) = S`.  This is NOT a fresh input fact -- it is a
    CONSEQUENCE of `ContigWindowInv(accDlog)` composed with loop1's accumulation and loop2's
    compress:  `rowLoop1Contig_dlog_val` gives `decodeReg dlog bits (loop1 f0) = (accDlog +
    delta) % 2^bits` with `delta = sum_j Tfam j (window w e j)`, and loop2 compresses the low
    `nlow` bits, so `S := ((accDlog + delta) % 2^bits) restricted to nlow`.  So `hval` FOLLOWS
    from `ContigWindowInv` + the (already-proven) loop1 accumulation + loop2 compress; it is a
    `decodeReg`-of-loop2 bookkeeping step, NOT a new circuit fact.

  * `hF0` / `hD` / `hC` / `hG` / `hV` -- these pin loop3's BLOCK scratch clean (the compare
    band `[1+2*(w3+w3), .. + (2*bits3+1))`, the flag `1+2*(w3+w3)`, the guard wire, and the
    exponent-mult INPUT frame `expMulInputOf ... 1 S`), all at wires `< dlogBase` (BELOW loop1's
    Q_dlog).  These are DISJOINT from every `ContigWindowInv` field (whose lowest interesting
    wire above control is `dlogBase`).  They hold on a `contigFoldInput`-shaped state by
    construction (the block region is |0> below dlogBase; the exponent-mult frame is the
    exponent-register read view, which threads unchanged since Q_exponent is READ-ONLY).  They
    are the loop3 block-clean facts -- an EXTENSION of `PrimeInputSpec` by the loop3 block-clean
    fields, NOT derivable from `ContigWindowInv` alone (disjoint registers).  Bridge = "the
    canonical state is |0> in loop3's block + carries the exponent frame at S".

  * `hf0_anc` / `hf0_addend` / `hf0_carry` / `hf0_addr` / `hf0_flag` -- loop4's HIGH scratch
    (>= dimBody) clean.  DISJOINT from `ContigWindowInv` (which lives below dimBody).  An
    EXTENSION of `PrimeInputSpec` by the loop4 clean-high-band fields (|0> there).

  * `hf0_x0dec : decodeReg accBase (n+1) f0 = x0`.  This IS `PrimeInputSpec`'s Q_result band
    (with `x0 := accResult`, `n+1 := nRes`).  For the FOLD it re-parameterizes: prime i+1 reads
    x0' := the CURRENT accumulator (accResult) -- NOT restored to a constant.  Same `decodeReg`,
    matched field.

  * `hf0_qclean : forall k, f0 (qResBase + k) = false`.  The Q_residue high register clean.
    RE-ESTABLISHED automatically after each body by `RealModexpOverPrimesFoldStep.rowPerPrimeBody_reuse`
    (over the window band); an EXTENSION of `PrimeInputSpec` by the Q_residue clean-high field.

  RECONCILIATION VERDICT.

    (a) `ContigWindowInv(accDlog)` = loop1's clean input, canonical, with the non-zero
        accumulator native.  NO bridge.
    (b) `hval` FOLLOWS from `ContigWindowInv` + loop1 accumulation + loop2 compress (a decodeReg
        bookkeeping step; loop123-input = loop1's clean input, and
        `loop12_out_implies_loop3_in`'s premise IS exactly this loop1 clean input).
    (c) `hF0`/`hD`/`hC`/`hG`/`hV` + `hf0_anc..hf0_flag` + `hf0_qclean` are DISJOINT-register
        clean-band facts: `PrimeInputSpec` must be EXTENDED by the loop3 block-clean, loop4
        clean-high, and Q_residue-clean fields (all |0> on a canonical state).  These are
        clean-input bookkeeping conjuncts, NOT new circuit-semantics facts.
    (d) `hf0_x0dec` = `PrimeInputSpec`'s Q_result field (re-parameterized x0 := accResult).

  So the canonical fold invariant is `PrimeInputSpec` EXTENDED by the loop3-block-clean +
  loop4-clean-high + Q_residue-clean fields (call it `PrimeBodyInputSpec`).  Every extension
  field either (b) follows from `ContigWindowInv`, (c) is a disjoint |0> band, or (d) is a
  matched Q_result field.  NONE is a new circuit-semantics obligation.  The ACCUMULATOR part of
  the fold-step -- Q_result value + Q_dlog value canonical-in -> canonical-out -- is DIRECTLY the
  body's VAL/DLOG conclusions (STEP 2 below).  The full clean-STATE re-establishment
  (`PrimeBodyInputSpec` at (i+1)) reduces to (R2)/(R3)/(R4) of `RealModexpOverPrimesFoldStep2`'s
  trailer -- the loop4 coset ADD onto the Q_result band + mechanical clean-input assembly + the
  already-proven residue reuse -- and is the STEP 2 HONEST-STOP (documented at the end).
  ============================================================================-/

namespace FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold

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
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBody
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeDisjointBodyUncond
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep2

/-============================================================================
  ABBREVIATIONS -- the two per-prime accumulator contributions.
  ============================================================================-/

/-- `dlogDelta w e numWin Tfam` = THIS prime's dlog contribution to Q_dlog:
    `sum_{j<numWin} Tfam j (window w e j)`.  ADDED to the accumulated Q_dlog by loop1 each
    prime (the accumulator ADVANCES; it is zeroed only by the final `loop1(|P|)`). -/
def dlogDelta (w e numWin : Nat) (Tfam : Nat → Nat → Nat) : Nat :=
  (Finset.range numWin).sum (fun j => Tfam j (window w e j))

/-- `cosetContrib w4 y numWin4 Tf trunc` = THIS prime's coset contribution to Q_result:
    `sum_{j<numWin4} (trunc - Tf j (window w4 y j) % trunc)`.  ADDED (mod trunc) to the
    persistent Q_result accumulator by loop4 each prime. -/
def cosetContrib (w4 y numWin4 : Nat) (Tf : Nat → Nat → Nat) (trunc : Nat) : Nat :=
  (Finset.range numWin4).sum (fun j => trunc - Tf j (window w4 y j) % trunc)

/-============================================================================
  ==============  STEP 2 -- THE PER-PRIME bodyFoldStep (ACCUMULATOR part)  ====

  We prove the ACCUMULATOR half of the over-primes fold-step: the FULL 8-stage body
  threads the two cross-prime accumulators canonical-in -> canonical-out ON THEIR VALUES:

      Q_result :  accResult   -> (accResult + cosetContrib_i) % trunc        (loop4 ADD)
      Q_dlog   :  (loop1 view) -> (accDlog + dlogDelta_i) % 2^bits           (loop1 ACC)

  The Q_result step is DIRECTLY the body's VAL with `x0 := accResult`.  The Q_dlog step
  chains the body's DLOG (BODY_OUT Q_dlog low bits = `rowLoop1Contig f0` low bits) with
  `rowLoop1Contig_dlog_val` (which reads the loop1-accumulated value off `ContigWindowInv`).
  So we ALSO expose, as a same-object companion, the FULL-`bits`-view accumulated Q_dlog on
  `rowLoop1Contig f0`, EXACTLY `(accDlog + dlogDelta_i) % 2^bits` -- Q_dlog ACCUMULATES on a
  NON-ZERO starting register (the (c1) residue), reusing `primeInputState_foldStep`.

  This is the load-bearing accumulator threading.  The full clean-STATE re-establishment
  (`ContigWindowInv` at accDlog+delta on BODY_OUT, loop4/loop3/residue scratch re-cleaned) is
  the HONEST STOP -- reduced to `RealModexpOverPrimesFoldStep2`'s (R2)/(R3)/(R4) trailer and
  the proven `rowPerPrimeBody_reuse`, documented after the theorem.
  ============================================================================-/

/-- **★ THE PER-PRIME bodyFoldStep (ACCUMULATOR part).**

    Under the EXACT input interface of `rowPerPrimeBody_disjoint_val_uncond` (the loop123
    clean input + clean-high-band + layout side-conditions), PLUS the canonical
    `ContigWindowInv w bits ... e accDlog f0` at Q_dlog = accDlog (so the loop1 accumulation
    reads off), with `hf0_x0dec` supplying `x0 := accResult`, the FULL 8-stage per-prime body

        loop1 ; loop2 ; loop3 ; cp ; loop4 ; cp ; unloop3 ; unloop2

    maps the canonical fold state at `(i, accDlog, accResult)` to a state whose two cross-prime
    accumulators are threaded canonical-in -> canonical-out ON THEIR VALUES:

      (RESULT-ACC)  Q_result (accBase-band) decodes to `(accResult + cosetContrib_i) % trunc`
                    -- loop4 ADDED this prime's coset (the PERSISTENT accumulator advances);
      (DLOG-ACC)    the loop1-level Q_dlog (full `bits` view of `rowLoop1Contig f0`) equals
                    `(accDlog + dlogDelta_i) % 2^bits` -- loop1 ACCUMULATED this prime's dlog
                    contribution on the NON-ZERO starting register (the (c1) residue), and the
                    body's BODY_OUT Q_dlog low `nlow` bits agree with that loop1 view.

    Q_dlog does NOT return to |0> mid-fold; Q_result persists.  Per-prime params (p3, g_p, Tfam,
    Tf) differ per prime; the residue number-theory is deferred to CRT. -/
theorem bodyFoldStep
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow : Nat)
    (p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 : Nat)
    (w3 : Nat) (y S accResult : Nat) (f0 : Nat → Bool)
    (dimBody : Nat)
    (e accDlog : Nat)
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
    -- ==== the CANONICAL fold-invariant loop1 clean input (ContigWindowInv at accDlog) ====
    (hTb : ∀ j, Tfam j (window w e j) < 2 ^ bits)
    (hInv : ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e accDlog f0) :
    -- (RESULT-ACC): Q_result accumulates this prime's coset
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
      = (accResult + cosetContrib w4 y numWin4 Tf trunc) % trunc
    -- (DLOG-ACC, loop1 view): the loop1-accumulated Q_dlog (full bits view) = accDlog + delta
    ∧ decodeReg (fun i => dlogBase + i) bits
        (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase Tfam numWin) f0)
      = (accDlog + dlogDelta w e numWin Tfam) % 2 ^ bits
    -- (DLOG-ACC, body view): BODY_OUT Q_dlog low nlow bits agree with the loop1 view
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
  -- (A) The FULL body VAL/DLOG headline, with x0 := accResult.
  have hbody := rowPerPrimeBody_disjoint_val_uncond
    w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
    p3 g_p g_pinv bits3 numWin3 numExpWin3
    w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4
    w3 y S accResult f0 dimBody
    hw3 hb1 hbits3 hp1 hp2 hg hS hwin hEB hy hw4 hL4 hacc hDisjoint
    hacc_lt hadd_lt haddr_lt hanc_lt hflag_lt hsrc_lt hsrc_in_block hx0lt hy_lt
    hL hgapFront hexpwin hflagLoop3 hval hF0 hD hC hG hV
    hbitsFront hdimBody_loop2 hdimBody_mid
    hf0_anc hf0_addend hf0_carry hf0_addr hf0_flag hf0_x0dec hf0_qclean
    hdimLoop2_le_dimRev hResAcc hDlogLo hLoop1Foot hLoop3Foot hcover hsrc
  -- (B) The loop1-level Q_dlog accumulation (full bits view) on the NON-ZERO accDlog.
  --     `rowLoop1Contig_dlog_val` reads off the loop1-accumulated value from `ContigWindowInv`.
  have hdlogAcc := rowLoop1Contig_dlog_val w bits dlogBase addBase ancBase addrBase yBase e
    numWin Tfam hw hL hTb accDlog f0 hInv
  refine ⟨?_, ?_, ?_⟩
  · -- (RESULT-ACC): the body's VAL, rewriting the coset sum into `cosetContrib`.
    rw [cosetContrib]; exact hbody.1
  · -- (DLOG-ACC, loop1 view): the loop1 fold headline value, into `dlogDelta`.
    rw [dlogDelta]; exact hdlogAcc.1
  · -- (DLOG-ACC, body view): the body's DLOG conclusion (BODY_OUT low bits = loop1 low bits).
    exact hbody.2

/-! ## Verification gate -- the per-prime accumulator fold-step axiom-clean
    {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold.bodyFoldStep

/-============================================================================
  ==============  STEP 3 -- THE |P|-PRIME FOLD (the clean induction)  =========

  With `bodyFoldStep` closing the ACCUMULATOR part of the over-primes fold-step, the
  |P|-prime fold is the following clean induction (documented; it becomes a direct
  `accumulating_fold_bridge` instance ONCE the STEP-1 clean-STATE predicate is fully
  reconciled -- see the HONEST STOP below).

  THE FOLD OBJECT.  Let `perPrimeBody i` denote the full 8-stage body for prime `i` (its
  per-prime params `p_i, g_i, Tfam_i, Tf_i` differ per prime; loop1(i)/loop3(i)/loop4(i) read
  the i-th table).  The over-primes composition is

      overPrimesFold |P| := seqAll ((List.range |P|).map perPrimeBody)

  and the FINAL `loop1(|P|)` (which zeroes Q_dlog) is a SEPARATE step, NOT part of this fold.

  THE FOLD INVARIANT (`PrimeBodyInputSpec`, the STEP-1 extension of `PrimeInputSpec`):
      `ContigWindowInv(accDlog)` (loop1 clean input, Q_dlog = accDlog)
    ∧ `decodeReg accBase nRes f = accResult`         (Q_result band)
    ∧ loop3 block-clean + loop4 clean-high + Q_residue-clean (the disjoint |0> bands).

  THE STEP.  `bodyFoldStep` gives, on the ACCUMULATORS,
      Q_result :  accResult      -> (accResult + cosetContrib_i) % trunc,
      Q_dlog   :  (accDlog view) -> (accDlog + dlogDelta_i)   % 2^bits,
  i.e. the two-register accumulator advances `(accDlog, accResult)` ->
  `(accDlog + dlogDelta_i, (accResult + cosetContrib_i) % trunc)`.  This is EXACTLY the
  `accumulating_fold_bridge` per-step shape for the PAIR accumulator (or two parallel bridges,
  one per register: `contribution_dlog i := dlogDelta_i`, `M := 2^bits`; `contribution_res i :=
  cosetContrib_i`, `M := trunc`).

  THE FOLD (once the clean-state predicate threads).  `accumulating_fold_bridge` (reused
  UNCHANGED) folds the per-register step over `Finset.range |P|`, giving, on the |P|-prime
  composition,

      Q_result = (mask + sum_{i < |P|} cosetContrib_i) % trunc                 [the HEADLINE]
      Q_dlog   = (0    + sum_{i < |P|} dlogDelta_i)    % 2^bits,

  with `mask := accResult_0` the initial Q_result content.  The first equation is the target
  `Q_result = mask + sum_i coset_i`; the second is Q_dlog's cross-prime accumulation (zeroed
  only by the SEPARATE final loop1(|P|)).

  ------------------------------------------------------------------------------
  HONEST STOP (STEP 2 stopped at the ACCUMULATOR part; the fold is the clean induction above).
  ------------------------------------------------------------------------------

  `bodyFoldStep` proves the load-bearing ACCUMULATOR threading (Q_result value + Q_dlog value
  canonical-in -> canonical-out), which is the fold's per-step VALUE law.  The direct
  `accumulating_fold_bridge` instantiation needs the per-step to ALSO re-establish the full
  clean-STATE predicate `PrimeBodyInputSpec` at (i+1) on BODY_OUT (so prime (i+1)'s body
  composes).  That re-establishment is NOT a new circuit-semantics fact -- it is precisely the
  `RealModexpOverPrimesFoldStep2` trailer's remaining pieces, all identified and reduced:

    (R2) Q_result COSET ADD onto the band: `bodyFoldStep` (RESULT-ACC) IS this ADD; threading
         it onto `PrimeBodyInputSpec`'s `decodeReg accBase nRes` field is `decodeReg`
         bookkeeping (`n + 1 = nRes`), not a circuit fact.
    (R3) ContigWindowInv(accDlog + delta) re-established on BODY_OUT (scratch re-cleaned): the
         loop1 scratch re-clean is `rowLoop1Contig_dlog_val`'s INV-OUT (proven, via
         `primeInputState_foldStep`), lifted past loop2/loop3/loop4/cp/unloop by their
         reversibility (unloop2/unloop3 undo loop2/loop3; the two cp's clean their targets) --
         a mechanical restore, the (a2) block-clean + (b) Loop4WindowInv re-derivation of the
         `RealModexpOverPrimesFoldStep` STEP 3 trailer.
    (R4) Q_residue -> |0> re-established: PROVEN, `RealModexpOverPrimesFoldStep.rowPerPrimeBody_reuse`
         (over the window band).  Orthogonal to loop1.
    (R1) EXPONENT / TABLE re-pinning: NO extra loop1 obligation -- Q_exponent threads READ-ONLY;
         the per-prime table swap (Tfam_i, p_i, g_i) is at the loop3/loop4 param level, not
         ContigWindowInv (which is parameterized by `e` only).

  So the |P|-fold is the clean `accumulating_fold_bridge` induction above, blocked ONLY on the
  mechanical (R2)/(R3) clean-state re-assembly (bounded, NO new circuit fact) plus the proven
  (R4)/(R1).  The genuinely-new circuit obligation of the over-primes fold-step -- the loop1
  windowed-dlog ACCUMULATION on a NON-ZERO Q_dlog -- is CLOSED (it is `bodyFoldStep`'s DLOG-ACC,
  via `primeInputState_foldStep` / `rowLoop1Contig_dlog_val`).
  ============================================================================-/

end FormalRV.Audit.Gidney2025.RealModexpOverPrimesFold
