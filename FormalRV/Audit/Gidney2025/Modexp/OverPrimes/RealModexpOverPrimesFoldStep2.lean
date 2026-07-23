/-
  FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep2
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- AUTORESEARCH STEP 2b-i' (the OVER-PRIMES
  FOLD-STEP, the deepest structural piece).  This file scopes the CLEANEST
  formulation of the per-prime fold-step and proves the load-bearing conjunct:
  the CANONICAL per-prime input state threads canonical-in -> canonical-out through
  loop1's windowed accumulation on the CROSS-PRIME accumulators (Q_dlog, Q_result).

  ## Why this formulation (the STEP 3 (c1) residue -- see RealModexpOverPrimesFoldStep)

  The STEP-1 assessment (RealModexpOverPrimesFoldStep.lean) identified the SINGLE
  genuinely-new proof obligation for a full over-primes fold-step:

      (c1) loop1's windowed-dlog ACCUMULATION on a NON-ZERO starting Q_dlog.

  Every other input condition either (a) re-establishes clean automatically
  (Q_residue -> |0>, PROVEN there as `rowPerPrimeBody_reuse`), (b) is a mechanical
  re-derivation of loop4's restored `Loop4WindowInv`, or (d) is the FAITHFUL
  accumulator re-parameterization (Q_result / Q_dlog value threading, NOT a
  restore-to-constant).  This file addresses (c1) + the Q_result-frame half of (d)
  HEAD ON, at the loop1 level where the accumulation actually happens: it gives a
  CANONICAL input-state predicate and proves loop1's accumulation is a
  canonical -> canonical map on BOTH cross-prime accumulators.

  ## The design: a CANONICAL-INPUT PREDICATE, not one monolithic state

  Q_dlog's clean-input spec is EXACTLY loop1's fold invariant `ContigWindowInv` (all
  scratch clean, exponent pinned, control set, Q_dlog decoding to the accumulator).
  We package the per-prime canonical input as

      `PrimeInputSpec ... accDlog accResult f`
        := ContigWindowInv (Q_dlog = accDlog) AND Q_result band decodes to accResult.

  `ContigWindowInv` already carries an ARBITRARY accumulator `accDlog` (its `Q_dlog =
  accDlog` field is NOT forced to 0), so the NON-ZERO carried-in Q_dlog is native.
  Q_result is a SEPARATE disjoint band above loop1's footprint, so its persistence is
  a FRAME fact -- we do NOT bake it into `ContigWindowInv` (whose `hexp` field pins the
  exponent for ALL windows, which would clash with a finite result band; keeping the
  two orthogonal is the honest structural choice).

  We also EXHIBIT a concrete canonical state satisfying the Q_dlog half of the spec
  (`RealModexpLoop1ContigFold.contigFoldInput`, the numerically-validated clean loop1
  input), so the predicate is NON-VACUOUS.

  ## What this file DEFINES and PROVES

  * `PrimeInputSpec` -- the canonical per-prime input predicate (ContigWindowInv at
    `accDlog` + Q_result band decoding to `accResult`, band disjoint from loop1).
  * `contigFoldInput_PrimeInputSpec` -- `contigFoldInput` satisfies the Q_dlog half of
    the spec (NON-VACUITY of the ContigWindowInv part), for ANY `accDlog < 2^bits`.
  * `primeInputState_foldStep` (**★ THE FOLD-STEP**) -- ONE prime's loop1 windowed
    accumulation `rowLoop1Contig` maps any `PrimeInputSpec`-state at `(accDlog,
    accResult)` to a state that
      - has Q_dlog decoding to `(accDlog + delta) % 2^bits`, `delta = sum_j Tfam j [win]`
        (the prime's dlog contribution ADDED -- ACCUMULATES, does NOT return to |0>),
      - STILL satisfies `ContigWindowInv` at that new accumulated value (scratch
        re-cleaned, exponent still `e`, so the NEXT prime's loop1 composes), and
      - STILL has Q_result decoding to `accResult` (loop1 FRAMES the high band -- the
        persistent accumulator is untouched by loop1),
    i.e. `PrimeInputSpec` at `(accDlog + delta, accResult)` MINUS the exponent
    re-pinning caveat (loop1 preserves the SAME exponent `e`, which the next prime's
    loop1 will read for its OWN table -- see the trailer on per-prime table swap).
    So the accumulators thread CANONICAL-IN `(accDlog, accResult)` -> CANONICAL-OUT
    `(accDlog + delta, accResult)`, EXACTLY the over-primes fold-step on the two
    cross-prime registers loop1 governs.

  ## FAITHFULNESS (locked, matching RealModexpOverPrimesFoldStep)

  Q_dlog ACCUMULATES across primes (delta added each prime; zeroed only by the final
  loop1(|P|), NOT here); Q_result PERSISTS (loop1 frames it; loop4 adds each prime's
  coset -- that is the (b)/(d) coset piece, orthogonal to loop1).  The residue
  number-theory (g_p^S = M mod p) is deferred to the CRT gap.

  ## What is NOT closed here (PRECISE, honest -- see the trailer block)

  This file proves the loop1-level fold-step (Q_dlog accumulation + Q_result frame +
  scratch re-clean), which is the (c1) residue + the Q_result-frame half of (d).  It
  does NOT re-run the FULL 8-stage body (loop1..unloop2) on the canonical state -- that
  needs the loop2/loop3/loop4/copy scratch input conditions (`hF0`/`hD`/.../`hylow`)
  assembled on the canonical state, the (a)/(b) mechanical residue documented in
  RealModexpOverPrimesFoldStep STEP 3, plus loop4's coset ADD onto Q_result.  The
  precise remaining pieces are enumerated in the trailer.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1ContigFold
import FormalRV.Audit.Gidney2025.Modexp.Loop1.RealModexpLoop1FrameHigh

namespace FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep2

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.Gidney2025.RealModexpPerWindow
open FormalRV.Audit.Gidney2025.RealModexpLoop1Contig
open FormalRV.Audit.Gidney2025.RealModexpLoop1ContigFold
open FormalRV.Audit.Gidney2025.RealModexpLoop1FrameHigh

/-============================================================================
  PART 1 -- THE CANONICAL PER-PRIME INPUT PREDICATE.

  `ContigWindowInv` (loop1's fold invariant) already carries an ARBITRARY accumulator
  `accDlog` in its `Q_dlog = accDlog` field, so the NON-ZERO carried-in Q_dlog is
  native.  We ADD a persistent Q_result accumulator band, placed at a HIGH base
  `accBase >= ancBase + w` (above loop1's whole footprint), decoding to `accResult`.
============================================================================-/

/-- **★ THE CANONICAL PER-PRIME loop1 INPUT PREDICATE.**

    `PrimeInputSpec w bits dlogBase addBase ancBase addrBase yBase e accBase nRes
    accDlog accResult f` says the state `f` is a clean per-prime loop1 input carrying
    the cross-prime accumulators:
      * `ContigWindowInv ... e accDlog f` -- loop1's fold invariant at Q_dlog = accDlog
        (all loop1 scratch clean, control set, exponent pinning `e`, Q_dlog = the
        ARBITRARY accumulator `accDlog < 2^bits`); AND
      * `decodeReg (fun i => accBase + i) nRes f = accResult` -- the PERSISTENT Q_result
        accumulator band at the HIGH base `accBase` decodes to `accResult`.

    The band base `accBase` is DISJOINT from loop1's footprint (`ancBase + w <= accBase`,
    supplied at the fold-step), so loop1 never touches it. -/
def PrimeInputSpec
    (w bits dlogBase addBase ancBase addrBase yBase e accBase nRes accDlog accResult : Nat)
    (f : Nat → Bool) : Prop :=
  ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e accDlog f
  ∧ decodeReg (fun i => accBase + i) nRes f = accResult

/-============================================================================
  PART 2 -- NON-VACUITY: a concrete canonical state satisfies the Q_dlog half.

  `contigFoldInput` (the numerically-validated clean loop1 input, on the standard
  stacked layout) satisfies the `ContigWindowInv` half of `PrimeInputSpec` at any
  `accDlog < 2^bits`.  The Q_result band content on that literal state is then whatever
  `contigFoldInput` returns there; we do NOT force a particular `accResult` (the spec
  is stated for the value it decodes to).  This witnesses the ContigWindowInv part is
  satisfiable with a NON-ZERO accumulator, so the fold-step is non-vacuous.
============================================================================-/

/-- **The concrete clean loop1 input satisfies `ContigWindowInv` at any `accDlog`.**
    (`contigFoldInput_inv` on the standard stacked layout; the ARBITRARY `accDlog`
    shows the fold-step's carried-in Q_dlog is genuinely unconstrained.) -/
theorem contigFoldInput_ContigWindowInv (w bits accDlog e : Nat)
    (hw : 0 < w) (hbits : 0 < bits) (hdlog0 : accDlog < 2 ^ bits) :
    ContigWindowInv w bits 1 (1 + bits) (1 + 2 * bits + 1 + w) (1 + 2 * bits + 1)
      (1 + 2 * bits + 1 + 2 * w) e accDlog (contigFoldInput w bits accDlog e) :=
  contigFoldInput_inv w bits accDlog e hw hbits hdlog0

/-============================================================================
  PART 3 -- THE FOLD-STEP: canonical-in -> canonical-out on (Q_dlog, Q_result).
============================================================================-/

/-- **★ THE OVER-PRIMES FOLD-STEP (loop1 level, on both cross-prime accumulators).**

    ONE prime's loop1 windowed accumulation `rowLoop1Contig` maps a canonical
    `PrimeInputSpec`-state at `(accDlog, accResult)` to a state that:

      (DLOG-ACC)  Q_dlog decodes to `(accDlog + delta) % 2^bits`, where
                  `delta = sum_{j<numWin} Tfam j (window w e j)` is THIS prime's dlog
                  contribution -- ADDED to the accumulator (ACCUMULATES; does NOT
                  return to |0>);
      (INV-OUT)   the output STILL satisfies `ContigWindowInv` at `(accDlog + delta) %
                  2^bits` (scratch re-cleaned, control set, exponent still `e`), so the
                  NEXT prime's loop1 composes; and
      (RESULT)    Q_result STILL decodes to `accResult` (loop1 FRAMES the high band --
                  the persistent accumulator is untouched by loop1).

    Hence loop1 threads CANONICAL-IN `(accDlog, accResult)` -> CANONICAL-OUT
    `(accDlog + delta, accResult)` on the two cross-prime registers.

    Requires ONLY per-window bounds (`Tfam j [window] < 2^bits`), the per-window
    layout, and the band disjointness `ancBase + w <= accBase` (so loop1 frames the
    Q_result band).  Proven by `rowLoop1Contig_dlog_val` (DLOG-ACC + INV-OUT) plus
    `rowLoop1Contig_frame_high` (RESULT, via a `decodeReg_ext` over the framed band). -/
theorem primeInputState_foldStep
    (w bits dlogBase addBase ancBase addrBase yBase e accBase nRes accDlog accResult
      numWin : Nat) (Tfam : Nat → Nat → Nat)
    (hw : 0 < w)
    (hL : ∀ j, ContigLayout w bits dlogBase addBase ancBase addrBase yBase j)
    (hTb : ∀ j, Tfam j (window w e j) < 2 ^ bits)
    (hband : ancBase + w ≤ accBase)
    (f : Nat → Bool)
    (hf : PrimeInputSpec w bits dlogBase addBase ancBase addrBase yBase e accBase nRes
        accDlog accResult f) :
    -- (DLOG-ACC): Q_dlog accumulates the prime's dlog contribution
    decodeReg (fun i => dlogBase + i) bits
        (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase
          Tfam numWin) f)
      = (accDlog + (Finset.range numWin).sum (fun j => Tfam j (window w e j))) % 2 ^ bits
    -- (INV-OUT): the output re-satisfies ContigWindowInv at the accumulated value
    ∧ ContigWindowInv w bits dlogBase addBase ancBase addrBase yBase e
        ((accDlog + (Finset.range numWin).sum (fun j => Tfam j (window w e j))) % 2 ^ bits)
        (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase
          Tfam numWin) f)
    -- (RESULT): the persistent Q_result accumulator is PRESERVED
    ∧ decodeReg (fun i => accBase + i) nRes
        (EGate.applyNat (rowLoop1Contig w bits dlogBase addBase ancBase addrBase yBase
          Tfam numWin) f)
      = accResult := by
  obtain ⟨hInv, hRes⟩ := hf
  -- (DLOG-ACC) + (INV-OUT): the loop1 fold headline on the ContigWindowInv half.
  have hhead := rowLoop1Contig_dlog_val w bits dlogBase addBase ancBase addrBase yBase e
    numWin Tfam hw hL hTb accDlog f hInv
  refine ⟨hhead.1, hhead.2, ?_⟩
  -- (RESULT): loop1 FRAMES every wire >= ancBase + w; the whole band [accBase, accBase+nRes)
  -- sits at/above accBase >= ancBase + w, so the band decode is preserved.
  rw [← hRes]
  refine decodeReg_ext _ _ _ _ (fun i _ => ?_)
  exact rowLoop1Contig_frame_high w bits dlogBase addBase ancBase addrBase yBase Tfam numWin f hL
    (accBase + i) (by omega)

/-! ## Verification gates -- the canonical spec + non-vacuity + fold-step axiom-clean
    {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep2.contigFoldInput_ContigWindowInv
#verify_clean FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep2.primeInputState_foldStep

/-============================================================================
  ==============  TRAILER -- PRECISE REMAINING FOLD-STEP PIECES  ==============

  This file CLOSED the loop1-level fold-step:  the canonical input predicate
  `PrimeInputSpec` (ContigWindowInv at an ARBITRARY accumulated Q_dlog + a persistent
  Q_result band) threads CANONICAL-IN `(accDlog, accResult)` -> CANONICAL-OUT
  `(accDlog + delta, accResult)` through loop1 (`primeInputState_foldStep`), with
  `delta = sum_j Tfam j (window w e j)` the prime's dlog contribution ADDED (Q_dlog
  ACCUMULATES; Q_result PERSISTS via the loop1 high-frame).  Non-vacuity of the
  ContigWindowInv half at a NON-ZERO `accDlog` is exhibited
  (`contigFoldInput_ContigWindowInv`).  This is the (c1) residue that
  RealModexpOverPrimesFoldStep STEP 3 named as "the SINGLE genuinely-new proof
  obligation," plus the Q_result-frame half of (d).

  PRECISE REMAINING PIECES for the FULL 8-stage-body over-primes fold-step:

  (R1) EXPONENT / TABLE re-pinning across primes.  `primeInputState_foldStep`
       preserves the SAME exponent `e` and re-establishes ContigWindowInv for the SAME
       `e`.  The next prime's loop1 reads the SAME exponent `e` (Q_exponent is
       READ-ONLY across the whole fold -- faithful) but uses its OWN table `Tfam_{i+1}`
       and its OWN prime `p_{i+1}` for loop3.  So the ContigWindowInv re-established
       here (parameterized by `e`) IS directly the next prime's loop1 input; the
       per-prime PARAMETER swap (Tfam, p, g) is at the loop3/loop4 level, NOT loop1's
       ContigWindowInv.  NO extra loop1 obligation -- the exponent register threads
       unchanged.

  (R2) Q_result COSET ADD (the loop4 half of the accumulator step).  This file frames
       Q_result THROUGH loop1 (it is untouched by loop1).  The prime's coset
       `sum_j (trunc - Tf j [window j y] % trunc)` is ADDED to Q_result by loop4 (the
       body's VAL conjunct, `rowPerPrimeBody_disjoint_val_uncond` VAL).  A full
       accumulator step composes THIS loop1 frame (Q_result unchanged by loop1) with
       loop4's ADD (Q_result += coset_i).  The loop4 ADD is already the body's VAL
       conclusion; the missing glue is threading it onto a `PrimeInputSpec`-shaped
       Q_result decode -- mechanical `decodeReg` bookkeeping, NOT a new circuit fact.

  (R3) ASSEMBLING the FULL body input spec on the canonical state.  To run the whole
       body (loop1..unloop2, i.e. `rowPerPrimeBody_disjoint_val_uncond`) on a
       `PrimeInputSpec`-state, its OTHER input hyps must hold on that state:
         * `hval`/`hF0`/`hD`/`hC`/`hG`/`hV` (loop3's clean-input, on the loop12 output):
           `hval` = "loop12 output Q_dlog low bits = S" -- follows from (DLOG-ACC)
           composed with loop2's compress, at S := (accDlog + delta) truncated to nlow
           (a decodeReg-of-loop2 bookkeeping step); `hF0`/`hD`/`hC`/`hG`/`hV` pin
           loop3's block scratch clean + the exponent-mult INPUT frame -- these are the
           block-scratch-clean facts that hold on `contigFoldInput`-shaped states by
           construction (the block region is |0> below dlogBase).
         * the loop4/copy clean-high-band hyps (`hf0_anc`/../`hf0_qclean`) at HIGH
           positions -- hold on a `PrimeInputSpec`-state whose high band beyond
           Q_result is clean (an extension of the spec: add the loop4-scratch-clean
           fields, which `contigFoldInput` satisfies as |0> there).
       None of these is a NEW circuit-semantics fact; each is a clean-input bookkeeping
       conjunct on the canonical state, mechanical given (DLOG-ACC)/(RESULT) here.

  (R4) Q_residue REUSE re-establishment (already PROVEN elsewhere).  The body's
       `hf0_qclean` (Q_residue -> |0>) re-establishes automatically via
       `RealModexpOverPrimesFoldStep.rowPerPrimeBody_reuse`; loop4-scratch clean via
       re-deriving `Loop4WindowInv` (that file's STEP 3 (b)).  Orthogonal to loop1.

  SUMMARY: the load-bearing (c1) loop1 ACCUMULATION on a NON-ZERO Q_dlog + the
  Q_result loop1-frame are CLOSED here (canonical -> canonical).  The full-body
  fold-step remains, reduced to (R2) loop4 coset-add bookkeeping + (R3) mechanical
  clean-input assembly on the canonical state + (R4) the already-proven residue reuse
  -- NO new circuit-semantics obligation beyond the loop4 coset ADD, which is itself
  already the body's VAL conclusion.
  ============================================================================-/

end FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldStep2
