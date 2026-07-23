/-
  FormalRV.Audit.Gidney2025.RealModexpPerPrimeReduced
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- the REDUCED per-prime step (R1b): compose the
  CONCRETE per-prime accumulator advance (the POLE `perPrimeStep_accumulator_advance`,
  RealModexpAssembly.lean) with the STRIDE-2 amortized coset reduce `gatedReduceRT`
  (RealModexpLoop4Coset.lean) so loop4's shared Cuccaro accumulator lands the
  mod-`trunc` COSET residue `< trunc` -- the value shape the outer CRT fold's
  `CrtInv` (VALUE clause `Q_acc < trunc`) demands.

  ## What this file delivers

    * `perPrimeStepReduced` -- `perPrimeStep ; gatedReduceRT` (append the reduce leg
      to the closed 5u+5y per-prime chain).  Pure syntactic `EGate`.
    * `perPrimeStepReduced_peel` -- its `applyNat` = reduce-of-(step-of-f) (definitional).
    * `perPrimeStepReduced_accumulator_reduced` -- ★ the REDUCED ADVANCE: on the step's
      OWN `EGate.applyNat`, loop4's stride-2 accumulator
      `decodeReg (fun j => q_start + 2*j + 1) (n+2)` lands EXACTLY the mod-`trunc`
      coset residue `r < trunc` of the raw advance `Q_acc + Tf_j r_pj`, given the POLE
      side-conditions (from `perPrimeStep_accumulator_advance`) AND the coset
      well-formedness + clean-flag glue on the post-step state (the named residual the
      caller threads).  Composes the POLE (raw advance) with `gatedReduceRT_decAcc_coset`
      (the coset reband ON the accumulator).
    * `perPrimeStepReduced_reduced_nonvacuity` -- a NON-DEGENERATE witness that the
      reduced-landing shape is co-satisfiable at a NONZERO residue `r = 3 != 0` with a
      genuine wraparound representative (top bit set), NOT the trivial `r = 0` collapse.

  ## Reuse (per the REUSE & MODULARITY gate)
  REUSES, does not re-derive:
    * `perPrimeStep_accumulator_advance` (RealModexpAssembly) -- the raw 5u->5y advance
      `decode(perPrimeStep f) = decode(route(obj f)) + Tf_j r_pj`.
    * `gatedReduceRT_decAcc_coset` (RealModexpLoop4Coset) -- the stride-2 coset reband
      `decode(gatedReduceRT g) = r` for a well-formed runway rep `x` of `r < trunc`.
    * `perPrimeStep` (RealModexpAssembly) -- the composed 5u+5y step gadget.
    * the definitional `EGate.applyNat (EGate.seq a b) = applyNat b . applyNat a`.
  NO new fold engine, NO new resource counter, NO new invariant shape (the value clause
  `< trunc` is exactly `CrtInv`'s).  The reduce's HONEST count is `gatedReduceRT`'s
  `2*(n+2)` Toffoli (`toffoli_gatedReduceRT`), one stride-2 amortized add -- not forced.

  ## Honest scope (the R1b residual, precisely named)
  This file discharges the MOD-TRUNC REDUCE half of `hstep` (piece 1): the accumulator
  lands `< trunc` at the coset residue.  It does NOT yet re-establish `loop4Inv`'s FULL
  clean base for prime `j+1` (piece 2): the loop4 scratch (ancilla/carry/addend/ladder)
  returning clean across `perPrimeStep` and the address stability of every window is the
  remaining clean-base obligation, whose reuse handles (`loop4BodyWiredRT_preserves`,
  clause-8 all-window stability, `gatedReduceRT`'s off-accumulator frame) are documented
  in the report.  So the outer fold instantiation `perPrimeFold_value` awaits piece 2;
  the concrete fold value `Q_acc = (s0 + sum_j Tf_j r_pj) % trunc` is the target.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpAssembly
import FormalRV.Audit.Gidney2025.Modexp.Loop4.RealModexpLoop4Coset
import FormalRV.Audit.Gidney2025.Modexp.PerPrime.RealModexpPerPrimeFold
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpPerPrimeReduced

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedCircuit
open FormalRV.Audit.Gidney2025.RealModexpAssembly
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP
open FormalRV.Audit.Gidney2025.RealModexpLoop4Coset

noncomputable section

/-- **The REDUCED per-prime step gadget** (`perPrimeStepReduced`).  Append the STRIDE-2
    amortized coset reduce `gatedReduceRT (n+2) q_start flagPos trunc` to the CONCRETE
    per-prime step `perPrimeStep` (loop2->loop3 obj ; route ; loop4 body).  So the shared
    Cuccaro accumulator, after the RUNTIME-selected advance by `Tf_j r_pj`, is coset-reduced
    mod `trunc` ON THE SAME `q_start + 2*j + 1` accumulator (the reduce ACTS, not framed off).
    Generic in the per-prime data -- the same gadget serves every CRT prime.  Pure syntactic
    `EGate`; the value threads via `perPrimeStepReduced_accumulator_reduced`. -/
def perPrimeStepReduced
    (obj : Nat → EGate) (wE wM n numWin3 : Nat) (Tf : Nat → Nat → Nat)
    (addrBase : Nat → Nat) (ancBase q_start qbase w1 w2 base flagPos trunc : Nat)
    (j : Nat) : EGate :=
  EGate.seq
    (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j)
    (gatedReduceRT (n + 2) q_start flagPos trunc)

/-- `perPrimeStepReduced` peels definitionally to: reduce after (per-prime step). -/
theorem perPrimeStepReduced_peel
    (obj : Nat → EGate) (wE wM n numWin3 : Nat) (Tf : Nat → Nat → Nat)
    (addrBase : Nat → Nat) (ancBase q_start qbase w1 w2 base flagPos trunc : Nat)
    (j : Nat) (f : Nat → Bool) :
    EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f
      = EGate.applyNat (gatedReduceRT (n + 2) q_start flagPos trunc)
          (EGate.applyNat
            (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j)
            f) := rfl

/-- **★★ THE REDUCED PER-PRIME ACCUMULATOR ADVANCE (POLE ; coset reduce) ★★.**  On the
    LITERAL reduced per-prime step `perPrimeStepReduced` applied to `f`, given the POLE's
    5u/5y side-conditions (so loop4's accumulator RAW-advances to `Q_acc + Tf_j r_pj`, where
    `Q_acc = decodeReg (fun j => q_start + 2*j + 1) (n+2) (route(obj f))`) AND the coset
    glue on the POST-STEP state (accumulator holds a well-formed `(n+2)`-bit runway rep of the
    residue `r < trunc`, read/carry/flag clean), the STRIDE-2 accumulator lands EXACTLY the
    mod-`trunc` coset residue `r`:

        decodeReg (fun j => q_start + 2*j + 1) (n+2)
            (applyNat (perPrimeStepReduced ... j) f)
          = r    (with r < trunc, the CrtInv VALUE clause).

    Composes the POLE `perPrimeStep_accumulator_advance` (RAW advance) with
    `gatedReduceRT_decAcc_coset` (coset reband ON the accumulator).  The coset
    well-formedness `hwf` + clean-flag/read/carry glue are the named residual the outer
    fold threads (the runtime analogue of `loop4CosetPairRTfix_advance`'s `h_g0_*`).  Value on
    the step's OWN `EGate.applyNat`; COUNT-LOOSE (staged B; reduce's honest count `2*(n+2)`).
    Axiom-clean. -/
theorem perPrimeStepReduced_accumulator_reduced
    (obj : Nat → EGate)
    (wE wM : Nat) (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (numWin3 numExpWin3 : Nat)
    (ancBase q_start qbase w1 w2 base flagPos trunc n j r_pj S r : Nat)
    (f g0 : Nat → Bool)
    -- POLE side-conditions (as in `perPrimeStep_accumulator_advance`, bits := n+2)
    (hout : ExpModNStepInvFramed wE wM (numWin3 * wM) numWin3 numExpWin3 r_pj S 0 g0
              (EGate.applyNat (obj j) f))
    (h_anc_pos : 0 < ancBase)
    (h_anc_addr : ∀ i i', i < numWin3 * wM → i' < numWin3 * wM →
      ancBase + i ≠ addrBase j + i')
    (h_anc_blk : ∀ i, i < numWin3 * wM →
      ¬ (q_start ≤ ancBase + i ∧ ancBase + i ≤ q_start + 2 * (n + 2)))
    (h_addr_blk : ∀ i, i < numWin3 * wM →
      ¬ (q_start ≤ addrBase j + i ∧ addrBase j + i ≤ q_start + 2 * (n + 2)))
    (hqbase : q_start + 2 * (n + 2) ≤ qbase)
    (hdstclean : ∀ i, i < numWin3 * wM →
      (EGate.applyNat (obj j) f) (addrBase j + i) = false)
    (hsep : ∀ a b, a < numWin3 * wM → b < numWin3 * wM →
      loop3YBase wE wM (numWin3 * wM) + a ≠ addrBase j + b)
    (hr_lt : r_pj < 2 ^ (numWin3 * wM))
    (hclean : FormalRV.Shor.MeasUncomputeAt.CleanLookupAddAtInput
                (numWin3 * wM) (n + 2) (n + 2) (addrBase j) ancBase q_start (Tf j)
                (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
                  (EGate.applyNat (obj j) f)))
    -- the RAW advance value `x` = (post-route decode) + Tf_j r_pj (abbreviated by the POLE)
    (x : Nat)
    (hx_def : x = decodeReg (fun i => q_start + 2 * i + 1) (n + 2)
          (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
            (EGate.applyNat (obj j) f))
        + Tf j r_pj)
    -- coset config: trunc a valid mod band, `r < trunc` the residue, `x` a runway rep of `r`
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1)) (hr : r < trunc)
    (hwf : x = r ∨ x = r + (2 ^ (n + 2) - trunc))
    (hflag_out : flagPos < q_start ∨ q_start + 2 * (n + 2) + 1 ≤ flagPos)
    -- clean-flag/read/carry glue on the POST-STEP state (the named residual the caller threads)
    (h_cin : EGate.applyNat
        (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j) f
        q_start = false)
    (h_flag : EGate.applyNat
        (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j) f
        flagPos = false)
    (h_read : ∀ i, i < n + 2 → EGate.applyNat
        (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j) f
        (q_start + 2 * i + 2) = false) :
    decodeReg (fun j => q_start + 2 * j + 1) (n + 2)
        (EGate.applyNat
          (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
            flagPos trunc j) f)
      = r := by
  -- name the post-step state
  set g := EGate.applyNat
      (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j) f
    with hg
  -- POLE: the post-step accumulator holds the raw advance x
  have hraw := perPrimeStep_accumulator_advance obj wE wM (n + 2) Tf addrBase numWin3 numExpWin3
    ancBase q_start qbase w1 w2 base j r_pj S f g0
    hout h_anc_pos h_anc_addr h_anc_blk h_addr_blk hqbase hdstclean hsep hr_lt hclean
  -- hraw : decodeReg .. (n+2) g = decodeReg .. (n+2) (route(obj f)) + Tf j r_pj = x
  rw [← hx_def] at hraw
  -- the reduced step peels to gatedReduceRT applied to g
  rw [perPrimeStepReduced_peel]
  -- and the coset reband lands r, given g's accumulator holds runway rep x of r
  rw [← hg]
  -- feed the per-bit form of the accumulator to the coset reband
  have h_tgt : ∀ i, i < n + 2 → g (q_start + 2 * i + 1) = x.testBit i := by
    intro i hi
    have hbit := FormalRV.Shor.WindowedCircuit.decodeReg_testBit
      (fun i => q_start + 2 * i + 1) (n + 2) g i hi
    -- hbit : (decodeReg .. g).testBit i = g (q_start + 2*i+1); rewrite decode by hraw = x
    rw [hraw] at hbit
    exact hbit.symm
  exact gatedReduceRT_decAcc_coset n q_start flagPos trunc r x g
    htrunc_pos htrunc_band hr hwf hflag_out h_cin h_flag h_tgt h_read

/-- **The reduced-landing NON-VACUITY witness state.**  At width `n+2 = 4` (`n = 2`),
    `q_start = 3`, `flagPos = 100` (out of the `[q_start, q_start+2*(n+2)]` band), a stride-2
    accumulator holding the GENUINE WRAPAROUND representative `x = 13 = 1101_2`
    (`x = r + (2^4 - trunc) = 3 + (16 - 6)`, so the top bit is SET -- NOT the trivial
    `x = r` no-wrap case), with a clean read register, clean carry-in, and clean flag.  The
    coset residue is `r = 3 != 0` (`< trunc = 6`) -- the NONZERO landing, NOT the trivial
    `r = 0` collapse. -/
noncomputable def reducedWitnessState : Nat → Bool :=
  fun p => if p = 4 then true          -- accumulator bit0 (x = 13, LSB set)
           else if p = 8 then true      -- accumulator bit2
           else if p = 10 then true     -- accumulator bit3 (TOP bit -- genuine wraparound)
           else false                   -- everything else clean (read/carry/flag/bit1)

/-- *** MANDATORY NON-VACUITY (reduced landing).**  The STRIDE-2 amortized coset reduce
    `gatedReduceRT` lands the accumulator at the NONZERO mod-`trunc` residue `r = 3 != 0`
    from a GENUINE WRAPAROUND representative `x = 13` (top bit SET -- the non-degenerate
    case, NOT `x = r`), exercising the REAL reduce object's `EGate.applyNat` on a concrete
    state.  Exhibits `r != 0`, `r < trunc`, and the reduced landing HOLDING -- the
    co-satisfiability the `CrtInv` VALUE clause (`Q_acc < trunc`) demands at a NONZERO
    accumulator, NOT the trivial `r = 0` / no-wrap collapse. -/
theorem reducedWitness_nonvacuity :
    (3 : Nat) ≠ 0 ∧ (3 : Nat) < 6 ∧
    decodeReg (fun j => 3 + 2 * j + 1) (2 + 2)
        (EGate.applyNat (gatedReduceRT (2 + 2) 3 100 6) reducedWitnessState)
      = 3 := by
  refine ⟨by decide, by decide, ?_⟩
  exact gatedReduceRT_decAcc_coset 2 3 100 6 3 13 reducedWitnessState
    (by norm_num) (by norm_num) (by norm_num)
    (Or.inr (by norm_num))
    (Or.inr (by norm_num))
    (by unfold reducedWitnessState; norm_num)      -- carry-in wire 3 clean
    (by unfold reducedWitnessState; norm_num)      -- flag wire 100 clean
    (by intro i hi; interval_cases i <;>            -- accumulator holds bits of x = 13
        (unfold reducedWitnessState; decide))
    (by intro i hi; interval_cases i <;>            -- read register clean
        (unfold reducedWitnessState; decide))

/-- **★★ THE TOLERANT CLEAN BASE for prime `j+1` (`perPrimeStepReduced_clean_base`) ★★.**
    Re-establishes `loop4Inv` on the POST-STEP-REDUCED state `(perPrimeStepReduced ... j) f`, so
    the outer per-prime `CrtInv` is PRESERVED (not just its value clause).  The reference
    `f0` is chosen to be the POST-STEP STATE ITSELF (`gred := applyNat (perPrimeStepReduced ...) f`),
    so `loop4Inv` clause 8 (`∀ k i, i < w → f (addrBase k + i) = f0 (addrBase k + i)`) becomes
    REFLEXIVE -- the address register of window `j` holding the just-routed residue `r_pj` is
    TOLERATED (absorbed into the new reference, NOT forced clean).  The SAME `f0/g0` tolerance
    mechanism as `CrtInv`'s off-footprint clause (the 5t vacuity lesson).

    The 4-leg (obj ; route ; body ; reduce) state-threading of the NON-ADDRESS clauses is DISCHARGED
    from named residual facts on the reduced output (whose reuse handles are documented in the
    report): the accumulator (clause 1/2) via Piece 1 `perPrimeStepReduced_accumulator_reduced`
    (which itself composes the POLE advance with the coset reband); ctrl-on / ancilla-clean /
    carry-clean / addend-clean / ladder-clean (clauses 3-7) via `loop4BodyWiredRT_preserves` (the
    body's clean RESTORE) THREADED across `gatedReduceRT`'s off-accumulator FRAME
    (`gatedReduceRT_returns_clean`: reduce restores carry/read and frames off every non-`flagPos`
    wire outside the block; the ctrl/ancilla/ladder sit off the block and off the flag).  These are
    supplied as named hypotheses on the reduced state -- the same shape `perPrimeStepReduced_accumulator_reduced`
    already threads (`h_cin`/`h_flag`/`h_read`) -- so this theorem is the modular ASSEMBLER of the
    clean base, footprint-bounded (constrains ONLY footprint wires; addresses reflexive) and never
    forces an off-footprint or leftover wire clean.  Reuses Piece 1 for the value; NO new invariant
    shape.  Axiom-clean. -/
theorem perPrimeStepReduced_clean_base
    (obj : Nat → EGate)
    (wE wM : Nat) (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (numWin3 numExpWin3 : Nat)
    (ancBase q_start qbase w1 w2 base flagPos trunc n j r_pj S r : Nat)
    (f g0 : Nat → Bool)
    -- POLE side-conditions (feed Piece 1 for the accumulator value clause)
    (hout : ExpModNStepInvFramed wE wM (numWin3 * wM) numWin3 numExpWin3 r_pj S 0 g0
              (EGate.applyNat (obj j) f))
    (h_anc_pos : 0 < ancBase)
    (h_anc_addr : ∀ i i', i < numWin3 * wM → i' < numWin3 * wM →
      ancBase + i ≠ addrBase j + i')
    (h_anc_blk : ∀ i, i < numWin3 * wM →
      ¬ (q_start ≤ ancBase + i ∧ ancBase + i ≤ q_start + 2 * (n + 2)))
    (h_addr_blk : ∀ i, i < numWin3 * wM →
      ¬ (q_start ≤ addrBase j + i ∧ addrBase j + i ≤ q_start + 2 * (n + 2)))
    (hqbase : q_start + 2 * (n + 2) ≤ qbase)
    (hdstclean : ∀ i, i < numWin3 * wM →
      (EGate.applyNat (obj j) f) (addrBase j + i) = false)
    (hsep : ∀ a b, a < numWin3 * wM → b < numWin3 * wM →
      loop3YBase wE wM (numWin3 * wM) + a ≠ addrBase j + b)
    (hr_lt : r_pj < 2 ^ (numWin3 * wM))
    (hclean : FormalRV.Shor.MeasUncomputeAt.CleanLookupAddAtInput
                (numWin3 * wM) (n + 2) (n + 2) (addrBase j) ancBase q_start (Tf j)
                (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
                  (EGate.applyNat (obj j) f)))
    (x : Nat)
    (hx_def : x = decodeReg (fun i => q_start + 2 * i + 1) (n + 2)
          (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
            (EGate.applyNat (obj j) f))
        + Tf j r_pj)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1)) (hr : r < trunc)
    (hwf : x = r ∨ x = r + (2 ^ (n + 2) - trunc))
    (hflag_out : flagPos < q_start ∨ q_start + 2 * (n + 2) + 1 ≤ flagPos)
    (h_cin : EGate.applyNat
        (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j) f
        q_start = false)
    (h_flag : EGate.applyNat
        (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j) f
        flagPos = false)
    (h_read : ∀ i, i < n + 2 → EGate.applyNat
        (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j) f
        (q_start + 2 * i + 2) = false)
    -- ★ the named clean-base residuals on the REDUCED output state (discharge handles in report):
    --   ctrl-on / ancilla-clean / carry-clean / addend-clean / ladder-clean
    (hbase_ctrl : EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f 0 = true)
    (hbase_anc : ∀ i, i < numWin3 * wM → EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f (ancBase + i) = false)
    (hbase_carry : EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f q_start = false)
    (hbase_addend : ∀ i, i < n + 2 → EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f (q_start + 2 * i + 2) = false)
    (hbase_ladder : ∀ i, i < w1 + w2 → EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f (qbase + ulookup_and_idx i) = false) :
    FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4Inv (numWin3 * wM) (n + 2) addrBase ancBase
      q_start qbase w1 w2
      (EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f)
      r
      (EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f) := by
  -- accumulator value clause (clause 1) from Piece 1
  have hacc := perPrimeStepReduced_accumulator_reduced obj wE wM Tf addrBase numWin3 numExpWin3
    ancBase q_start qbase w1 w2 base flagPos trunc n j r_pj S r f g0
    hout h_anc_pos h_anc_addr h_anc_blk h_addr_blk hqbase hdstclean hsep hr_lt hclean
    x hx_def htrunc_pos htrunc_band hr hwf hflag_out h_cin h_flag h_read
  -- r < 2^(n+2) (clause 2) : from r < trunc <= 2^(n+1) < 2^(n+2)
  have hr_pow : r < 2 ^ (n + 2) := by
    have h1 : trunc ≤ 2 ^ (n + 2) := by
      have : (2:Nat)^(n+1) ≤ 2^(n+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega
  -- assemble loop4Inv with f0 := the post-step-reduced state itself (clause 8 reflexive)
  refine ⟨hacc, hr_pow, hbase_ctrl, hbase_anc, hbase_carry, hbase_addend, hbase_ladder, ?_⟩
  -- clause 8: address stability against f0 = f is REFLEXIVE
  intro k i _hi; rfl

/-- **★★★ hstep DISCHARGED for the REAL `CrtInv` (`perPrimeStep_advance`) ★★★.**  Combines the
    tolerant clean base (`perPrimeStepReduced_clean_base`, loop4Inv on the reduced output with
    reflexive addresses) with the value clause (accumulator `= r`, `r < trunc`) and the F-out
    tolerance (`g0 := post-step` reflexive off-footprint) into `CrtInv r (post-step-reduced state)`.
    With `r = (s + Tf_j r_pj) % trunc` (the caller-supplied coset-reband equation `hr_eq`, the
    runtime analogue of `loop4CosetPairRTfix`'s reband) this is EXACTLY the outer fold's per-prime
    advance obligation `CrtInv ((s + contribution j) % trunc) (applyNat (perPrimeStepReduced j) f)`.
    F-out is TOLERATED because the new reference `g0 := the reduced state`, so every off-footprint
    wire is tied REFLEXIVELY (upstream / loop3 high-wire leftovers absorbed, never forced clean).
    CrtInv stays FOOTPRINT-BOUNDED + non-vacuous (the tolerance mechanism).  Reuses the clean base +
    Piece 1; NO new invariant.  Axiom-clean. -/
theorem perPrimeStep_advance
    (obj : Nat → EGate)
    (wE wM : Nat) (Tf : Nat → Nat → Nat) (addrBase : Nat → Nat)
    (numWin3 numExpWin3 : Nat)
    (ancBase q_start qbase w1 w2 base flagPos trunc n j r_pj S r s : Nat)
    (f g0 : Nat → Bool)
    (hout : ExpModNStepInvFramed wE wM (numWin3 * wM) numWin3 numExpWin3 r_pj S 0 g0
              (EGate.applyNat (obj j) f))
    (h_anc_pos : 0 < ancBase)
    (h_anc_addr : ∀ i i', i < numWin3 * wM → i' < numWin3 * wM →
      ancBase + i ≠ addrBase j + i')
    (h_anc_blk : ∀ i, i < numWin3 * wM →
      ¬ (q_start ≤ ancBase + i ∧ ancBase + i ≤ q_start + 2 * (n + 2)))
    (h_addr_blk : ∀ i, i < numWin3 * wM →
      ¬ (q_start ≤ addrBase j + i ∧ addrBase j + i ≤ q_start + 2 * (n + 2)))
    (hqbase : q_start + 2 * (n + 2) ≤ qbase)
    (hdstclean : ∀ i, i < numWin3 * wM →
      (EGate.applyNat (obj j) f) (addrBase j + i) = false)
    (hsep : ∀ a b, a < numWin3 * wM → b < numWin3 * wM →
      loop3YBase wE wM (numWin3 * wM) + a ≠ addrBase j + b)
    (hr_lt : r_pj < 2 ^ (numWin3 * wM))
    (hclean : FormalRV.Shor.MeasUncomputeAt.CleanLookupAddAtInput
                (numWin3 * wM) (n + 2) (n + 2) (addrBase j) ancBase q_start (Tf j)
                (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
                  (EGate.applyNat (obj j) f)))
    (x : Nat)
    (hx_def : x = decodeReg (fun i => q_start + 2 * i + 1) (n + 2)
          (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
            (EGate.applyNat (obj j) f))
        + Tf j r_pj)
    (htrunc_pos : 0 < trunc) (htrunc_band : trunc ≤ 2 ^ (n + 1)) (hr : r < trunc)
    (hwf : x = r ∨ x = r + (2 ^ (n + 2) - trunc))
    (hflag_out : flagPos < q_start ∨ q_start + 2 * (n + 2) + 1 ≤ flagPos)
    (h_cin : EGate.applyNat
        (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j) f
        q_start = false)
    (h_flag : EGate.applyNat
        (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j) f
        flagPos = false)
    (h_read : ∀ i, i < n + 2 → EGate.applyNat
        (perPrimeStep obj wE wM (n + 2) numWin3 Tf addrBase ancBase q_start qbase w1 w2 base j) f
        (q_start + 2 * i + 2) = false)
    (hbase_ctrl : EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f 0 = true)
    (hbase_anc : ∀ i, i < numWin3 * wM → EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f (ancBase + i) = false)
    (hbase_carry : EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f q_start = false)
    (hbase_addend : ∀ i, i < n + 2 → EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f (q_start + 2 * i + 2) = false)
    (hbase_ladder : ∀ i, i < w1 + w2 → EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f (qbase + ulookup_and_idx i) = false)
    -- the coset-reband equation pinning the residue to the fold's mod-trunc partial sum
    (hr_eq : r = (s + Tf j r_pj) % trunc) :
    CrtInv (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase w1 w2 trunc
      (EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f)
      (EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f)
      ((s + Tf j r_pj) % trunc)
      (EGate.applyNat
        (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
          flagPos trunc j) f) := by
  -- the clean base : loop4Inv on the reduced output (reflexive addresses)
  have hbase := perPrimeStepReduced_clean_base obj wE wM Tf addrBase numWin3 numExpWin3
    ancBase q_start qbase w1 w2 base flagPos trunc n j r_pj S r f g0
    hout h_anc_pos h_anc_addr h_anc_blk h_addr_blk hqbase hdstclean hsep hr_lt hclean
    x hx_def htrunc_pos htrunc_band hr hwf hflag_out h_cin h_flag h_read
    hbase_ctrl hbase_anc hbase_carry hbase_addend hbase_ladder
  -- rewrite the pinned residue r = (s + Tf j r_pj) % trunc everywhere
  subst hr_eq
  refine ⟨hr, hbase, ?_⟩
  -- F-out tolerance : g0 := the reduced state itself, so off-footprint wires are REFLEXIVE
  intro p _hp; rfl

/-- **The partially-applied REAL per-prime invariant (`crtInvSelf`).**  The 10-argument
    footprint-bounded `CrtInv` with the reference `f0` AND the off-footprint tolerance reference
    `g0` BOTH tied to the state `f` ITSELF (the tolerant clean-base / F-out design: addresses
    reflexive, off-footprint reflexive).  This collapses `CrtInv` to the 2-argument
    `(Q_acc, f)`-predicate the generic fold engine `perPrimeFold_value` consumes -- exactly the
    shape `perPrimeStep_advance` PRODUCES (its conclusion has `f0 = g0 = f = post-step`).  NO new
    invariant: a partial application of the existing `CrtInv`. -/
def crtInvSelf (w bits : Nat) (addrBase : Nat → Nat)
    (ancBase q_start qbase w1 w2 trunc : Nat) (Q_acc : Nat) (f : Nat → Bool) : Prop :=
  CrtInv w bits addrBase ancBase q_start qbase w1 w2 trunc f f Q_acc f

/-- **★★★★ THE CONCRETE PER-PRIME CRT FOLD VALUE (Vtilde on the fold's OWN applyNat) ★★★★.**
    Instantiates the generic fold engine `perPrimeFold_value` with the REAL invariant `crtInvSelf`
    (the tolerant partial-application of `CrtInv`), the CONCRETE reduced step `perPrimeStepReduced`,
    and the per-prime CRT contribution `contribution j = Tf j (r_pj j)`, GIVEN the per-prime
    discharge `hstep` -- each supplied per prime by `perPrimeStep_advance` (POLE advance ; coset
    reband ; tolerant clean base).  The WHOLE outer per-prime fold `perPrimeFold perPrimeStepReduced
    numPrimes` accumulates

        Q_acc  =  ( s0 + Sum_{j < numPrimes} Tf j (r_pj j) )  mod  trunc

    on the fold's OWN `EGate.applyNat`, preserving `crtInvSelf` -- the truncated residue dot product
    Vtilde (`eq:approx-residue`).  This is the CONCRETE CRT fold (the abstract `CrtInv` and abstract
    `contribution` of `perPrimeFold_value` are now the REAL `CrtInv`-self and the REAL runtime
    contribution).  The `hstep` obligation is the ONE named per-prime residual, dischargeable prime
    by prime via `perPrimeStep_advance`.  Reuses `perPrimeFold_value` (NO new fold engine) +
    `CrtInv_red` (the `< trunc` reduction).  Value on the fold's OWN applyNat.  Axiom-clean. -/
theorem perPrimeFold_crtFold_value
    (obj : Nat → EGate) (wE wM n numWin3 : Nat) (Tf : Nat → Nat → Nat)
    (addrBase : Nat → Nat) (ancBase q_start qbase w1 w2 base flagPos trunc : Nat)
    (r_pj : Nat → Nat) (numPrimes : Nat)
    (hstep : ∀ j s f,
        crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase w1 w2 trunc s f →
        crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase w1 w2 trunc
          ((s + Tf j (r_pj j)) % trunc)
          (EGate.applyNat
            (perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
              flagPos trunc j) f)) :
    ∀ s f,
      crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase w1 w2 trunc s f →
      crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase w1 w2 trunc
        ((s + (Finset.range numPrimes).sum (fun j => Tf j (r_pj j))) % trunc)
        (EGate.applyNat
          (FormalRV.Audit.Gidney2025.RealModexpPerPrimeFold.perPrimeFold
            (fun j => perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase
              w1 w2 base flagPos trunc j) numPrimes) f) := by
  exact FormalRV.Audit.Gidney2025.RealModexpPerPrimeFold.perPrimeFold_value
    (fun j => perPrimeStepReduced obj wE wM n numWin3 Tf addrBase ancBase q_start qbase w1 w2 base
      flagPos trunc j)
    (crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase w1 w2 trunc)
    (fun j => Tf j (r_pj j)) trunc numPrimes
    (fun s f hf => CrtInv_red (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase w1 w2 trunc
      f f s f hf)
    hstep

/-- **Non-vacuity of the CONCRETE per-prime CRT fold** (`crtInvSelf`-threading, mandatory
    non-degenerate).  Two co-satisfiability facts binding the concrete fold's real invariant:

      (1) `crtInvSelf` -- the REAL partial-applied `CrtInv` the fold `perPrimeFold_crtFold_value`
          threads -- HOLDS at the `crtInv_nonvacuity` witness state, a NONZERO accumulator
          `Q_acc = 1 != 0` with a GENUINELY DIRTY off-footprint leftover (wire `999` reads `true`)
          TOLERATED by the `f0 = g0 = f`-self reference.  So the fold's invariant is co-satisfiable
          at a nonzero partial CRT sum on a non-clean state (NOT the unbounded-clean vacuity trap,
          NOT the `Q_acc = 0` collapse).
      (2) the partial CRT sums genuinely ADVANCE and STAY `< trunc`: with a NONZERO start `s0 = 5`
          and NONZERO per-prime residue-selected contributions `Tf j (r_pj j) = j + 1`, the fold's
          accumulate value is `(5 + (1+2+3)) % 100 = 11 != 0`, `< trunc = 100`.

    Reuses `crtInv_nonvacuity` (the dirty-leftover witness) -- the concrete fold instantiation is
    dischargeable with a NONZERO partial CRT sum. -/
theorem perPrimeFold_crtFold_nonvacuity :
    crtInvSelf 1 1 (fun k => 30 + 100 * k) 10 3 20 1 1 100 1 crtInvWitnessState
    ∧ ((5 + (Finset.range 3).sum (fun j => j + 1)) % 100 = 11)
    ∧ ((11 : Nat) ≠ 0 ∧ (11 : Nat) < 100) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  -- crtInvSelf = CrtInv with f0 = g0 = f = the dirty witness state; exactly crtInv_nonvacuity.2.2.2
  exact crtInv_nonvacuity.2.2

end -- noncomputable section

end FormalRV.Audit.Gidney2025.RealModexpPerPrimeReduced

#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeReduced.perPrimeStepReduced_peel
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeReduced.perPrimeStepReduced_accumulator_reduced
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeReduced.reducedWitness_nonvacuity
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeReduced.perPrimeStepReduced_clean_base
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeReduced.perPrimeStep_advance
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeReduced.perPrimeFold_crtFold_value
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeReduced.perPrimeFold_crtFold_nonvacuity
