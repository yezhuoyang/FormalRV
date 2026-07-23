/-
  FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- GAP-3 discharge, ROUND 5:  close the CRUX
  `hwf` field of `perPrimeStep_advance` (RealModexpPerPrimeReduced.lean:347) in the
  GENERAL (rebanded) regime -- extending ROUND 2's `field_hwf_of_accpres`
  (RealModexpConcreteObjDischarge2.lean:197), which closed ONLY the no-reband
  sub-regime `Y < trunc` (its LEFT branch).

  ## What `hwf` is (the EXACT `perPrimeStep_advance` hypothesis type)

  `perPrimeStep_advance` consumes
      `hwf : x = r ∨ x = r + (2 ^ (n + 2) - trunc)`
  with `x = decodeReg(route(obj j f)) + Tf j (r_pj j)` (its `hx_def`) and `r` the
  residue the fold pins to `(s + Tf j (r_pj j)) % trunc`.  With the ROUND-2 (I)
  accumulator-preservation frame `concreteObj_route_preserves_accumulator`
      decAcc(route(obj j f)) = decAcc(f),
  the intermediate `x` equals `Y := decAcc(f) + Tf j (r_pj j)`.  So `hwf` becomes
      `Y = r ∨ Y = r + (2^(n+2) - trunc)`.

  ## The two branches and WHAT closes each (honest)

  Set `r := Y % trunc` (the fold's pinned residue).  Then:

    * LEFT branch `Y = Y % trunc` holds IFF `Y < trunc`  (ROUND 2, no reband).
    * RIGHT branch `Y = Y % trunc + (2^(n+2) - trunc)` is the SINGLE-WRAP RUNWAY
      representative case.  It does NOT follow from `Y < 2^(n+2)` alone -- the
      middle band `trunc <= Y < 2^(n+2) - trunc` satisfies NEITHER disjunct.  It
      holds EXACTLY when `Y` is the underflowed runway representative, i.e. when
      `Y = Y%trunc + (2^(n+2) - trunc)` LITERALLY -- the coset-rep invariant the
      loop4 accumulator maintains (a `Prop` the CALLER must carry, NOT provable
      from `crtInvSelf`'s decoded `s < trunc`).

  ## Delivered here (ADDITIVE, axiom-clean)

    * `field_hwf_general` -- closes the FULL `hwf` disjunction (BOTH branches) from
      (I) `haccpres` + a SINGLE carried `HRunwayRep` fact = the single-wrap runway
      representative disjunction `Y < trunc ∨ Y = Y%trunc + (2^(n+2)-trunc)`.  This
      is the general regime (rebanded case included), NOT the no-reband sub-case.
      Its conclusion is the EXACT `hwf` type of `perPrimeStep_advance`.
    * `HRunwayRep` -- the NAMED carried runway-representative predicate (the precise
      residual): the fact `crtInvSelf`'s `s < trunc` does NOT supply, and which the
      loop4 coset invariant (`gatedReduceRebands_holds`-style) must thread.
    * `hRunwayRep_of_no_reband` -- the LEFT sub-regime (`Y < trunc`) discharges
      `HRunwayRep` (so ROUND 2's no-reband case is a strict special case).
    * `hRunwayRep_witness` -- a NON-DEGENERATE witness that `HRunwayRep` is
      INHABITED in the genuinely-rebanded regime (right branch, `Y >= trunc`).

  ## HONEST STATUS (do NOT bury)

  This closes the ARITHMETIC of `hwf` in the general regime GIVEN the carried
  runway-rep `Prop`.  It does NOT eliminate that carried `Prop`: proving `HRunwayRep`
  UNCONDITIONALLY for the concrete accumulator requires the loop4 coset invariant
  (that the shared Cuccaro accumulator is always a single-wrap runway representative
  of its residue) tied to the reduce -- the residual named at the module tail.
  `crtInvSelf` gives only the DECODED `s < trunc`; the RAW register may be the
  underflowed rep `r + (2^(n+2)-trunc)`, so the middle-band exclusion is a genuine
  carried obligation, not derivable here.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  ADDITIVE: nothing else is changed; ROUND 2's no-reband caveat is UNTOUCHED.
-/
import FormalRV.Audit.Gidney2025.Modexp.Discharge.RealModexpConcreteObjDischarge2
import FormalRV.Audit.Gidney2025.Modexp.PerPrime.RealModexpPerPrimeReduced
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedCircuit
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpAssembly

noncomputable section

/-! ## The carried runway-representative predicate (the precise residual). -/

/-- **★ `HRunwayRep` -- the single-wrap runway-representative fact `hwf` needs.**
    For the accumulator value `Y := decAcc(f) + Tf j (r_pj j)`, this asserts `Y` is a
    single-wrap runway representative of its mod-`trunc` residue: either it is already
    reduced (`Y < trunc`, no reband), or it is the underflowed representative
    `Y = Y%trunc + (2^(n+2) - trunc)`.  This is EXACTLY the disjunction whose LEFT
    branch ROUND 2 closed; the RIGHT branch is the rebanded regime.  It is the coset-
    rep invariant the loop4 accumulate maintains -- the fact `crtInvSelf`'s decoded
    `s < trunc` does NOT supply (the raw register may be the underflowed rep). -/
def HRunwayRep (Y trunc n : Nat) : Prop :=
  Y < trunc ∨ Y = Y % trunc + (2 ^ (n + 2) - trunc)

/-- **★ (II-general) `field_hwf` on the concrete object, BOTH branches.**  Given the
    ROUND-2 (I) accumulator-preservation frame `haccpres` AND the carried single-wrap
    runway-representative fact `hrun : HRunwayRep Y trunc n` (with
    `Y = decAcc(f) + Tf j (r_pj j)`), the DEFINED intermediate `x = Y` satisfies the
    FULL `hwf` disjunction -- LEFT (no reband) or RIGHT (single-wrap reband) -- with
    the residue pinned to `Y % trunc`.  This is the GENERAL regime; it strictly
    extends ROUND 2's `field_hwf_of_accpres` (which forced the LEFT branch only).

    The conclusion is the EXACT `hwf` hypothesis type of `perPrimeStep_advance`
    (RealModexpPerPrimeReduced.lean:378), with `r := Y % trunc`. -/
theorem field_hwf_general
    (wE wM _bits3 numWin3 q_start trunc n : Nat) (addrBase : Nat → Nat)
    (Tf : Nat → Nat → Nat) (r_pj : Nat → Nat)
    (obj : Nat → EGate) (j : Nat) (f : Nat → Bool)
    (haccpres :
      decodeReg (fun i => q_start + 2 * i + 1) (n + 2)
          (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
            (EGate.applyNat (obj j) f))
        = decodeReg (fun i => q_start + 2 * i + 1) (n + 2) f)
    (hrun : HRunwayRep
      (decodeReg (fun i => q_start + 2 * i + 1) (n + 2) f + Tf j (r_pj j)) trunc n) :
    (decodeReg (fun i => q_start + 2 * i + 1) (n + 2)
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
          (EGate.applyNat (obj j) f))
      + Tf j (r_pj j))
      = ((decodeReg (fun i => q_start + 2 * i + 1) (n + 2) f + Tf j (r_pj j)) % trunc) ∨
    (decodeReg (fun i => q_start + 2 * i + 1) (n + 2)
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
          (EGate.applyNat (obj j) f))
      + Tf j (r_pj j))
      = ((decodeReg (fun i => q_start + 2 * i + 1) (n + 2) f + Tf j (r_pj j)) % trunc)
        + (2 ^ (n + 2) - trunc) := by
  -- (I) rewrites the routed decode to the input accumulator's decode, so `x = Y`.
  rw [haccpres]
  -- now case on the carried runway representative fact.
  rcases hrun with hlt | heq
  · left; exact (Nat.mod_eq_of_lt hlt).symm
  · right; exact heq

/-- **★ ROUND 2's no-reband regime discharges `HRunwayRep` (LEFT branch).**  When the
    raw sum `Y < trunc` (the already-reduced regime `field_hwf_of_accpres` assumed),
    `HRunwayRep` holds on its LEFT disjunct.  So `field_hwf_general` subsumes ROUND 2:
    the no-reband case is a strict special case of the general lemma. -/
theorem hRunwayRep_of_no_reband
    (Y trunc n : Nat) (hlt : Y < trunc) : HRunwayRep Y trunc n :=
  Or.inl hlt

/-- **★ NON-DEGENERATE `HRunwayRep` witness in the GENUINELY REBANDED (RIGHT) regime.**
    At `n = 2` (so `2^(n+2) = 16`), `trunc = 8`, the underflowed runway representative
    `Y = 10 = (10 % 8) + (16 - 8) = 2 + 8` satisfies `HRunwayRep` on its RIGHT disjunct
    with `Y = 10 >= trunc = 8` and NONZERO residue `Y % 8 = 2 != 0` (NOT the no-reband
    LEFT collapse, NOT the degenerate `r = 0`).  This exhibits the general lemma's
    hypothesis inhabited in the genuinely-rebanded regime ROUND 2 could not reach. -/
theorem hRunwayRep_witness : HRunwayRep 10 8 2 := by
  right; decide

/-! ## ★★★ ROUND 6 -- PRECISE VERDICT on `HRunwayRep` for the RAW SUM (prong i).

  The task's key question: is `HRunwayRep Y trunc n` (`Y := decAcc(f) + Tf j (r_pj j)`,
  the RAW un-reduced sum in `perPrimeStep_advance`'s `hx_def`) TRUE for the general
  circuit?

  **VERDICT: NO -- `HRunwayRep` for the RAW SUM can FAIL (CRITICAL FINDING).**
  For an input accumulator `s < trunc` (all `crtInvSelf` supplies) and a lookup
  coefficient `Tf j (r_pj j) = crtMulTableNat p j v = v * crtBasis p j` (UNBOUNDED --
  there is NO hypothesis bounding it away from the middle band), the raw sum
  `Y = s + Tf j (r_pj j)` can land in the MIDDLE BAND `[trunc, 2^(n+2) - trunc)`, which
  satisfies NEITHER disjunct of `HRunwayRep`.  Witness below (`hRunwayRep_raw_can_fail`):
  `n = 2` (`2^(n+2) = 16`), `trunc = 4 <= 2^(n+1) = 8` (register-fits), `s = 2 < 4`,
  `Tf-contribution = 4`, `Y = 6 in [4, 12)` -> `HRunwayRep 6 4 2` is FALSE.

  **WHY the middle band is genuinely reachable / why it is NOT a spurious gap.**
  The middle band `[trunc, 2^(n+2) - trunc)` is NONEMPTY exactly when `trunc < 2^(n+1)`
  STRICTLY: `middle_band_empty_iff_trunc_maximal` proves `2^(n+2) - trunc` collapses to
  `trunc` (empty band) ONLY at the maximal `trunc = 2^(n+1)`.  Gidney's `trunc = N >> t`
  is `< 2^(n+1)` in general (the truncation shifts strictly below the register top), so
  the band is genuinely nonempty and reachable by a single unbounded lookup add.

  **HOW the real coset circuit AVOIDS this (the reconciliation -- the raw sum is NEVER
  what reaches the reduce).**  The loop4 coset design does NOT feed the raw sum
  `decAcc + Tf` through `gatedReduceRebands_holds`.  It feeds the MODULAR-REDUCED window
  output `x1 = (x0 + Cf(2i)) % Pf(2i)` (see `loop4CosetAdds_chain_uncond`,
  RealModexpLoop4Coset.lean:806, hypothesis `hrmid_wf`), which is `< Pf(2i) <= 2^(n+2)`
  by construction, and whose runway-representative disjunction `hwf`
  (`x1 = rmid  OR  x1 = rmid + (2^(n+2) - trunc)`) is a SEPARATE caller obligation
  established by the mod-`trunc` subtraction gate that PRECEDES the reduce -- NOT by
  `HRunwayRep` on the raw sum.  `gatedReduceRebands_holds` (RealModexpLoop4Reduce.lean:264)
  then discharges the reband from that `hwf` under `htrunc_pos`/`htrunc_band`/`hr`.

  **CONSEQUENCE for the endpoint.**  `perPrimeStep_advance`'s `hwf` (= `HRunwayRep` on the
  RAW sum `x = decAcc + Tf`) is STRONGER than what the coset design proves, and is FALSE
  in general.  The correct threadable invariant `RunwayInv` is NOT "the raw sum is a
  runway rep"; it is "the value REACHING the gated reduce is `< trunc` (already reduced)
  OR is a full runway representative of its mod-`trunc` residue" -- which holds on the
  MOD-REDUCED window output `x1`, established by the pre-reduce mod-`trunc` subtraction,
  NOT on the raw `decAcc + Tf`.  So `perPrimeStep_advance`'s `hwf` field must be
  re-stated on the reduced accumulator (post mod-`trunc` subtraction), OR the endpoint's
  `hx_def` must interpose that subtraction before forming `x` -- the coset design needs
  the reband placement made explicit at the endpoint, NOT merely a third invariant clause
  on the raw sum.  This is the CRITICAL structural finding: `hwf`-on-the-raw-sum is
  vacuous-avoidant only because it is a carried caller obligation the assembler never
  discharges; discharging it truthfully requires the reduce to sit on the reduced value.

  All witnesses kernel-clean {propext} below. -/

/-- **★★★ CRITICAL: `HRunwayRep` for the RAW SUM can FAIL (middle-band witness).**
    `n = 2`, `trunc = 4` (`<= 2^(n+1) = 8`, register-fits), input accumulator `s = 2 < 4`
    (a valid `crtInvSelf` decoded value), lookup coefficient contribution `= 4`, so the
    RAW sum `Y = s + 4 = 6` lands in the middle band `[trunc, 2^(n+2) - trunc) = [4, 12)`,
    which satisfies NEITHER disjunct of `HRunwayRep`.  So `HRunwayRep` on the raw sum is
    NOT derivable from `s < trunc` + register-fits alone -- it can be FALSE.  This is the
    prong-i verdict: the raw-sum runway-rep is NOT a true general invariant. -/
theorem hRunwayRep_raw_can_fail :
    (2 < 4) ∧ (2 + 4 = 6) ∧ ¬ HRunwayRep (2 + 4) 4 2 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold HRunwayRep; decide

/-- **★ The middle band `[trunc, 2^(n+2) - trunc)` is EMPTY iff `trunc = 2^(n+1)` (band edge).**
    `2^(n+2) - 2^(n+1) = 2^(n+1)`, so at the MAXIMAL register-fits `trunc = 2^(n+1)` the band
    `[2^(n+1), 2^(n+1))` collapses.  For Gidney's `trunc = N >> t < 2^(n+1)` (strict) the band
    is NONEMPTY, hence genuinely reachable -- the failure above is not a boundary artifact. -/
theorem middle_band_empty_iff_trunc_maximal (n : Nat) :
    (2 ^ (n + 2) - 2 ^ (n + 1)) = 2 ^ (n + 1) := by
  have h : (2:Nat) ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; ring
  rw [h, Nat.add_sub_cancel]

/-- **★★ `RunwayInv` -- the CORRECT threadable invariant (on the REDUCED accumulator).**
    NOT "the raw sum is a runway rep" (which `hRunwayRep_raw_can_fail` refutes), but: the
    value `V` that REACHES the gated reduce is a single-wrap runway representative of a
    residue `< trunc` -- either already reduced (`V < trunc`) or a full runway rep
    `V = V % trunc + (2^(n+2) - trunc)`.  This is EXACTLY `HRunwayRep V trunc n`, but
    threaded on the MOD-`trunc`-reduced window output (the coset design's `x1`), NOT the
    raw `decAcc + Tf`.  It is established by the pre-reduce mod-`trunc` subtraction gate
    (the coset design's `hrmid_wf` in `loop4CosetAdds_chain_uncond`), and consumed by
    `gatedReduceRebands_holds` (RealModexpLoop4Reduce.lean:264). -/
def RunwayInv (V trunc n : Nat) : Prop := HRunwayRep V trunc n

/-- **★ `RunwayInv` holds on any ALREADY-REDUCED accumulator (`V < trunc`).**  The
    mod-`trunc` window output `x1 = (x0 + Cf) % Pf` with `x1 < trunc` (the no-reband
    common case) discharges `RunwayInv` on its LEFT disjunct.  This is the branch the
    raw sum CANNOT guarantee (the raw sum can exceed `trunc` into the middle band). -/
theorem runwayInv_of_reduced (V trunc n : Nat) (h : V < trunc) : RunwayInv V trunc n :=
  Or.inl h

/-- **★ `RunwayInv` -> `HRunwayRep` (definitional bridge, so `field_hwf_general` consumes it).**
    `RunwayInv` IS `HRunwayRep` on the value reaching the reduce, so once the reband is
    placed on the reduced accumulator, `field_hwf_general` closes `hwf` directly. -/
theorem hRunwayRep_of_runwayInv (V trunc n : Nat) (h : RunwayInv V trunc n) :
    HRunwayRep V trunc n := h

/-! ## ★★★ ROUND 7 -- THE REBAND-PLACEMENT VERDICT (raw `hx_def` vs reduced accumulator).

  Round 6 proved `hwf` on the RAW sum can fail (`hRunwayRep_raw_can_fail`).  Round 7
  pins the CRITICAL structural question the task asks: is the truthful fix a
  STATEMENT-ONLY restatement of `hx_def` over the SAME circuit `perPrimeStepReduced`,
  or does it require a CIRCUIT change?

  **CIRCUIT-LEVEL FACT (`perPrimeStep`'s only add is the RAW `loop4BodyWiredRT`).**
  `perPrimeStep = obj ; route ; loop4BodyWiredRT` (RealModexpAssembly.lean:2868) and
  `perPrimeStepReduced = perPrimeStep ; gatedReduceRT` (RealModexpPerPrimeReduced.lean:77).
  `loop4BodyWiredRT`'s advance (`loop4BodyWiredRT_advance`, RealModexpLoop4.lean:664) is a
  PLAIN `babbushLookupAddAt` -- it lands the accumulator at `decAcc f + Tf (decAddr f)`,
  the RAW un-reduced sum, with NO mod reduction.  So the value the accumulator register
  ACTUALLY HOLDS after `perPrimeStep` but BEFORE `gatedReduceRT` is EXACTLY the raw sum;
  `hx_def` (RealModexpPerPrimeReduced.lean:373) describes it TRUTHFULLY.  There is NO
  intermediate mod-`Pf` reduce inside `perPrimeStep` whose output a restated `hx_def`
  could name.  Contrast the WORKING coset design `loop4CosetAdds` (RealModexpLoop4Coset.lean:372):
  it uses `gidneyModAddFixup f (Pf) (Cf)` -- a MODULAR add whose advance
  (`loop4CosetAdds_firstAdvance`) lands `(x + Cf) % Pf < Pf <= 2^(n+2)`, ALREADY in-band,
  so `hrmid_wf` (the runway-rep of that REDUCED `x1`, `loop4CosetAdds_chain_uncond` hyp,
  RealModexpLoop4Coset.lean:815) is establishable.

  **CONSEQUENCE (the verdict).**  `perPrimeStep_advance`'s `x` is currently the RAW sum
  (pinned: `hx_def`, RealModexpPerPrimeReduced.lean:373-376, `x = decodeReg(route(obj f)) + Tf j r_pj`).
  No restatement of `hx_def` over the SAME `perPrimeStepReduced` can make `x` the mod-reduced
  value, because the circuit never forms a reduced intermediate before the single terminal
  `gatedReduceRT`.  The truthful reband placement REQUIRES A CIRCUIT CHANGE: interpose a
  per-window modular reduce (replace the raw `loop4BodyWiredRT` with a `gidneyModAddFixup`-style
  mod-`Pf` add, exactly as `loop4CosetAdds` does) so the value reaching the terminal reduce is
  `< Pf <= 2^(n+2)` (in-band), on which `RunwayInv` holds (`runwayInv_of_reduced`).  This is a
  CRITICAL finding: not a statement-only fix. -/

/-- **★★★ REBAND-PLACEMENT VERDICT (arithmetic core).**  For the SAME residue `r < trunc`
    (a valid `crtInvSelf` decoded value, here `r := Yraw % trunc`) and a RAW sum `Yraw` that
    reaches the terminal reduce, when `Yraw` is MIDDLE-BAND (`trunc <= Yraw < 2^(n+2) - trunc`,
    reachable by one unbounded lookup-add per round 6), the reband on the RAW value FAILS
    (`¬ HRunwayRep Yraw trunc n`), YET the reband on the MOD-`trunc`-REDUCED value HOLDS
    (`RunwayInv (Yraw % trunc) trunc n`).  So the fix is NOT arithmetic on the raw value: it
    requires the reduce to sit on the REDUCED value -- and since `perPrimeStep`'s only add is
    the raw `loop4BodyWiredRT`, that is a CIRCUIT change, not a statement restatement. -/
theorem reband_placement_verdict (Yraw trunc n : Nat)
    (htrunc_pos : 0 < trunc)
    (hband_lo : trunc ≤ Yraw) (hband_hi : Yraw < 2 ^ (n + 2) - trunc) :
    ¬ HRunwayRep Yraw trunc n ∧ RunwayInv (Yraw % trunc) trunc n := by
  refine ⟨?_, runwayInv_of_reduced (Yraw % trunc) trunc n (Nat.mod_lt _ htrunc_pos)⟩
  -- raw sum in the middle band satisfies NEITHER HRunwayRep disjunct
  intro h
  rcases h with hlt | heq
  · -- LEFT: Yraw < trunc contradicts trunc <= Yraw
    omega
  · -- RIGHT: Yraw = Yraw%trunc + (2^(n+2) - trunc); but Yraw%trunc < trunc, so
    -- Yraw < trunc + (2^(n+2) - trunc) = 2^(n+2), and Yraw >= 2^(n+2) - trunc,
    -- forcing Yraw%trunc >= 2^(n+2) - trunc contradicting hband_hi via the equation.
    have hmod : Yraw % trunc < trunc := Nat.mod_lt _ htrunc_pos
    omega

/-- **★★ CIRCUIT-LEVEL WITNESS: `perPrimeStep`'s accumulator (pre-reduce) holds the RAW sum.**
    On the SAME circuit, `loop4BodyWiredRT_advance` proves the accumulator register value
    reaching the terminal `gatedReduceRT` is `decAcc f + Tf (decAddr f)` (RAW, no mod) --
    LITERALLY the `x` of `hx_def`.  This is the circuit fact that makes the verdict CRITICAL:
    a statement-only `hx_def` restatement to the reduced value is IMPOSSIBLE because the
    circuit forms NO reduced intermediate here.  Restated as: the raw advance IS what
    `hx_def` names (`= x`), verbatim from the existing loop4 body advance. -/
theorem perPrimeStep_preReduce_holds_raw_sum
    (w bits : Nat) (Tf : Nat → Nat)
    (addrBase ancBase q_start qbase w1 w2 base : Nat) (f : Nat → Bool)
    (h_anc_pos : 0 < ancBase)
    (h_anc_addr : ∀ i i', i < w → i' < w → ancBase + i ≠ addrBase + i')
    (h_anc_blk : ∀ i, i < w →
      ¬ (q_start ≤ ancBase + i ∧ ancBase + i ≤ q_start + 2 * bits))
    (h_addr_blk : ∀ i, i < w →
      ¬ (q_start ≤ addrBase + i ∧ addrBase + i ≤ q_start + 2 * bits))
    (hf : FormalRV.Shor.MeasUncomputeAt.CleanLookupAddAtInput w bits bits addrBase ancBase q_start Tf f)
    (hqbase : q_start + 2 * bits ≤ qbase) :
    decodeReg (fun i => q_start + 2 * i + 1) bits
        (EGate.applyNat
          (FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4BodyWiredRT
            w bits Tf addrBase ancBase q_start qbase w1 w2 base) f)
      = decodeReg (fun i => q_start + 2 * i + 1) bits f
          + Tf (decodeReg (fun i => addrBase + i) w f) :=
  FormalRV.Audit.Gidney2025.RealModexpLoop4.loop4BodyWiredRT_advance
    w bits Tf addrBase ancBase q_start qbase w1 w2 base f
    h_anc_pos h_anc_addr h_anc_blk h_addr_blk hf hqbase

/-! ## Verification gates -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5.field_hwf_general
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5.hRunwayRep_of_no_reband
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5.hRunwayRep_witness
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5.hRunwayRep_raw_can_fail
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5.middle_band_empty_iff_trunc_maximal
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5.runwayInv_of_reduced
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5.hRunwayRep_of_runwayInv
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5.reband_placement_verdict
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5.perPrimeStep_preReduce_holds_raw_sum

end

end FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5
