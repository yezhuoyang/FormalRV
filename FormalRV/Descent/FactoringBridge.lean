/-
  FormalRV.Descent.FactoringBridge
  ────────────────────────────────
  **THE COMPILED PPM PROGRAM FACTORS `N`.**

  `Descent/` stopped at ORDER FINDING.  `FixedBridgeProof.frameSuccessProb` — the ratio of the
  compiled `PPMProg` `exactShorPPMFrame`'s OWN accepting Born weight to its OWN total Born weight —
  was bounded below by `κ/(log₂N)⁴`, and its acceptance predicate was `r_found`: "did this branch's
  classical readout recover the order `r`".  `Shor/` had the factoring theorems.  No theorem in
  `Descent/` cited them.

  This module closes that, in four steps.

  ## §A  THE OPERATOR IDENTIFICATION
  `FamBridgeProof.verifiedOp k bits N a ainv` IS `uc_eval (QPE_var_lsb (k+1) (bits+anc) f)` at the
  compiler's own oracle family, and its final state IS `Shor_final_state`.  Both are one `rw` on top
  of two existing `rfl` anchors (`WholeProgramExact.uc_eval_QPE_var_lsb_factor`,
  `Shor_final_state_eq_finalStateOfOp`) — but they were never chained, and without them nothing in
  `Descent/` can reach `Shor/`'s factoring layer.

  ## §B  THE FACTORING CONCLUSION, PARAMETRIC
  `MeasuredQPE.shor_factoring_succeeds_density` applied at the compiled operator's final density.

  ## §C  ★ THE HEADLINE — a PROGRAM-DEPENDENT factoring bound
  The subject is the `PPMProg`.  `frameFactorProb` is defined exactly like
  `PPMSuccess.ppmSuccessProb` — same branch set `2^cwidth`, same `PPMBorn.bornWeightPPM` branch
  weights, same `PPMBorn.bornTotalPPM` denominator, same `ppmReadout` classical slots — with ONE
  change: the branch score is `factorIndicator a N (OF_post a N · (k+1))` instead of `r_found`.
  Since `r_found ≤ factorIndicator ∘ OF_post` pointwise for a good base
  (`ShorFactoringEndToEnd.r_found_le_factorIndicator`) and Born weights are non-negative, the
  program's FACTOR-yielding Born ratio inherits `≥ κ/(log₂N)⁴`.

  ## §E  ★★★ HONEST SCOPE — WHICH CONJUNCT IS DECORATION
  `∃ d, d ∣ N ∧ 1 < d ∧ d < N` **does NOT depend on the program.**  §E proves it here from
  `1 < N`, `Order a r N`, `Even r` and `a^(r/2) ≢ −1 (mod N)` ALONE, in a theorem that mentions no
  circuit, no operator and no `PPMProg`.  Conjoining it to a program statement is DECORATION.
  The program-dependent content of the headline is therefore conjunct (2), `frameFactorProb ≥
  κ/(log₂N)⁴`, and conjunct (3) is retained only because it is the shape the repo's `Shor/` layer
  ships — it is flagged as decoration in the docstring of every theorem that carries it.

  No `sorry`, no `axiom`, no `native_decide`, no `admit`, no `decide` in any parametric theorem.
  Every theorem is `#verify_clean`-gated.
-/
import FormalRV.Descent.BandedFrameRSA
import FormalRV.Shor.MeasuredQPE
import FormalRV.Shor.ProgramAdapters.VanillaFactoring
import FormalRV.Shor.VerifiedShor.ModExpWelded
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

namespace FormalRV.Descent.FactoringBridge

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.NumberTheory.ShorFactoring
open FormalRV.PPM.Prog
open FormalRV.SQIRPort (QPE_var_lsb Shor_final_state ModMulImpl uc_well_typed Order κ
  r_found OF_post)
open FormalRV.Descent.PPMBorn (sumSlots bornWeightPPM bornTotalPPM stateFactor stateFactor_pos nrm2)
open FormalRV.Descent.PPMSuccess (cascadeWidth ppmWidth ppmInState ppmReadout ppmAcceptWeight
  sumSlots_le ppmSuccess_denominator)
open FormalRV.Descent.PPMSuccessFam (famWidth)
open FormalRV.Descent.FixedBridgeProof (framedOracleGate exactShorPPMFrame frameSuccessProb)

/-! ## §A. THE OPERATOR IDENTIFICATION.

`FamBridgeProof.verifiedOp_eq` factors the verified operator as `QFTinv · oracleStage · npar_H`.
`WholeProgramExact.uc_eval_QPE_var_lsb_factor` says (by `rfl`) that this three-factor product IS
`uc_eval (QPE_var_lsb …)`.  Chaining them names the operator. -/

/-- **★★★ (A) THE COMPILED OPERATOR IS THE REPO'S `QPE_var_lsb`, at the compiler's own oracle
family.**  This is the link `Descent/` was missing: every `Shor/` theorem is stated about
`QPE_var_lsb`, and until now no `Descent/` object was known to be one. -/
theorem verifiedOp_eq_uc_eval_QPE (k bits N a ainv : Nat) :
    FormalRV.Descent.FamBridgeProof.verifiedOp k bits N a ainv
      = uc_eval (QPE_var_lsb (k + 1) (bits + sqir_modmult_rev_anc bits)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)) := by
  rw [FormalRV.Descent.FamBridgeProof.verifiedOp_eq,
    FormalRV.Descent.WholeProgramExact.uc_eval_QPE_var_lsb_factor]

/-- **★★★ (A′) THE STATE-LEVEL COROLLARY.**  The post-circuit state of the compiled operator IS
`Shor_final_state` at the compiler's oracle family — the exact object `Shor/`'s Born-measure
success probabilities are defined over. -/
theorem finalStateOfOp_verifiedOp (k bits N a ainv : Nat) :
    FormalRV.Descent.WholeProgramExact.finalStateOfOp (k + 1) bits (sqir_modmult_rev_anc bits)
        (FormalRV.Descent.FamBridgeProof.verifiedOp k bits N a ainv)
      = Shor_final_state (k + 1) bits (sqir_modmult_rev_anc bits)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits) := by
  rw [FormalRV.Descent.WholeProgramExact.Shor_final_state_eq_finalStateOfOp,
    verifiedOp_eq_uc_eval_QPE]

/-! ## §A.1 The multiplier interface, discharged for the compiler's oracle family. -/

/-- `1 < N` from the relaxed setting's own first conjunct (`0 < a ∧ a < N`). -/
theorem one_lt_N_of_basicRelaxed {a r N m bits : Nat} (h : BasicSettingRelaxed a r N m bits) :
    1 < N := by
  obtain ⟨⟨ha_pos, ha_lt⟩, _, _, _⟩ := h
  omega

/-- **`ModMulImpl` for the COMPILER's oracle family** — one `rw`
(`SuccessBound.compilerOracleFamily_eq_verified`) onto the repo's verified instance. -/
theorem compilerOracleFamily_MMI (a ainv N bits : Nat) (hbits : 1 ≤ bits) (hN_ge_2 : 2 ≤ N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1) :
    ModMulImpl a N bits (sqir_modmult_rev_anc bits)
      (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits) := by
  rw [FormalRV.Descent.SuccessBound.compilerOracleFamily_eq_verified]
  exact f_modmult_circuit_verified_bits_MMI a ainv N bits hbits hN_ge_2 hN hN2 h_inv

/-- **Well-typedness for the COMPILER's oracle family.** -/
theorem compilerOracleFamily_wt (a ainv N bits : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    ∀ i, uc_well_typed (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits i) := by
  rw [FormalRV.Descent.SuccessBound.compilerOracleFamily_eq_verified]
  exact f_modmult_circuit_verified_bits_uc_well_typed a ainv N bits hbits hN_pos hN hN2

/-! ## §B. THE FACTORING CONCLUSION, PARAMETRIC.

⚠ The `∃ d` conjunct here is NOT program-dependent — see §E. -/

/-- **★★★ (B) THE COMPILED OPERATOR'S FINAL DENSITY FACTORS `N`.**

`MeasuredQPE.shor_factoring_succeeds_density` at `ρ_meas = pureDensity (finalStateOfOp … verifiedOp
…)`, with `h_meas` discharged by §A′ (not assumed), `ModMulImpl`/well-typedness discharged by §A.1
(not assumed), and `1 < N` / sizing recovered from `h_basic_r` (not assumed).

The five surviving hypotheses are the honest minimum:
  * `h_basic_r` — Shor's order/phase-register precondition;
  * `hN2` — `2N ≤ 2^bits`, the multiplier's headroom, NOT implied by `BasicSettingRelaxed`;
  * `h_inv` — the supplied `ainv` really inverts `a` mod `N`;
  * `hr_even`, `hgood` — the good-base condition.

⚠ HONEST: the second conjunct `∃ d, d ∣ N ∧ 1 < d ∧ d < N` follows from `h_basic_r`, `hr_even`,
`hgood` ALONE — see `factor_exists_without_the_program`.  The program-dependent content is the
FIRST conjunct. -/
theorem verifiedOp_finalDensity_factors (a ainv r N bits k : Nat)
    (h_basic_r : BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits)
    (h_inv : a * ainv % N = 1)
    (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    FormalRV.Shor.MeasuredQPE.factoringSuccessProbDensity a N (k + 1)
        (FormalRV.Shor.MeasuredQPE.pureDensity
          (FormalRV.Descent.WholeProgramExact.finalStateOfOp (k + 1) bits
            (sqir_modmult_rev_anc bits)
            (FormalRV.Descent.FamBridgeProof.verifiedOp k bits N a ainv)))
      ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N := by
  obtain ⟨hN_pos, hN, hbits, _⟩ :=
    FormalRV.Descent.FixedBridgeProof.sizing_of_basicRelaxed h_basic_r hN2
  have hN1 : 1 < N := one_lt_N_of_basicRelaxed h_basic_r
  exact FormalRV.Shor.MeasuredQPE.shor_factoring_succeeds_density _
    (by rw [finalStateOfOp_verifiedOp])
    h_basic_r
    (compilerOracleFamily_MMI a ainv N bits hbits hN1 hN hN2 h_inv)
    (fun i _ => compilerOracleFamily_wt a ainv N bits hbits hN_pos hN hN2 i)
    hN1 hr_even hgood

/-! ## §C. ★ THE HEADLINE — THE COMPILED `PPMProg`'s OWN FACTOR-YIELDING BORN RATIO.

`PPMSuccess.ppmAcceptWeight` scores each of the program's `2^cwidth` branches by `r_found` at that
branch's own classical readout.  `frameFactorAcceptWeight` is the SAME sum over the SAME branch set
with the SAME `PPMBorn.bornWeightPPM` weights, scored instead by `factorIndicator a N (OF_post …)`:
"does this branch's classical readout post-process to an order that yields a nontrivial factor".
Nothing but the program's own branch operators and its own outcome slots enters either. -/

/-- **★★★ THE COMPILED PROGRAM'S FACTOR-YIELDING BORN WEIGHT.**  `exactShorPPMFrame` is the
subject; `bornWeightPPM` is `PPMBorn`'s branch weight `‖branch_ω · in‖²` computed from the program's
own `progDenote`. -/
noncomputable def frameFactorAcceptWeight (a ainv N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : ℝ :=
  sumSlots
    (fun ω => factorIndicator a N
        (OF_post a N
          (ppmReadout ω (cascadeWidth (famWidth k bits N a ainv) k
            (framedOracleGate k bits N a ainv)) (k + 1)) (k + 1))
      * bornWeightPPM
          (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
          (exactShorPPMFrame k bits N a ainv anc)
          (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) ψ) ω)
    (cascadeWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) + (k + 1))
    0 (fun _ => false)

/-- **★★★ THE COMPILED PROGRAM'S FACTORING SUCCESS PROBABILITY.**  Factor-yielding Born weight over
`PPMBorn.bornTotalPPM` OF `exactShorPPMFrame` — a genuine normalised probability of the program. -/
noncomputable def frameFactorProb (a ainv N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) : ℝ :=
  frameFactorAcceptWeight a ainv N bits k anc ψ
    / bornTotalPPM (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
        (exactShorPPMFrame k bits N a ainv anc)
        (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) ψ)

/-- **ANCHOR (`rfl`).**  `frameSuccessProb`'s denominator is `bornTotalPPM` of the `PPMProg`
`exactShorPPMFrame k bits N a ainv anc` — the same object `frameFactorProb` divides by.  So both
ratios are read off ONE program. -/
theorem frameSuccessProb_is_exactShorPPMFrame_ratio (a ainv r N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    frameSuccessProb a ainv r N bits k anc ψ
      = ppmAcceptWeight a r N (famWidth k bits N a ainv) k anc
            (framedOracleGate k bits N a ainv) ψ
        / bornTotalPPM (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
            (exactShorPPMFrame k bits N a ainv anc)
            (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) ψ) := rfl

/-- **ANCHOR (`rfl`).**  The two ratios differ ONLY in the branch score. -/
theorem frameFactorProb_is_exactShorPPMFrame_ratio (a ainv N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    frameFactorProb a ainv N bits k anc ψ
      = frameFactorAcceptWeight a ainv N bits k anc ψ
        / bornTotalPPM (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
            (exactShorPPMFrame k bits N a ainv anc)
            (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) ψ) := rfl

/-- **★★★ THE POINTWISE DOMINATION, BRANCH BY BRANCH.**  For a good base every branch whose readout
recovers the order is also a branch whose readout yields a factor, so the program's factor-yielding
Born weight dominates its order-finding Born weight — at EVERY input, no normalisation involved. -/
theorem ppmAcceptWeight_le_frameFactorAcceptWeight (a ainv r N bits k anc : Nat)
    (hN1 : 1 < N) (h_ord : Order a r N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    ppmAcceptWeight a r N (famWidth k bits N a ainv) k anc (framedOracleGate k bits N a ainv) ψ
      ≤ frameFactorAcceptWeight a ainv N bits k anc ψ := by
  show sumSlots _ _ _ _ ≤ sumSlots _ _ _ _
  exact sumSlots_le _ _
    (fun ω => mul_le_mul_of_nonneg_right
      (r_found_le_factorIndicator hN1 h_ord hr_even hgood _ (k + 1))
      (FormalRV.Descent.PPMBorn.bornWeightPPM_nonneg _ _ _ ω)) _ _ _

/-- The program's Born denominator is strictly positive at the frame-correct unit input. -/
theorem bornTotal_pos (a ainv N bits k anc : Nat) (hbits : 1 ≤ bits) :
    0 < bornTotalPPM (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
        (exactShorPPMFrame k bits N a ainv anc)
        (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv)
          (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)) := by
  rw [← FormalRV.Descent.FixedBridgeProof.exactShorPPM_at_frame_is_exactShorPPMFrame,
    ppmSuccess_denominator,
    FormalRV.Descent.FamInputStateRev.nrm2_famInitStateRev k bits N a ainv hbits, mul_one]
  exact stateFactor_pos _ _

/-- **★★★★ THE PROGRAM'S FACTORING RATIO DOMINATES ITS ORDER-FINDING RATIO.** -/
theorem frameSuccessProb_le_frameFactorProb (a ainv r N bits k anc : Nat) (hbits : 1 ≤ bits)
    (hN1 : 1 < N) (h_ord : Order a r N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    frameSuccessProb a ainv r N bits k anc
        (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)
      ≤ frameFactorProb a ainv N bits k anc
        (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv) := by
  rw [frameSuccessProb_is_exactShorPPMFrame_ratio, frameFactorProb_is_exactShorPPMFrame_ratio]
  exact div_le_div_of_nonneg_right
    (ppmAcceptWeight_le_frameFactorAcceptWeight a ainv r N bits k anc hN1 h_ord hr_even hgood _)
    (le_of_lt (bornTotal_pos a ainv N bits k anc hbits))

/-! ### §C.1 The headline. -/

/-- **★★★★★ (C) THE HEADLINE — THE COMPILED `PPMProg` FACTORS `N`.**

ONE statement, ONE set of parameters, FOUR conjuncts, all about
`exactShorPPMFrame k bits N a ainv anc`:

  (0) the program is well-formed (`PPMProg.wf`);
  (1) its OWN order-finding Born ratio is `≥ κ/(log₂N)⁴`
      (`FixedBridgeProof.frameSuccessProb`, numerator `PPMSuccess.ppmAcceptWeight`, denominator
      `PPMBorn.bornTotalPPM (exactShorPPMFrame …)`);
  (2) ★ its OWN FACTOR-YIELDING Born ratio is `≥ κ/(log₂N)⁴` — same branch set, same branch
      weights, same denominator, branch score `factorIndicator a N (OF_post …)`;
  (3) a nontrivial factor of `N` exists.

⚠⚠ **CORRECTED AFTER ADVERSARIAL AUDIT — DO NOT READ (2) AS NEW CONTENT.**
This docstring previously said "CONJUNCT (2) IS THE CONTENT ... the only conjunct that is
simultaneously about the compiled program AND about factoring".  **That was an overclaim**, and §F
below now proves why: under these very hypotheses `frameFactorProb = frameSuccessProb` — the SAME
REAL NUMBER, not a bound on it.  `factorWitnessed` (`ShorFactoringEndToEnd.lean:47`) carries its own
MINIMALITY clause, so `factorWitnessed a N o` forces `o = r`; hence
`factorIndicator a N (OF_post a N x m) = r_found x m r a N` POINTWISE and the `≤` in
`r_found_le_factorIndicator` is an equality in disguise.

So the four conjuncts decompose honestly as:
  (0) pre-existing (`FixedBridgeProof.exactShorPPMFrame_wf`);
  (1) pre-existing (`FixedBridgeProof.exactShorPPMFrame_succeeds_minimal`, SAME hypotheses);
  (2) EQUAL to (1) — a relabelling of the branch score, §F;
  (3) DECORATION — `factor_exists_without_the_program` derives it with no program anywhere.
**NET NEW PROGRAM-DEPENDENT CONTENT IN THIS HEADLINE: ZERO.**

That is not a defect in the proof — it is a FACT ABOUT SHOR, and it is the honest good news: once
`r` is even and `a^(r/2) ≢ −1`, the factoring event and the order-finding event are THE SAME EVENT,
so the repo's pre-existing order-finding bound ALREADY WAS the factoring bound.  The genuinely new
material in this module is §A (`verifiedOp_eq_uc_eval_QPE`, `finalStateOfOp_verifiedOp` — the
`Descent`→`Shor` link that did not exist) and §A.1 (the `ModMulImpl`/well-typedness discharges). -/
theorem exactShorPPMFrame_factors_N (a ainv r N bits k anc : Nat)
    (h_basic_r : BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits)
    (h_inv : a * ainv % N = 1)
    (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    PPMProg.wf (exactShorPPMFrame k bits N a ainv anc) = true
    ∧ frameSuccessProb a ainv r N bits k anc
        (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ frameFactorProb a ainv N bits k anc
        (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N := by
  obtain ⟨hN_pos, hN, hbits, _⟩ :=
    FormalRV.Descent.FixedBridgeProof.sizing_of_basicRelaxed h_basic_r hN2
  have hN1 : 1 < N := one_lt_N_of_basicRelaxed h_basic_r
  have h_ord : Order a r N := BasicSettingRelaxed_order h_basic_r
  have h1 : frameSuccessProb a ainv r N bits k anc
      (FormalRV.Descent.FamInputStateRev.famInitStateRev k bits N a ainv)
      ≥ κ / (Nat.log2 N : ℝ) ^ 4 :=
    FormalRV.Descent.FixedBridgeProof.frameSuccessProb_ge_kappa_minimal a ainv r N bits k anc
      h_basic_r hN2 h_inv
  refine ⟨FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame_wf k bits N a ainv anc
      hbits hN_pos hN hN2, h1, ?_, ?_⟩
  · exact le_trans h1
      (frameSuccessProb_le_frameFactorProb a ainv r N bits k anc hbits hN1 h_ord hr_even hgood)
  · exact (verifiedOp_finalDensity_factors a ainv r N bits k h_basic_r hN2 h_inv hr_even hgood).2

/-! ## §D. HYPOTHESIS-FREE WITNESSES. -/

/-- `2` is a good base mod `15`: `2^(4/2) = 4 ≢ −1 ≡ 14 (mod 15)`.  Closed numerals. -/
theorem good15 : ¬ ((2 : ℤ) ^ (4 / 2) ≡ -1 [ZMOD ((15 : ℕ) : ℤ)]) := by
  norm_num [Int.ModEq]

/-- `3956` is a good base mod `16385`: `3956² % 16385 = 2261 ≠ 16384 ≡ −1`.  Closed numerals. -/
theorem good16385 : ¬ ((3956 : ℤ) ^ (4 / 2) ≡ -1 [ZMOD ((16385 : ℕ) : ℤ)]) := by
  norm_num [Int.ModEq]

/-- **★ NEGATIVE CONTROL for `good15` / `good16385`.**  The good-base predicate is a real
constraint, not something the `norm_num [Int.ModEq]` call discharges for every input: `4` has order
`2` mod `5` and `4^(2/2) = 4 ≡ −1 (mod 5)`, so `4` is a BAD base and the congruence HOLDS.  Same
statement shape, same tactic, opposite polarity — so `good15`/`good16385` are assertions about the
particular numerals, not tautologies of the notation. -/
theorem bad_base_4_mod_5 : ((4 : ℤ) ^ (2 / 2) ≡ -1 [ZMOD ((5 : ℕ) : ℤ)]) := by
  norm_num [Int.ModEq]

/-- **★★★★★ (D1) THE `N = 15` INSTANCE — NO HYPOTHESES.**  `a = 2`, `ainv = 8`, `r = 4`,
`bits = 5`, `k = 7` (eight phase bits), `N = 15` ODD.  All four conjuncts of §C discharged. -/
theorem exactShorPPMFrame_factors_15 (anc : Nat) :
    PPMProg.wf (exactShorPPMFrame 7 5 15 2 8 anc) = true
    ∧ frameSuccessProb 2 8 4 15 5 7 anc
        (FormalRV.Descent.FamInputStateRev.famInitStateRev 7 5 15 2 8)
        ≥ κ / (Nat.log2 15 : ℝ) ^ 4
    ∧ frameFactorProb 2 8 15 5 7 anc
        (FormalRV.Descent.FamInputStateRev.famInitStateRev 7 5 15 2 8)
        ≥ κ / (Nat.log2 15 : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ 15 ∧ 1 < d ∧ d < 15 :=
  exactShorPPMFrame_factors_N 2 8 4 15 5 7 anc
    FormalRV.Shor.ProgramAdapters.witness15_basic (by norm_num)
    FormalRV.Shor.ProgramAdapters.witness15_inv ⟨2, by norm_num⟩ good15

/-- **★★★★★ (D2) THE `N = 16385` INSTANCE — NO HYPOTHESES.**  `a = 3956`, `ainv = 14691`, `r = 4`,
`bits = 16`, `k = 28` (29 phase bits).  `16385 = 5 · 29 · 113` is odd and composite. -/
theorem exactShorPPMFrame_factors_16385 (anc : Nat) :
    PPMProg.wf (exactShorPPMFrame 28 16 16385 3956 14691 anc) = true
    ∧ frameSuccessProb 3956 14691 4 16385 16 28 anc
        (FormalRV.Descent.FamInputStateRev.famInitStateRev 28 16 16385 3956 14691)
        ≥ κ / (Nat.log2 16385 : ℝ) ^ 4
    ∧ frameFactorProb 3956 14691 16385 16 28 anc
        (FormalRV.Descent.FamInputStateRev.famInitStateRev 28 16 16385 3956 14691)
        ≥ κ / (Nat.log2 16385 : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ 16385 ∧ 1 < d ∧ d < 16385 :=
  exactShorPPMFrame_factors_N 3956 14691 4 16385 16 28 anc
    FormalRV.Descent.BandedFrameRSA.witness16385_basic
    FormalRV.Descent.BandedFrameRSA.witness16385_hN2
    FormalRV.Descent.BandedFrameRSA.witness16385_inv ⟨2, by norm_num⟩ good16385

/-! ## §E. ★★★ HONEST SCOPE, AS THEOREMS.

The question the audit must be able to answer: **does the headline's `∃ d` conjunct depend on the
program at all?**  The answer is NO, and the proof is below — it mentions no circuit, no operator,
no `PPMProg`, and no Born weight. -/

/-- **★★★★★ (E) THE `∃ d` CONJUNCT IS DECORATION — PROVED, NOT ASSERTED.**

A nontrivial factor of `N` exists given ONLY: `1 < N`, `Order a r N`, `Even r`, and
`a^(r/2) ≢ −1 (mod N)`.  No program, no circuit, no probability.  Therefore conjoining
`∃ d, d ∣ N ∧ 1 < d ∧ d < N` to ANY statement about the compiled program — including
`exactShorPPMFrame_factors_N` conjunct (3) and `verifiedOp_finalDensity_factors` conjunct (2) —
adds no program-dependent content.

★ The program-dependent factoring content of this module is
`exactShorPPMFrame_factors_N` conjunct (2): the compiled `PPMProg`'s OWN Born-weight ratio over
factor-yielding branches is `≥ κ/(log₂N)⁴`.  That statement is FALSE for a program with the wrong
branch operators, and it is the one an audit should attack. -/
theorem factor_exists_without_the_program (a r N : Nat)
    (hN : 1 < N) (h_ord : Order a r N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N := by
  obtain ⟨hr_pos, h_arN, h_min⟩ := h_ord
  exact factorWitnessed_yields_factor hN
    ⟨hr_even, hr_pos, pow_modEq_one_int hN h_arN, pow_ne_one_int hN h_min, hgood⟩

/-- **★★★★ (E′) …AND THE `∃ d` CONJUNCT OF THE HEADLINE IS *LITERALLY* THAT THEOREM.**  Same
hypotheses, no program: so the headline's conjunct (3) is derivable from its own hypotheses without
ever mentioning `exactShorPPMFrame`.  This is the falsification of "the headline's factoring clause
is program-dependent", on the record. -/
theorem headline_factor_conjunct_is_program_free (a _ainv r N bits k _anc : Nat)
    (h_basic_r : BasicSettingRelaxed a r N (k + 1) bits)
    (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  factor_exists_without_the_program a r N (one_lt_N_of_basicRelaxed h_basic_r)
    (BasicSettingRelaxed_order h_basic_r) hr_even hgood

/-- **★★★ (E″) WHAT IS *NOT* CLOSED — the surviving gap, stated as a theorem about what the
statement means rather than as prose.**

`frameFactorProb` scores a branch by `factorIndicator a N (OF_post a N x (k+1))`, i.e. by the
CLASSICAL post-processing of that branch's readout.  It does NOT assert that the classical
post-processing is itself compiled into the `PPMProg` — the standing scope rule for this repo is
that `Shor/Program/` is the parametric QUANTUM circuit only.  What the definition unfolds to is
exactly this sum, and nothing else; recorded here by `rfl` so the claim cannot drift. -/
theorem frameFactorAcceptWeight_unfold (a ainv N bits k anc : Nat)
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    frameFactorAcceptWeight a ainv N bits k anc ψ
      = sumSlots
          (fun ω => factorIndicator a N
              (OF_post a N
                (ppmReadout ω (cascadeWidth (famWidth k bits N a ainv) k
                  (framedOracleGate k bits N a ainv)) (k + 1)) (k + 1))
            * bornWeightPPM
                (ppmWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv))
                (exactShorPPMFrame k bits N a ainv anc)
                (ppmInState (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) ψ) ω)
          (cascadeWidth (famWidth k bits N a ainv) k (framedOracleGate k bits N a ainv) + (k + 1))
          0 (fun _ => false) := rfl

/-! ## §F. ★ THE COLLAPSE — "YIELDS A FACTOR" AND "YIELDS THE ORDER" ARE THE SAME EVENT.

Found by adversarial audit of this module's own headline, and proved here rather than left as a
caveat. `factorWitnessed a N o` (`NumberTheory/ShorFactoringEndToEnd.lean:47`) is NOT merely "o
yields a factor" — it contains the minimality clause `∀ k, 0 < k → k < o → ¬ a^k ≡ 1`, which is
`Order`'s own minimality. So it pins `o = r`, and the two branch scores coincide POINTWISE.
-/

/-- **`factorWitnessed` PINS `o` TO THE TRUE ORDER.**  Its minimality clause and `Order`'s are the
same minimality, so the factoring event and the order-found event coincide. -/
theorem factorWitnessed_iff_eq_order {a r N : Nat} (hN : 1 < N) (h_ord : FormalRV.SQIRPort.Order a r N)
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) (o : Nat) :
    FormalRV.NumberTheory.ShorFactoring.factorWitnessed a N o ↔ o = r := by
  obtain ⟨hr_pos, h_arN, h_min⟩ := h_ord
  constructor
  · rintro ⟨he, hpos, hord, hmin, hg⟩
    by_contra hne
    rcases Nat.lt_or_ge o r with hlt | hge
    · have h1 : ((a ^ o : ℕ) : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD (N : ℤ)] := by push_cast; exact hord
      have hmod : a ^ o ≡ 1 [MOD N] := Int.natCast_modEq_iff.mp h1
      have hval : a ^ o % N = 1 := by
        unfold Nat.ModEq at hmod; rwa [Nat.mod_eq_of_lt hN] at hmod
      exact h_min o hpos hlt hval
    · exact hmin r hr_pos (by omega) (FormalRV.NumberTheory.ShorFactoring.pow_modEq_one_int hN h_arN)
  · rintro rfl
    exact ⟨hr_even, hr_pos, FormalRV.NumberTheory.ShorFactoring.pow_modEq_one_int hN h_arN,
      FormalRV.NumberTheory.ShorFactoring.pow_ne_one_int hN h_min, hgood⟩

/-- **THE TWO BRANCH SCORES ARE THE SAME FUNCTION.**  So `r_found_le_factorIndicator`'s `≤` is an
equality in disguise, under the good-base hypotheses. -/
theorem factorIndicator_eq_r_found {a r N : Nat} (hN : 1 < N) (h_ord : FormalRV.SQIRPort.Order a r N)
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) (x m : Nat) :
    FormalRV.NumberTheory.ShorFactoring.factorIndicator a N (FormalRV.SQIRPort.OF_post a N x m)
      = FormalRV.SQIRPort.r_found x m r a N := by
  unfold FormalRV.NumberTheory.ShorFactoring.factorIndicator FormalRV.SQIRPort.r_found
  by_cases h : FormalRV.SQIRPort.OF_post a N x m = r
  · rw [if_pos h, if_pos ((factorWitnessed_iff_eq_order hN h_ord hr_even hgood _).mpr h)]
  · rw [if_neg h, if_neg (fun hc => h ((factorWitnessed_iff_eq_order hN h_ord hr_even hgood _).mp hc))]

/-- …hence the two ACCEPT WEIGHTS agree, at EVERY input. -/
theorem frameFactorAcceptWeight_eq_ppmAcceptWeight (a ainv r N bits k anc : Nat) (hN1 : 1 < N)
    (h_ord : FormalRV.SQIRPort.Order a r N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    frameFactorAcceptWeight a ainv N bits k anc ψ
      = FormalRV.Descent.PPMSuccess.ppmAcceptWeight a r N (famWidth k bits N a ainv) k anc
          (framedOracleGate k bits N a ainv) ψ := by
  show FormalRV.Descent.PPMBorn.sumSlots _ _ _ _ = FormalRV.Descent.PPMBorn.sumSlots _ _ _ _
  congr 1
  funext ω
  rw [factorIndicator_eq_r_found hN1 h_ord hr_even hgood]
  rfl

/-- **★★★★★ THE COLLAPSE.**  The compiled program's FACTOR-yielding Born ratio IS its ORDER-FINDING
Born ratio — the same real number, at every input.

This is the honest content of this module's headline, and it is good news rather than bad: it says
the repo's pre-existing `frameSuccessProb_ge_kappa` ALREADY WAS a factoring theorem, given a good
base.  It also means conjunct (2) of `exactShorPPMFrame_factors_N` adds nothing to conjunct (1). -/
theorem frameFactorProb_eq_frameSuccessProb (a ainv r N bits k anc : Nat) (hN1 : 1 < N)
    (h_ord : FormalRV.SQIRPort.Order a r N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (ψ : Fin (2 ^ famWidth k bits N a ainv) → ℂ) :
    frameFactorProb a ainv N bits k anc ψ = frameSuccessProb a ainv r N bits k anc ψ := by
  rw [frameFactorProb_is_exactShorPPMFrame_ratio,
    frameSuccessProb_is_exactShorPPMFrame_ratio a ainv r N bits k anc ψ,
    frameFactorAcceptWeight_eq_ppmAcceptWeight a ainv r N bits k anc hN1 h_ord hr_even hgood ψ]

/-- The collapse at the module's own `N = 15` witness, with NO hypotheses — so the reader can see
that conjuncts (1) and (2) of `exactShorPPMFrame_factors_15` are literally the same number. -/
theorem frameFactorProb_eq_frameSuccessProb_at_15 (anc : Nat) :
    frameFactorProb 2 8 15 5 7 anc
        (FormalRV.Descent.FamInputStateRev.famInitStateRev 7 5 15 2 8)
      = frameSuccessProb 2 8 4 15 5 7 anc
        (FormalRV.Descent.FamInputStateRev.famInitStateRev 7 5 15 2 8) :=
  frameFactorProb_eq_frameSuccessProb 2 8 4 15 5 7 anc (by norm_num)
    (FormalRV.BQAlgo.BasicSettingRelaxed_order FormalRV.Shor.ProgramAdapters.witness15_basic)
    ⟨2, by norm_num⟩ good15 _

#verify_clean FormalRV.Descent.FactoringBridge.factorWitnessed_iff_eq_order
#verify_clean FormalRV.Descent.FactoringBridge.factorIndicator_eq_r_found
#verify_clean FormalRV.Descent.FactoringBridge.frameFactorAcceptWeight_eq_ppmAcceptWeight
#verify_clean FormalRV.Descent.FactoringBridge.frameFactorProb_eq_frameSuccessProb
#verify_clean FormalRV.Descent.FactoringBridge.frameFactorProb_eq_frameSuccessProb_at_15

end FormalRV.Descent.FactoringBridge

#verify_clean FormalRV.Descent.FactoringBridge.verifiedOp_eq_uc_eval_QPE
#verify_clean FormalRV.Descent.FactoringBridge.finalStateOfOp_verifiedOp
#verify_clean FormalRV.Descent.FactoringBridge.one_lt_N_of_basicRelaxed
#verify_clean FormalRV.Descent.FactoringBridge.compilerOracleFamily_MMI
#verify_clean FormalRV.Descent.FactoringBridge.compilerOracleFamily_wt
#verify_clean FormalRV.Descent.FactoringBridge.verifiedOp_finalDensity_factors
#verify_clean FormalRV.Descent.FactoringBridge.frameSuccessProb_is_exactShorPPMFrame_ratio
#verify_clean FormalRV.Descent.FactoringBridge.frameFactorProb_is_exactShorPPMFrame_ratio
#verify_clean FormalRV.Descent.FactoringBridge.ppmAcceptWeight_le_frameFactorAcceptWeight
#verify_clean FormalRV.Descent.FactoringBridge.bornTotal_pos
#verify_clean FormalRV.Descent.FactoringBridge.frameSuccessProb_le_frameFactorProb
#verify_clean FormalRV.Descent.FactoringBridge.exactShorPPMFrame_factors_N
#verify_clean FormalRV.Descent.FactoringBridge.good15
#verify_clean FormalRV.Descent.FactoringBridge.good16385
#verify_clean FormalRV.Descent.FactoringBridge.bad_base_4_mod_5
#verify_clean FormalRV.Descent.FactoringBridge.exactShorPPMFrame_factors_15
#verify_clean FormalRV.Descent.FactoringBridge.exactShorPPMFrame_factors_16385
#verify_clean FormalRV.Descent.FactoringBridge.factor_exists_without_the_program
#verify_clean FormalRV.Descent.FactoringBridge.headline_factor_conjunct_is_program_free
#verify_clean FormalRV.Descent.FactoringBridge.frameFactorAcceptWeight_unfold
