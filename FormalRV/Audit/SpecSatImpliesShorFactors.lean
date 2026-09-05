/-
  FormalRV.Audit.SpecSatImpliesShorFactors —
  ★★★★★★★★ **PROVING THE SPEC *IS* PROVING SHOR: the arrow, compiled, for all three papers.**

  The standing question about this repo is "what would closing the rows actually buy?".  This file
  answers it with a theorem instead of a plan:

      specSat <paper>TopReq …  ⟹  the LOWERED program factors N with probability ≥ the declared bound

  `specSat` (`QParamSpec/ProgramSatisfiesItsSpec.lean`) is the WHOLE obligation — it conjoins the
  lowering, `specTriple`, `specCostOK`, `specLayeringOK`, `resourceIsFullyMeant` and
  `specOutcomesOf`.  Its SIXTH conjunct is exactly the `hMeasuredOutcomesRow` hypothesis that
  `Audit/ShorSucceedsWithBoundedProbability.lean` and
  `Audit/Gidney2025/FullSemanticCorrectness.gidney2025_factors_N` have been carrying.  So the
  papers' factoring conclusions are not *conditional on a separate assumption* — they are
  conditional on **the artifact's own program satisfying the artifact's own spec**, and this file
  is the identification.

  ── ⚠⚠⚠ WHAT THIS DOES *NOT* SAY, AND IT IS THE WHOLE POINT ──────────────────
  **`specTriple` is not `specSat`.**  Closing all 21 open `specTriple` rows would discharge ONE of
  the six conjuncts.  The algorithmic content lives in `specOutcomesOf`, and
  `Audit/SemanticEnforcement.cskip_satisfies_the_gidney2025_row` shows the state column alone is
  satisfied by the EMPTY CIRCUIT.  §3 pins that: the hypothesis of §1/§2 is *provably not* met by
  `Circ.skip`, so the arrow is never fed by a program that computes nothing.

  ── WHAT IS ASSUMED, NAMED ──────────────────────────────────────────────────
  `hEH` is Ekerå–Håstad lattice recovery, stated AGAINST THE ARTIFACT'S OWN PREDICATE — classical
  post-processing the papers cite rather than prove, assumed here exactly as they assume it.  The
  QUANTUM side is NOT assumed away: it is `specSat`, and it is consumed.
-/
import FormalRV.Audit.ShorSucceedsWithBoundedProbability
import FormalRV.Audit.TrivialCircuitFailsTheOutcomesColumn
import FormalRV.QParamSpec.ProgramSatisfiesItsSpec
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.SpecSatShor

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Gidney2025.ResourceProof (gTopReq gDefs)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geTopReq)
open FormalRV.Audit.CainXu2026.ProgramProof (cxTopReq)
open FormalRV.Audit.ShorSucceedsWithBoundedProbability

/-! ## §1.  GIDNEY 2025 — the obligation delivers the paper's factoring claim. -/

open FormalRV.Audit.Gidney2025.FullSemanticCorrectness (gidney2025_factors_N) in
/-- ★★★★★★★★ **IF THE PROGRAM SATISFIES ITS SPEC, GIDNEY-2025 FACTORS `N`.**

Every hypothesis except `hEH` is either the artifact's own parse (`hbind`/`hass`/`hout`, all `rfl`
at the artifact), the block's own `requires`, or the obligation itself.  The conclusion names the
LOWERED program — `specSat` produces it, so there is no gap between "the spec holds" and "the
circuit that runs does this". -/
theorem satisfying_the_spec_makes_gidney2025_factor_N
    (de : DefEnv) (fuel : Nat) (genv : GadgetEnv) (aenv : ArrEnv) (efuel dim : Nat)
    (env : VarEnv) (prog : Circ)
    (pre : Assertion) (pr : SProp') (bound : SExpr)
    (hbind : gTopReq.binders = []) (hass : gTopReq.assumes = some pre)
    (hout : gTopReq.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hProgramSatisfiesItsSpec : specSat gTopReq de fuel genv aenv prog efuel)
    (hRequiresHolds : gTopReq.pre de fuel (blockCtx gTopReq de fuel dim env))
    (recover : Nat → Nat) (d : Nat)
    (hEH : ∀ v : Nat,
      SProp'.holds de fuel
        { blockCtx gTopReq de fuel dim env with regs := fun k => Nat.testBit v k } pr →
      recover v = d)
    (N p q : Nat) (hN : N = p * q) (hd : d = p + q - 2) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ C : BaseCom dim,
      -- the artifact's program lowers to `C` …
      (elabAt genv aenv efuel env prog).toBaseCom aenv dim env 0 = some C
      -- … `C` meets the declared Born bound …
      ∧ ((SExpr.evalF de fuel (blockCtx gTopReq de fuel dim env) bound).re
          ≤ (eventProb de fuel (blockCtx gTopReq de fuel dim env) dim
              (rowOutputState de fuel (blockCtx gTopReq de fuel dim env) C pre) pr).re)
      -- … and every satisfying record yields a proper nontrivial divisor of `N`.
      ∧ (∀ v : Nat,
          SProp'.holds de fuel
            { blockCtx gTopReq de fuel dim env with regs := fun k => Nat.testBit v k } pr →
          p ∣ N ∧ 1 < p ∧ p < N ∧ p * (recover v - p + 2) = N) := by
  -- ⚠ EIGHT components since 2026-08-30 (`specSat` gained `specCregOf` after `specOutcomesOf`).
  obtain ⟨C, hLowers, -, -, -, -, hMeasuredOutcomesRow, -⟩ :=
    hProgramSatisfiesItsSpec dim env hRequiresHolds
  exact ⟨C, hLowers,
    gidney2025_factors_N de fuel _ dim C pre pr bound hbind hass hout hMeasuredOutcomesRow
      recover d hEH N p q hN hd hp hq⟩

/-! ## §2.  THE OTHER TWO PAPERS, ON THE SAME ROUTE.

`60_GE2021.prog` and `80_CainXu2026.prog` carry the same top-level `outcomes` shape and the same
`1/8`, so the same conjunct of `specSat` feeds their shipped factoring theorems verbatim. -/

/-- ★★★★★★★ **GIDNEY–EKERÅ 2021, FROM THE OBLIGATION.** -/
theorem satisfying_the_spec_makes_ge2021_factor_N
    (de : DefEnv) (fuel : Nat) (genv : GadgetEnv) (aenv : ArrEnv) (efuel dim : Nat)
    (env : VarEnv) (prog : Circ)
    (hProgramSatisfiesItsSpec : specSat geTopReq de fuel genv aenv prog efuel)
    (hRequiresHolds : geTopReq.pre de fuel (blockCtx geTopReq de fuel dim env))
    (recover : Nat → Nat) (d N p q : Nat)
    (hN : N = p * q) (hd : d = p + q - 2) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ (C : BaseCom dim) (pre : Assertion) (pr : SProp'),
      (elabAt genv aenv efuel env prog).toBaseCom aenv dim env 0 = some C
      ∧ geTopReq.assumes = some pre
      ∧ geTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8))
      ∧ (1 : ℝ) / 8 ≤ (eventProb de fuel (blockCtx geTopReq de fuel dim env) dim
          (rowOutputState de fuel (blockCtx geTopReq de fuel dim env) C pre) pr).re
      ∧ ((∀ v : Nat,
            SProp'.holds de fuel
              { blockCtx geTopReq de fuel dim env with regs := fun k => Nat.testBit v k } pr →
            recover v = d) →
          ∀ v : Nat,
            SProp'.holds de fuel
              { blockCtx geTopReq de fuel dim env with regs := fun k => Nat.testBit v k } pr →
            p ∣ N ∧ 1 < p ∧ p < N ∧ p * (recover v - p + 2) = N) := by
  -- ⚠ EIGHT components since 2026-08-30 (`specSat` gained `specCregOf` after `specOutcomesOf`).
  obtain ⟨C, hLowers, -, -, -, -, hMeasuredOutcomesRow, -⟩ :=
    hProgramSatisfiesItsSpec dim env hRequiresHolds
  obtain ⟨pre, pr, h1, h2, h3, h4⟩ :=
    ge2021_factors_N_with_probability_at_least_one_eighth de fuel _ dim C
      hMeasuredOutcomesRow recover d N p q hN hd hp hq
  exact ⟨C, pre, pr, hLowers, h1, h2, h3, h4⟩

/-- ★★★★★★★ **CAIN–XU 2026, FROM THE OBLIGATION.** -/
theorem satisfying_the_spec_makes_cainxu2026_factor_N
    (de : DefEnv) (fuel : Nat) (genv : GadgetEnv) (aenv : ArrEnv) (efuel dim : Nat)
    (env : VarEnv) (prog : Circ)
    (hProgramSatisfiesItsSpec : specSat cxTopReq de fuel genv aenv prog efuel)
    (hRequiresHolds : cxTopReq.pre de fuel (blockCtx cxTopReq de fuel dim env))
    (recover : Nat → Nat) (d N p q : Nat)
    (hN : N = p * q) (hd : d = p + q - 2) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ (C : BaseCom dim) (pre : Assertion) (pr : SProp'),
      (elabAt genv aenv efuel env prog).toBaseCom aenv dim env 0 = some C
      ∧ cxTopReq.assumes = some pre
      ∧ cxTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8))
      ∧ (1 : ℝ) / 8 ≤ (eventProb de fuel (blockCtx cxTopReq de fuel dim env) dim
          (rowOutputState de fuel (blockCtx cxTopReq de fuel dim env) C pre) pr).re
      ∧ ((∀ v : Nat,
            SProp'.holds de fuel
              { blockCtx cxTopReq de fuel dim env with regs := fun k => Nat.testBit v k } pr →
            recover v = d) →
          ∀ v : Nat,
            SProp'.holds de fuel
              { blockCtx cxTopReq de fuel dim env with regs := fun k => Nat.testBit v k } pr →
            p ∣ N ∧ 1 < p ∧ p < N ∧ p * (recover v - p + 2) = N) := by
  -- ⚠ EIGHT components since 2026-08-30 (`specSat` gained `specCregOf` after `specOutcomesOf`).
  obtain ⟨C, hLowers, -, -, -, -, hMeasuredOutcomesRow, -⟩ :=
    hProgramSatisfiesItsSpec dim env hRequiresHolds
  obtain ⟨pre, pr, h1, h2, h3, h4⟩ :=
    cainxu2026_factors_N_with_probability_at_least_one_eighth de fuel _ dim C
      hMeasuredOutcomesRow recover d N p q hN hd hp hq
  exact ⟨C, pre, pr, hLowers, h1, h2, h3, h4⟩

/-! ## §3.  ⚠⚠⚠ THE HYPOTHESIS IS NOT MET BY A PROGRAM THAT COMPUTES NOTHING.

An implication is only worth its hypothesis.  `specSat` is not a formality that any circuit passes:
the EMPTY program — which `specTriple`, the state column, ACCEPTS on this very block — fails it.
So §1's arrow cannot be discharged by writing `skip`, and the six-conjunct obligation is doing
real work in exactly the place the state column is blind. -/

/-- ★★★★★★★★ **ONE BLOCK, TWO VERDICTS — and §1 consumes the strict one.** -/
theorem the_shor_arrow_is_not_fed_by_the_empty_program
    (F : Nat) (genv : GadgetEnv) (aenv : ArrEnv) (efuel dim : Nat) (env : VarEnv)
    -- ⚠ NEW 2026-09-04.  `Meaning.eventProb` samples the record by band EXTENT now, so the Born
    --   window is `[top, top + max(cb + mx, base2 + my))` and the register has to hold it.  The
    --   block's `requires` bounds `top + mx` and `top + my` and nothing wider, so the fit is
    --   carried.  `TrivialFails.g25_record_band_fits_the_register` says why in full.
    (hwindow : (blockCtx gTopReq gDefs (F + 2) dim env).recBase
        + Nat.max
            (toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
              ((SExpr.var "cb").add (SExpr.var "mx"))))
            (toN (SExpr.evalF gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)
              (FormalRV.Audit.TrivialFails.g25Base2.add (SExpr.var "my")))) ≤ dim)
    (hRequiresHolds : gTopReq.pre gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env)) :
    specTriple gTopReq gDefs (F + 2) (blockCtx gTopReq gDefs (F + 2) dim env) dim Com.cskip
    ∧ ¬ specSat gTopReq gDefs (F + 2) genv aenv Circ.skip efuel :=
  FormalRV.Audit.TrivialFails.the_outcomes_column_is_what_separates_skip_from_the_paper
    F genv aenv efuel dim env hwindow hRequiresHolds

/-! ## §4.  VERIFICATION GATES. -/

#verify_clean FormalRV.Audit.SpecSatShor.satisfying_the_spec_makes_gidney2025_factor_N
#verify_clean FormalRV.Audit.SpecSatShor.satisfying_the_spec_makes_ge2021_factor_N
#verify_clean FormalRV.Audit.SpecSatShor.satisfying_the_spec_makes_cainxu2026_factor_N
#verify_clean FormalRV.Audit.SpecSatShor.the_shor_arrow_is_not_fed_by_the_empty_program


end FormalRV.Audit.SpecSatShor
