/-
  FormalRV.Shor.ProgramAdapters.VanillaFactoring
  ──────────────────────────────────────────────
  ★ The frozen program FACTORS `N` — the arc no longer stops at the probability bound.

  ## What was missing

  Every capstone in `Shor/Program/` ends at

      probability_of_success … ≥ κ / (log₂ N)⁴

  i.e. at ORDER FINDING.  Nothing connected `shorProgram` to a factor of `N`.  For an audited
  claim that is the wrong terminus: the paper claim is "factors `N`", the probability bound is
  a lemma on the way there, and the repo already had the missing hop — it was simply never
  applied to the frozen program.

  ## What this module does

  `NumberTheory/ShorFactoringEndToEnd.lean:130` `shor_factoring_succeeds_good_base` is already
  parametric over ANY oracle family satisfying `ModMulImpl`.  So the factoring capstone for the
  frozen program is an INSTANTIATION, not new mathematics:

    * §1 discharges `ModMulImpl` for the AST family, by the same one-`rw` transport
      (`astModMulFamily_eq`) the probability capstone uses;
    * §2 instantiates the end-to-end factoring theorem at it;
    * §3 lifts the statement to the FROZEN PROGRAM, by giving the program's trailing
      `measure_phase` stage its *factoring* reading — the same unitary prefix denotation
      (`DenoteU.denoteU`, reused verbatim), scored by `factorIndicator` instead of `r_found`.
      The `rfl` linking it to `factoringSuccessProb` is the exact analogue of
      `DenoteU.bornPhaseSum_QPE_var_lsb`;
    * §4 is the discharged non-vacuity witness at `N = 15` — a genuinely odd composite, and one
      the pre-repair strict capstone provably could not reach
      (`VanillaRelaxed.strict_capstone_cannot_reach_15`).

  The two scorings are the honest content of the difference: `r_found` asks "did we recover the
  order `r`", `factorIndicator` asks "does the recovered order yield a factor".  They are
  different questions about the same measured distribution, and keeping them as two dictionary
  entries over ONE unitary denotation is what makes that visible.

  Depends on `VanillaRelaxed` for the relaxed regime: at the strict hypotheses this module's
  theorems would be unusable at every odd `N`, i.e. at every `N` worth factoring.
-/
import FormalRV.Shor.ProgramAdapters.VanillaRelaxed
import FormalRV.NumberTheory.ShorFactoringEndToEnd

namespace FormalRV.Shor.ProgramAdapters

open FormalRV.SQIRPort FormalRV.BQAlgo
open FormalRV.NumberTheory.ShorFactoring
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.SpecTransplant
open FormalRV.Shor.ProgramAdapters.Denote
open FormalRV.Shor.ProgramAdapters.DenoteU

/-! ## §1. The AST family is a legal modular multiplier

`ModMulImpl` is the interface `shor_factoring_succeeds_good_base` consumes.  The AST family
satisfies it because it IS the repo's verified family (`astModMulFamily_eq`, one `rw`). -/

/-- **The AST oracle family satisfies `ModMulImpl`**, with the sizing side conditions supplied
by the same `VerifiedCircuitSizing` the relaxed capstone uses. -/
theorem astModMulFamily_MMI (a ainv N bits : Nat)
    (h_sizing : VerifiedCircuitSizing N bits) (hN : 1 < N)
    (h_inv : a * ainv % N = 1) :
    ModMulImpl a N bits (sqir_modmult_rev_anc bits) (astModMulFamily a ainv N bits) := by
  rw [astModMulFamily_eq]
  exact f_modmult_circuit_verified_bits_MMI a ainv N bits
    h_sizing.1 (by omega) h_sizing.2.1 h_sizing.2.2 h_inv

/-! ## §2. The AST family factors `N` -/

/-- **The AST program's oracle family factors `N`.**  For a good base (even order, and
`a^(r/2) ≢ −1`), the whole algorithm — QPE on the AST-built oracle, continued-fraction
post-processing, classical gcd — outputs a nontrivial factor with probability `≥ κ/(log₂N)⁴`,
and such a factor exists.

Proof: §1 plus the EXISTING `shor_factoring_succeeds_good_base`.  No part of either the quantum
analysis or the classical reduction is re-derived. -/
theorem astShorProgram_factors
    (a ainv r N m bits : Nat)
    (h_basic_r : BasicSettingRelaxed a r N m bits)
    (h_sizing : VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1)
    (hN : 1 < N) (hr_even : Even r)
    (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    factoringSuccessProb a N m bits (sqir_modmult_rev_anc bits)
        (astModMulFamily a ainv N bits) ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ ∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N :=
  shor_factoring_succeeds_good_base h_basic_r
    (astModMulFamily_MMI a ainv N bits h_sizing hN h_inv)
    (fun i _ => astModMulFamily_uc_well_typed a ainv N bits h_sizing.1 (by omega)
      h_sizing.2.1 h_sizing.2.2 i)
    hN hr_even hgood

/-! ## §3. Lifting to the FROZEN PROGRAM

The program's trailing `measure_phase` stage gets its *factoring* reading.  Everything before
it — the whole unitary prefix — is `DenoteU.denoteU`, reused verbatim: this is a second scoring
of one denotation, not a second denotation. -/

/-- The factoring analogue of `DenoteU.bornPhaseSum`: score each measured outcome by whether its
continued-fraction-recovered order yields a factor, rather than by whether it equals `r`. -/
noncomputable def factorBornSum (a N m bits anc : Nat)
    (U : BaseUCom (m + (bits + anc))) : ℝ :=
  ∑ x ∈ Finset.range (2 ^ m),
    factorIndicator a N (OF_post a N x m) *
      prob_partial_meas (basis_vector (2 ^ m) x)
        (QState.cast (b := 2 ^ m * 2 ^ bits * 2 ^ anc)
          (by rw [pow_add, pow_add, mul_assoc])
          (uc_eval U (Shor_initial_state m bits anc)))

/-- At `U = QPE_var_lsb …` the factoring Born sum IS the repo's `factoringSuccessProb`.
`rfl` — the exact analogue of `DenoteU.bornPhaseSum_QPE_var_lsb`. -/
theorem factorBornSum_QPE_var_lsb (a N m bits anc : Nat)
    (f : Nat → BaseUCom (bits + anc)) :
    factorBornSum a N m bits anc (QPE_var_lsb m (bits + anc) f)
      = factoringSuccessProb a N m bits anc f := rfl

/-- **The FACTORING denotation of a program.**  Identical to `DenoteU.denoteProbU` except for
the final scoring: same matcher, same measurement split, same unitary denotation `denoteU`.
A program that is not the Shor skeleton denotes `none`, exactly as before. -/
noncomputable def denoteFactorU (cfg : ShorCfg) (p : Circ) : Option ℝ :=
  match matchShorProgram p with
  | none => none
  | some s =>
      match splitMeasure p with
      | none => none
      | some (pre, mv) =>
          if mv = s.mVar then
            match denoteU cfg.env s.mVar s.jVar s.bitsE pre with
            | none => none
            | some U =>
                some (factorBornSum (s.aE.eval cfg.env) (s.NE.eval cfg.env)
                        ((GExpr.var s.mVar).eval cfg.env) (s.bitsE.eval cfg.env)
                        (sqir_modmult_rev_anc (s.bitsE.eval cfg.env)) U)
          else none

/-- The frozen program's factoring denotation is the repo's `factoringSuccessProb` at the AST
oracle family.  `rfl`, by the same chain that gives `DenoteU.denoteProbU_shorProgram`. -/
theorem denoteFactorU_shorProgram (cfg : ShorCfg) :
    denoteFactorU cfg FormalRV.Shor.Program.shorProgram
      = some (factoringSuccessProb cfg.a cfg.N cfg.m cfg.bits
                (sqir_modmult_rev_anc cfg.bits)
                (astModMulFamily cfg.a cfg.ainv cfg.N cfg.bits)) := rfl

/-- **★ CAPSTONE — the FROZEN PROGRAM factors `N`.**

`shorProgram` denotes a factoring-success probability `≥ κ/(log₂N)⁴`, and a nontrivial factor
of `N` exists.  The arc now terminates where the claim does. -/
theorem shorProgram_factors_N (cfg : ShorCfg)
    (h_basic_r : BasicSettingRelaxed cfg.a cfg.r cfg.N cfg.m cfg.bits)
    (h_sizing : VerifiedCircuitSizing cfg.N cfg.bits)
    (h_inv : cfg.a * cfg.ainv % cfg.N = 1)
    (hN : 1 < cfg.N) (hr_even : Even cfg.r)
    (hgood : ¬ (cfg.a : ℤ) ^ (cfg.r / 2) ≡ -1 [ZMOD (cfg.N : ℤ)]) :
    (∃ p : ℝ, denoteFactorU cfg FormalRV.Shor.Program.shorProgram = some p
              ∧ p ≥ κ / (Nat.log2 cfg.N : ℝ) ^ 4)
    ∧ ∃ d : ℕ, d ∣ cfg.N ∧ 1 < d ∧ d < cfg.N := by
  obtain ⟨hprob, hfac⟩ :=
    astShorProgram_factors cfg.a cfg.ainv cfg.r cfg.N cfg.m cfg.bits
      h_basic_r h_sizing h_inv hN hr_even hgood
  exact ⟨⟨_, denoteFactorU_shorProgram cfg, hprob⟩, hfac⟩

/-- The two readings share one unitary denotation: wherever the probability reading is defined,
so is the factoring reading, and vice versa.  Recorded so "a second scoring, not a second
denotation" is machine-checked. -/
theorem denoteFactorU_isSome_iff (cfg : ShorCfg) (p : Circ) :
    (denoteFactorU cfg p).isSome = (denoteProbU cfg p).isSome := by
  unfold denoteFactorU denoteProbU
  cases matchShorProgram p <;> simp
  case some s =>
    cases splitMeasure p <;> simp
    case some pm =>
      by_cases h : pm.2 = s.mVar <;> simp [h]
      cases denoteU cfg.env s.mVar s.jVar s.bitsE pm.1 <;> simp

/-! ## §4. Non-vacuity at `N = 15`

`a = 2` has order `4` mod `15`; `4` is even and `2² = 4 ≢ −1 (mod 15)`, so `2` is a GOOD base
and the good-base hypotheses are discharged, not assumed. -/

/-- `2` is a good base mod `15`: `2^(4/2) = 4 ≢ −1 (mod 15)`. -/
theorem witness15_good : ¬ ((2 : ℤ) ^ (4 / 2) ≡ -1 [ZMOD (15 : ℤ)]) := by
  decide

/-- **★ THE CANARY — the frozen program factors 15, fully discharged.**

No hypotheses: `shorProgram` denotes a factoring-success probability `≥ κ/(log₂15)⁴` and a
nontrivial factor of `15` exists.  The pre-repair strict capstone could not even state this
(`VanillaRelaxed.strict_capstone_cannot_reach_15`). -/
theorem shorProgram_factors_15 :
    (∃ p : ℝ, denoteFactorU witness15 FormalRV.Shor.Program.shorProgram = some p
              ∧ p ≥ κ / (Nat.log2 15 : ℝ) ^ 4)
    ∧ ∃ d : ℕ, d ∣ 15 ∧ 1 < d ∧ d < 15 :=
  shorProgram_factors_N witness15 witness15_basic witness15_sizing witness15_inv
    (by decide) (by decide) witness15_good

end FormalRV.Shor.ProgramAdapters

#verify_clean FormalRV.Shor.ProgramAdapters.astModMulFamily_MMI
#verify_clean FormalRV.Shor.ProgramAdapters.astShorProgram_factors
#verify_clean FormalRV.Shor.ProgramAdapters.factorBornSum_QPE_var_lsb
#verify_clean FormalRV.Shor.ProgramAdapters.denoteFactorU_shorProgram
#verify_clean FormalRV.Shor.ProgramAdapters.shorProgram_factors_N
#verify_clean FormalRV.Shor.ProgramAdapters.denoteFactorU_isSome_iff
#verify_clean FormalRV.Shor.ProgramAdapters.witness15_good
#verify_clean FormalRV.Shor.ProgramAdapters.shorProgram_factors_15
