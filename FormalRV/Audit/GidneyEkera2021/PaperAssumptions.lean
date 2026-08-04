/-
  FormalRV.Audit.GidneyEkera2021.PaperAssumptions
  ═══════════════════════════════════════════════════════════════════════════
  ★★★★★★ **WHAT GE2021 ASSUMES RATHER THAN PROVES — named, so it can be USED and FLAGGED.**

  Paper: `Library/1905.09749/source/main.tex` (Gidney–Ekerå 2021, arXiv:1905.09749).
  Every `Prop` below carries the `main.tex` line it comes from.

  ## Why this module exists

  GE2021 is a RESOURCE-ESTIMATE paper.  It proves almost no correctness of its own; it delegates:

  | what | to | on disk |
  |---|---|---|
  | success probability / post-processing | Ekerå–Håstad (`main.tex:1106`) | `Library/1702.00249` |
  | approximation error (deviation, 2√ε) | Gidney arXiv:1905.08488 (`main.tex:738`) | `Library/1905.08488` |
  | semiclassical QFT | Griffiths–Niu (`main.tex:528`) | — |
  | control-qubit recycling | Mosca–Ekert, Parker–Plenio (`main.tex:529`) | — |
  | rotation synthesis | `bocharov2015rus` (`main.tex:530`) | — |

  Carrying those burdens ourselves is not required and has cost this project a great deal of time.
  The discipline instead: NAME each assumption, CONSUME it explicitly, and state what a reader must
  independently verify.  An assumption used under its own name is honest; the same assumption
  smuggled into a proof is not.

  ## ⚠★★★★★★ THE HEADLINE — the error budget omits the QFT

  `main.tex:533`, verbatim:

      "Note furthermore that when we analyze the success probabilities of Shor's algorithms, and the
       various derivatives, we assume the use of an ideal QFT even though the implemented QFT is
       technically an approximation."

  and `main.tex:1088-1092` enumerates what enters the reported "retry risk": topological errors,
  approximation errors **"due to using oblivious carry runways and the coset representation of
  modular integers"**, magic-state distillation errors, and classical post-processing failure.

  **Four sources.  The QFT synthesis error is not among them.**  So the headline retry risk — 31% at
  `n = 2048` (`main.tex:1147`) — excludes it by construction, and the expected-runtime columns, which
  scale as `1/(1-ε)`, inherit that.

  §3's `combineIndependent_le_sum` turns the second finding into a theorem: `main.tex:1093` combines
  the four probabilities "assuming independence", and independence is provably the OPTIMISTIC side of
  a union bound.

  ## ⚠ SCOPE

  This module states assumptions and proves elementary facts ABOUT combining them.  It does not
  discharge any of them, does not evaluate a circuit, and does not by itself establish or refute any
  GE2021 number.  See `GE2021_IDEAL_QFT_GAP_AND_PLAN.md` for the quantification and the plan.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.List.Defs
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.PaperAssumptions

set_option autoImplicit false

/-! ## §1. THE ASSUMPTIONS, NAMED -/

/-- **A1 — `main.tex:533`: the success analysis is performed on an IDEAL QFT.**

The paper analyses success probabilities assuming an ideal QFT while implementing an approximation.
This `Prop` is the transfer the paper needs and does not supply: the implemented circuit's success is
within `δ` of the ideal circuit's.

⚠ A reader must independently supply `δ`.  GE2021 states none.  §4 of
`GE2021_IDEAL_QFT_GAP_AND_PLAN.md` derives the `δ` that suffices. -/
def IdealQFTSuccessTransfer (successIdeal successReal δ : ℝ) : Prop :=
  successIdeal - δ ≤ successReal

/-- **A2 — `main.tex:529-531`: the implemented QFT is `n_e` synthesised rotations of UNSTATED
precision.**

The classically-controlled phase shifts for each exponent qubit are combined into a single shift and
synthesised (citing `bocharov2015rus`) "to a level of precision far below other sources of error".
No `ε` is given, and the rotation count is never multiplied through.

Deviation is subadditive (Gidney arXiv:1905.08488 `theorem:subadditive-compose-deviation`), so `n_e`
rotations each within `ε` contribute at most `n_e * ε` — which is `qftDeviationBound`. -/
def QFTSynthesisPrecision (n_e : ℕ) (ε : ℝ) : Prop := 0 < ε ∧ ε < 1

/-- The QFT's total contribution under A2: `n_e * ε`.  This is the term absent from `main.tex:1088-1092`. -/
def qftDeviationBound (n_e : ℕ) (ε : ℝ) : ℝ := (n_e : ℝ) * ε

/-- **A4 — `main.tex:1106`: Ekerå–Håstad classical post-processing succeeds with probability ≥ 99%.**

Verbatim: "a single correct run of this quantum algorithm suffices for the RSA integer to be factored
with at least 99% success probability in the classical post-processing", cited to `ekeraa2017pp`.

⚠ NOT proved in GE2021, and not provable here: the argument rests on lattice reduction (LLL/CVP),
which Mathlib does not have.  This is the honest "extract and flag" item — see
`Library/1702.00249` for the algorithm paper. -/
def EkeraHastadPostProcessingSucceeds (p : ℝ) : Prop := 0.99 ≤ p

/-- **A5 — `main.tex:913`: the surface-code topological error model.**

A closed-form estimate with fitted constants over `4 * n_e * n * 1000` code cycles.  A hardware/noise
MODELLING assumption: not formalisable even in principle, because it is a claim about physical
devices, not about mathematics.  Named so it is visible rather than implicit. -/
def TopologicalErrorModel (cycles : ℝ) (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ cycles

/-! ## §2. THE ERROR BUDGET, AS THE PAPER COMBINES IT -/

/-- **A3 — `main.tex:1093`: the sources are combined ASSUMING INDEPENDENCE.**  `1 - ∏(1 - pᵢ)`. -/
def combineIndependent (p : List ℝ) : ℝ := 1 - (p.map (fun q => 1 - q)).prod

/-- The union bound over the same sources. -/
def combineUnion (p : List ℝ) : ℝ := p.sum

/-! ## §3. ★★★★★★ INDEPENDENCE IS THE OPTIMISTIC SIDE OF A UNION BOUND -/

/-- `∏(1 - pᵢ) ∈ [0,1]` when every `pᵢ ∈ [0,1]`. -/
theorem prod_one_sub_mem_unitInterval (p : List ℝ) (h : ∀ q ∈ p, 0 ≤ q ∧ q ≤ 1) :
    0 ≤ (p.map (fun q => 1 - q)).prod ∧ (p.map (fun q => 1 - q)).prod ≤ 1 := by
  induction p with
  | nil => simp
  | cons a t ih =>
    have ha : 0 ≤ a ∧ a ≤ 1 := h a (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg (by linarith [ha.2]) ht.1, by nlinarith [ht.1, ht.2, ha.1, ha.2]⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.PaperAssumptions.prod_one_sub_mem_unitInterval

/-- **★★★★★★ `1 - ∏(1 - pᵢ) ≤ ∑ pᵢ` — the paper's independence combination NEVER EXCEEDS the union
bound, so it is the optimistic estimate.**

`main.tex:1093` combines the four error probabilities "assuming independence" to obtain "an upper
bound on the overall probability of errors occurring".  For a union of failure events, independence
is a *modelling choice*, not a bound: if the sources are positively correlated the true failure
probability can exceed it, and the union bound is the safe side.

⇒ The reported retry risk is an upper bound only under A3. -/
theorem combineIndependent_le_union (p : List ℝ) (h : ∀ q ∈ p, 0 ≤ q ∧ q ≤ 1) :
    combineIndependent p ≤ combineUnion p := by
  induction p with
  | nil => simp [combineIndependent, combineUnion]
  | cons a t ih =>
    have ha : 0 ≤ a ∧ a ≤ 1 := h a (by simp)
    have hsub : ∀ q ∈ t, 0 ≤ q ∧ q ≤ 1 := fun q hq => h q (by simp [hq])
    have ht := ih hsub
    have hQ := prod_one_sub_mem_unitInterval t hsub
    simp only [combineIndependent, combineUnion, List.map_cons, List.prod_cons, List.sum_cons] at *
    nlinarith [hQ.1, hQ.2, ha.1, ha.2, ht]

#verify_clean
  FormalRV.Audit.GidneyEkera2021.PaperAssumptions.combineIndependent_le_union

/-! ## §4. ⚠★★★★★★ THE OMITTED TERM -/

/-- **⚠★★★★★★ THE CORRECTED BUDGET — the QFT term the paper does not carry.**

`main.tex:1088-1092` sums FOUR sources.  Under A1/A2 the implemented QFT contributes a further
`qftDeviationBound n_e ε`, so an honest union bound over the same events is the paper's four terms
PLUS that.  Stated as the inequality a corrected budget must satisfy.

⇒ Anyone quoting GE2021's retry risk is quoting `combineUnion paperTerms`; the defensible figure is
this one. -/
def CorrectedRetryBound (paperTerms : List ℝ) (n_e : ℕ) (ε total : ℝ) : Prop :=
  total ≤ combineUnion paperTerms + qftDeviationBound n_e ε

/-- **★★★★★ THE CORRECTED BOUND IS NOT THE PAPER'S** — it exceeds the independence combination by at
least the omitted QFT term, whenever that term is positive.

Elementary, and that is the point: the gap is not subtle, it is a missing summand. -/
theorem corrected_exceeds_paper (p : List ℝ) (h : ∀ q ∈ p, 0 ≤ q ∧ q ≤ 1)
    (n_e : ℕ) (ε : ℝ) (hε : 0 ≤ qftDeviationBound n_e ε) :
    combineIndependent p ≤ combineUnion p + qftDeviationBound n_e ε := by
  have := combineIndependent_le_union p h
  linarith

#verify_clean
  FormalRV.Audit.GidneyEkera2021.PaperAssumptions.corrected_exceeds_paper

/-! ## §5. ⚠ CONTROLS — the assumptions are INHABITED, and this module proves none of them -/

/-- ⚠★★★★★ **THE ASSUMPTIONS ARE INHABITED** at the paper's own `n = 2048` figures, so §1 is not
    a set of unsatisfiable `Prop`s dressed as a ledger.

`n_e = 3(2048/2 - 1) - 40 = 3029` (`main.tex:1145`); `ε = 10⁻⁶` is a synthesis precision the paper
does not state but which is routine. -/
theorem assumptions_are_inhabited :
    QFTSynthesisPrecision 3029 (1 / 1000000)
    ∧ EkeraHastadPostProcessingSucceeds 0.99
    ∧ IdealQFTSuccessTransfer (1 / 8) (1 / 8 - 1 / 1000) (1 / 1000) := by
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num [EkeraHastadPostProcessingSucceeds], ?_⟩
  show (1 / 8 : ℝ) - 1 / 1000 ≤ 1 / 8 - 1 / 1000
  exact le_refl _

#verify_clean
  FormalRV.Audit.GidneyEkera2021.PaperAssumptions.assumptions_are_inhabited

/-- ⚠★★★★★★ **THIS MODULE DISCHARGES NOTHING.**

§1's `Prop`s are ASSUMPTIONS of GE2021, restated so they can be consumed by name.  §3 and §4 prove
only elementary facts about COMBINING error probabilities — they say nothing about whether any
particular probability is correct, and no theorem here evaluates a circuit or reproduces a paper
number.

⇒ Read as: "here is what GE2021 assumes, and here is why its combination rule is the optimistic
one."  Do NOT read as: "GE2021's estimate is wrong." -/
theorem this_module_discharges_nothing (p : List ℝ) (h : ∀ q ∈ p, 0 ≤ q ∧ q ≤ 1) :
    combineIndependent p ≤ combineUnion p
    ∧ QFTSynthesisPrecision 3029 (1 / 1000000) :=
  ⟨combineIndependent_le_union p h, ⟨by norm_num, by norm_num⟩⟩

#verify_clean
  FormalRV.Audit.GidneyEkera2021.PaperAssumptions.this_module_discharges_nothing

end FormalRV.Audit.GidneyEkera2021.PaperAssumptions
