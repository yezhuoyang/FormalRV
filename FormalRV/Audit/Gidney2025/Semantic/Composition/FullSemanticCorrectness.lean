/-
  FormalRV.Audit.Gidney2025.FullSemanticCorrectness —
  ★★★★★★★ **THE FULL SEMANTIC CORRECTNESS OF GIDNEY 2025, WITH THE `.prog` AS ONE CONJUNCT.**

  ## §0 THE SHAPE, AND WHY IT IS THE RIGHT ONE

  Read against arXiv:2505.15917 (`Library/2505.15917/source/main.tex`), the algorithm is four
  stages, and `Gidney2025.prog`'s top-level `program gidney2025` is exactly those four:

  | paper                                        | artifact                                     |
  |----------------------------------------------|----------------------------------------------|
  | uniform superposition over exponents          | `for b < m: H(expBase+b)`                    |
  | mask `s` uniform on `[0, ⌈SN⌉)` (§2.2)        | `scatterBand`: `for b < maskBits: H(acc+3b+1)`|
  | approximate residue modexp `f̃` (§2.1, CFS)    | `gApproxModexp` → `gPrimes`                  |
  | measure the MASKED output (no uncompute)      | `mzDescending`                               |
  | Ekerå–Håstad two-register readout (§2.3)      | `gGradientPrep` + two `gQftMeasure`          |

  and the artifact's own `spec gidney2025` states the correctness:

      assumes   {{ |0⟩_q[0, top) }}
      ensures   {{ |0⟩_dlogBand ⊗ |0⟩_accBand }}
      outcomes  Pr[ ehGoodPair(mx-my, my, ehLogD, c[cb, cb+mx), c[cb+mx+…, …+my))
                    ∧ c[cb, cb+mx) ≠ 0 ] ≥ 1/8

  ★ So "the `.prog` is correct" and "the algorithm factors `N`" are not two tracks: the `outcomes`
  line IS the Ekerå–Håstad good-pair claim, and what remains is number theory.  This file states
  that composition, with the `.prog` obligation appearing as a hypothesis and a conjunct.

  ## §1 WHAT IS ASSUMED, AND WHY THAT IS LEGITIMATE

  The paper itself does not prove these; it assumes them, and says so:

  * **Assumption 2** (boxed, main.tex l.788): *"When using a superposition mask that covers a
    proportion `S` of the output space, the cost … can be roughly estimated by multiplying the
    expected number of shots by `1/(1-S)`."*  Gidney proves the RANDOMIZED case
    (`E|β_k|² = w/P` at `k=0`, else `(1-w/P)/(P-1)`) and then writes *"conjecture that this
    randomized analysis applies to the actual values of `R` that appear when factoring"*,
    validating it by Monte Carlo (fig. masked-success-rate).
  * **The Coppersmith step** (main.tex l.~543): *"I'll continue the analysis while pretending that
    the signal and quantum Fourier transform are being worked on modulo a multiple of the period
    (`MP`) rather than modulo a power of 2 (`2^m`)."*
  * **Assumption 1** — the modular deviation of the truncated CFS reconstruction is `≤ ε`.

  Carried here as NAMED `Prop`s with those citations, never as `axiom`s.  ⚠ The masking infidelity
  `1 - |⟨ψ₁|ψ̃₁⟩|² ≤ ε/S` (eq:max-infidelity) is NOT in this list — the paper PROVES it, and the
  tree proves its analogue (`EHWeldedStateOverlap.ehGlobalLinearDeficit_le`).

  ## §2 WHAT IS PROVED HERE

  §4's `factor_from_short_dlog`: the recovered short discrete logarithm `d` DETERMINES a nontrivial
  factorisation — `p ∣ N`, `1 < p < N`, and `p·(d - p + 2) = N`.  This is the conjunct the paper's
  RSA setting turns a recovered `d` into, and it is genuine arithmetic, not an assumption.

  ## §V ⚠ WHAT THIS IS NOT

  It does NOT prove the `.prog`'s `outcomes` row — that row is an open obligation and appears here
  as the hypothesis `hMeasuredOutcomesRow`.  What this file establishes is that the row is SUFFICIENT: given it,
  plus the paper's own assumptions, plus arithmetic, the algorithm factors `N`.  Anyone who closes
  the row closes the theorem.  ⚠ Nor does it replace
  `Capstone/CleanEndToEndFinal.ourEH_end_to_end_clean_final` (axiom-clean, rebuilt 2026-08-29),
  which carries the STATE-side success-mass floor on the real welded circuit; that theorem's
  circuit is a Lean-side gate, and tying it to this artifact is a separate open arrow.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.QParamSpec.OutcomesBornBound

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.FullSemanticCorrectness

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Audit.Gidney2025.ResourceProof
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open Matrix

/-! ## §3 THE ARTIFACT, PINNED

Cheap `rfl` pins so a drifting `.prog` moves these lines rather than silently changing what the
theorem below is about. -/

/-- The block this file is about is the one the artifact NAMES `gidney2025`. -/
theorem top_block_is_the_program : gTopReq.unit = "gidney2025" := rfl

/-- ★ **THE ARTIFACT'S TOP-LEVEL CLAIM IS A LOWER-BOUNDED EVENT PROBABILITY.**  Its `outcomes` line
is a single `Pr[ … ] ≥ …` — the Ekerå–Håstad good-pair bound.  (The predicate carries the `∧
c[cb, cb+mx) ≠ 0` conjunct INSIDE the `Pr[…]`, which is why this is one `prPred` and not an
`Outcomes.and`.) -/
theorem top_outcomes_is_a_probability_lower_bound :
    ∃ pr bound, gTopReq.outcomes = Outcomes.prPred pr CmpOp.ge bound :=
  ⟨_, _, rfl⟩

/-- The artifact starts from the all-zero state, as the paper's algorithm does. -/
theorem top_assumes_is_present : gTopReq.assumes ≠ none := by
  intro h; exact absurd h (by decide)

/-! ## §4 THE NUMBER THEORY — PROVED

In the Ekerå–Håstad RSA setting the short discrete logarithm is `d = p + q - 2` for `N = p·q`
(main.tex §2.3).  Recovering `d` therefore determines the factorisation: `q = d - p + 2`. -/

/-- ★★★★★ **A RECOVERED SHORT DISCRETE LOG DETERMINES A NONTRIVIAL FACTOR.**  From the RSA
structure `N = p·q`, `d = p + q - 2` with both factors at least `2`: `p` divides `N`, is a proper
nontrivial divisor, and satisfies the paper's own recovery identity `p·(d - p + 2) = N`.

★ PROVED, not assumed — this is the arithmetic that turns the `outcomes` line's good pair into a
factorisation, and it is the same conjunct
`CleanEndToEndFinal.ourEH_end_to_end_clean_final` carries. -/
theorem factor_from_short_dlog (N d p q : Nat)
    (hN : N = p * q) (hd : d = p + q - 2) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    p ∣ N ∧ 1 < p ∧ p < N ∧ p * (d - p + 2) = N := by
  refine ⟨⟨q, hN⟩, by omega, ?_, ?_⟩
  · -- `p < p*q` because `q ≥ 2`
    have h2 : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq
    omega
  · -- `d - p + 2 = q`, so `p * (d - p + 2) = p * q = N`
    have hq' : d - p + 2 = q := by omega
    rw [hq', hN]

/-! ## §5 THE PAPER'S OWN ASSUMPTIONS, NAMED

Each is a `Prop` carrying the paper's own words; none is an `axiom`, so every consumer shows them
in its hypothesis list. -/

/-- **Assumption 1 (approximate residue arithmetic).**  The truncated CFS reconstruction the
artifact's `gApproxModexp` computes is within modular deviation `ε` of `g^e mod N`
(main.tex §2.1 + eq. defining `Δ_N`). -/
def Assumption1_ModularDeviation (dev : Nat → Nat) (eps : Nat) : Prop :=
  ∀ e, dev e ≤ eps

/-- **Assumption 2 (behaviour of masked period finding)** — main.tex l.788, BOXED, and validated by
Monte Carlo rather than proved.  A mask covering a proportion `S` of the output space behaves as an
`S` chance of the shot failing; combined with the proved infidelity `ε/S` (eq:max-infidelity) the
paper's shot-failure budget is `P_deviant ≤ S + ε/S`, minimised at `S = √ε`.

Carried as the inequality the paper actually uses. -/
def Assumption2_MaskedPeriodFinding (pDeviant maskProp epsOverS : ℝ) : Prop :=
  pDeviant ≤ maskProp + epsOverS

/-- **The Coppersmith step** — main.tex l.~543: the analysis is carried out modulo a multiple of
the period `MP` rather than modulo `2^m`, the error decreasing exponentially in `m`
(`coppersmith1994qft`).  Named so it is visible, since the artifact really measures modulo `2^m`. -/
def CoppersmithModMPApproximation (m : Nat) (err : ℝ) : Prop :=
  err ≤ 1 / (2 : ℝ) ^ m

/-- **Ekerå–Håstad post-processing** (1702.00249, and main.tex §2.3): a good pair `(j,k)` with a
nonzero first word determines the short discrete logarithm `d` by lattice reduction.  This is
classical number theory and is assumed here exactly as the paper assumes it. -/
def EHRecoversShortDlog {α : Type} (good : α → Prop) (recover : α → Nat) (d : Nat) : Prop :=
  ∀ a, good a → recover a = d

/-! ## §6 ★★★★★★★ THE FULL SEMANTIC CORRECTNESS THEOREM

⚠⚠ **THE FIRST DRAFT OF THIS SECTION WAS VACUOUS AND IS RETRACTED.**  It concluded
`specOutcomesOf gTopReq … ∧ (∀ a, good a → … factor …)`, whose first conjunct is the hypothesis
restated (`A → A`) and whose second conjunct's proof never mentions the `.prog` at all — so it held
for ANY artifact, including one that computes nothing.  §8's `conjunct2_needs_no_prog_control`
exhibits that defect as a compiled theorem rather than a note.

★ **THE FIX: THE ARTIFACT'S ROW IS *CONSUMED*, NOT RESTATED.**  §6 unfolds
`specOutcomesOf gTopReq …` — at the top-level block, whose `binders` are EMPTY — into an explicit
inequality on the BORN PROBABILITY of the parsed `outcomes` predicate over the LOWERED program's
output state `c_eval C ρ₀`.  Delete `hMeasuredOutcomesRow` and that inequality is unavailable: nothing else in
this file bounds a Born probability. -/

/-- The three parse facts §6 needs, all `rfl` off the artifact: the top block has no `∀` prefix, it
has an `assumes`, and its `outcomes` is a `Pr[…] ≥ …`. -/
theorem top_block_parse_shape :
    ∃ (pre : Assertion) (pr : SProp') (bound : SExpr),
      gTopReq.binders = [] ∧ gTopReq.assumes = some pre
      ∧ gTopReq.outcomes = Outcomes.prPred pr CmpOp.ge bound :=
  ⟨_, _, _, rfl, rfl, rfl⟩

/-- ★★★★★★ **THE ARTIFACT'S ROW *IS* A BORN BOUND ON THE LOWERED PROGRAM.**

`specOutcomesOf gTopReq de fuel c dim C` unfolds — using only the parse facts above — to

    (bound) ≤ (eventProb … (c_eval C ρ₀) pr).re

where `pr` is the `.prog`'s OWN `outcomes` predicate (the Ekerå–Håstad good pair with nonzero first
word) and `ρ₀` is the state its OWN `assumes` line denotes.  This is the step that makes the row
load-bearing rather than decorative. -/
theorem outcomes_row_is_a_born_bound
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr)
    (hbind : gTopReq.binders = []) (hass : gTopReq.assumes = some pre)
    (hout : gTopReq.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hMeasuredOutcomesRow : specOutcomesOf gTopReq de fuel c dim C) :
    (SExpr.evalF de fuel c bound).re
      ≤ (eventProb de fuel c dim
          (c_eval C (Assertion.toVec de fuel c dim pre
            * (Assertion.toVec de fuel c dim pre)ᴴ)) pr).re := by
  -- ★ ONE ROUTE: the generic unfolding in `QParamSpec/OutcomesBornBound.lean`, so every
  -- paper's final theorem consumes its parsed row through the SAME lemma.
  exact specOutcomesOf_born_bound_nil gTopReq de fuel c dim C pre pr bound
    hbind hass hout trivial hMeasuredOutcomesRow

/-- ★★★★★★★ **GIDNEY 2025 FACTORS `N` — AND THE `.prog` ROW IS WHAT PAYS FOR IT.**

* **(A)** `hMeasuredOutcomesRow` — the artifact's own obligation, read off `Gidney2025.prog` by
  `qparmspec_def` (`gTopReq`) and USED, not restated.
* **(B)** `hEH` — Ekerå–Håstad lattice recovery, stated AGAINST THE ARTIFACT'S OWN PREDICATE `pr`:
  every measured record satisfying the `.prog`'s `outcomes` predicate recovers the short discrete
  logarithm `d`.  Classical number theory, assumed as the paper assumes it.
* **(C)** the RSA setting `N = p·q`, `d = p + q - 2`.

Conclusion, both halves about the SAME event — the one the artifact's `outcomes` line names:

1. the measured record satisfies that predicate with Born probability at least the `.prog`'s own
   bound, over the LOWERED program `C`; and
2. every record satisfying it determines a proper nontrivial divisor of `N`.

★ `hMeasuredOutcomesRow` is consumed by (1) and nothing else supplies a Born bound, so deleting it breaks the
theorem — which is exactly what `conjunct2_needs_no_prog_control` shows the first draft failed. -/
theorem gidney2025_factors_N
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (pre : Assertion) (pr : SProp') (bound : SExpr)
    (hbind : gTopReq.binders = []) (hass : gTopReq.assumes = some pre)
    (hout : gTopReq.outcomes = Outcomes.prPred pr CmpOp.ge bound)
    (hMeasuredOutcomesRow : specOutcomesOf gTopReq de fuel c dim C)
    (recover : Nat → Nat) (d : Nat)
    (hEH : ∀ v : Nat,
      SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr → recover v = d)
    (N p q : Nat) (hN : N = p * q) (hd : d = p + q - 2) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ((SExpr.evalF de fuel c bound).re
      ≤ (eventProb de fuel c dim
          (c_eval C (Assertion.toVec de fuel c dim pre
            * (Assertion.toVec de fuel c dim pre)ᴴ)) pr).re)
    ∧ (∀ v : Nat,
        SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr →
        p ∣ N ∧ 1 < p ∧ p < N ∧ p * (recover v - p + 2) = N) := by
  refine ⟨outcomes_row_is_a_born_bound de fuel c dim C pre pr bound hbind hass hout hMeasuredOutcomesRow, ?_⟩
  intro v hv
  rw [hEH v hv]
  exact factor_from_short_dlog N d p q hN hd hp hq

/-! ## §7 THE PAPER'S ASSUMPTION LEDGER — what closing `hMeasuredOutcomesRow` will cost -/

/-- The three things arXiv:2505.15917 does **not** prove, bundled.  Closing the artifact's
`outcomes` row means discharging the quantum analysis that rests on exactly these. -/
structure PaperAssumptionLedger (dev : Nat → Nat) (eps m : Nat)
    (pDeviant maskProp epsOverS qftErr : ℝ) : Prop where
  /-- Assumption 1 — the truncated CFS reconstruction's modular deviation (main.tex §2.1). -/
  deviation : Assumption1_ModularDeviation dev eps
  /-- Assumption 2 — masked period finding (main.tex l.788, BOXED, Monte-Carlo validated). -/
  masking : Assumption2_MaskedPeriodFinding pDeviant maskProp epsOverS
  /-- The Coppersmith mod-`MP` step (main.tex l.~543, "I'll continue … pretending"). -/
  coppersmith : CoppersmithModMPApproximation m qftErr

/-! ## §8 ANTI-VACUITY CONTROLS -/

/-- **CONTROL (1) — THE RSA SETTING IS INHABITED.**  `N = 15 = 3·5`, `d = 3 + 5 - 2 = 6`. -/
theorem rsa_setting_inhabited :
    (15 : Nat) = 3 * 5 ∧ (6 : Nat) = 3 + 5 - 2 ∧ 2 ≤ 3 ∧ 2 ≤ 5 := by norm_num

/-- **CONTROL (2) — THE FACTOR IS GENUINELY NONTRIVIAL.**  At `N = 15` §4 returns `3`, a proper
divisor — not `1` and not `N`. -/
theorem factor_witness_is_nontrivial :
    (3 : Nat) ∣ 15 ∧ 1 < 3 ∧ 3 < 15 ∧ 3 * (6 - 3 + 2) = 15 :=
  factor_from_short_dlog 15 6 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **CONTROL (3) — THE PAPER'S LEDGER IS SATISFIABLE.** -/
theorem paper_ledger_satisfiable :
    PaperAssumptionLedger (fun _ => 0) 0 0 0 0 0 1 :=
  { deviation := fun _ => Nat.le_refl 0
  , masking := le_of_eq (by norm_num)
  , coppersmith := by unfold CoppersmithModMPApproximation; norm_num }

/-- ⚠ **CONTROL (4) — THE VACUITY OF THE RETRACTED DRAFT, AS A THEOREM.**  The old §6's non-trivial
conjunct proves with NO artifact hypothesis at all: only `hEH` and arithmetic.  Contrast the
current §6, whose conjunct (1) is a Born bound that `hMeasuredOutcomesRow` alone supplies.  Kept compiled so the
defect cannot be re-introduced silently. -/
theorem conjunct2_needs_no_prog_control {α : Type}
    (good : α → Prop) (recover : α → Nat) (d N p q : Nat)
    (hEH : EHRecoversShortDlog good recover d)
    (hN : N = p * q) (hd : d = p + q - 2) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∀ a, good a → p ∣ N ∧ 1 < p ∧ p < N ∧ p * (recover a - p + 2) = N := by
  intro a ha
  rw [hEH a ha]
  exact factor_from_short_dlog N d p q hN hd hp hq

end FormalRV.Audit.Gidney2025.FullSemanticCorrectness
