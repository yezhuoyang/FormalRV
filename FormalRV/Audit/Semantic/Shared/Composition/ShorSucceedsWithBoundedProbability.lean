/-
Converts parsed outcome rows into numerical Born bounds. Every success statement
in this file assumes `specOutcomesOf`; none proves the circuit's outcome row.
Gidney 2025 declares 1/8. GE2021 and CainXu2026 declare Ekerå's recoverable bound
`Pr[ ehRecoverable(…) ] ≥ 1 - ehTail(ehM, ehL, ehA, ehR0) - 1/2^ehB` (2026-09-28), with the
short logarithm of Ekerå's offset reduction, `p + q = 2(d + 2^ehM + 1)` (ePrint 2017/1122,
App. A.2).

The zero-word lemmas check that the parsed event excludes the trivial record: Gidney 2025's by
its `first word ≠ 0` conjunct, GE2021's and CainXu2026's by the no-short-vector clause of the
recoverable test (`not_recoverable_zero_first_word`).
The factoring wrappers additionally assume classical recovery and a factorization.
-/
import FormalRV.Audit.Semantic.Shared.Composition.AllShorVersionsBornBound
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Adders
import FormalRV.Audit.Gidney2025.Semantic.Composition.FullSemanticCorrectness
import FormalRV.Audit.CainXu2026.Semantic.Readout.Outcomes.HoareReadoutEvent

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.ShorSucceedsWithBoundedProbability

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Audit.Gidney2025.ResourceProof (gTopReq)
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geTopReq geDefs)
open FormalRV.Audit.CainXu2026.ProgramProof (cxTopReq cxDefs)
open FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent (eventRec recBound)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open FormalRV.Shor.EkeraHastad.EkeraHastad (cresid)
open FormalRV.QParamSpec.CorpusShor (shShorReq)
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs gBit_app_value)

/-! ## §1 THE BOUND EVALUATES

⚠ THIS IS THE STEP THAT MAKES THE LANE MEAN ANYTHING.  A Born bound whose right-hand side is an
uninterpreted `SExpr` is compatible with `0 ≤ Pr[…]`. -/

/-- ★ the artifact's `1/8` really is one eighth, at every `de`, `fuel` and ctx — it is a closed
literal quotient, so nothing about the environment can change it. -/
theorem evalF_one_eighth (de : DefEnv) (fuel : Nat) (c : Ctx) :
    (SExpr.evalF de fuel c ((SExpr.lit 1).div (SExpr.lit 8))).re = 1 / 8 := by
  simp only [SExpr.evalF]
  norm_num

/-- ★ **GIDNEY 2025's DECLARED BOUND IS `1/8`** — `rfl` against the parse. -/
theorem g25_bound_is_one_eighth :
    ∃ (pr : SProp'),
      gTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8)) :=
  ⟨_, rfl⟩

/-- ★ **GIDNEY–EKERÅ 2021's DECLARED BOUND IS THE RECOVERABLE BOUND**
`Pr[ ehRecoverable(…) ] ≥ 1 - ehTail(ehM, ehL, ehA, ehR0) - 1/2^ehB` — `rfl` against the parse. -/
theorem ge2021_bound_is_recoverable :
    geTopReq.outcomes = Outcomes.prPred eventRec CmpOp.ge recBound :=
  FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent.outcomes_shapeRec

/-- ★ **CAIN–XU 2026's DECLARED BOUND IS THE SAME RECOVERABLE BOUND**, on the same event. -/
theorem cx_bound_is_recoverable :
    cxTopReq.outcomes = Outcomes.prPred eventRec CmpOp.ge recBound :=
  FormalRV.Audit.CainXu2026.HoareReadoutEvent.outcomes_shape

/-! ## §2 ★★★★★★★★ THE HEADLINE, PER PAPER

The parsed numerical bound is now in the statement.  `hMeasuredOutcomesRow` is the artifact's own `outcomes` row; everything
else is `rfl` off the parse. -/

/-- ★★★★★★★★ **GIDNEY 2025 SUCCEEDS WITH PROBABILITY AT LEAST `1/8`.**

Given the artifact's `outcomes` row, the LOWERED program's output state assigns Born probability at
least `1/8` to the event `Gidney2025.prog` itself names — the Ekerå–Håstad good pair with
nonzero first word. -/
theorem gidney2025_succeeds_with_probability_at_least_one_eighth
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hMeasuredOutcomesRow : specOutcomesOf gTopReq de fuel c dim C) :
    ∃ (pre : Assertion) (pr : SProp'),
      gTopReq.assumes = some pre
      ∧ gTopReq.outcomes = Outcomes.prPred pr CmpOp.ge ((SExpr.lit 1).div (SExpr.lit 8))
      ∧ (1 : ℝ) / 8 ≤ (eventProb de fuel c dim (rowOutputState de fuel c C pre) pr).re := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  have h := specOutcomesOf_born_bound_nil gTopReq de fuel c dim C _ _ _ rfl rfl rfl trivial
    hMeasuredOutcomesRow
  rwa [evalF_one_eighth] at h

/-- Evaluate GE2021's recoverable bound, assuming the outcome row is proved: read at the
program's defines, with `ehM, ehL, ehA, ehR0, ehB` bound to `m, ℓ, A, r, B`, the event has Born
probability at least `1 - ehTail(ℓ, m, A, r) - 1/2^B`. This conversion does not supply a circuit
success proof. -/
theorem ge2021_outcomes_row_implies_recoverable_bound
    (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) (m ℓ A r B : Nat) (h5 : 5 ≤ ℓ + m)
    (hM : c.lookupVar "ehM" = (m : ℂ)) (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hA : c.lookupVar "ehA" = (A : ℂ)) (hR : c.lookupVar "ehR0" = (r : ℂ))
    (hB : c.lookupVar "ehB" = (B : ℂ))
    (hMeasuredOutcomesRow : specOutcomesOf geTopReq geDefs (F + 1) c dim C) :
    ∃ (pre : Assertion),
      geTopReq.assumes = some pre
      ∧ 1 - ehTail ℓ m A r - 1 / 2 ^ B ≤
        (eventProb geDefs (F + 1) c dim (rowOutputState geDefs (F + 1) c C pre) eventRec).re := by
  refine ⟨_, rfl, ?_⟩
  have h := specOutcomesOf_born_bound_nil geTopReq geDefs (F + 1) c dim C _ _ _ rfl rfl
    ge2021_bound_is_recoverable trivial hMeasuredOutcomesRow
  rwa [FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent.recBound_value F c m ℓ A r B h5 hM hL hA
    hR hB] at h

/-- Evaluate Cain–Xu's recoverable bound, assuming the outcome row is proved, as for GE2021.
This conversion does not supply a circuit success proof. -/
theorem cainxu2026_outcomes_row_implies_recoverable_bound
    (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) (m ℓ A r B : Nat) (h5 : 5 ≤ ℓ + m)
    (hM : c.lookupVar "ehM" = (m : ℂ)) (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hA : c.lookupVar "ehA" = (A : ℂ)) (hR : c.lookupVar "ehR0" = (r : ℂ))
    (hB : c.lookupVar "ehB" = (B : ℂ))
    (hMeasuredOutcomesRow : specOutcomesOf cxTopReq cxDefs (F + 1) c dim C) :
    ∃ (pre : Assertion),
      cxTopReq.assumes = some pre
      ∧ 1 - ehTail ℓ m A r - 1 / 2 ^ B ≤
        (eventProb cxDefs (F + 1) c dim (rowOutputState cxDefs (F + 1) c C pre) eventRec).re := by
  refine ⟨_, rfl, ?_⟩
  have h := specOutcomesOf_born_bound_nil cxTopReq cxDefs (F + 1) c dim C _ _ _ rfl rfl
    cx_bound_is_recoverable trivial hMeasuredOutcomesRow
  rwa [FormalRV.Audit.CainXu2026.HoareReadoutEvent.recBound_value F c m ℓ A r B h5 hM hL hA hR
    hB] at h

/-! ## §3 THE EVENT EXCLUDES THE TRIVIAL OUTPUT

⚠⚠ THE DEFECT THIS PINS.  `ehGoodPair(m,l,d,j,k) = bmodAbs(d*j + 2^m*k, 2^(l+m)) ≤ 2^(m-2)` is TRUE
at `j = k = 0`, so BEFORE the 2026-08-29 repair an all-zeros record was a "good pair" and every one
of the three headline bounds held with probability ONE for a program that computes nothing.

★ The repair added a `first word ≠ 0` conjunct.  The three theorems below are `rfl` against the
PARSE, so they certify that the conjunct is in the artifact these headlines actually read — if it
were ever removed, this file would stop compiling. -/

/-- ★★ **GIDNEY 2025's EVENT CARRIES THE `≠ 0` CONJUNCT.** -/
theorem g25_event_excludes_zero_first_word :
    ∃ (l : SProp') (e : SExpr) (bnd : SExpr),
      gTopReq.outcomes
        = Outcomes.prPred (SProp'.and l (SProp'.cmp CmpOp.ne e (SExpr.lit 0))) CmpOp.ge bnd :=
  ⟨_, _, _, rfl⟩

/-- ★★ **GIDNEY–EKERÅ 2021's EVENT IS THE RECOVERABLE TEST** `ehRecoverable(…)` (2026-09-28). -/
theorem ge2021_event_is_the_recoverable_test :
    ∃ bnd : SExpr, geTopReq.outcomes = Outcomes.prPred eventRec CmpOp.ge bnd :=
  ⟨_, ge2021_bound_is_recoverable⟩

/-- ★★ **AND CAIN–XU 2026's.** -/
theorem cx_event_is_the_recoverable_test :
    ∃ bnd : SExpr, cxTopReq.outcomes = Outcomes.prPred eventRec CmpOp.ge bnd :=
  ⟨_, cx_bound_is_recoverable⟩

/-- ★★ **THE RECOVERABLE EVENT EXCLUDES A ZERO FIRST WORD.** At `j = 0` the vector `a = 1` of the
lattice `L_0` has residue `0`, so the no-short-vector clause fails for every `r₀ ≥ 2`: an all-zero
first register is never recoverable. (The RSA-2048 paper points take `r₀ = 2^1006`.) -/
theorem not_recoverable_zero_first_word (ℓ m d A r₀ k : ℕ) (hr : 2 ≤ r₀) :
    ¬ Recoverable ℓ m d A r₀ 0 k := by
  rintro ⟨-, h⟩
  have h1 := h 1 one_pos (by omega)
  simp [cresid] at h1
  omega

/-! ## §4 VANILLA SHOR'S BOUND IS NOT A LITERAL

`Shor.prog`'s block declares `4 / (π²·K(N))`, `K(N)` the largest `k` with `k! ≤ N`, printed as the
count `Σ k < ilog2(N) + 1 . (if (Π i < k + 1 . (i + 1)) ≤ N then 1 else 0)`: an order-finding bound
that decays with `N`, not a constant.  (Until 2026-10-13 it was the textbook
`4·e⁻² / (π²·(log₂ N)⁴)`.)  Pinned here so the contrast with the three papers' bounds is visible,
and so a later reader does not assume every version carries the same number. -/

/-- The bound of `Shor.prog`'s `outcomes` row, as parsed. -/
def vanillaShorBound : SExpr :=
  (SExpr.lit 4).div
    ((SExpr.pi.pow (SExpr.lit 2)).mul
      (SExpr.sum "k" (((SExpr.var "N").ilog2).add (SExpr.lit 1))
        (SExpr.iteCmp CmpOp.le
          (SExpr.prod "i" ((SExpr.var "k").add (SExpr.lit 1)) ((SExpr.var "i").add (SExpr.lit 1)))
          (SExpr.var "N") (SExpr.lit 1) (SExpr.lit 0))))

theorem vanillaShor_bound_is_the_inverse_factorial_expression :
    ∃ (pr : SProp'),
      shShorReq.outcomes = Outcomes.prPred pr CmpOp.ge vanillaShorBound :=
  ⟨_, rfl⟩

/-- ⚠ CONTROL — **THE FOUR VERSIONS DO NOT ALL DECLARE THE SAME BOUND.**  Gidney 2025 says `1/8`;
vanilla Shor says the expression that decays with `N`.  So a reader cannot transfer one headline's
number to another version. -/
theorem the_bounds_are_not_all_equal :
    ((SExpr.lit 1).div (SExpr.lit 8)) ≠ vanillaShorBound := by
  intro h
  unfold vanillaShorBound at h
  injection h with h1 _
  injection h1 with h2
  exact absurd h2 (by decide)





/-! ## §5 ★★★★★★★★ A ZEROS-OUTPUT CIRCUIT PROVABLY FAILS THE EVENT

§3 pins that the `≠ 0` conjunct is IN the parse.  This section shows it BITES: on an all-zero
register the artifact's own first-word expression reads `0`, so the event is FALSE there.  Together
with §2 that means the headline `≥ 1/8` cannot be met by a circuit that computes nothing — the
exact defect `4070f5ab` repaired, now a theorem rather than a comment.

Since 2026-10-11 the first word of Gidney 2025's event is the record band itself,
`c[cb, cb + mx)`, as recorded (finding S14 of docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md: the
event no longer applies `wordRev` to it). The pin and the zero-record theorem below are stated for
that event: a band read of an all-zero register is `0` (`bandRead_zero_regs`). `wordRev_of_zero`
is kept as a fact about the program's `wordRev` define; the event does not use it. -/

/-- ⚠ `evalF`'s `.sum` arm folds over the range COERCED TO `ℂ`, not over the raw `List Nat` — the
elaborator put the cast on the list, not on the binder.  So the vanishing lemma is stated by
MEMBERSHIP, which does not care about the list's shape. -/
theorem foldl_add_zero_of_mem (f : ℂ → ℂ) :
    ∀ (L : List ℂ), (∀ k ∈ L, f k = 0) → ∀ acc : ℂ,
      L.foldl (fun acc k => acc + f k) acc = acc := by
  intro L
  induction L with
  | nil => intro _ acc; rfl
  | cons a t ih =>
      intro h acc
      rw [List.foldl_cons, h a (by simp)]
      simpa using ih (fun k hk => h k (by simp [hk])) acc

/-- a `bandRead`'s fold over an all-zero register never leaves its accumulator. -/
theorem bandFold_zero (g : Nat → Bool) (hg : ∀ w, g w = false) (a stv : Nat) :
    ∀ (n acc : Nat),
      (List.range n).foldl (fun acc j => acc + (if g (a + stv * j) then 2 ^ j else 0)) acc
        = acc := by
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ n ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, hg]
      simp

/-- ★★ **A BAND READS `0` ON AN ALL-ZERO REGISTER** — at either stride arm, so no side condition. -/
theorem bandRead_zero_regs (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hregs : ∀ w, c.regs w = false) (sp : Space) (lo hi st : SExpr) :
    SExpr.evalF de fuel c (SExpr.bandRead sp lo hi st) = ((0 : Nat) : ℂ) := by
  simp only [SExpr.evalF]
  split
  · simp
  · rw [bandFold_zero c.regs hregs _ _ _ 0]


/-- the `wordRev` define, read off the parse. -/
theorem gWordRev_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "wordRev") = some ("wordRev", d)
      ∧ d.params = ["n", "x"]
      ∧ d.body = SExpr.sum "i" (SExpr.var "n")
          ((SExpr.app "bit" [SExpr.var "x", SExpr.var "i"]).mul
            ((SExpr.lit 2).pow (((SExpr.var "n").sub (SExpr.lit 1)).sub (SExpr.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★ **AND `wordRev` OF A ZERO WORD IS `0`.**

`wordRev(n, x) = Σ i < n . bit(x,i) * 2^(n-1-i)`, and at `x = 0` every `bit` vanishes. -/
theorem wordRev_of_zero (F : Nat) (c : Ctx) (N X : SExpr) (nv : Nat)
    (hN : SExpr.evalF gDefs (F + 1) c N = ((nv : Nat) : ℂ))
    (hX : SExpr.evalF gDefs (F + 1) c X = ((0 : Nat) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "wordRev" [N, X]) = 0 := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gWordRev_lookup
  rw [evalF_app_any gDefs (F + 1) c "wordRev" "wordRev" [N, X] d hfind, hparams, hbody]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, hN, hX]
  conv_lhs => rw [SExpr.evalF]
  refine foldl_add_zero_of_mem _ _ (fun k hk => ?_) 0
  simp at hk
  obtain ⟨a, _, rfl⟩ := hk
  conv_lhs => rw [SExpr.evalF]
  have hx : SExpr.evalF gDefs F
      ({ c with vars := [("n", ((nv : Nat) : ℂ)), ("x", ((0 : Nat) : ℂ))] ++ c.vars }.withVar "i"
        ((a : Nat) : ℂ)) (SExpr.var "x") = ((0 : Nat) : ℂ) :=
    valN_var _ _ _ _ _ rfl
  have hi : SExpr.evalF gDefs F
      ({ c with vars := [("n", ((nv : Nat) : ℂ)), ("x", ((0 : Nat) : ℂ))] ++ c.vars }.withVar "i"
        ((a : Nat) : ℂ)) (SExpr.var "i") = ((a : Nat) : ℂ) :=
    valN_var _ _ _ _ _ rfl
  rw [gBit_app_value F _ _ _ 0 a hx hi]
  simp


/-- ★★★★★★★★ **THE ARTIFACT'S EVENT FORCES A NONZERO FIRST WORD.**

Any record satisfying the parsed `outcomes` predicate has `toI` of its first-word expression
nonzero — read straight off the `and`/`≠` structure §3 pinned. -/
theorem event_forces_nonzero_first_word (de : DefEnv) (fuel : Nat) (c : Ctx)
    (l : SProp') (e : SExpr)
    (h : SProp'.holds de fuel c (SProp'.and l (SProp'.cmp CmpOp.ne e (SExpr.lit 0)))) :
    toI (SExpr.evalF de fuel c e) ≠ 0 := by
  have h2 := h.2
  simp only [SProp'.holds, CmpOp.rel, SExpr.evalF] at h2
  simpa [toI] using h2


/-- ★★ **THE ARTIFACT'S FIRST WORD IS A BAND READ** — `rfl` against the parse, so the composite
below is about the predicate `gTopReq` actually carries: the record word as recorded, with no
`wordRev` applied to it (finding S14). -/
theorem g25_first_word_is_a_band_read :
    ∃ (l : SProp') (sp : Space) (lo hi st : SExpr) (bnd : SExpr),
      gTopReq.outcomes = Outcomes.prPred
        (SProp'.and l (SProp'.cmp CmpOp.ne (SExpr.bandRead sp lo hi st) (SExpr.lit 0)))
        CmpOp.ge bnd :=
  ⟨_, _, _, _, _, _, rfl⟩

/-- ★★★★★★★★ **AN ALL-ZERO REGISTER FAILS THE EVENT.**

For any predicate of the artifact's shape — anything `∧ ⟨a band read⟩ ≠ 0` — a register that is
identically `|0⟩` does not satisfy it, at every `define` environment and fuel: the band reads `0`
there (`bandRead_zero_regs`).  With §2 that says the headline `≥ 1/8` is UNREACHABLE for a circuit
that computes nothing.

★ THIS IS THE DEFECT `4070f5ab` REPAIRED, CLOSED AS A THEOREM.  Before the repair the predicate was
just `ehGoodPair(…)`, which is TRUE at `j = k = 0`, so the bound held with probability ONE for the
empty circuit. -/
theorem zeros_record_fails_the_event (de : DefEnv) (fuel : Nat) (c : Ctx) (l : SProp')
    (hregs : ∀ w, c.regs w = false) (sp : Space) (lo hi st : SExpr) :
    ¬ SProp'.holds de fuel c
        (SProp'.and l (SProp'.cmp CmpOp.ne (SExpr.bandRead sp lo hi st) (SExpr.lit 0))) := by
  intro h
  refine event_forces_nonzero_first_word de fuel c l _ h ?_
  rw [bandRead_zero_regs de fuel c hregs sp lo hi st]
  simp [toI]


/-! ## §6 ★★★★★★★★ ALL THREE PAPERS FACTOR `N`, ON ONE ROUTE

`Gidney2025.FullSemanticCorrectness.gidney2025_factors_N` did this for one paper.  GE2021 and
CainXu2026 carry Ekerå's recoverable bound and the short logarithm of his offset reduction,
`d = (p − 1)/2 + (q − 1)/2 − 2^m`, so `p + q = 2(d + 2^m + 1)`. These are conditional conversions
only.

★ WHAT IS ASSUMED, NAMED: `hEH` is Ekerå–Håstad lattice recovery, stated AGAINST THE ARTIFACT'S OWN
PREDICATE — every measured record satisfying the `.prog`'s `outcomes` predicate recovers the short
discrete logarithm `d`.  That is classical post-processing the papers cite rather than prove, and
it is assumed here exactly as they assume it.

The quantum outcome row is an assumption here. Conjunct (1) converts it into a Born bound;
this file does not establish that the actual circuit satisfies the row. -/

/-- Conditional conversion of GE2021's measured event and recovery of Ekerå's short logarithm.
The outcome row and the recovery map remain explicit premises; the factor is read from
`p + q = 2(d + 2^m + 1)`. -/
theorem ge2021_factors_N_of_outcomes_row_and_recovery
    (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) (m ℓ A r B : Nat) (h5 : 5 ≤ ℓ + m)
    (hM : c.lookupVar "ehM" = (m : ℂ)) (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hA : c.lookupVar "ehA" = (A : ℂ)) (hR : c.lookupVar "ehR0" = (r : ℂ))
    (hB : c.lookupVar "ehB" = (B : ℂ))
    (hMeasuredOutcomesRow : specOutcomesOf geTopReq geDefs (F + 1) c dim C)
    (recover : Nat → Nat) (d : Nat) (N p q : Nat)
    (hN : N = p * q) (hd : 2 * (d + 2 ^ m + 1) = p + q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ (pre : Assertion),
      geTopReq.assumes = some pre
      ∧ 1 - ehTail ℓ m A r - 1 / 2 ^ B ≤
        (eventProb geDefs (F + 1) c dim (rowOutputState geDefs (F + 1) c C pre) eventRec).re
      ∧ ((∀ v : Nat,
            SProp'.holds geDefs (F + 1) { c with regs := fun k => Nat.testBit v k } eventRec →
            recover v = d) →
          ∀ v : Nat,
            SProp'.holds geDefs (F + 1) { c with regs := fun k => Nat.testBit v k } eventRec →
            p ∣ N ∧ 1 < p ∧ p < N ∧ p * (2 * (recover v + 2 ^ m + 1) - p) = N) := by
  obtain ⟨pre, hass, hbound⟩ := ge2021_outcomes_row_implies_recoverable_bound F c dim C m ℓ A r
    B h5 hM hL hA hR hB hMeasuredOutcomesRow
  refine ⟨pre, hass, hbound, ?_⟩
  intro hEH v hv
  rw [hEH v hv, hd]
  refine ⟨⟨q, hN⟩, by omega, ?_, ?_⟩
  · nlinarith
  · simp [hN]

#verify_clean ge2021_bound_is_recoverable
#verify_clean ge2021_outcomes_row_implies_recoverable_bound
#verify_clean ge2021_factors_N_of_outcomes_row_and_recovery
#verify_clean not_recoverable_zero_first_word

/-- ★★★★★★★★ **CAIN–XU 2026 FACTORS `N`, WITH PROBABILITY AT LEAST `1 - ehTail - 1/2^B`** — GIVEN
its outcome row and a recovery map; neither is proved here. -/
theorem cainxu2026_factors_N_of_outcomes_row_and_recovery
    (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) (m ℓ A r B : Nat) (h5 : 5 ≤ ℓ + m)
    (hM : c.lookupVar "ehM" = (m : ℂ)) (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hA : c.lookupVar "ehA" = (A : ℂ)) (hR : c.lookupVar "ehR0" = (r : ℂ))
    (hB : c.lookupVar "ehB" = (B : ℂ))
    (hMeasuredOutcomesRow : specOutcomesOf cxTopReq cxDefs (F + 1) c dim C)
    (recover : Nat → Nat) (d : Nat) (N p q : Nat)
    (hN : N = p * q) (hd : 2 * (d + 2 ^ m + 1) = p + q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ (pre : Assertion),
      cxTopReq.assumes = some pre
      ∧ 1 - ehTail ℓ m A r - 1 / 2 ^ B ≤
        (eventProb cxDefs (F + 1) c dim (rowOutputState cxDefs (F + 1) c C pre) eventRec).re
      ∧ ((∀ v : Nat,
            SProp'.holds cxDefs (F + 1) { c with regs := fun k => Nat.testBit v k } eventRec →
            recover v = d) →
          ∀ v : Nat,
            SProp'.holds cxDefs (F + 1) { c with regs := fun k => Nat.testBit v k } eventRec →
            p ∣ N ∧ 1 < p ∧ p < N ∧ p * (2 * (recover v + 2 ^ m + 1) - p) = N) := by
  obtain ⟨pre, hass, hbound⟩ := cainxu2026_outcomes_row_implies_recoverable_bound F c dim C m ℓ A
    r B h5 hM hL hA hR hB hMeasuredOutcomesRow
  refine ⟨pre, hass, hbound, ?_⟩
  intro hEH v hv
  rw [hEH v hv, hd]
  refine ⟨⟨q, hN⟩, by omega, ?_, ?_⟩
  · nlinarith
  · simp [hN]

/-- ⚠ ANTI-VACUITY — **THE RSA SETTING IS INHABITED AND THE FACTOR IS PROPER.**  At
`N = 15 = 3·5`, `m = 1`, `d = (3 − 1)/2 + (5 − 1)/2 − 2 = 1`: `2(d + 2^m + 1) = 8 = 3 + 5`, and the
conclusion's `p ∣ N ∧ 1 < p ∧ p < N` is a real statement about a real factorisation. -/
theorem the_factoring_conclusion_is_inhabited :
    (15 : Nat) = 3 * 5 ∧ 2 * (1 + 2 ^ 1 + 1) = 3 + 5 ∧ 2 ≤ 3 ∧ 2 ≤ 5
      ∧ (3 ∣ 15 ∧ 1 < 3 ∧ 3 < 15 ∧ 3 * (2 * (1 + 2 ^ 1 + 1) - 3) = 15) := by
  refine ⟨rfl, rfl, by omega, by omega, ⟨5, rfl⟩, by omega, by omega, by omega⟩

end FormalRV.Audit.ShorSucceedsWithBoundedProbability
