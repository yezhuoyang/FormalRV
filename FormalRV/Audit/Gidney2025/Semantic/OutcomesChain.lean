import FormalRV.Audit.TrivialCircuitFailsTheOutcomesColumn
import FormalRV.QParamSpec.Hoare.PreparedComposition

/-!
# Outcome proof boundaries and event-width regression checks

This module checks the parsed-call census, the missing `ensures` of `gQftMeasure`, and
the limits of the historical outcome refutation. The repaired event-width reader makes
that refutation's hypotheses unsatisfiable. These regression checks neither refute the
current source outcome nor prove it. The probability link for the complete program is open.

New gadget contracts and the canonical composition path are checked by `Audit.Hoare`.
Prepared-state and measurement helpers retained from the former `HoareChain` module now
live in `QParamSpec/Hoare/PreparedComposition.lean`; public state rules live in `Hoare.lean`.
This file embeds `.prog` bindings and must be re-elaborated when they change.
`scripts/build_hoare.py` refreshes only bindings reachable from `Audit.Hoare`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.OutcomesChain

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
-- ⚠ `eventWidth` is NOT taken from `TrivialFails` any more: since 2026-09-04 it lives with the
--   definition it describes (`Meaning.eventWidth`, opened above), so the window and `eventProb`
--   cannot fall out of step — which is exactly how they DID fall out of step.
open FormalRV.Audit.TrivialFails (g25Pred g25Word1 g25Word2 g25Band1 g25Band2 g25Base2
  g25_outcomes_is_g25Pred g25_cBands_are_mx_and_my)
open FormalRV.Audit.Gidney2025.ResourceProof (gTopReq gDefs)
open FormalRV.Audit.SemanticEnforcement (gTop_binders gTop_assumes)
open FormalRV.Audit.ShorSucceedsWithBoundedProbability
  (bandFold_zero bandRead_zero_regs wordRev_of_zero event_forces_nonzero_first_word
   evalF_one_eighth)
open Matrix

/-! ## §1  THE PROGRAM'S DIRECT CALLEES, BOUND TO THEIR PARSES

⚠ These are the rows a chain would take as HYPOTHESES.  They are `qparmspec_def` bindings — the
elaborator reading `70_Gidney2025.prog` off disk — never hand-built `SpecBlock`s, which is the only
thing that makes a hypothesis bite.

★ THE CENSUS METHOD, so the numbers in §C can be re-run: take every `gadget`/`program` header, its
body up to the next top-level declaration, and every `name(` occurrence in that body naming another
unit; close under reachability from `gidney2025`; intersect with the set of `spec <name>:` headers.
Comment lines are skipped, so a `define` continuation cannot masquerade as a call. -/

qparmspec_def gApproxModexpReq from
  "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gApproxModexp"
qparmspec_def gGradientPrepReq from
  "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gGradientPrep"
qparmspec_def gQftMeasureReq from
  "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gQftMeasure"
qparmspec_def gMzDescendingReq from
  "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "mzDescending"

/-- ★ each block is bound to the unit it names — `rfl` against the parse. -/
theorem callees_name_their_units :
    gApproxModexpReq.unit = "gApproxModexp" ∧ gGradientPrepReq.unit = "gGradientPrep"
      ∧ gQftMeasureReq.unit = "gQftMeasure" ∧ gMzDescendingReq.unit = "mzDescending" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### ⚠⚠ THE TRAP: `gQftMeasure` HAS NO `ensures`, SO ITS `specTriple` IS REFUTABLE. -/

/-- `rfl` against the parse: the block really does omit the line. -/
theorem gQftMeasure_has_no_ensures : gQftMeasureReq.ensures = none := rfl

/-- …and it DOES carry an `assumes`, so the omission is a genuine `False`, not an ill-formed row. -/
theorem gQftMeasure_has_an_assumes : ∃ a : Assertion, gQftMeasureReq.assumes = some a := ⟨_, rfl⟩

/-- ★ `gQftMeasure` opens with TWO binders, `∀ x < 2^w . ∀ r < 2^w` — `rfl` against the parse. -/
theorem gQftMeasure_binders :
    gQftMeasureReq.binders =
      [("x", some ((SExpr.lit 2).pow (SExpr.var "w"))),
       ("r", some ((SExpr.lit 2).pow (SExpr.var "w")))] := rfl

/-- ★★★★★ **`gQftMeasure`'s STATE ROW IS FALSE.**

`specTriple`'s default for a missing `ensures` is `False` (§7's inverted default in
`QParamMeaning`), and the block's binder prefix quantifies over a range that is non-empty as soon
as `2^w` evaluates above zero — which it does at every environment where `w` is a natural number.

⇒ **`specTriple gQftMeasureReq …` MUST NOT APPEAR AS A CHAIN HYPOTHESIS**: a theorem that took it
would be vacuous.  The `outcomes` row is the only column of this block a caller may cite, and §4
cites exactly that. -/
theorem gQftMeasure_state_row_is_refutable
    (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hx : 0 < toN (SExpr.evalF de fuel c ((SExpr.lit 2).pow (SExpr.var "w"))))
    (hr : 0 < toN (SExpr.evalF de fuel (c.withVar "x" ((0 : Nat) : ℂ))
            ((SExpr.lit 2).pow (SExpr.var "w")))) :
    ¬ specTriple gQftMeasureReq de fuel c dim C := by
  intro h
  simp only [specTriple, gQftMeasure_binders, underBinders, gQftMeasure_has_no_ensures] at h
  exact h 0 hx 0 hr

/-! ## §2  THE BORN WINDOW — GENERIC, AND IT COVERS ALL THREE PAPERS

⚠ Nothing in this section mentions Gidney 2025.  The content is: **`eventProb` can only ever see
record slots below its own window width**, so a `Pr[ … ]` predicate whose bands are based at or
above that width reads a constant `0`.

★ NO DUPLICATE RULES.  Both lemmas GENERALISE a shipped one and each is pinned by re-deriving the
shipped statement as an instance (`bandFold_zero_is_an_instance`,
`bandRead_zero_regs_is_an_instance`), so this is a widening, not a sibling. -/

/-- ★ generalises `ShorSucceedsWithBoundedProbability.bandFold_zero`: only the slots the fold
actually visits need be clear, not the whole register. -/
theorem bandFold_zeroOn (g : Nat → Bool) (a stv : Nat) :
    ∀ (n : Nat), (∀ j, j < n → g (a + stv * j) = false) → ∀ acc : Nat,
      (List.range n).foldl (fun acc j => acc + (if g (a + stv * j) then 2 ^ j else 0)) acc
        = acc := by
  intro n
  induction n with
  | zero => intro _ acc; rfl
  | succ n ih =>
      intro h acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]
      simp

/-- ★ PIN: the shipped `bandFold_zero` is the `∀ w` instance of the above. -/
theorem bandFold_zero_is_an_instance (g : Nat → Bool) (hg : ∀ w, g w = false)
    (a stv n acc : Nat) :
    (List.range n).foldl (fun acc j => acc + (if g (a + stv * j) then 2 ^ j else 0)) acc = acc :=
  bandFold_zeroOn g a stv n (fun j _ => hg _) acc

/-- ★★ **A BAND BASED AT OR ABOVE `B` READS `0` WHEN THE REGISTER IS CLEAR FROM `B` UP.**
Generalises `bandRead_zero_regs`, which is the `B = 0` corner. -/
theorem bandRead_zero_above (de : DefEnv) (fuel : Nat) (c : Ctx) (B : Nat)
    (hz : ∀ w, B ≤ w → c.regs w = false) (sp : Space) (lo hi st : SExpr)
    (hlo : B ≤ toN (SExpr.evalF de fuel c lo)) :
    SExpr.evalF de fuel c (SExpr.bandRead sp lo hi st) = ((0 : Nat) : ℂ) := by
  simp only [SExpr.evalF]
  split
  · simp
  · rw [bandFold_zeroOn c.regs _ _ _
      (fun j _ => hz _ (Nat.le_trans hlo (Nat.le_add_right _ _))) 0]

/-- ★ PIN: `bandRead_zero_regs` is the `B = 0` instance. -/
theorem bandRead_zero_regs_is_an_instance (de : DefEnv) (fuel : Nat) (c : Ctx)
    (hregs : ∀ w, c.regs w = false) (sp : Space) (lo hi st : SExpr) :
    SExpr.evalF de fuel c (SExpr.bandRead sp lo hi st) = ((0 : Nat) : ℂ) :=
  bandRead_zero_above de fuel c 0 (fun w _ => hregs w) sp lo hi st (Nat.zero_le _)

/-- ★★ **THE SUMMATION VARIABLE HAS NO BITS AT OR ABOVE THE WINDOW.**  This is the whole of the
defect: `eventProb` ranges `v` over `[0, 2^w)`, so `v` is silent on every slot index `≥ w`. -/
theorem testBit_false_above (v W B : Nat) (hv : v < 2 ^ W) (hWB : W ≤ B) :
    ∀ w, B ≤ w → Nat.testBit v w = false := by
  intro w hw
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (Nat.le_trans hWB hw)))

/-- ★ a `.var` read ignores `regs`, so a band base evaluates the same before and after
`eventProb` installs a reading. -/
theorem evalF_var_regs_blind (de : DefEnv) (fuel : Nat) (c : Ctx) (f : Nat → Bool) (s : String) :
    SExpr.evalF de fuel { c with regs := f } (SExpr.var s)
      = SExpr.evalF de fuel c (SExpr.var s) := by
  simp only [SExpr.evalF, Ctx.lookupVar]

open Classical in
/-- ★★★★★ **AN EVENT NO READING SATISFIES HAS PROBABILITY `0`** — for EVERY state, so this says
nothing about any circuit.  ⚠ Strictly weaker in hypothesis and stronger in conclusion than
`TrivialFails.eventProb_zeros_eq_zero`, which needs the state to be the all-`|0⟩` one and a wire
bound; here the state is arbitrary because no term of the sum is ever reached. -/
theorem eventProb_of_rejecting_predicate (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (rho : DensityMat dim) (pr : SProp')
    (hfail : ∀ v, v < 2 ^ eventWidth de fuel c pr →
      ¬ SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr) :
    eventProb de fuel c dim rho pr = 0 :=
  -- ⚠ 2026-09-04: NO SECOND PROOF.  The argument used to be written out here AND in
  --   `CainXu2026/Semantic/OutcomesChain.lean`; it now lives once, beside `eventProb` itself, and
  --   this declaration is its instance at the window `eventProb` uses.
  Meaning.eventProbAtWidth_eq_zero_of_no_witness de fuel c dim rho pr (eventWidth de fuel c pr)
    hfail

/-- ★ the two callees whose `outcomes` line is `none` — so their `outcomes` column is vacuous and
only their `specTriple` is worth citing.  `rfl` against the parse. -/
theorem callee_outcomes_are_none :
    gApproxModexpReq.outcomes = Outcomes.none ∧ gGradientPrepReq.outcomes = Outcomes.none :=
  ⟨rfl, rfl⟩

/-- ★ and the three callees that DO carry a state column really carry one. -/
theorem callee_ensures_exist :
    (∃ e, gApproxModexpReq.ensures = some e) ∧ (∃ e, gGradientPrepReq.ensures = some e)
      ∧ (∃ e, gMzDescendingReq.ensures = some e) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

open Classical in
/-- ★★★★★ **THE SEMANTICS, EXHIBITED** — `rfl`, so this is `eventProb`'s definition and not a
paraphrase of it.  Two things are visible and both matter:

* the WIRES measured are `[c.recBase, c.recBase + eventWidth)` — the window never moves, whatever
  base the predicate's bands name;
* the predicate is evaluated with `regs := Nat.testBit v`, so a band `c[lo, hi)` inside it reads
  BIT `lo + j` OF `v`, i.e. `lo` is a SLOT index into that window and nothing adds `recBase`.

⚠⚠ **AND THE SISTER ARM READS THE SAME TEXT DIFFERENTLY.**  `Outcomes.prCmp` — the
`Pr[ c[lo,hi) = e ] = p` shape — does NOT go through `eventProb` at all; `outcomesHolds` sends it
straight to `bandReadsProb dim (band.wires …)`, and `Band.wires` IS `rbase + lo + j`.  Which arm a
line lands in is decided by SYNTAX (`QParamParser.lean:674-680`: an event that starts with `c[` and
contains `=` becomes `prCmp`, everything else `prPred`).  So

  * `mzDescending`'s and `gQftMeasure`'s `Pr[ c[cb, cb+w) = … ]` are `prCmp` — `cb` is a WIRE
    offset, which is what those blocks mean;
  * every top-level `Pr[ ehGoodPair(…) ∧ … ]` is `prPred` — and there `cb` is read as a SLOT.

★ THIS IS WHY VANILLA SHOR CLOSED AND THE THREE PAPERS DID NOT.  `50_Shor.prog`'s `prPred` names
`c[0, m)`; base `0` is the one base at which the two readings agree, so
`Audit/Vanilla/ChainOutcomes.lean` could decode it.  The three paper blocks name `cb + …` /
`measLaChain(…) + …` and cannot be decoded at all.

⚠ Repairing that is a READER question and is not this file's business; §3 only records what the
current reader makes of the current artifact. -/
theorem eventProb_reads_only_the_first_window_wires (de : DefEnv) (fuel : Nat) (c : Ctx)
    (dim : Nat) (rho : DensityMat dim) (pr : SProp') :
    eventProb de fuel c dim rho pr
      = ((List.range (2 ^ eventWidth de fuel c pr)).map (fun v =>
          if SProp'.holds de fuel { c with regs := fun k => Nat.testBit v k } pr
          then bandReadsProb dim
            ((List.range (eventWidth de fuel c pr)).map (fun j => c.recBase + j)) v rho
          else 0)).sum := rfl

/-! ## §3  THE OBSTRUCTION, AT `70_Gidney2025.prog`'s TOP-LEVEL BLOCK

Everything here is `rfl`-pinned to the parse through `TrivialFails.g25Pred` /
`g25_outcomes_is_g25Pred`, so the artifact's own `outcomes` text is what is being refuted. -/

/-- ★ the block's `requires` is a CONJUNCTION, not an implication, so `specOutcomesOf`'s guard is
`tt` and the column is claimed UNCONDITIONALLY.  `rfl` against the parse. -/
theorem g25_guard_is_tt : gTopReq.requires.guard = SProp'.tt := rfl

/-- ★★★★ **THE ARTIFACT'S EVENT PREDICATE REJECTS EVERY READING THE BORN SUM RANGES OVER**, once
the band base `cb` sits at or above the window width.

The `∧ wordRev(mx, c[cb, cb+mx)) ≠ 0` conjunct is what fails: the band reads `0`, `wordRev` of `0`
is `0`, and `0 ≠ 0` is false. -/
theorem g25Pred_fails_above (F : Nat) (c : Ctx) (cbv mxv : Nat)
    (hz : ∀ w, cbv ≤ w → c.regs w = false)
    (hcb : cbv ≤ toN (SExpr.evalF gDefs (F + 1) c (SExpr.var "cb")))
    (hmx : SExpr.evalF gDefs (F + 1) c (SExpr.var "mx") = ((mxv : Nat) : ℂ)) :
    ¬ SProp'.holds gDefs (F + 2) c g25Pred := by
  intro h
  refine event_forces_nonzero_first_word gDefs (F + 2) c _ g25Word1 h ?_
  rw [g25Word1,
    wordRev_of_zero F c (SExpr.var "mx") g25Band1 mxv hmx
      (bandRead_zero_above gDefs (F + 1) c cbv hz Space.c (SExpr.var "cb")
        ((SExpr.var "cb").add (SExpr.var "mx")) (SExpr.lit 1) hcb)]
  simp [toI]

open Classical in
/-- ★★★★★★ **THE EVENT PROBABILITY IS `0`, FOR EVERY STATE.**  No circuit appears. -/
theorem g25_eventProb_is_zero (F : Nat) (c : Ctx) (dim : Nat) (rho : DensityMat dim)
    (cbv mxv : Nat)
    (hwin : eventWidth gDefs (F + 2) c g25Pred ≤ cbv)
    (hcb : cbv ≤ toN (SExpr.evalF gDefs (F + 1) c (SExpr.var "cb")))
    (hmx : SExpr.evalF gDefs (F + 1) c (SExpr.var "mx") = ((mxv : Nat) : ℂ)) :
    eventProb gDefs (F + 2) c dim rho g25Pred = 0 := by
  refine eventProb_of_rejecting_predicate gDefs (F + 2) c dim rho g25Pred (fun v hv => ?_)
  exact g25Pred_fails_above F { c with regs := fun k => Nat.testBit v k } cbv mxv
    (fun w hw => testBit_false_above v (eventWidth gDefs (F + 2) c g25Pred) cbv hv hwin w hw)
    (by rw [evalF_var_regs_blind]; exact hcb)
    (by rw [evalF_var_regs_blind]; exact hmx)

/-- ★★★★★★★★ **THE TOP `outcomes` ROW OF `70_Gidney2025.prog` IS FALSE — FOR EVERY CIRCUIT.**

⚠ There is NO hypothesis about `C`, about the program's lowering, or about any gadget.  The three
hypotheses are about the CONTEXT only, and they say exactly one thing: the record window the Born
read scans (`max(mx, my)` slots, wide) does not reach the band base `cb` the `outcomes` line names.
The artifact's own `requires` column WRITES that base as `cb = top + P*(…) + … + f + 1` with
`1 ≤ f`, i.e. strictly above `top`, and `mx < m ≤ top` follows from the same column — so this is
the situation the block itself prescribes, not a pathological corner. -/
theorem g25_top_outcomes_is_refuted (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (cbv mxv : Nat)
    (hwin : eventWidth gDefs (F + 2) c g25Pred ≤ cbv)
    (hcb : cbv ≤ toN (SExpr.evalF gDefs (F + 1) c (SExpr.var "cb")))
    (hmx : SExpr.evalF gDefs (F + 1) c (SExpr.var "mx") = ((mxv : Nat) : ℂ)) :
    ¬ specOutcomesOf gTopReq gDefs (F + 2) c dim C := by
  intro h
  -- ★ the three parse pins are taken as LOCAL FACTS so the dependency closure of this theorem
  --   really contains them; `simp only` would otherwise discharge each `rfl` definitionally and
  --   `#deps_of` would report the parse as uncited.
  have hbind := gTop_binders
  have hass := gTop_assumes
  have hout := g25_outcomes_is_g25Pred
  simp only [specOutcomesOf, hbind, underBinders, hass] at h
  have h2 := h (by rw [g25_guard_is_tt]; trivial)
  simp only [specOutcomes, hout, outcomesHolds,
    g25_eventProb_is_zero F c dim _ cbv mxv hwin hcb hmx] at h2
  rw [Complex.zero_re, evalF_one_eighth gDefs (F + 2) c] at h2
  exact absurd h2 (not_le.mpr (by norm_num))

/-- ★★★★★★ **CONTRAPOSITIVE — A PROOF OF THE ROW WOULD FORCE THE BAND BASE INSIDE THE WINDOW.**

Read this against the artifact: `cb` would have to be STRICTLY BELOW `max(mx, my)`, while the
block's own `requires` sets `cb = top + …`.  So the row is satisfiable only where the `requires`
column fails — the two columns of the same block contradict each other. -/
theorem g25_row_forces_the_band_base_below_the_window
    (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) (cbv mxv : Nat)
    (hcb : cbv ≤ toN (SExpr.evalF gDefs (F + 1) c (SExpr.var "cb")))
    (hmx : SExpr.evalF gDefs (F + 1) c (SExpr.var "mx") = ((mxv : Nat) : ℂ))
    (hrow : specOutcomesOf gTopReq gDefs (F + 2) c dim C) :
    cbv < eventWidth gDefs (F + 2) c g25Pred := by
  by_contra hle
  exact g25_top_outcomes_is_refuted F c dim C cbv mxv (Nat.le_of_not_lt hle) hcb hmx hrow

/-! ### §3-fix  ★★★★★★★★ **AND AFTER THE 2026-09-04 REPAIR THE REFUTATION CANNOT FIRE AT ALL.**

`Meaning.eventWidth` was the maximum band WIDTH (`hi - lo`) and is now the maximum band EXTENT
(`hi`).  §3's refutation needs `eventWidth ≤ cbv ≤ cb` — the window must STOP BELOW the base of a
band the predicate itself names.  Under the extent reading the window reaches that band's TOP,
`cb + mx`, which is strictly above `cb` whenever `0 < mx`; so the two hypotheses are contradictory
and `g25_top_outcomes_is_refuted` is vacuous.

⚠ THE REFUTATION WAS NOT WRONG.  It measured the READER, correctly, and is what forced the reader
to be repaired.  Both are kept side by side so the measurement and its resolution stay together. -/

/-- ⚠⚠⚠★★★★★★★★ **§3's HYPOTHESES ARE UNSATISFIABLE.**

`hwin` and `hcb` say the sampled window stops at or below `cb`, the base of the first word the
`outcomes` line reads.  With the window measured by EXTENT that contradicts `0 < mx`.

★ Nothing about `70_Gidney2025.prog` changed: it names the same two words at the same offsets, and
`g25_cBands_are_mx_and_my` is still the census of them.  What changed is where `eventProb` looks.

⚠ `hcbn` (that `cb` READS AS A NATURAL NUMBER) is not an extra assumption at any real context:
`Meaning.blockCtx_var_value_is_a_nat` proves it for every `blockCtx`, which is where the row is
evaluated.  `hmxpos` is the block's own `0 < mx`. -/
theorem g25_refutation_hypotheses_are_unsatisfiable (F : Nat) (c : Ctx) (cbv mxv cbn : Nat)
    (hcbn : SExpr.evalF gDefs (F + 1) c (SExpr.var "cb") = ((cbn : Nat) : ℂ))
    (hmx : SExpr.evalF gDefs (F + 1) c (SExpr.var "mx") = ((mxv : Nat) : ℂ))
    (hmxpos : 0 < mxv)
    (hwin : eventWidth gDefs (F + 2) c g25Pred ≤ cbv)
    (hcb : cbv ≤ toN (SExpr.evalF gDefs (F + 1) c (SExpr.var "cb"))) :
    False := by
  -- (1) a `.var` read ignores the fuel, so §3's `F + 1` readings are the window's `F + 2` ones.
  have hcbn' : SExpr.evalF gDefs (F + 2) c (SExpr.var "cb") = ((cbn : Nat) : ℂ) := by
    simp only [SExpr.evalF] at hcbn ⊢; exact hcbn
  have hmx' : SExpr.evalF gDefs (F + 2) c (SExpr.var "mx") = ((mxv : Nat) : ℂ) := by
    simp only [SExpr.evalF] at hmx ⊢; exact hmx
  have hcbv : toN (SExpr.evalF gDefs (F + 1) c (SExpr.var "cb")) = cbn := by
    rw [hcbn]; simp only [toN, toI_natCast, Int.toNat_natCast]
  -- (2) the first word's TOP is `cb + mx` …
  have htop : toN (SExpr.evalF gDefs (F + 2) c ((SExpr.var "cb").add (SExpr.var "mx")))
      = cbn + mxv := by
    have hadd : SExpr.evalF gDefs (F + 2) c ((SExpr.var "cb").add (SExpr.var "mx"))
        = (((cbn + mxv : Nat)) : ℂ) := by
      conv_lhs => rw [SExpr.evalF]
      rw [hcbn', hmx']; push_cast; ring
    rw [hadd]; simp only [toN, toI_natCast, Int.toNat_natCast]
  -- (3) … and the window reaches it, because the band is one of the predicate's own.
  have hmem : ((SExpr.var "cb"), (SExpr.var "cb").add (SExpr.var "mx")) ∈ g25Pred.cBands := by
    rw [g25_cBands_are_mx_and_my]; simp
  have hle : toN (SExpr.evalF gDefs (F + 2) c ((SExpr.var "cb").add (SExpr.var "mx")))
      ≤ eventWidth gDefs (F + 2) c g25Pred :=
    Meaning.le_eventWidth_of_mem gDefs (F + 2) c g25Pred
      ((SExpr.var "cb"), (SExpr.var "cb").add (SExpr.var "mx")) hmem
  omega

/-! ## §4  THE TOP THEOREM, IN THE SHAPE THAT WAS ASKED FOR

The task was: *the gadget rows as explicit HYPOTHESES, concluding `specOutcomesOf gTopReq …`*.
That implication is written out below, as `hchain`, over the FOUR direct callees' parsed rows —
and the theorem says what §3 forces: **the implication and its own hypotheses cannot both hold.**

★ WHICH COLUMN OF EACH CALLEE IS CITED, and why:

| callee | column cited | why not the other |
|---|---|---|
| `gApproxModexp` | `specTriple` | its `outcomes` is `none`, hence `True` |
| `mzDescending` | `specTriple` and `specOutcomesOf` | it has both, and the record half is the point |
| `gGradientPrep` | `specTriple` | its `outcomes` is `none` |
| `gQftMeasure` | `specOutcomesOf` ONLY | its `specTriple` is FALSE — §1's trap |

⚠ The rows are stated at INDEPENDENT contexts and circuits (`cme`, `Cme`, …) because that is what
an assembly would instantiate them at: each callee is entered at its own argument binding, and
`@ id()` placement means each lowers to its own `BaseCom dim`.  Nothing here fixes them, so the
theorem covers every assembly, not one.

⚠⚠ THE HYPOTHESES ARE NOT USED IN THE PROOF, AND THAT IS THE CONTENT.  §3 refutes the conclusion
with no reference to any gadget, so no strengthening of the gadget rows can rescue the arrow. -/
theorem the_chain_would_refute_the_gadget_rows
    (F fu : Nat) (c cme cmz cgp cq1 cq2 : Ctx) (dim : Nat)
    (C Cme Cmz Cgp Cq1 Cq2 : BaseCom dim) (cbv mxv : Nat)
    (hwin : eventWidth gDefs (F + 2) c g25Pred ≤ cbv)
    (hcb : cbv ≤ toN (SExpr.evalF gDefs (F + 1) c (SExpr.var "cb")))
    (hmx : SExpr.evalF gDefs (F + 1) c (SExpr.var "mx") = ((mxv : Nat) : ℂ))
    (hchain :
      specTriple gApproxModexpReq gDefs fu cme dim Cme →
      specTriple gMzDescendingReq gDefs fu cmz dim Cmz →
      specOutcomesOf gMzDescendingReq gDefs fu cmz dim Cmz →
      specTriple gGradientPrepReq gDefs fu cgp dim Cgp →
      specOutcomesOf gQftMeasureReq gDefs fu cq1 dim Cq1 →
      specOutcomesOf gQftMeasureReq gDefs fu cq2 dim Cq2 →
      specOutcomesOf gTopReq gDefs (F + 2) c dim C) :
    ¬ (specTriple gApproxModexpReq gDefs fu cme dim Cme
        ∧ specTriple gMzDescendingReq gDefs fu cmz dim Cmz
        ∧ specOutcomesOf gMzDescendingReq gDefs fu cmz dim Cmz
        ∧ specTriple gGradientPrepReq gDefs fu cgp dim Cgp
        ∧ specOutcomesOf gQftMeasureReq gDefs fu cq1 dim Cq1
        ∧ specOutcomesOf gQftMeasureReq gDefs fu cq2 dim Cq2) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  exact g25_top_outcomes_is_refuted F c dim C cbv mxv hwin hcb hmx
    (hchain h1 h2 h3 h4 h5 h6)


/-! ## §5  CONTROLS — THE REFUTATION IS NOT VACUOUS, AND ITS HYPOTHESES ARE NOT FREE

⚠ A refutation whose hypotheses no context satisfies would prove nothing.  §5 exhibits a
CONCRETE, non-degenerate layout — a three-bit first word, a one-bit second word, a two-bit
gradient register, and a record band based at slot `8` — at which all three hypotheses hold, so
`g25_top_outcomes_is_refuted` really does fire.  The last theorem shows the window hypothesis
DISCRIMINATES: at that same layout the window is `3`, so the refutation could NOT be applied with
`cbv = 0` — i.e. it depends on the artifact writing a record WIRE where a record SLOT belongs, and
would not fire against a repaired `outcomes` line. -/

/-- the control layout.  `cb = 8` is the shape the artifact's own `requires` prescribes — a record
base strictly above the data register — with everything else as small as the block admits. -/
noncomputable def probeCtx : Ctx :=
  { vars := [("cb", ((8 : Nat) : ℂ)), ("mx", ((3 : Nat) : ℂ)), ("my", ((1 : Nat) : ℂ)),
             ("gradBits", ((2 : Nat) : ℂ))] }

theorem probe_cb (F : Nat) :
    SExpr.evalF gDefs F probeCtx (SExpr.var "cb") = ((8 : Nat) : ℂ) := by
  simp [SExpr.evalF, Ctx.lookupVar, probeCtx]

theorem probe_mx (F : Nat) :
    SExpr.evalF gDefs F probeCtx (SExpr.var "mx") = ((3 : Nat) : ℂ) := by
  simp [SExpr.evalF, Ctx.lookupVar, probeCtx]

theorem probe_my (F : Nat) :
    SExpr.evalF gDefs F probeCtx (SExpr.var "my") = ((1 : Nat) : ℂ) := by
  simp [SExpr.evalF, Ctx.lookupVar, probeCtx]

theorem probe_gradBits (F : Nat) :
    SExpr.evalF gDefs F probeCtx (SExpr.var "gradBits") = ((2 : Nat) : ℂ) := by
  simp [SExpr.evalF, Ctx.lookupVar, probeCtx]

theorem probe_one (F : Nat) :
    SExpr.evalF gDefs F probeCtx (SExpr.lit 1) = ((1 : Nat) : ℂ) := by
  simp [SExpr.evalF]

/-- ★ **THE WINDOW AT THE CONTROL LAYOUT IS `14`** — the larger band EXTENT, `base2 + my = 14`,
computed off the artifact's own `cBands` rather than assumed.

⚠⚠ **IT WAS `3` UNTIL 2026-09-04**, when `Meaning.eventWidth` still measured the widest BAND
(`max(mx, my) = max(3, 1)`) instead of the furthest SLOT.  That is the whole defect, in one
number: the predicate reads slots `8..10` and `13`, and the old window stopped at slot `2`. -/
theorem probe_eventWidth (F : Nat) : eventWidth gDefs F probeCtx g25Pred = 14 := by
  have hb1 : toN (SExpr.evalF gDefs F probeCtx ((SExpr.var "cb").add (SExpr.var "mx"))) = 11 := by
    simp [SExpr.evalF, Ctx.lookupVar, probeCtx, toN, toI] <;> decide
  have hb2h : toN (SExpr.evalF gDefs F probeCtx (g25Base2.add (SExpr.var "my"))) = 14 := by
    simp [SExpr.evalF, Ctx.lookupVar, probeCtx, g25Base2, toN, toI] <;> norm_num <;> decide
  show ((g25Pred.cBands.map (fun b =>
      toN (SExpr.evalF gDefs F probeCtx b.2))).foldl Nat.max 0) = 14
  rw [g25_cBands_are_mx_and_my]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hb1, hb2h] <;> decide

/-- ⚠⚠⚠★★★★★★★★ **THE REFUTATION NO LONGER FIRES AT THE CONTROL LAYOUT — AND THIS IS THE PROOF.**

Until 2026-09-04 this theorem read `¬ specOutcomesOf gTopReq gDefs (F+2) probeCtx dim C`, applying
`g25_top_outcomes_is_refuted` at `cbv = 8`: the window was `3` slots, the band base was slot `8`,
and `3 ≤ 8` discharged `hwin`.  With the window measured by EXTENT it is `14`, and NO `cbv`
whatever can satisfy both `hwin` (`14 ≤ cbv`) and `hcb` (`cbv ≤ 8`).

★ THE LAYOUT DID NOT MOVE.  Same `probeCtx`, same `cb = 8`, same artifact — only the reader
changed, and the refutation it enabled is gone with it. -/
theorem the_refutation_no_longer_applies_at_the_control_layout (F : Nat) (cbv : Nat) :
    ¬ (eventWidth gDefs (F + 2) probeCtx g25Pred ≤ cbv
        ∧ cbv ≤ toN (SExpr.evalF gDefs (F + 1) probeCtx (SExpr.var "cb"))) := by
  rintro ⟨hwin, hcb⟩
  rw [probe_eventWidth] at hwin
  rw [probe_cb, toN_natCast] at hcb
  omega

/-- ★★ **THE WINDOW HYPOTHESIS DISCRIMINATES.**  At the control layout the window is `14`, so the
refutation cannot be applied at `cbv = 0` — nor, since 2026-09-04, at the artifact's own `cb = 8`
(`the_refutation_no_longer_applies_at_the_control_layout`).  A band inside the window reads real
bits, and every band this predicate names now is. -/
theorem the_window_hypothesis_is_load_bearing (F : Nat) :
    ¬ (eventWidth gDefs (F + 2) probeCtx g25Pred ≤ 0) := by
  rw [probe_eventWidth]; omega

/-! ## §6  `#verify_clean` — every theorem above is fully proved, no `sorry`, no extra axiom. -/

#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.callees_name_their_units
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.gQftMeasure_has_no_ensures
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.gQftMeasure_has_an_assumes
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.gQftMeasure_binders
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.gQftMeasure_state_row_is_refutable
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.bandFold_zeroOn
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.bandFold_zero_is_an_instance
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.bandRead_zero_above
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.bandRead_zero_regs_is_an_instance
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.testBit_false_above
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.evalF_var_regs_blind
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.eventProb_of_rejecting_predicate
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.callee_outcomes_are_none
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.callee_ensures_exist
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.eventProb_reads_only_the_first_window_wires
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.g25_guard_is_tt
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.g25Pred_fails_above
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.g25_eventProb_is_zero
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.g25_top_outcomes_is_refuted
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.g25_row_forces_the_band_base_below_the_window
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.the_chain_would_refute_the_gadget_rows
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.probe_cb
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.probe_mx
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.probe_my
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.probe_gradBits
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.probe_one
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.probe_eventWidth
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.the_refutation_no_longer_applies_at_the_control_layout
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.g25_refutation_hypotheses_are_unsatisfiable
#verify_clean FormalRV.Audit.Gidney2025.OutcomesChain.the_window_hypothesis_is_load_bearing

end FormalRV.Audit.Gidney2025.OutcomesChain
