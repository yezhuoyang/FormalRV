import FormalRV.Audit.Textbook.Semantic.Contracts.RequiresDecode
import FormalRV.Audit.Textbook.Semantic.Readout.Outcomes.OutcomesOrbit

/-!
# Textbook Shor: closing the `outcomes` column of `Shor.prog`

`RequiresDecode` reduces the parsed `outcomes` column to one obligation, a lower bound on the record-band
Born read (`vanillaShor_outcomes_row_of_bound`); `OutcomesOrbit` computes that read in closed form
(`shorBandRead_eq_avg_qpe_prob`) and packages the per-outcome probability with its Dirichlet peak (`qpeAvg`,
`qpeAvg_peak`); and `Shor.shor_bound_of_peak` turns a peak into the headline bound over an abstract
per-outcome probability. This module is the joint: `eventProb_shPred_eq_weighted` identifies `eventProb`'s
filtered sum with `shor_bound_of_peak`'s weighted sum, and `vanillaShor_outcomes_closed` proves the parsed
column `specOutcomesOf shShorReq`. Its remaining circuit input is `hterm`, the per-outcome fact that the
lowered program's action on its own `assumes` state is the post-IQFT superposition with the record loop
applied; the Born read, the predicate decode, the peak and the totient bound
(`shor_bound_of_peak_invFact`) are theorems.

## The two sums

`eventProb` sums `bandReadsProb` over the record values that satisfy the predicate, while
`shor_bound_of_peak` sums `r_found x · P x` over all of `range (2^m)`. `rFound_is_r_found` converts the
filter into the 0/1 weight, and `sum_range_revN` absorbs the endianness: the artifact's outcome `v` is
SQIR's `x = revN m v`. This module is separate from both because `RequiresDecode` and `OutcomesOrbit` are
siblings: each imports `RowClose`, and neither imports the other.
-/

namespace FormalRV.QParamSpec.CorpusShorRow.OutcomesClose

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode
open FormalRV.QParamSpec.CorpusShorRow.OutcomesOrbit
open FormalRV.QParamSpec.CorpusShor.QftInv (revN_lt revN_revN)
open FormalRV.SQIRPort (r_found invFact)
open FormalRV.Framework (DensityMat BaseCom)
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Arithmetic (shor_bound_of_peak_invFact BasicSettingRelaxed_order)
open Matrix   -- `ᴴ`, as `RequiresDecode` opens it

/-! ## §1  The width the predicate asks for

`eventProb` reads its window width off the predicate's own `cBands`; for `shPred` the only `c`-band
is `c[0,m)`.  A `rfl` pin on `shPred.cBands` does NOT hold definitionally — `cBands` recurses
through `.app`'s argument LIST, and that fold does not reduce at a variable-free-but-symbolic
`SProp'`.  The width is therefore taken as a hypothesis (`hw`) and discharged at the call site,
where the `evalF` readings are available.

**2026-09-04 — THE WINDOW IS THE BAND EXTENT NOW, AND THIS ROW IS THE PLACE IT DOES NOT MATTER.**
`Meaning.eventWidth` was the maximum band WIDTH (`hi - lo`) and is now the maximum band EXTENT
(`hi`), because at any nonzero `lo` the old window did not contain the slots the band names — see
the definition's own docstring, and `Meaning.eventProb_is_unchanged_when_every_band_starts_at_zero`
for the general no-op.  `Shor.prog:161` writes `c[0, m)`, so `hi - lo = hi = m` and every number
below is the number it was; `hw` merely names the definition instead of restating its body. -/

/-! ## §2  The filtered sum is the weighted sum

`eventProb` is a `List.sum` over `List.range`, not a `Finset.sum`.  `Finset.range n`'s underlying
multiset IS `List.range n`, so the bridge is definitional — but it must be crossed explicitly, and
the `.re` has to be pushed through the list before the reindex. -/

open scoped Classical in
/-- **`eventProb` OF THE ARTIFACT'S PREDICATE IS SQIR's WEIGHTED SUM.**

Hypotheses, in order: the width reading (`m`), the per-outcome Born read (from
`shorBandRead_eq_avg_qpe_prob`), and the predicate decode (from `rFound_is_r_found`).  Both of the
latter are proved elsewhere and are passed in so this file states only the JOINT. -/
theorem eventProb_shPred_eq_weighted
    (de : DefEnv) (F : Nat) (c : Ctx) (dim m r aa N : Nat) (ρ : DensityMat dim)
    -- 2026-09-04: the window is `Meaning.eventWidth` — the maximum band EXTENT — and no longer
    --   the maximum band WIDTH.  For `shPred` the two are the SAME NUMBER (`c[0,m)` has `lo = 0`,
    --   and `eventProb_is_unchanged_when_every_band_starts_at_zero` is the general statement of
    --   that), so this row reads exactly the value it read before; only the SPELLING of the
    --   hypothesis moved, and it now names the definition instead of restating it.
    (hw : eventWidth de F c shPred = m)
    (hterm : ∀ v, v < 2 ^ m →
      (if SProp'.holds de F { c with regs := fun k => Nat.testBit v k } shPred
        then bandReadsProb dim ((List.range m).map (fun j => c.recBase + j)) v ρ else 0)
        = (((r_found (revN m v) m r aa N * qpeAvg m r (revN m v) : ℝ)) : ℂ)) :
    (eventProb de F c dim ρ shPred).re
      = ∑ x ∈ Finset.range (2 ^ m), r_found x m r aa N * qpeAvg m r x := by
  classical
  -- (1)  unfold `eventProb` at the width the predicate asks for
  have hE : eventProb de F c dim ρ shPred
      = ((List.range (2 ^ m)).map (fun v =>
          if SProp'.holds de F { c with regs := fun k => Nat.testBit v k } shPred
          then bandReadsProb dim ((List.range m).map (fun j => c.recBase + j)) v ρ else 0)).sum := by
    show eventProbAtWidth de F c dim ρ shPred (eventWidth de F c shPred) = _
    rw [hw]
    rfl
  -- (2)  every term is the `ofReal` of the weighted summand
  have hmap : ((List.range (2 ^ m)).map (fun v =>
        if SProp'.holds de F { c with regs := fun k => Nat.testBit v k } shPred
        then bandReadsProb dim ((List.range m).map (fun j => c.recBase + j)) v ρ else 0))
      = (List.range (2 ^ m)).map (fun v =>
          (((r_found (revN m v) m r aa N * qpeAvg m r (revN m v) : ℝ)) : ℂ)) := by
    refine List.map_congr_left ?_
    intro v hv
    exact hterm v (List.mem_range.mp hv)
  rw [hE, hmap]
  -- (3)  `.re` of a list of `ofReal`s is the list of reals
  have hre : (((List.range (2 ^ m)).map (fun v =>
        (((r_found (revN m v) m r aa N * qpeAvg m r (revN m v) : ℝ)) : ℂ))).sum).re
      = ((List.range (2 ^ m)).map (fun v =>
          (r_found (revN m v) m r aa N * qpeAvg m r (revN m v) : ℝ))).sum := by
    -- NOT a bare `simp`: it rewrites `↑(x * y)` to `↑x * ↑y` (`Complex.ofReal_mul`), after
    --   which the goal no longer matches `ih`, whose cast is unsplit.  Restrict the set.
    induction (List.range (2 ^ m)) with
    | nil => simp
    | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, Complex.add_re, Complex.ofReal_re, ih]
  rw [hre]
  -- (4)  the list sum IS the `Finset.range` sum (definitional), then reindex by `revN`
  have hlist : ((List.range (2 ^ m)).map (fun v =>
        (r_found (revN m v) m r aa N * qpeAvg m r (revN m v) : ℝ))).sum
      = ∑ v ∈ Finset.range (2 ^ m),
          (r_found (revN m v) m r aa N * qpeAvg m r (revN m v) : ℝ) := rfl
  rw [hlist]
  exact sum_range_revN m (fun x => r_found x m r aa N * qpeAvg m r x)

#print axioms eventProb_shPred_eq_weighted


/-! ## §3  The column, closed

Everything analytic is now discharged.  What `hstate` reduces to is ONE fact about the CIRCUIT:
that the lowered program's action on its own `assumes` state is the post-IQFT superposition with
the record loop applied.  That fact is supplied per-`j` as `hterm`, and every other input —
the Born read, the predicate decode, the peak, the totient bound — is a theorem. -/

open scoped Classical in
/-- **`Shor.prog`'s `outcomes` COLUMN.**

`specOutcomesOf shShorReq` — the PARSED column, not a restatement — from:

* `hterm`, the per-outcome circuit fact (`eventProb`'s summand at record value `v` is
  `r_found (revN m v) · qpeAvg m r (revN m v)`), which is `shorBandRead_eq_avg_qpe_prob`
  composed with `rFound_is_r_found` at the program's own lowering;
* `shAnt_decode`, which turns the block's OWN guard into `BasicSettingRelaxed`;
* `eventProb_shPred_eq_weighted`, the filtered-to-weighted joint (§2);
* `qpeAvg_nonneg` / `qpeAvg_peak`, the Dirichlet peak;
* `shor_bound_of_peak_invFact`, the object-generic totient assembly with `φ(r)/r ≥ 1/invFact N`.

`hbound` is the same mechanical `SExpr.evalF` reading `vanillaShor_outcomes_row_of_bound`
already takes: the parsed bound evaluates to `4 / (π² · invFact N)`. -/
theorem vanillaShor_outcomes_closed
    (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (m bits N aa ainv rec : Nat)
    (G : ShorGrounding de F c m bits N aa ainv rec dim)
    (pre : Assertion) (bound : SExpr)
    (hass : shShorReq.assumes = some pre)
    (hout : shShorReq.outcomes = Outcomes.prPred shPred CmpOp.ge bound)
    (hN0 : 0 < N)
    (hbound : ∀ j : Nat, (SExpr.evalF de F (c.withVar "r" ((j : Nat) : ℂ)) bound).re
      = 4 / (Real.pi ^ 2 * (invFact N : ℝ)))
    -- 2026-09-04: `Meaning.eventWidth`, the maximum band EXTENT.  `c[0,m)` starts at `0`, so
    --   this is the same number the old maximum-band-WIDTH reading gave.
    (hw : ∀ j : Nat, eventWidth de F (c.withVar "r" ((j : Nat) : ℂ)) shPred = m)
    -- THE ONE CIRCUIT FACT.  Everything else below is a theorem.
    (hterm : ∀ j : Nat, j < N → ∀ v, v < 2 ^ m →
      (if SProp'.holds de F
            { (c.withVar "r" ((j : Nat) : ℂ)) with regs := fun k => Nat.testBit v k } shPred
        then bandReadsProb dim
              ((List.range m).map (fun i => (c.withVar "r" ((j : Nat) : ℂ)).recBase + i)) v
              (c_eval C (Assertion.toVec de F (c.withVar "r" ((j : Nat) : ℂ)) dim pre
                * (Assertion.toVec de F (c.withVar "r" ((j : Nat) : ℂ)) dim pre)ᴴ))
        else 0)
        = (((r_found (revN m v) m j aa N * qpeAvg m j (revN m v) : ℝ)) : ℂ)) :
    specOutcomesOf shShorReq de F c dim C := by
  refine vanillaShor_outcomes_row_of_bound de F c dim C m bits N aa ainv rec G pre shPred bound _
    hass hout hbound ?_
  intro j hjN hg
  have hbasic := shAnt_decode de F c m bits N aa ainv rec dim j G hN0 hg
  have hjpos : 0 < j := (BasicSettingRelaxed_order hbasic).1
  rw [eventProb_shPred_eq_weighted de F (c.withVar "r" ((j : Nat) : ℂ)) dim m j aa N _
    (hw j) (hterm j hjN)]
  exact shor_bound_of_peak_invFact aa j N m bits (qpeAvg m j) hbasic (qpeAvg_nonneg m j)
    (fun i hi => qpeAvg_peak m j i hjpos hi)

#print axioms vanillaShor_outcomes_closed

end FormalRV.QParamSpec.CorpusShorRow.OutcomesClose
