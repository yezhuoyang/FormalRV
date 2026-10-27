import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.MulFromLow

/-!
# GidneyEkera2021 resource proof: `gIdealIQFT`

Two nested varying-cell loops and the first `rot` column. The inner loop's lower bound depends on
the outer binder and its cell is `crzCost` of the angle index, which runs `L, L−1, …, 1`: the
`min`/`max` bridges, the `crzCost` ladder with its case split and four sums; the pins and cost
witnesses (`ladderLenN`, `idealIQFTCost`); the pricing lemmas (`gIdealIQFTRead_elab_cost`,
`gIdealIQFT_elab_cost`); the spec half, `ladderLen` and the three `Σ`s over it; the column
(`gIdealIQFT_R_count_parsed_holds`); and anti-vacuity with every `requires` conjunct checked
numerically, with negative controls.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- `Binding` carries `ctxOf`; without it `geCtx` would elaborate to an auto-bound implicit and
-- the theorems would be about nothing, which is why `autoImplicit` is off.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §18 `gIdealIQFT` — TWO NESTED VARYING-CELL LOOPS, AND THE FIRST `rot` COLUMN IN THIS
    LANE

§10.5 RECORDED THIS UNIT AS "the one INDEPENDENT remainder" and named its blocker as SHAPE:
*"its inner loop is `for (m·wExp//nA)·nA ≤ u < m·wExp + i`, a `forRange` whose LOWER bound is
non-zero AND depends on the outer binder, and whose CELL costs `{cliff := 2, t := 2}` at `d = 1` and
`{cliff := 2, rot := 2}` at `d ≥ 2`."*  **EVERY CLAUSE OF THAT IS TRUE AND NONE OF IT IS A
BLOCKER.**  `Grover.cost_unrollAsc_sum` is indexed by the trip number `k`, not by the loop variable,
so a non-zero lower bound is simply an offset inside the cell's own arithmetic; and the case split
is `crzCost`'s, not a new rule's.  The work §10.5 said "was not attempted" is the ARITHMETIC below,
and it is four `Finset` lemmas.

## THE LADDER, AND WHY THE THREE `define`s ARE THE LINES THEY ARE

Trip `k` of the inner loop sits at `u = lo + k` and its `Rz` index is `d = (m·wExp + i) − u
= L − k`, where `L = ladderLen(wExp, nA, m, i)` is the trip count.  So the angle indices enumerate
`L, L−1, …, 1` — **never `0`** — and `crzCost` splits them in exactly one place:

  * `crzCost 1 = rzCost 2 + rzCost 2 + {cliff := 2} = { t := 2, cliff := 2 }`  (T-class)
  * `crzCost (j+2) = rzCost (j+3) + rzCost (j+3) + {cliff := 2} = { rot := 2, cliff := 2 }`

⇒ per inner loop: `t = 2·min(L,1)` (exactly one trip is at `d = 1`, and none if `L = 0`),
`rot = 2·(L−1)`, `cliff = 2·L`; plus the outer trip's own `H` at `{cliff := 1}`.  Summing over
`i < wExp` gives `tIdealRead`, `rotIdealRead` and `cliffIdealRead = wExp + 2·Σ L` **verbatim** —
the `wExp` in the `clifford` line is the `H` column, which is the sort of thing that only becomes
visible when the two halves are proved equal rather than eyeballed.

`max(L−1, 0)` IS NOT `evalF_sub_nat`.  At `L = 0` the spec side subtracts in ℂ and gets `−1`; the
`max` is what rescues it, and ℕ-monus agrees only AFTER the `max` is taken.  `evalF_max_sub_one`
below is that step, and it is stated at an ARBITRARY sub-expression rather than assumed away with a
`1 ≤ L` hypothesis that the block's `requires` does not supply (at `i = 0, m·wExp % nA = 0` the
length genuinely IS zero).

## THE NUMBERS, MEASURED BEFORE ANYTHING WAS PROVED

`(wExp, expWire, numMults, nA) = (4, 0, 2, 4)` prices to `{ t := 12, cliff := 32, rot := 12 }`,
which is `Σ_m {tIdealRead, cliffIdealRead, rotIdealRead}` exactly.
`gIdealIQFT_circuit_costs_twelve_rotations` pins it live. -/

/-! ### §18a THE TWO MISSING ℕ BRIDGES — `min` AND A `max` OVER A ℂ SUBTRACTION

These belong in `QParamSpec/QParamEval.lean` beside `evalF_add_nat`/`evalF_sub_nat`, and are
stated HERE only because this pass owns one file.  **They are general — nothing in either mentions
GE2021** except the `geDefs` instantiation.  Reported as a rail request rather than added behind a
sibling's back. -/

private theorem evalF_min_one (F : Nat) (c : Ctx) (A : SExpr) (av : Nat)
    (hA : SExpr.evalF geDefs F c A = ((av : ℕ) : ℂ)) :
    SExpr.evalF geDefs F c (.min A (.lit 1)) = ((min av 1 : ℕ) : ℂ) := by
  rw [evalF_min_any, hA, evalF_lit_any]
  have hre : (((av : ℕ) : ℂ)).re = (av : ℝ) := by simp
  have hre1 : (((1 : ℕ) : ℂ)).re = (1 : ℝ) := by simp
  rw [hre, hre1]
  by_cases h : av ≤ 1
  · have hr : (av : ℝ) ≤ 1 := by exact_mod_cast h
    rw [if_pos hr, Nat.min_eq_left h]
  · have hr : ¬ ((av : ℝ) ≤ 1) := by
      intro hc; exact h (by exact_mod_cast hc)
    rw [if_neg hr, show min av 1 = 1 from by omega]

/-- **`max(A − 1, 0)` IS ℕ-MONUS — AND THE `max` IS WHAT MAKES IT SO.**  Without the `max` the
    two sides genuinely disagree at `A = 0` (ℂ gives `−1`, ℕ gives `0`); with it they agree at
    EVERY `A`, so no side condition is needed and none is invented. -/
private theorem evalF_max_sub_one (F : Nat) (c : Ctx) (A : SExpr) (av : Nat)
    (hA : SExpr.evalF geDefs F c A = ((av : ℕ) : ℂ)) :
    SExpr.evalF geDefs F c (.max (.sub A (.lit 1)) (.lit 0)) = ((av - 1 : ℕ) : ℂ) := by
  rw [evalF_max_any, evalF_sub_any, hA, evalF_lit_any, evalF_lit_any]
  have hre : ((((av : ℕ) : ℂ) - (((1 : ℕ) : ℂ)))).re = (av : ℝ) - 1 := by simp
  have hre0 : (((0 : ℕ) : ℂ)).re = (0 : ℝ) := by simp
  rw [hre, hre0]
  by_cases h : av ≤ 1
  · have hr : (av : ℝ) - 1 ≤ 0 := by
      have : (av : ℝ) ≤ 1 := by exact_mod_cast h
      linarith
    rw [if_pos hr, show av - 1 = 0 from by omega]
  · have h1 : 1 ≤ av := by omega
    have hr : ¬ ((av : ℝ) - 1 ≤ 0) := by
      intro hc
      have : (av : ℝ) ≤ 1 := by linarith
      exact h (by exact_mod_cast this)
    rw [if_neg hr, Nat.cast_sub h1]

/-! ### §18b THE `crzCost` LADDER — the case split, and its four sums

THE LEAF PRICES ARE QUOTED, NOT INVENTED, and neither moves: `crzCost 0 = { cliff := 3 }` is
frozen (and unreachable here — the ladder never emits index `0`), `rzCost 2 = { t := 1 }`,
`rzCost k = { rot := 1 }` for `k ≥ 3`. -/

private theorem crzCost_ge_two (j : Nat) : crzCost (j + 2) = ({ rot := 2, cliff := 2 } : Cost) :=
  rfl

/-- THE PROJECTIONS ARE SEPARATE LEMMAS ON PURPOSE: `omega` does not reduce a structure
projection, so `rw [crzCost_ge_two]` alone leaves `({rot := 2, cliff := 2} : Cost).t` as an opaque
atom and the arithmetic silently stops being provable. -/
private theorem crzCost_one_t : (crzCost 1).t = 2 := rfl
private theorem crzCost_one_rot : (crzCost 1).rot = 0 := rfl
private theorem crzCost_one_cliff : (crzCost 1).cliff = 2 := rfl
private theorem crzCost_ge_two_t (j : Nat) : (crzCost (j + 2)).t = 0 := rfl
private theorem crzCost_ge_two_rot (j : Nat) : (crzCost (j + 2)).rot = 2 := rfl
private theorem crzCost_ge_two_cliff (j : Nat) : (crzCost (j + 2)).cliff = 2 := rfl

/-- A tiny leaf: an elaborated `ctrl q (Rz t k)` at ground indices is `crzCost k` and nothing
    else.  Stated so the ladder proof never has to unfold `Circ.costN?` by hand. -/
private theorem cost_ctrl_Rz_lit (lenv : VarEnv) (aenv : ArrEnv) (a b c : Nat) :
    (Circ.ctrl (GExpr.lit a) (Circ.Rz (GExpr.lit b) (GExpr.lit c))).costN? 0 lenv aenv
      = some (crzCost c) := rfl

/-- **THE REFLECTION.**  The summand's index is `L − k`, which runs DOWN; every sum below is
    stated at `j + 1`, which runs UP.  `Finset.sum_range_reflect` is the whole of the bridge —
    exactly as §15's leaf needed it for `W − 1 − j`. -/
private theorem ladder_reflect (g : Nat → Nat) (L : Nat) :
    ∑ k ∈ Finset.range L, g (L - k) = ∑ j ∈ Finset.range L, g (j + 1) := by
  have h := Finset.sum_range_reflect (fun j => g (j + 1)) L
  rw [← h]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp only [Finset.mem_range] at hj
  congr 1
  omega

private theorem crz_t_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).t = 2 * min L 1 := by
  induction L with
  | zero => simp
  | succ L' ih =>
      rw [Finset.sum_range_succ, ih]
      cases L' with
      | zero => decide
      | succ L'' =>
          rw [show L'' + 1 + 1 = L'' + 2 from rfl, crzCost_ge_two_t]
          omega

private theorem crz_rot_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).rot = 2 * (L - 1) := by
  induction L with
  | zero => simp
  | succ L' ih =>
      rw [Finset.sum_range_succ, ih]
      cases L' with
      | zero => decide
      | succ L'' =>
          rw [show L'' + 1 + 1 = L'' + 2 from rfl, crzCost_ge_two_rot]
          omega

private theorem crz_cliff_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).cliff = 2 * L := by
  induction L with
  | zero => simp
  | succ L' ih =>
      rw [Finset.sum_range_succ, ih]
      cases L' with
      | zero => decide
      | succ L'' =>
          rw [show L'' + 1 + 1 = L'' + 2 from rfl, crzCost_ge_two_cliff]
          omega

private theorem crz_toff_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).toff = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  cases j with
  | zero => decide
  | succ j' => rw [show j' + 1 + 1 = j' + 2 from rfl, crzCost_ge_two]

private theorem crz_meas_sum (L : Nat) :
    ∑ j ∈ Finset.range L, (crzCost (j + 1)).meas = 0 := by
  refine Finset.sum_eq_zero (fun j _ => ?_)
  cases j with
  | zero => decide
  | succ j' => rw [show j' + 1 + 1 = j' + 2 from rfl, crzCost_ge_two]

/-! ### §18c THE `*_defines` PINS AND THE COST WITNESSES -/

theorem gIdealIQFTRead_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gIdealIQFTRead" = some d
      ∧ d.params = ["wExp", "expWire", "m", "nA"]
      ∧ d.body =
          Circ.forRange "i" (.lit 0) (.var "wExp")
            (Circ.seq
              (Circ.forRange "u"
                (GExpr.mul (GExpr.div (GExpr.mul (.var "m") (.var "wExp")) (.var "nA"))
                           (.var "nA"))
                (GExpr.add (GExpr.mul (.var "m") (.var "wExp")) (.var "i"))
                (Circ.ctrl (GExpr.add (.var "expWire") (.var "u"))
                  (Circ.Rz
                    (GExpr.add (GExpr.add (.var "expWire")
                                          (GExpr.mul (.var "m") (.var "wExp"))) (.var "i"))
                    (GExpr.sub (GExpr.add (GExpr.mul (.var "m") (.var "wExp")) (.var "i"))
                               (.var "u")))))
              (Circ.H (GExpr.add (GExpr.add (.var "expWire")
                                            (GExpr.mul (.var "m") (.var "wExp"))) (.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gIdealIQFT_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gIdealIQFT" = some d
      ∧ d.params = ["expWire", "nE", "nA"]
      ∧ d.body =
          Circ.forRange "p" (.lit 0) (.var "nE")
            (Circ.call "gIdealIQFTRead"
              [.lit 1, .var "expWire", .var "p", .var "nA"]
              (MapExpr.gen (.var "#i"))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- `ladderLen(wExp, nA, m, i)` in ℕ — the inner loop's trip count. -/
def ladderLenN (wExp nA mv i : Nat) : Nat := mv * wExp + i - mv * wExp / nA * nA

/-- one outer trip: an inner ladder of `L` controlled rotations plus one `H`. -/
def idealReadCost (wExp nA mv : Nat) : Cost :=
  { t := 2 * ∑ i ∈ Finset.range wExp, min (ladderLenN wExp nA mv i) 1,
    rot := 2 * ∑ i ∈ Finset.range wExp, (ladderLenN wExp nA mv i - 1),
    cliff := wExp + 2 * ∑ i ∈ Finset.range wExp, ladderLenN wExp nA mv i }

def idealIQFTCost (wExp nA numMults : Nat) : Cost :=
  { t := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).t,
    rot := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).rot,
    cliff := ∑ mv ∈ Finset.range numMults, (idealReadCost wExp nA mv).cliff }

/-! ### §18d THE PRICING LEMMAS -/

set_option maxHeartbeats 1000000 in
/-- **THE NESTED VARYING-CELL LOOP.**  The inner `forRange`'s lower bound reads the OUTER
binder, and `cost_unrollAsc_sum` does not care: it is indexed by the trip NUMBER. -/
theorem gIdealIQFTRead_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wExpE expWireE mE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true)
    (wExp nA mv : Nat)
    (hw : wExpE.eval eenv aenv = wExp) (hmv : mE.eval eenv aenv = mv)
    (hn : nAE.eval eenv aenv = nA) :
    (elabAt geGadgets aenv (f + 6) eenv
        (Circ.call "gIdealIQFTRead" [wExpE, expWireE, mE, nAE] mp)).costN? 0 lenv aenv
      = some (idealReadCost wExp nA mv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gIdealIQFTRead_defines
  have hsub : d.body.substE (d.params.zip
      ([wExpE, expWireE, mE, nAE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "i" (.lit 0) (.lit wExp)
          (Circ.seq
            (Circ.forRange "u"
              (GExpr.mul (GExpr.div (GExpr.mul (.lit mv) (.lit wExp)) (.lit nA)) (.lit nA))
              (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
              (Circ.ctrl (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "u"))
                (Circ.Rz
                  (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                        (GExpr.mul (.lit mv) (.lit wExp))) (.var "i"))
                  (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
                             (.var "u")))))
            (Circ.H (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                          (GExpr.mul (.lit mv) (.lit wExp))) (.var "i")))) := by
    rw [hparams, hbody, ← hw, ← hmv, ← hn]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 4) (("i", (0 : Nat) + k) :: eenv)
        (Circ.seq
          (Circ.forRange "u"
            (GExpr.mul (GExpr.div (GExpr.mul (.lit mv) (.lit wExp)) (.lit nA)) (.lit nA))
            (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
            (Circ.ctrl (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "u"))
              (Circ.Rz
                (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                      (GExpr.mul (.lit mv) (.lit wExp))) (.var "i"))
                (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
                           (.var "u")))))
          (Circ.H (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                        (GExpr.mul (.lit mv) (.lit wExp)))
                             (.var "i"))))).costN? 0 lenv aenv
      = some ({ t := 2 * min (ladderLenN wExp nA mv k) 1,
                rot := 2 * (ladderLenN wExp nA mv k - 1),
                cliff := 2 * ladderLenN wExp nA mv k + 1 } : Cost) := by
    intro k
    have hL : (GExpr.add (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp)) (GExpr.var "i")).eval
          (("i", (0 : Nat) + k) :: eenv) aenv
        - (GExpr.mul (GExpr.div (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp)) (GExpr.lit nA))
            (GExpr.lit nA)).eval (("i", (0 : Nat) + k) :: eenv) aenv
        = ladderLenN wExp nA mv k := by
      simp [nexpr_eval, ladderLenN]
    have hinner : ∀ k2 : Nat,
        (elabAt geGadgets aenv (f + 2)
          (("u", (GExpr.mul (GExpr.div (GExpr.mul (GExpr.lit mv) (GExpr.lit wExp))
                    (GExpr.lit nA)) (GExpr.lit nA)).eval (("i", (0 : Nat) + k) :: eenv) aenv + k2)
            :: ("i", (0 : Nat) + k) :: eenv)
          (Circ.ctrl (GExpr.add (.lit (expWireE.eval eenv aenv)) (.var "u"))
            (Circ.Rz
              (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                    (GExpr.mul (.lit mv) (.lit wExp))) (.var "i"))
              (GExpr.sub (GExpr.add (GExpr.mul (.lit mv) (.lit wExp)) (.var "i"))
                         (.var "u"))))).costN? 0 lenv aenv
        = some (crzCost (ladderLenN wExp nA mv k - k2)) := by
      intro k2
      rw [show f + 2 = f + 1 + 1 from rfl, FormalRV.QParam.elab_ctrl,
          FormalRV.QParam.elab_Rz, cost_ctrl_Rz_lit]
      congr 2
      simp [nexpr_eval, ladderLenN]
      all_goals omega
    rw [show f + 4 = f + 3 + 1 from rfl, FormalRV.QParam.elab_seq]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (x := ({ t := 2 * min (ladderLenN wExp nA mv k) 1,
               rot := 2 * (ladderLenN wExp nA mv k - 1),
               cliff := 2 * ladderLenN wExp nA mv k } : Cost)) ?_
      (show (elabAt geGadgets aenv (f + 3) (("i", (0 : Nat) + k) :: eenv)
          (Circ.H (GExpr.add (GExpr.add (.lit (expWireE.eval eenv aenv))
                                        (GExpr.mul (.lit mv) (.lit wExp)))
                             (.var "i")))).costN? 0 lenv aenv
        = some ({ cliff := 1 } : Cost) from rfl)) ?_
    · rw [show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_forRange, hL]
      refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
        (fun k2 => crzCost (ladderLenN wExp nA mv k - k2)) hinner _) ?_
      simp only [Option.some_inj, Cost.mk.injEq,
        ladder_reflect (fun j => (crzCost j).t),
        ladder_reflect (fun j => (crzCost j).toff),
        ladder_reflect (fun j => (crzCost j).cliff),
        ladder_reflect (fun j => (crzCost j).rot),
        ladder_reflect (fun j => (crzCost j).meas)]
      exact ⟨crz_t_sum _, crz_toff_sum _, crz_cliff_sum _, crz_rot_sum _, crz_meas_sum _⟩
    · simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Option.some_inj, Cost.mk.injEq]
      and_intros <;> first | rfl | omega | simp
  show (elabAt geGadgets aenv (f + 4 + 2) eenv
    (Circ.call "gIdealIQFTRead" [wExpE, expWireE, mE, nAE] mp)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 4) hfind
    [wExpE, expWireE, mE, nAE] hmp rfl hsub
    (fun k => ({ t := 2 * min (ladderLenN wExp nA mv k) 1,
                 rot := 2 * (ladderLenN wExp nA mv k - 1),
                 cliff := 2 * ladderLenN wExp nA mv k + 1 } : Cost)) hcell) ?_
  have htrip : (GExpr.lit wExp).eval eenv aenv - (GExpr.lit 0).eval eenv aenv = wExp := by
    simp [nexpr_eval]
  rw [htrip]
  simp only [Option.some_inj, idealReadCost, Cost.mk.injEq]
  and_intros <;>
    first
      | (trivial; done)
      | (simp; done)
      | (rw [Finset.mul_sum]; done)
      | (rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
             Nat.mul_one, Finset.mul_sum]; omega)

set_option maxHeartbeats 1000000 in
/-- One `gIdealIQFTRead` per exponent bit, at `wExp = 1`. -/
theorem gIdealIQFT_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (expWireE nEE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true) (nA nE : Nat)
    (hne : nEE.eval eenv aenv = nE) (hn : nAE.eval eenv aenv = nA) :
    (elabAt geGadgets aenv (f + 8) eenv
        (Circ.call "gIdealIQFT" [expWireE, nEE, nAE] mp)).costN? 0 lenv aenv
      = some (idealIQFTCost 1 nA nE) := by
  subst hne; subst hn
  obtain ⟨d, hfind, hparams, hbody⟩ := gIdealIQFT_defines
  have hsub : d.body.substE (d.params.zip
      ([expWireE, nEE, nAE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "p" (.lit 0) (.lit (nEE.eval eenv aenv))
          (Circ.call "gIdealIQFTRead"
            [.lit 1, .lit (expWireE.eval eenv aenv), .var "p", .lit (nAE.eval eenv aenv)]
            (MapExpr.gen (.var "#i"))) := by
    rw [hparams, hbody]; rfl
  have hcell : ∀ k : Nat,
      (elabAt geGadgets aenv (f + 6) (("p", (0 : Nat) + k) :: eenv)
        (Circ.call "gIdealIQFTRead"
          [.lit 1, .lit (expWireE.eval eenv aenv), .var "p", .lit (nAE.eval eenv aenv)]
          (MapExpr.gen (.var "#i")))).costN? 0 lenv aenv
      = some (idealReadCost 1 (nAE.eval eenv aenv) k) := by
    intro k
    rw [Nat.zero_add]
    exact gIdealIQFTRead_elab_cost (("p", k) :: eenv) lenv f _ _ _ _
      (MapExpr.gen (.var "#i")) rfl _ _ _ rfl rfl rfl
  show (elabAt geGadgets aenv (f + 6 + 2) eenv
    (Circ.call "gIdealIQFT" [expWireE, nEE, nAE] mp)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 6) hfind
    [expWireE, nEE, nAE] hmp rfl hsub
    (fun k => idealReadCost 1 (nAE.eval eenv aenv) k) hcell) ?_
  have htrip : (GExpr.lit (nEE.eval eenv aenv)).eval eenv aenv
      - (GExpr.lit 0).eval eenv aenv = nEE.eval eenv aenv := by simp [nexpr_eval]
  rw [htrip]
  simp only [Option.some_inj, idealIQFTCost, idealReadCost, Cost.mk.injEq]
  and_intros <;> first | (trivial; done) | (rfl; done) | (simp; done)

/-! ### §18e THE SPEC HALF — `ladderLen`, and the three `Σ`s over it -/

theorem ladderLen_lookup :
    geDefs.find? (fun p => p.1 == "ladderLen")
      = some ("ladderLen",
              { params := ["wExp", "nA", "m", "i"],
                body := SExpr.sub
                          (.add (.mul (.var "m") (.var "wExp")) (.var "i"))
                          (.mul (.fdiv (.mul (.var "m") (.var "wExp")) (.var "nA"))
                                (.var "nA")) }) := rfl

theorem tIdealRead_lookup :
    geDefs.find? (fun p => p.1 == "tIdealRead")
      = some ("tIdealRead",
              { params := ["wExp", "nA", "m"],
                body := SExpr.mul (.lit 2)
                          (.sum "i" (.var "wExp")
                            (.min (.app "ladderLen"
                                    [.var "wExp", .var "nA", .var "m", .var "i"])
                                  (.lit 1))) }) := rfl

theorem rotIdealRead_lookup :
    geDefs.find? (fun p => p.1 == "rotIdealRead")
      = some ("rotIdealRead",
              { params := ["wExp", "nA", "m"],
                body := SExpr.mul (.lit 2)
                          (.sum "i" (.var "wExp")
                            (.max (.sub (.app "ladderLen"
                                          [.var "wExp", .var "nA", .var "m", .var "i"])
                                        (.lit 1))
                                  (.lit 0))) }) := rfl

theorem cliffIdealRead_lookup :
    geDefs.find? (fun p => p.1 == "cliffIdealRead")
      = some ("cliffIdealRead",
              { params := ["wExp", "nA", "m"],
                body := SExpr.add (.var "wExp")
                          (.mul (.lit 2)
                            (.sum "i" (.var "wExp")
                              (.app "ladderLen"
                                [.var "wExp", .var "nA", .var "m", .var "i"]))) }) := rfl

/-- THE `hle` FOR THE `.sub` IS FREE, AND SAYING SO IS THE POINT: `(x / nA) * nA ≤ x` is
`Nat.div_mul_le_self`, so no `requires` conjunct is consumed and the value lemma holds at EVERY
`(wExp, nA, m, i)` — including `nA = 0`, where `evalF_fdiv_nat` and `Nat./` agree on `0`. -/
theorem ladderLen_value (F : Nat) (c : Ctx) (WE NE ME IE : SExpr) (wExp nA mv i : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((wExp : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c NE = ((nA : ℕ) : ℂ))
    (hM : ∀ f, SExpr.evalF geDefs f c ME = ((mv : ℕ) : ℂ))
    (hI : ∀ f, SExpr.evalF geDefs f c IE = ((i : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "ladderLen" [WE, NE, ME, IE])
      = ((ladderLenN wExp nA mv i : ℕ) : ℂ) := by
  rw [evalF_app4_unfold "ladderLen" "wExp" "nA" "m" "i" _ ladderLen_lookup F c WE NE ME IE,
      hW F, hN F, hM F, hI F]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((wExp : ℕ) : ℂ)) :: ("nA", ((nA : ℕ) : ℂ))
                      :: ("m", ((mv : ℕ) : ℂ)) :: ("i", ((i : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lm : ∀ f, SExpr.evalF geDefs f c1 (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lii : ∀ f, SExpr.evalF geDefs f c1 (.var "i") = ((i : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have hle : mv * wExp / nA * nA ≤ mv * wExp + i :=
    le_trans (Nat.div_mul_le_self _ _) (Nat.le_add_right _ _)
  exact evalF_sub_nat geDefs F c1 _ _ (mv * wExp + i) (mv * wExp / nA * nA) hle
    (evalF_add_nat geDefs F c1 _ _ (mv * wExp) i
      (evalF_mul_nat geDefs F c1 _ _ mv wExp (lm F) (lw F)) (lii F))
    (evalF_mul_nat geDefs F c1 _ _ (mv * wExp / nA) nA
      (evalF_fdiv_nat geDefs F c1 _ _ (mv * wExp) nA
        (evalF_mul_nat geDefs F c1 _ _ mv wExp (lm F) (lw F)) (ln F))
      (ln F))

set_option maxHeartbeats 1000000 in
/-- The three `Σ`-over-`ladderLen` value lemmas, one shape.  The three bodies differ ONLY in the
summand wrapper (`min _ 1`, `max (_ − 1) 0`, bare), which is exactly the difference between the `t`,
`rot` and `clifford` keys. -/
theorem ladderSum_value (F : Nat) (c : Ctx) (wExp nA mv : Nat)
    (lw : ∀ f, SExpr.evalF geDefs f c (.var "wExp") = ((wExp : ℕ) : ℂ))
    (ln : ∀ f, SExpr.evalF geDefs f c (.var "nA") = ((nA : ℕ) : ℂ))
    (lm : ∀ f, SExpr.evalF geDefs f c (.var "m") = ((mv : ℕ) : ℂ))
    (lwv : c.lookupVar "wExp" = ((wExp : ℕ) : ℂ))
    (wrap : SExpr → SExpr) (g : Nat → Nat)
    (hwrap : ∀ (c' : Ctx) (A : SExpr) (av : Nat),
      SExpr.evalF geDefs (F + 1) c' A = ((av : ℕ) : ℂ) →
        SExpr.evalF geDefs (F + 1) c' (wrap A) = ((g av : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c
        (.sum "i" (.var "wExp")
          (wrap (.app "ladderLen" [.var "wExp", .var "nA", .var "m", .var "i"])))
      = ((∑ i ∈ Finset.range wExp, g (ladderLenN wExp nA mv i) : ℕ) : ℂ) := by
  refine (evalF_sum_nat geDefs (F + 1) c "i" (.var "wExp") _ wExp
      (fun j => g (ladderLenN wExp nA mv j)) ?_ ?_).trans ?_
  · rw [evalF_var_any, lwv]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c.withVar "i" ((j : ℕ) : ℂ) with hc2
    have mw : ∀ f, SExpr.evalF geDefs f c2 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]
      have : (c.withVar "i" ((j : ℕ) : ℂ)).lookupVar "wExp" = c.lookupVar "wExp" := by
        simp [Ctx.withVar, Ctx.lookupVar]
      rw [this, ← evalF_var_any geDefs f c "wExp", lw f]
    have mn : ∀ f, SExpr.evalF geDefs f c2 (.var "nA") = ((nA : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]
      have : (c.withVar "i" ((j : ℕ) : ℂ)).lookupVar "nA" = c.lookupVar "nA" := by
        simp [Ctx.withVar, Ctx.lookupVar]
      rw [this, ← evalF_var_any geDefs f c "nA", ln f]
    have mm : ∀ f, SExpr.evalF geDefs f c2 (.var "m") = ((mv : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]
      have : (c.withVar "i" ((j : ℕ) : ℂ)).lookupVar "m" = c.lookupVar "m" := by
        simp [Ctx.withVar, Ctx.lookupVar]
      rw [this, ← evalF_var_any geDefs f c "m", lm f]
    have mi : ∀ f, SExpr.evalF geDefs f c2 (.var "i") = ((j : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    exact hwrap c2 _ (ladderLenN wExp nA mv j)
      (ladderLen_value F c2 _ _ _ _ wExp nA mv j mw mn mm mi)
  · rw [list_map_sum_range]

theorem tIdealRead_value (F : Nat) (c : Ctx) (WE NE ME : SExpr) (wExp nA mv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((wExp : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c NE = ((nA : ℕ) : ℂ))
    (hM : ∀ f, SExpr.evalF geDefs f c ME = ((mv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "tIdealRead" [WE, NE, ME])
      = ((2 * ∑ i ∈ Finset.range wExp, min (ladderLenN wExp nA mv i) 1 : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "tIdealRead" "wExp" "nA" "m" _ tIdealRead_lookup (F + 2) c WE NE ME,
      hW (F + 2), hN (F + 2), hM (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((wExp : ℕ) : ℂ)) :: ("nA", ((nA : ℕ) : ℂ))
                      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lm : ∀ f, SExpr.evalF geDefs f c1 (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwv : c1.lookupVar "wExp" = ((wExp : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ 2
    (∑ i ∈ Finset.range wExp, min (ladderLenN wExp nA mv i) 1)
    (evalF_lit_any geDefs (F + 2) c1 2)
    (ladderSum_value (F + 1) c1 wExp nA mv lw ln lm lwv
      (fun A => .min A (.lit 1)) (fun x => min x 1)
      (fun c' A av h => evalF_min_one (F + 2) c' A av h))

theorem rotIdealRead_value (F : Nat) (c : Ctx) (WE NE ME : SExpr) (wExp nA mv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((wExp : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c NE = ((nA : ℕ) : ℂ))
    (hM : ∀ f, SExpr.evalF geDefs f c ME = ((mv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "rotIdealRead" [WE, NE, ME])
      = ((2 * ∑ i ∈ Finset.range wExp, (ladderLenN wExp nA mv i - 1) : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "rotIdealRead" "wExp" "nA" "m" _ rotIdealRead_lookup (F + 2) c WE NE ME,
      hW (F + 2), hN (F + 2), hM (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((wExp : ℕ) : ℂ)) :: ("nA", ((nA : ℕ) : ℂ))
                      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lm : ∀ f, SExpr.evalF geDefs f c1 (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwv : c1.lookupVar "wExp" = ((wExp : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ 2
    (∑ i ∈ Finset.range wExp, (ladderLenN wExp nA mv i - 1))
    (evalF_lit_any geDefs (F + 2) c1 2)
    (ladderSum_value (F + 1) c1 wExp nA mv lw ln lm lwv
      (fun A => .max (.sub A (.lit 1)) (.lit 0)) (fun x => x - 1)
      (fun c' A av h => evalF_max_sub_one (F + 2) c' A av h))

theorem cliffIdealRead_value (F : Nat) (c : Ctx) (WE NE ME : SExpr) (wExp nA mv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((wExp : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c NE = ((nA : ℕ) : ℂ))
    (hM : ∀ f, SExpr.evalF geDefs f c ME = ((mv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "cliffIdealRead" [WE, NE, ME])
      = ((wExp + 2 * ∑ i ∈ Finset.range wExp, ladderLenN wExp nA mv i : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "cliffIdealRead" "wExp" "nA" "m" _ cliffIdealRead_lookup (F + 2)
        c WE NE ME, hW (F + 2), hN (F + 2), hM (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((wExp : ℕ) : ℂ)) :: ("nA", ((nA : ℕ) : ℂ))
                      :: ("m", ((mv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((wExp : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "nA") = ((nA : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lm : ∀ f, SExpr.evalF geDefs f c1 (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwv : c1.lookupVar "wExp" = ((wExp : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 2) c1 _ _ wExp
    (2 * ∑ i ∈ Finset.range wExp, ladderLenN wExp nA mv i)
    (lw (F + 2))
    (evalF_mul_nat geDefs (F + 2) c1 _ _ 2
      (∑ i ∈ Finset.range wExp, ladderLenN wExp nA mv i)
      (evalF_lit_any geDefs (F + 2) c1 2)
      (ladderSum_value (F + 1) c1 wExp nA mv lw ln lm lwv (fun A => A) (fun x => x)
        (fun _ _ _ h => h)))

/-! ### §18f THE CONTEXT, THE PARSE PIN AND THE COLUMN -/

/-- `gIdealIQFT`'s `resource` line reads `nE` and `nA`.  A context missing `nA` would divide by
`0` inside `ladderLen` and prove a column about `L = p + i` — LARGER, not smaller, so an "it would
read as zero" heuristic would not have caught it. -/
noncomputable def geCtxIQ (dim nA nE : Nat) : Ctx :=
  ctxOf geTopReq dim [("nA", nA), ("nE", nE)]

theorem geCtxIQ_vars (dim nA nE : Nat) :
    (geCtxIQ dim nA nE).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("nA", ((nA : ℕ) : ℂ)), ("nE", ((nE : ℕ) : ℂ))] := rfl

theorem gIdealIQFT_resource_is_the_parse :
    geIQFTReq.resource =
      [ (ResKey.toffoli, .lit 0)
      , (ResKey.t, .sum "p" (.var "nE")
                     (.app "tIdealRead" [.lit 1, .var "nA", .var "p"]))
      , (ResKey.clifford, .sum "p" (.var "nE")
                            (.app "cliffIdealRead" [.lit 1, .var "nA", .var "p"]))
      , (ResKey.rot, .sum "p" (.var "nE")
                       (.app "rotIdealRead" [.lit 1, .var "nA", .var "p"]))
      , (ResKey.meas, .lit 0)
      , (ResKey.qubits, .var "nE") ] := rfl

set_option maxHeartbeats 1000000 in
/-- **`gIdealIQFT`'s `resource` COLUMN HOLDS** — and it is this file's FIRST column whose `rot`
key is not `0`. -/
theorem gIdealIQFT_R_count_parsed (dim nA nE : Nat) :
    specCostOK geIQFTReq geDefs 64 (geCtxIQ dim nA nE) (idealIQFTCost 1 nA nE) := by
  have lne : (geCtxIQ dim nA nE).lookupVar "nE" = ((nE : ℕ) : ℂ) := by
    simp [Ctx.lookupVar, geCtxIQ_vars]
  -- one recipe for all three Σ-over-p keys
  have hsum : ∀ (nm : String) (h : Nat → Nat),
      (∀ (c' : Ctx) (mv : Nat),
        (∀ f, SExpr.evalF geDefs f c' (.lit 1) = ((1 : ℕ) : ℂ)) →
        (∀ f, SExpr.evalF geDefs f c' (.var "nA") = ((nA : ℕ) : ℂ)) →
        (∀ f, SExpr.evalF geDefs f c' (.var "p") = ((mv : ℕ) : ℂ)) →
        SExpr.evalF geDefs 64 c' (SExpr.app nm [.lit 1, .var "nA", .var "p"])
          = ((h mv : ℕ) : ℂ)) →
      SExpr.evalF geDefs 64 (geCtxIQ dim nA nE)
          (.sum "p" (.var "nE") (.app nm [.lit 1, .var "nA", .var "p"]))
        = ((∑ mv ∈ Finset.range nE, h mv : ℕ) : ℂ) := by
    intro nm h hval
    refine (evalF_sum_nat geDefs 64 (geCtxIQ dim nA nE) "p" (.var "nE") _
        nE h ?_ ?_).trans ?_
    · rw [evalF_var_any, lne]; simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro j _
      set c2 : Ctx := (geCtxIQ dim nA nE).withVar "p" ((j : ℕ) : ℂ) with hc2
      have m1 : ∀ f, SExpr.evalF geDefs f c2 (.lit 1) = ((1 : ℕ) : ℂ) :=
        fun f => evalF_lit_any geDefs f c2 1
      have mn : ∀ f, SExpr.evalF geDefs f c2 (.var "nA") = ((nA : ℕ) : ℂ) := by
        intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar, geCtxIQ_vars]
      have mp : ∀ f, SExpr.evalF geDefs f c2 (.var "p") = ((j : ℕ) : ℂ) := by
        intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      exact hval c2 j m1 mn mp
    · rw [list_map_sum_range]
  intro key val hmem
  rw [gIdealIQFT_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · refine toI_of_natCast_eq
      (m := ∑ mv ∈ Finset.range nE, (idealReadCost 1 nA mv).t) ?_
    exact hsum "tIdealRead" (fun mv => (idealReadCost 1 nA mv).t)
      (fun c' mv hw hn hm => tIdealRead_value 61 c' _ _ _ 1 nA mv hw hn hm)
  · refine toI_of_natCast_eq
      (m := ∑ mv ∈ Finset.range nE, (idealReadCost 1 nA mv).cliff) ?_
    exact hsum "cliffIdealRead" (fun mv => (idealReadCost 1 nA mv).cliff)
      (fun c' mv hw hn hm => cliffIdealRead_value 61 c' _ _ _ 1 nA mv hw hn hm)
  · refine toI_of_natCast_eq
      (m := ∑ mv ∈ Finset.range nE, (idealReadCost 1 nA mv).rot) ?_
    exact hsum "rotIdealRead" (fun mv => (idealReadCost 1 nA mv).rot)
      (fun c' mv hw hn hm => rotIdealRead_value 61 c' _ _ _ 1 nA mv hw hn hm)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- `qubits` is NOT a `specCostOK` key

/-- **`gIdealIQFT`'s COLUMN, WELDED.** -/
theorem gIdealIQFT_R_count_parsed_holds (dim nA nE : Nat) (env : VarEnv) (off : Nat)
    (expWireE nEE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true)
    (hne : nEE.eval env [] = nE) (hn : nAE.eval env [] = nA) :
    SpecCost env []
      (elabAt geGadgets [] (off + 8) env
        (Circ.call "gIdealIQFT" [expWireE, nEE, nAE] mp))
      geIQFTReq geDefs 64 (geCtxIQ dim nA nE) :=
  Meaning.SpecCost.intro
    (gIdealIQFT_elab_cost env env off expWireE nEE nAE mp hmp nA nE hne hn)
    (gIdealIQFT_R_count_parsed dim nA nE)

/-! ### §18g ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`gIdealIQFT` at `expWire = 0, nE = 8, nA = 4`, `dim = 64`:
`0 < nA = 4` ✓; `0 < nE − nA = 4` ✓; `nE − nA = 4 ≤ nA = 4` ✓; `expWire + nE = 8 ≤ dim = 64` ✓.
AND THE POINT IS NOT VACUOUS EITHER: at this witness the `rot` key is `12`, not `0`, so the
column is about a circuit that genuinely contains synthesised rotations. -/

theorem gIdealIQFT_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 8) []
        (Circ.call "gIdealIQFT" [.lit 0, .lit 8, .lit 4] MapExpr.idM))
      geIQFTReq geDefs 64 (geCtxIQ 64 4 8) :=
  gIdealIQFT_R_count_parsed_holds 64 4 8 [] 0
    (.lit 0) (.lit 8) (.lit 4) MapExpr.idM rfl rfl rfl

/-- AND THE NUMBERS ARE NOT `0`.  `{ t := 12, cliff := 32, rot := 12 }` — the pair §10.5 measured
    on 2026-08-25 (then as four windows of width 2); one read per bit is the same gate sequence. -/
theorem gIdealIQFT_circuit_costs_twelve_rotations :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 []
        (Circ.call "gIdealIQFT" [.lit 0, .lit 8, .lit 4] MapExpr.idM))
      = some { t := 12, cliff := 32, rot := 12 } := rfl

/-- THE SECOND WIDTH, so the agreement is not a coincidence at one point:
    `(expWire, nE, nA) = (0, 6, 2)` gives `{ t := 6, cliff := 12 }` and `rot = 0` — with registers
    of width `2` every ladder is at most one rung long, so there is nothing to synthesise. -/
theorem gIdealIQFT_circuit_costs_six_t_at_width_two :
    Circ.cost? [] []
      (elabAt geGadgets [] 20 []
        (Circ.call "gIdealIQFT" [.lit 0, .lit 6, .lit 2] MapExpr.idM))
      = some { t := 6, cliff := 12 } := rfl

theorem gIdealIQFT_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "gIdealIQFT" [.lit 0, .lit 8, .lit 4] MapExpr.idM) = none := rfl

/-- **THE COLUMN CAN REFUSE, AND THE LADDER IS WHAT IT REFUSES ON.**  Stated at an ARBITRARY
`Cost`: a witness whose `rot` is not the Σ over `rotIdealRead` is rejected, which is what separates
a column that reads the ladder LENGTHS from one that only counts gates. -/
theorem gIdealIQFT_refutes_a_wrong_rot (dim nA nE : Nat) (kc : Cost)
    (hk : kc.rot ≠ ∑ mv ∈ Finset.range nE, (idealReadCost 1 nA mv).rot) :
    ¬ specCostOK geIQFTReq geDefs 64 (geCtxIQ dim nA nE) kc := by
  intro h
  have hgood := gIdealIQFT_R_count_parsed dim nA nE
  have hmem : (ResKey.rot,
      SExpr.sum "p" (.var "nE")
        (SExpr.app "rotIdealRead" [.lit 1, .var "nA", .var "p"]))
      ∈ geIQFTReq.resource := by
    rw [gIdealIQFT_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [idealIQFTCost] at h2
  exact hk (by exact_mod_cast h2.symm)

/-- AND THE CONTROL IS INHABITED — at `(nA, nE) = (4, 8)` the true `rot` is `12`, so `11` is
REJECTED. -/
theorem gIdealIQFT_refutes_eleven_rotations :
    ¬ specCostOK geIQFTReq geDefs 64 (geCtxIQ 64 4 8) { rot := 11 } :=
  gIdealIQFT_refutes_a_wrong_rot 64 4 8 { rot := 11 } (by decide)

-- §18 — the two nested varying-cell loops, and the first `rot` column (2026-08-25)
#print axioms evalF_min_one
#print axioms evalF_max_sub_one
#print axioms ladder_reflect
#print axioms crz_t_sum
#print axioms crz_rot_sum
#print axioms crz_cliff_sum
#print axioms gIdealIQFTRead_defines
#print axioms gIdealIQFT_defines
#print axioms gIdealIQFTRead_elab_cost
#print axioms gIdealIQFT_elab_cost
#print axioms ladderLen_value
#print axioms ladderSum_value
#print axioms tIdealRead_value
#print axioms rotIdealRead_value
#print axioms cliffIdealRead_value
#print axioms gIdealIQFT_resource_is_the_parse
#print axioms gIdealIQFT_R_count_parsed
#print axioms gIdealIQFT_R_count_parsed_holds
#print axioms gIdealIQFT_column_is_satisfiable
#print axioms gIdealIQFT_circuit_costs_twelve_rotations
#print axioms gIdealIQFT_circuit_costs_six_t_at_width_two
#print axioms gIdealIQFT_unelaborated_call_refuses_to_price
#print axioms gIdealIQFT_refutes_a_wrong_rot
#print axioms gIdealIQFT_refutes_eleven_rotations

end FormalRV.Audit.GidneyEkera2021.ResourceProof
