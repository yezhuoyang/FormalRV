import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Adders

/-!
# Gidney2025 resource proof: `gQftMeasure`

The column of `gQftMeasure`, the semi-classical QFT's ladder: the reusable pieces
(`cost_call_head_forRange_sum_bdd`, `cif_fan_cost`), the context, trip cost and total
(`gCtxQ`, `qftTrip`, `qftTotal`), the spec half (`toffQft_evalF`, `measQft_evalF`,
`cliffQft_evalF`), the arithmetic, four closed forms and a reflection (`qft_toff_sum`, ...,
`qft_cliff_sum`), the circuit half (`gQftStage_elab_cost`, `gQftMeasure_elab_cost`), the weld
(`gQftMeasure_R_count_parsed_holds`) and the controls.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)

/-! ## §17 **`gQftMeasure` — THE THIRTEENTH COLUMN, AND THE SEMI-CLASSICAL QFT'S OWN**

§7 listed this one as blocked on "A + the nested `for 1 ≤ d < min(g, u+1)`".  Blocker A was
already shut; the nested loop is not a rule at all — it is a `for` of `when c[…]: CX(…)`, whose
cost is its trip count because `Circ.costN?` charges a `cif` **by its body** (`GateLang.lean:2017`,
`if n == 0 then b.costN? 0 …`).  §17a states that once, generically in the four index expressions,
and both fans of every trip go through it.

**THE `Σ` RUNS THE INDICES BACKWARDS, AND THAT IS THE WHOLE OF THE ARITHMETIC.**  The circuit's
trip `u` fans over `min(g, u+1)`; the `cliffQft` line sums `cliffGrad(g, w, k)` over `k < w−1`,
whose `min` is `min(g, w−k)`.  Those are the SAME multiset — `k = w−2−u` — and
`Finset.sum_range_reflect` is the step, exactly as §8's `rzCost` sum needed it.  Stated rather
than absorbed: if the artifact ever re-indexes one side, `qft_cliff_sum` is the line that fails.

THE `w` IN `cliffQft(w, g) = w + Σ …` IS THE `w` HADAMARDS, ONE PER `gQftStage`, AND ITS PLACE IS
NOT COSMETIC: our per-trip Clifford count is `2·(min − 1) + (14g − 15) + 1`, and the trailing `+1`
is the trip's own stage.  `1 + (w−1)` of those is the leading `w`.  A column that put the stage
Cliffords inside `cliffGrad` would agree on the total and disagree on every partial sum. -/

qparmspec_def gQftReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gQftMeasure"

/-! ### §17a THE TWO REUSABLE PIECES

Neither is a new induction.  `cost_call_head_forRange_sum_bdd` is `elab_call_idM`, `elab_seq`,
`elab_forRange`, `Grover.cost_seq` and §15a's bounded rule composed — the same wrapper
`cost_call_forRange_sum_bdd` already is, for a body whose loop carries a straight-line prefix. -/

theorem cost_call_head_forRange_sum_bdd {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    {name : String} {d : GadgetDef} (hfind : GadgetEnv.find gGadgets name = some d)
    (args : List GExpr) {mm : MapExpr} (hm : mm.isId = true)
    (hrev : FormalRV.Shor.Program.GateLang.isRev name = false)
    {hd : Circ} {v : String} {lo hi : GExpr} {cell : Circ}
    (hbody : d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq hd (Circ.forRange v lo hi cell))
    (c0 : Cost) (hhd : (elabAt gGadgets aenv (f + 1) eenv hd).costN? 0 lenv aenv = some c0)
    (x : Nat → Cost) (nv : Nat) (hn : hi.eval eenv aenv - lo.eval eenv aenv = nv)
    (hcell : ∀ k, k < nv →
      (elabAt gGadgets aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
        = some (x k)) :
    (elabAt gGadgets aenv (f + 3) eenv (Circ.call name args mm)).costN? 0 lenv aenv
      = some (c0 + { t     := ∑ k ∈ Finset.range nv, (x k).t
                   , toff  := ∑ k ∈ Finset.range nv, (x k).toff
                   , cliff := ∑ k ∈ Finset.range nv, (x k).cliff
                   , rot   := ∑ k ∈ Finset.range nv, (x k).rot
                   , meas  := ∑ k ∈ Finset.range nv, (x k).meas }) := by
  show (elabAt gGadgets aenv (f + 2 + 1) eenv (Circ.call name args mm)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 2) eenv hfind args hm hrev, hbody,
      show f + 2 = f + 1 + 1 from rfl, FormalRV.QParam.elab_seq,
      FormalRV.QParam.elab_forRange, hn]
  exact FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hhd (cost_unrollAsc_sum_bdd lenv aenv 0 x nv hcell)

/-- **A `for 1 ≤ d < B` OF `when c[…]: CX(…)` COSTS `B − 1` CLIFFORDS** — generic in all four
    index expressions, because the `cif` guard never reaches the tally. -/
theorem cif_fan_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bnd sE aE bE : GExpr) (nv : Nat) (hb : bnd.eval eenv aenv = nv + 1) :
    (elabAt gGadgets aenv (f + 3) eenv
      (Circ.forRange "d" (.lit 1) bnd (Circ.cif sE (Circ.CX aE bE)))).costN? 0 lenv aenv
      = some { cliff := nv } := by
  rw [show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_forRange, hb,
      show nv + 1 - (GExpr.lit 1).eval eenv aenv = nv from by
        show nv + 1 - 1 = nv
        omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
    ({ cliff := 1 } : Cost) (fun k => rfl) nv) ?_
  simp only [Option.some_inj, Cost.mk.injEq]
  and_intros <;> omega

/-- ANTI-VACUITY for §17a — the fan really does count, and the `when` really is transparent:
    a two-trip fan costs `1`, a five-trip fan costs `4`. -/
theorem cif_fan_cost_is_satisfiable :
    Circ.cost? [] [] (elabAt gGadgets [] 3 []
        (Circ.forRange "d" (.lit 1) (.lit 5) (Circ.cif (.lit 0) (Circ.CX (.lit 1) (.lit 2)))))
      = some { cliff := 4 } := rfl

/-! ### §17b THE CONTEXT, THE TRIP COST AND THE TOTAL -/

noncomputable def gCtxQ (dim w g : Nat) : Ctx := ctxOf gTopReq dim [("w", w), ("g", g)]

theorem gCtxQ_vars (dim w g : Nat) :
    (gCtxQ dim w g).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w", ((w : ℕ) : ℂ)), ("g", ((g : ℕ) : ℂ)) ] := rfl

/-- trip `k` (the loop runs `u = 1 + k`): TWO fans of `min(g, u+1) − 1` CX, one
    `gidneyAddNoCarry(g)` and one `gQftStage`.  Written at `g = jg + 2` for the same reason §16's
    trips are written at `j`: `gidneyAddNoCarry_elab_cost` is stated there. -/
def qftTrip (jg k : Nat) : Cost :=
  { t := 7 * (jg + 1), toff := jg + 1
  , cliff := 2 * (min (jg + 2) (k + 2) - 1) + 14 * jg + 14
  , meas := jg + 2 }

def qftTotal (w jg : Nat) : Cost :=
  { t     := ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).t
  , toff  := ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).toff
  , cliff := 1 + ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).cliff
  , rot   := ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).rot
  , meas  := 1 + ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).meas }

/-! ### §17c THE SPEC HALF -/

theorem gToffQft_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffQft") = some ("toffQft", d)
      ∧ d.params = ["w", "g"]
      ∧ d.body = SExpr.mul (SExpr.sub (.var "w") (.lit 1)) (SExpr.sub (.var "g") (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasQft_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measQft") = some ("measQft", d)
      ∧ d.params = ["w", "g"]
      ∧ d.body =
          SExpr.add (.var "w")
            (SExpr.mul (SExpr.sub (.var "w") (.lit 1)) (SExpr.sub (.var "g") (.lit 1))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffQft_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffQft") = some ("cliffQft", d)
      ∧ d.params = ["w", "g"]
      ∧ d.body =
          SExpr.add (.var "w")
            (SExpr.sum "k" (SExpr.sub (.var "w") (.lit 1))
              (SExpr.app "cliffGrad" [.var "g", .var "w", .var "k"])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffGrad_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffGrad") = some ("cliffGrad", d)
      ∧ d.params = ["g", "w", "j"]
      ∧ d.body =
          SExpr.add
            (SExpr.mul (.lit 2)
              (SExpr.max (.lit 0)
                (SExpr.sub (SExpr.min (.var "g") (SExpr.sub (.var "w") (.var "j"))) (.lit 1))))
            (SExpr.app "cliffAdd" [.var "g"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffAdd_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffAdd") = some ("cliffAdd", d)
      ∧ d.params = ["n"]
      ∧ d.body = SExpr.sub (SExpr.mul (.lit 14) (.var "n")) (.lit 15) :=
  ⟨_, rfl, rfl, rfl⟩

/-- RAIL MATERIAL — the ℕ bridge for `.min`.  §8's `gGradientPrep` did this inline at a literal
    `2`; a `Σ` body needs it at two arbitrary sub-expressions. -/
theorem evalF_min_nat (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) (av bv : Nat)
    (ha : SExpr.evalF de f c a = ((av : ℕ) : ℂ)) (hb : SExpr.evalF de f c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF de f c (.min a b) = ((min av bv : ℕ) : ℂ) := by
  rw [evalF_min_any, ha, hb]
  by_cases h : av ≤ bv
  · have hre : (((av : ℕ) : ℂ)).re ≤ (((bv : ℕ) : ℂ)).re := by
      simp only [Complex.natCast_re]; exact_mod_cast h
    rw [if_pos hre, Nat.min_eq_left h]
  · have hre : ¬ (((av : ℕ) : ℂ)).re ≤ (((bv : ℕ) : ℂ)).re := by
      simp only [Complex.natCast_re, not_le]
      exact_mod_cast (by omega : bv < av)
    rw [if_neg hre, Nat.min_eq_right (by omega)]

/-- `max(0, e)` where `e` already reads as a ℕ — which is what a ℕ-monus `resource` line means. -/
theorem evalF_max_zero_nat (de : DefEnv) (f : Nat) (c : Ctx) (a b : SExpr) (bv : Nat)
    (ha : SExpr.evalF de f c a = ((0 : ℕ) : ℂ))
    (hb : SExpr.evalF de f c b = ((bv : ℕ) : ℂ)) :
    SExpr.evalF de f c (.max a b) = ((bv : ℕ) : ℂ) := by
  rw [evalF_max_any, ha, hb, if_pos (by simp)]

theorem cliffAdd_app_value (F : Nat) (c : Ctx) (nE : SExpr) (nv : Nat)
    (hn : SExpr.evalF gDefs F c nE = ((nv : ℕ) : ℂ)) (h15 : 15 ≤ 14 * nv) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "cliffAdd" [nE]) = ((14 * nv - 15 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffAdd_lookup
  rw [evalF_app_any gDefs F c "cliffAdd" "cliffAdd" [nE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with
      vars := (["n"].zip ([nE].map (fun a => SExpr.evalF gDefs F c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  exact evalF_sub_nat gDefs F c1 _ _ _ 15 h15
    (evalF_mul_nat gDefs F c1 _ _ 14 _ (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hn1]))
    (evalF_lit_any _ _ _ _)

/-- `cliffGrad(g, w, j) = 2·(min(g, w−j) − 1) + (14g − 15)`, at arbitrary arguments.
    THE `max(0, ·)` IS DISCHARGED, NOT DROPPED: it is `min(g, w−j) − 1`, and `2 ≤ g` together
    with `1 ≤ w − j` is exactly what makes it non-negative — the block's own `requires` supplies
    the first and the `Σ`'s own bound the second. -/
theorem cliffGrad_app_value (F : Nat) (c : Ctx) (gE wE jE : SExpr) (gv wv jv : Nat)
    (hg : SExpr.evalF gDefs (F + 1) c gE = ((gv : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 1) c wE = ((wv : ℕ) : ℂ))
    (hj : SExpr.evalF gDefs (F + 1) c jE = ((jv : ℕ) : ℂ))
    (hjw : jv ≤ wv) (h2 : 2 ≤ gv) (h1 : 1 ≤ wv - jv) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "cliffGrad" [gE, wE, jE])
      = ((2 * (min gv (wv - jv) - 1) + (14 * gv - 15) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffGrad_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "cliffGrad" "cliffGrad" [gE, wE, jE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["g", "w", "j"].zip ([gE, wE, jE].map (fun a => SExpr.evalF gDefs (F + 1) c a)))
        ++ c.vars } with hc1
  have hg1 : c1.lookupVar "g" = ((gv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hg]
  have hw1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hj1 : c1.lookupVar "j" = ((jv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hj]
  refine evalF_add_nat gDefs (F + 1) c1 _ _ (2 * (min gv (wv - jv) - 1)) (14 * gv - 15) ?_
    (cliffAdd_app_value F c1 _ gv (by rw [evalF_var_any, hg1]) (by omega))
  refine evalF_mul_nat gDefs (F + 1) c1 _ _ 2 _ (evalF_lit_any _ _ _ _) ?_
  exact evalF_max_zero_nat gDefs (F + 1) c1 _ _ _ (evalF_lit_any _ _ _ _)
    (evalF_sub_nat gDefs (F + 1) c1 _ _ _ 1 (by omega)
      (evalF_min_nat gDefs (F + 1) c1 _ _ gv (wv - jv) (by rw [evalF_var_any, hg1])
        (evalF_sub_nat gDefs (F + 1) c1 _ _ _ _ hjw
          (by rw [evalF_var_any, hw1]) (by rw [evalF_var_any, hj1])))
      (evalF_lit_any _ _ _ _))

theorem toffQft_evalF (dim w g : Nat) (hw : 1 ≤ w) (hg : 1 ≤ g) :
    SExpr.evalF gDefs 64 (gCtxQ dim w g) (.app "toffQft" [.var "w", .var "g"])
      = (((w - 1) * (g - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffQft_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxQ dim w g) "toffQft" "toffQft"
        [SExpr.var "w", SExpr.var "g"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxQ dim w g with vars :=
      (["w", "g"].zip ([SExpr.var "w", SExpr.var "g"].map
        (fun a => SExpr.evalF gDefs 63 (gCtxQ dim w g) a))) ++ (gCtxQ dim w g).vars } with hc1
  have hw1 : c1.lookupVar "w" = ((w : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxQ_vars]
  have hg1 : c1.lookupVar "g" = ((g : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxQ_vars]
  exact evalF_mul_nat gDefs 63 c1 _ _ _ _
    (evalF_sub_nat gDefs 63 c1 _ _ w 1 hw (by rw [evalF_var_any, hw1]) (evalF_lit_any _ _ _ _))
    (evalF_sub_nat gDefs 63 c1 _ _ g 1 hg (by rw [evalF_var_any, hg1]) (evalF_lit_any _ _ _ _))

theorem measQft_evalF (dim w g : Nat) (hw : 1 ≤ w) (hg : 1 ≤ g) :
    SExpr.evalF gDefs 64 (gCtxQ dim w g) (.app "measQft" [.var "w", .var "g"])
      = ((w + (w - 1) * (g - 1) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasQft_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxQ dim w g) "measQft" "measQft"
        [SExpr.var "w", SExpr.var "g"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxQ dim w g with vars :=
      (["w", "g"].zip ([SExpr.var "w", SExpr.var "g"].map
        (fun a => SExpr.evalF gDefs 63 (gCtxQ dim w g) a))) ++ (gCtxQ dim w g).vars } with hc1
  have hw1 : c1.lookupVar "w" = ((w : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxQ_vars]
  have hg1 : c1.lookupVar "g" = ((g : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxQ_vars]
  exact evalF_add_nat gDefs 63 c1 _ _ w _ (by rw [evalF_var_any, hw1])
    (evalF_mul_nat gDefs 63 c1 _ _ _ _
      (evalF_sub_nat gDefs 63 c1 _ _ w 1 hw (by rw [evalF_var_any, hw1]) (evalF_lit_any _ _ _ _))
      (evalF_sub_nat gDefs 63 c1 _ _ g 1 hg (by rw [evalF_var_any, hg1]) (evalF_lit_any _ _ _ _)))

theorem cliffQft_evalF (dim w g : Nat) (hw : 1 ≤ w) (hg : 2 ≤ g) :
    SExpr.evalF gDefs 64 (gCtxQ dim w g) (.app "cliffQft" [.var "w", .var "g"])
      = ((w + ∑ k ∈ Finset.range (w - 1), (2 * (min g (w - k) - 1) + (14 * g - 15)) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffQft_lookup
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxQ dim w g) "cliffQft" "cliffQft"
        [SExpr.var "w", SExpr.var "g"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxQ dim w g with vars :=
      (["w", "g"].zip ([SExpr.var "w", SExpr.var "g"].map
        (fun a => SExpr.evalF gDefs 63 (gCtxQ dim w g) a))) ++ (gCtxQ dim w g).vars } with hc1
  have hw1 : c1.lookupVar "w" = ((w : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxQ_vars]
  have hg1 : c1.lookupVar "g" = ((g : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxQ_vars]
  refine evalF_add_nat gDefs 63 c1 _ _ w _ (by rw [evalF_var_any, hw1]) ?_
  refine Eq.trans (evalF_sum_nat gDefs 63 c1 "k" _ _ (w - 1)
      (fun k => 2 * (min g (w - k) - 1) + (14 * g - 15)) ?_ ?_) ?_
  · rw [evalF_sub_nat gDefs 63 c1 _ _ w 1 hw (by rw [evalF_var_any, hw1]) (evalF_lit_any _ _ _ _)]
    simp [toN]
  · intro i hi
    have hwv : (c1.withVar "k" ((i : ℕ) : ℂ)).lookupVar "w" = ((w : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
    have hgv : (c1.withVar "k" ((i : ℕ) : ℂ)).lookupVar "g" = ((g : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hg1]; simp [Ctx.lookupVar]
    have hkv : (c1.withVar "k" ((i : ℕ) : ℂ)).lookupVar "k" = ((i : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    rw [show (63 : Nat) = 61 + 2 from rfl,
        cliffGrad_app_value 61 _ _ _ _ g w i (by rw [evalF_var_any, hgv])
          (by rw [evalF_var_any, hwv]) (by rw [evalF_var_any, hkv])
          (by omega) hg (by omega)]
  · rw [sum_map_range_eq_finset_sum]

/-! ### §17d THE ARITHMETIC — FOUR CLOSED FORMS, AND THE REFLECTION -/

theorem qft_toff_sum (w jg : Nat) :
    ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).toff = (w - 1) * (jg + 1) := by
  simp [qftTrip, Finset.sum_const, Finset.card_range, mul_comm]

theorem qft_t_sum (w jg : Nat) :
    ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).t = 7 * ((w - 1) * (jg + 1)) := by
  simp [qftTrip, Finset.sum_const, Finset.card_range]; ring

theorem qft_meas_sum (w jg : Nat) :
    ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).meas = (w - 1) * (jg + 2) := by
  simp [qftTrip, Finset.sum_const, Finset.card_range, mul_comm]

theorem qft_rot_sum (w jg : Nat) :
    ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).rot = 0 := by
  simp [qftTrip]

/-- the `meas:` line's two shapes meet: `w` stage outcomes plus `(w−1)(g−1)` adder slots is
    `1` (the hoisted stage) plus `(w−1)` trips of `(g−1) + 1`.  NOT `omega`'s job — the products
    are non-linear in `w−1`, which is why `(w−1)·(jg+2)` has to be split by `ring` first. -/
theorem qft_meas_total (w jg : Nat) (hw : 1 ≤ w) :
    1 + (w - 1) * (jg + 2) = w + (w - 1) * (jg + 1) := by
  have hsplit : (w - 1) * (jg + 2) = (w - 1) * (jg + 1) + (w - 1) := by ring
  omega

/-- **THE REFLECTION.**  The circuit fans over `min(g, u+1)` at trip `u`; the `cliffQft`
    line sums `min(g, w−k)` over `k < w−1`.  `k = w−2−u` matches them term for term, and
    `Finset.sum_range_reflect` is the whole of the step. -/
theorem qft_cliff_sum (w jg : Nat) (hw : 1 ≤ w) :
    1 + ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).cliff
      = w + ∑ k ∈ Finset.range (w - 1),
          (2 * (min (jg + 2) (w - k) - 1) + (14 * (jg + 2) - 15)) := by
  have hrefl : ∑ k ∈ Finset.range (w - 1),
        (2 * (min (jg + 2) (w - k) - 1) + (14 * (jg + 2) - 15))
      = ∑ k ∈ Finset.range (w - 1),
        (2 * (min (jg + 2) (k + 2) - 1) + (14 * (jg + 2) - 15)) := by
    rw [← Finset.sum_range_reflect
      (fun j => 2 * (min (jg + 2) (j + 2) - 1) + (14 * (jg + 2) - 15)) (w - 1)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [Finset.mem_range] at hk
    congr 3
    omega
  have hcell : ∀ k : Nat, (qftTrip jg k).cliff
      = (2 * (min (jg + 2) (k + 2) - 1) + (14 * (jg + 2) - 15)) + 1 := by
    intro k; simp only [qftTrip]; omega
  rw [hrefl, Finset.sum_congr rfl (fun k _ => hcell k), Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  omega

/-! ### §17e THE CIRCUIT HALF -/

theorem gQftStage_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gQftStage" = some d
      ∧ d.params = ["base", "k", "mb"]
      ∧ d.body =
          Circ.seq (Circ.H (GExpr.add (.var "base") (.var "k")))
            (Circ.measure (GExpr.add (.var "base") (.var "k")) (.var "mb")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gQftStage_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bE kE mbE : GExpr) (m : MapExpr) (hm : m.isId = true) :
    (elabAt gGadgets aenv (f + 3) eenv (Circ.call "gQftStage" [bE, kE, mbE] m)).costN? 0 lenv aenv
      = some { cliff := 1, meas := 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gQftStage_defines
  rw [show f + 3 = f + 2 + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 2) eenv hfind [bE, kE, mbE] hm,
      hparams, hbody]
  rfl

theorem gQftMeasure_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gQftMeasure" = some d
      ∧ d.params = ["base", "w", "gradBase", "g", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.call "gQftStage"
              [.var "base", GExpr.sub (.var "w") (.lit 1), .var "cb"] MapExpr.idM)
            (Circ.forRange "u" (.lit 1) (.var "w")
              (Circ.seq
                (Circ.forRange "d" (.lit 1)
                  (GExpr.ifLt (.var "g") (GExpr.add (.var "u") (.lit 1)) (.var "g")
                    (GExpr.add (.var "u") (.lit 1)))
                  (Circ.cif (GExpr.sub (GExpr.add (.var "cb") (.var "u")) (.var "d"))
                    (Circ.CX
                      (GExpr.sub (GExpr.sub (GExpr.add (.var "base") (.var "w")) (.lit 1))
                        (.var "u"))
                      (GExpr.add (.var "gradBase")
                        (GExpr.mul (.lit 3)
                          (GExpr.sub (GExpr.sub (.var "g") (.var "d")) (.lit 1)))))))
                (Circ.seq
                  (Circ.embed (.var "gradBase")
                    (Circ.call "gidneyAddNoCarry"
                      [.var "g",
                       GExpr.add (GExpr.add (.var "cb") (.var "w"))
                         (GExpr.mul (GExpr.sub (.var "u") (.lit 1))
                           (GExpr.sub (.var "g") (.lit 1)))] MapExpr.idM))
                  (Circ.seq
                    (Circ.forRange "d" (.lit 1)
                      (GExpr.ifLt (.var "g") (GExpr.add (.var "u") (.lit 1)) (.var "g")
                        (GExpr.add (.var "u") (.lit 1)))
                      (Circ.cif (GExpr.sub (GExpr.add (.var "cb") (.var "u")) (.var "d"))
                        (Circ.CX
                          (GExpr.sub (GExpr.sub (GExpr.add (.var "base") (.var "w")) (.lit 1))
                            (.var "u"))
                          (GExpr.add (.var "gradBase")
                            (GExpr.mul (.lit 3)
                              (GExpr.sub (GExpr.sub (.var "g") (.var "d")) (.lit 1)))))))
                    (Circ.call "gQftStage"
                      [.var "base",
                       GExpr.sub (GExpr.sub (.var "w") (.lit 1)) (.var "u"),
                       GExpr.add (.var "cb") (.var "u")] MapExpr.idM))))) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem gQftMeasure_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bE wE gbE gE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (wv jg : Nat)
    (hwE : wE.eval eenv aenv = wv) (hgE : gE.eval eenv aenv = jg + 2) :
    (elabAt gGadgets aenv (f + 24) eenv
        (Circ.call "gQftMeasure" [bE, wE, gbE, gE, cbE] m)).costN? 0 lenv aenv
      = some (qftTotal wv jg) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gQftMeasure_defines
  have hsub := hbody
  refine Eq.trans (cost_call_head_forRange_sum_bdd eenv lenv (f + 21) hfind
    [bE, wE, gbE, gE, cbE] hm rfl (by rw [hparams, hsub]; rfl)
    { cliff := 1, meas := 1 }
    (gQftStage_elab_cost eenv lenv (f + 19) _ _ _ MapExpr.idM rfl)
    (qftTrip jg) (wv - 1) ?_ ?_) ?_
  · show wE.eval eenv aenv - 1 = wv - 1
    rw [hwE]
  · intro k hk
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cif_fan_cost (("u", (1 : Nat) + k) :: eenv) lenv (f + 17) _ _ _ _
        (min (jg + 2) (k + 2) - 1) ?_)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (cost_embed (("u", (1 : Nat) + k) :: eenv) lenv (f + 18) _ _ _
          (gidneyAddNoCarry_elab_cost (("u", (1 : Nat) + k) :: eenv) lenv (f + 1) _ _
            MapExpr.idM rfl jg hgE))
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (cif_fan_cost (("u", (1 : Nat) + k) :: eenv) lenv (f + 15) _ _ _ _
            (min (jg + 2) (k + 2) - 1) ?_)
          (gQftStage_elab_cost (("u", (1 : Nat) + k) :: eenv) lenv (f + 15) _ _ _
            MapExpr.idM rfl)))) ?_
    · show (if gE.eval eenv aenv < (1 : Nat) + k + 1 then gE.eval eenv aenv
            else (1 : Nat) + k + 1) = (min (jg + 2) (k + 2) - 1) + 1
      rw [hgE]; split <;> omega
    · show (if gE.eval eenv aenv < (1 : Nat) + k + 1 then gE.eval eenv aenv
            else (1 : Nat) + k + 1) = (min (jg + 2) (k + 2) - 1) + 1
      rw [hgE]; split <;> omega
    · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, qftTrip, Cost.mk.injEq]
      and_intros <;> first | omega | trivial
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, qftTotal, Cost.mk.injEq]
    and_intros <;> first | omega | trivial

/-! ### §17f **THE THIRTEENTH COLUMN, WELDED** -/

theorem gQftMeasure_resource_is_the_parse :
    gQftReq.resource =
      [ (ResKey.toffoli, .app "toffQft" [.var "w", .var "g"])
      , (ResKey.t, .mul (.lit 7) (.app "toffQft" [.var "w", .var "g"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measQft" [.var "w", .var "g"])
      , (ResKey.clifford, .app "cliffQft" [.var "w", .var "g"]) ] := rfl

theorem gQftMeasure_R_count_parsed (dim w jg : Nat) (hw : 1 ≤ w) :
    specCostOK gQftReq gDefs 64 (gCtxQ dim w (jg + 2)) (qftTotal w jg) := by
  intro key val hmem
  rw [gQftMeasure_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := (qftTotal w jg).toff) ?_
    rw [toffQft_evalF dim w (jg + 2) hw (by omega)]
    refine congrArg _ ?_
    rw [show jg + 2 - 1 = jg + 1 from by omega]
    simp only [qftTotal, qft_toff_sum]
  · refine toI_of_natCast_eq (m := (qftTotal w jg).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (toffQft_evalF dim w (jg + 2) hw (by omega))]
    refine congrArg _ ?_
    rw [show jg + 2 - 1 = jg + 1 from by omega]
    simp only [qftTotal, qft_t_sum]
  · refine toI_of_natCast_eq (m := (qftTotal w jg).rot) ?_
    rw [evalF_lit_any]
    exact congrArg _ (by simp only [qftTotal, qft_rot_sum])
  · refine toI_of_natCast_eq (m := (qftTotal w jg).meas) ?_
    rw [measQft_evalF dim w (jg + 2) hw (by omega)]
    refine congrArg _ ?_
    rw [show jg + 2 - 1 = jg + 1 from by omega]
    simp only [qftTotal, qft_meas_sum]
    exact (qft_meas_total w jg hw).symm
  · refine toI_of_natCast_eq (m := (qftTotal w jg).cliff) ?_
    rw [cliffQft_evalF dim w (jg + 2) hw (by omega)]
    refine congrArg _ ?_
    show w + ∑ k ∈ Finset.range (w - 1),
        (2 * (min (jg + 2) (w - k) - 1) + (14 * (jg + 2) - 15))
      = 1 + ∑ k ∈ Finset.range (w - 1), (qftTrip jg k).cliff
    exact (qft_cliff_sum w jg hw).symm

/-- **`gQftMeasure`'s COLUMN HOLDS** — five keys, all five constrained. -/
theorem gQftMeasure_R_count_parsed_holds (dim wv jg : Nat) (env : VarEnv) (off : Nat)
    (bE wE gbE gE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hwE : wE.eval env [] = wv) (hgE : gE.eval env [] = jg + 2) (hw : 1 ≤ wv) :
    SpecCost env []
      (elabAt gGadgets [] (off + 24) env (Circ.call "gQftMeasure" [bE, wE, gbE, gE, cbE] m))
      gQftReq gDefs 64 (gCtxQ dim wv (jg + 2)) :=
  Meaning.SpecCost.intro
    (gQftMeasure_elab_cost env env off bE wE gbE gE cbE m hm wv jg hwE hgE)
    (gQftMeasure_R_count_parsed dim wv jg hw)

/-- ANTI-VACUITY, **INSIDE THE BLOCK'S OWN `requires`.**  `gQftMeasure` requires
    `0 < w ∧ 2 ≤ g ∧ (gradBase + 3·g ≤ base ∨ (base + w ≤ gradBase ∧ gradBase + 3·g ≤ top))
    ∧ base + w ≤ top ∧ top ≤ dim ∧ cb + w + (w−1)(g−1) ≤ dim ∧ top ≤ cb`.  At `w = 4, g = 3,
    gradBase = 0, base = 16, cb = 64, top = 20, dim = 128`: `0 < 4` ✓, `2 ≤ 3` ✓, `0 + 9 ≤ 16` ✓
    (the gradient below the data word), `16 + 4 = 20 ≤ 20` ✓, `20 ≤ 128` ✓,
    `64 + 4 + 3·2 = 74 ≤ 128` ✓, `20 ≤ 64` ✓ — **every conjunct**, checked numerically. -/
theorem gQftMeasure_column_is_satisfiable :
    SpecCost [("w", 4)] []
      (elabAt gGadgets [] (0 + 24) [("w", 4)]
        (Circ.call "gQftMeasure" [.lit 16, .var "w", .lit 0, .lit 3, .lit 64] MapExpr.idM))
      gQftReq gDefs 64 (gCtxQ 128 4 3) :=
  gQftMeasure_R_count_parsed_holds 128 4 1 [("w", 4)] 0
    (.lit 16) (.var "w") (.lit 0) (.lit 3) (.lit 64) MapExpr.idM rfl rfl rfl (by norm_num)

theorem gQftMeasure_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "gQftMeasure" [.lit 16, .var "w", .lit 0, .lit 3, .lit 64] MapExpr.idM))
      = none := rfl

/-- THE NEGATIVE CONTROL — **THE `min(g, u+1)` GUARD IS REAL.**  At `w = 4` the fan saturates
    at `g`, so widening `g` from `3` to `4` must move the Clifford count by MORE than the adder's
    own `14` per trip if the `min` is being read, and by exactly `3 × 14` if it is being ignored.
    Measured: `3 × 14 = 42` from the adders plus `2` from the one trip whose fan grows — `44`. -/
theorem gQftMeasure_min_guard_is_live :
    Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gQftMeasure" [.lit 16, .lit 4, .lit 0, .lit 4, .lit 64] MapExpr.idM))
      ≠ Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gQftMeasure" [.lit 16, .lit 4, .lit 0, .lit 3, .lit 64] MapExpr.idM)) := by
  decide

end FormalRV.Audit.Gidney2025.ResourceProof
