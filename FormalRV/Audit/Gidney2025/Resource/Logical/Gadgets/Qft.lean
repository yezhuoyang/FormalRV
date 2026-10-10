/-
  FormalRV.Audit.Gidney2025.Resource.Qft — §17-§21.

  * §17 `gQftMeasure` — the thirteenth column, and the semi-classical QFT's own ladder.
  * §19 ⚠⚠⚠ `lookupPP` — the cost model is MEASURED AND EXACT; the blocker was the array.
  * §20 `lookupPP` — the fourteenth column, and the first with a REAL TABLE on both channels.
  * §21 `gLoop1` — the fifteenth column, and the first composite over `lookupPP`.

  Split out of `Gidney2025/ResourceProof.lean` on 2026-08-26; content byte-identical.

  ⚠ THE `private` KEYWORD WAS DROPPED FROM 36 HELPER LEMMAS ACROSS THE LANE, AND FROM NOTHING
  ELSE.  Seventeen of them are spent across what are now module boundaries (`qft_*` by §33,
  `l2_*`/`u2_*`/`l3Total_*` by §31, `evalF_sum_fin` by §30/§31/§32/§33), and a `private` cannot
  cross one.  THE SPLIT IS WHAT MADE THOSE CROSSINGS VISIBLE — inside one 17,101-line file they
  were invisible.  Every statement and every proof is unchanged.
-/
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Adders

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

/-! ## §17 ★★★★★★ **`gQftMeasure` — THE THIRTEENTH COLUMN, AND THE SEMI-CLASSICAL QFT'S OWN**

★ §7 listed this one as blocked on "A + the nested `for 1 ≤ d < min(g, u+1)`".  Blocker A was
already shut; the nested loop is not a rule at all — it is a `for` of `when c[…]: CX(…)`, whose
cost is its trip count because `Circ.costN?` charges a `cif` **by its body** (`GateLang.lean:2017`,
`if n == 0 then b.costN? 0 …`).  §17a states that once, generically in the four index expressions,
and both fans of every trip go through it.

⚠⚠ **THE `Σ` RUNS THE INDICES BACKWARDS, AND THAT IS THE WHOLE OF THE ARITHMETIC.**  The circuit's
trip `u` fans over `min(g, u+1)`; the `cliffQft` line sums `cliffGrad(g, w, k)` over `k < w−1`,
whose `min` is `min(g, w−k)`.  Those are the SAME multiset — `k = w−2−u` — and
`Finset.sum_range_reflect` is the step, exactly as §8's `rzCost` sum needed it.  ⚠ Stated rather
than absorbed: if the artifact ever re-indexes one side, `qft_cliff_sum` is the line that fails.

★ THE `w` IN `cliffQft(w, g) = w + Σ …` IS THE `w` HADAMARDS, ONE PER `gQftStage`, AND ITS PLACE IS
NOT COSMETIC: our per-trip Clifford count is `2·(min − 1) + (14g − 15) + 1`, and the trailing `+1`
is the trip's own stage.  `1 + (w−1)` of those is the leading `w`.  A column that put the stage
Cliffords inside `cliffGrad` would agree on the total and disagree on every partial sum. -/

qparmspec_def gQftReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gQftMeasure"

/-! ### §17a THE TWO REUSABLE PIECES

⚠ Neither is a new induction.  `cost_call_head_forRange_sum_bdd` is `elab_call_idM`, `elab_seq`,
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

/-- ★★ **A `for 1 ≤ d < B` OF `when c[…]: CX(…)` COSTS `B − 1` CLIFFORDS** — generic in all four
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

/-- ⚠ ANTI-VACUITY for §17a — the fan really does count, and the `when` really is transparent:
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

/-- ★ trip `k` (the loop runs `u = 1 + k`): TWO fans of `min(g, u+1) − 1` CX, one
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

/-- ★ RAIL MATERIAL — the ℕ bridge for `.min`.  §8's `gGradientPrep` did this inline at a literal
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

/-- ★ `max(0, e)` where `e` already reads as a ℕ — which is what a ℕ-monus `resource` line means. -/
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

/-- ★★★★★ `cliffGrad(g, w, j) = 2·(min(g, w−j) − 1) + (14g − 15)`, at arbitrary arguments.
    ⚠ THE `max(0, ·)` IS DISCHARGED, NOT DROPPED: it is `min(g, w−j) − 1`, and `2 ≤ g` together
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

/-- ★ the `meas:` line's two shapes meet: `w` stage outcomes plus `(w−1)(g−1)` adder slots is
    `1` (the hoisted stage) plus `(w−1)` trips of `(g−1) + 1`.  ⚠ NOT `omega`'s job — the products
    are non-linear in `w−1`, which is why `(w−1)·(jg+2)` has to be split by `ring` first. -/
theorem qft_meas_total (w jg : Nat) (hw : 1 ≤ w) :
    1 + (w - 1) * (jg + 2) = w + (w - 1) * (jg + 1) := by
  have hsplit : (w - 1) * (jg + 2) = (w - 1) * (jg + 1) + (w - 1) := by ring
  omega

/-- ★★★★★ **THE REFLECTION.**  The circuit fans over `min(g, u+1)` at trip `u`; the `cliffQft`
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

/-! ### §17f ★★★★★★ **THE THIRTEENTH COLUMN, WELDED** -/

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

/-- ★★★★★★ **`gQftMeasure`'s COLUMN HOLDS** — five keys, all five constrained. -/
theorem gQftMeasure_R_count_parsed_holds (dim wv jg : Nat) (env : VarEnv) (off : Nat)
    (bE wE gbE gE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hwE : wE.eval env [] = wv) (hgE : gE.eval env [] = jg + 2) (hw : 1 ≤ wv) :
    SpecCost env []
      (elabAt gGadgets [] (off + 24) env (Circ.call "gQftMeasure" [bE, wE, gbE, gE, cbE] m))
      gQftReq gDefs 64 (gCtxQ dim wv (jg + 2)) :=
  Meaning.SpecCost.intro
    (gQftMeasure_elab_cost env env off bE wE gbE gE cbE m hm wv jg hwE hgE)
    (gQftMeasure_R_count_parsed dim wv jg hw)

/-- ⚠ ANTI-VACUITY, **INSIDE THE BLOCK'S OWN `requires`.**  `gQftMeasure` requires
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

/-- ⚠⚠ THE NEGATIVE CONTROL — **THE `min(g, u+1)` GUARD IS REAL.**  At `w = 4` the fan saturates
    at `g`, so widening `g` from `3` to `4` must move the Clifford count by MORE than the adder's
    own `14` per trip if the `min` is being read, and by exactly `3 × 14` if it is being ignored.
    Measured: `3 × 14 = 42` from the adders plus `2` from the one trip whose fan grows — `44`. -/
theorem gQftMeasure_min_guard_is_live :
    Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gQftMeasure" [.lit 16, .lit 4, .lit 0, .lit 4, .lit 64] MapExpr.idM))
      ≠ Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gQftMeasure" [.lit 16, .lit 4, .lit 0, .lit 3, .lit 64] MapExpr.idM)) := by
  decide

/-! ## §19 ⚠⚠⚠ **`lookupPP` — THE COST MODEL IS MEASURED AND EXACT.  THE BLOCKER IS THE ARRAY
CHANNEL, AND IT WOULD MAKE THE COLUMN *HOLLOW*, NOT FALSE.**

**DATED 2026-08-25.  RE-MEASURE BEFORE QUOTING.**

`lookupPP` is the gate for seven of the twelve columns still open (`gLoop1`, `gLoop3Step`,
`gLoop4Step`, `gUnloop3Step` and the three loops over them), so it is the next one to close and
this section is what the next agent should start from.  ★ **The obstacle is NOT a missing loop
rule and NOT the arithmetic.**  Both are measured below and both come out exact:

    powerProduct(k)         cliff = k + 1                 toff = 2^k − k − 1 = toffLk(k)
    powerProductRelease(k)  cliff = 5·(2^k − k − 1) + k+1 meas = 2^k − k − 1
    ⇒ lookupPP(a) cliff    = cliffPPTotal(a) + cxTable(a, W, tOff)   = cliffLk(a, W, tOff)

with `cliffPPTotal(k) = 5·(2^k − k − 1) + 2k + 2` — the artifact's own `define`, matched at four
widths in `lookupPP_cliffPPTotal_at_four_widths` below with **no table**, and at three widths WITH
a table in `lookupPP_cxTable_is_the_only_table_term`.

⚠⚠ **WHAT ACTUALLY BLOCKS IT: `ctxOf` HAS NO ARRAY CHANNEL.**  `cxTable(a, W, tOff)` is
`Σ s < 2^a . popCountBelow(W, Tanf[tOff + s])` — the ONLY `resource` term in this file that reads
an ARRAY.  The spec side reads it through `Ctx.lookupArr`, the circuit side through the
elaborator's `ArrEnv`, and `ctxOf` (`QParamBinding.lean:140`) builds a `Ctx` with
`arrs := []` — there is no argument by which a table can enter.  `ctxOf_has_no_array_channel`
below is that, as a theorem.

★★ **AND THAT IS WHY A COLUMN PROVED AT A `ctxOf` CONTEXT WOULD BE GREEN AND WORTHLESS.**  With
`arrs = []` the spec's `Tanf[·]` reads `0`, so `cxTable` reads `0`; with `aenv = []` the circuit's
`GExpr.idx "Tanf" _` also reads `0`, so `Nat.testBit 0 j` is false and **not one CX of the table
fires**.  Both sides agree — on the empty table.  `lookupPP_table_is_load_bearing` measures the
gap that agreement hides: at `a = 3, W = 5, tOff = 0` a real table costs **40** Cliffords where the
empty one costs **28**, and `Σ_{s<8} popCount(s,5) = 12` is exactly the difference.

⇒ THE NEXT AGENT SHOULD NOT PROVE `lookupPP` AT `ctxOf`.  Either extend `ctxOf` with an array
argument (rail work, `QParamBinding.lean`, not this file's to edit), or state the column at
`{ ctxOf … with arrs := [("Tanf", …)] }` **paired with the matching `ArrEnv`**, and ship a control
that the two channels carry the same table.  A column that does neither is the
`green-and-dead` pattern with extra steps. -/

/-- ★ `powerProduct`'s cliffords are `k+1` and its Toffolis are `toffLk(k) = 2^k − k − 1`, at four
    widths.  ⚠ MEASURED ON THE ELABORATE, not asserted from the `.prog` text. -/
theorem powerProduct_cost_at_four_widths :
    Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProduct" [.lit 1, .lit 0, .lit 100] MapExpr.idM))
      = some { cliff := 2 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProduct" [.lit 2, .lit 0, .lit 100] MapExpr.idM))
      = some { t := 7, toff := 1, cliff := 3 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProduct" [.lit 3, .lit 0, .lit 100] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 4 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProduct" [.lit 4, .lit 0, .lit 100] MapExpr.idM))
      = some { t := 77, toff := 11, cliff := 5 } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ★ `powerProductRelease`'s cell is `H ⨾ measure ⨾ when c[…]: (ctrl Rz(_,0) ⨾ X)` — `1 + 3 + 1`
    Cliffords, the `3` being `crzCost 0`, the frozen leaf price `256e8a20` corrected.  So the
    release is `5·(2^k − k − 1) + k + 1` Cliffords and `2^k − k − 1` measurements. -/
theorem powerProductRelease_cost_at_four_widths :
    Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProductRelease" [.lit 1, .lit 0, .lit 100, .lit 0] MapExpr.idM))
      = some { cliff := 2 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProductRelease" [.lit 2, .lit 0, .lit 100, .lit 0] MapExpr.idM))
      = some { cliff := 8, meas := 1 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProductRelease" [.lit 3, .lit 0, .lit 100, .lit 0] MapExpr.idM))
      = some { cliff := 24, meas := 4 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "powerProductRelease" [.lit 4, .lit 0, .lit 100, .lit 0] MapExpr.idM))
      = some { cliff := 60, meas := 11 } :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ★★ **`lookupPP` MINUS ITS TABLE IS `cliffPPTotal`, EXACTLY, AT FOUR WIDTHS**:
    `4, 11, 28, 65` against `5·(2^k−k−1) + 2k + 2 = 4, 11, 28, 65`.  ⚠ THIS IS THE MEASUREMENT
    THAT SAYS THE ARITHMETIC IS NOT THE BLOCKER. -/
theorem lookupPP_cliffPPTotal_at_four_widths :
    (Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 1, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { cliff := 4 })
  ∧ (Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 2, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { t := 7, toff := 1, cliff := 11, meas := 1 })
  ∧ (Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 3, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { t := 28, toff := 4, cliff := 28, meas := 4 })
  ∧ (Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 4, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { t := 77, toff := 11, cliff := 65, meas := 11 })
  ∧ (∀ k ∈ [1, 2, 3, 4], 5 * (2 ^ k - k - 1) + 2 * k + 2
        = [4, 11, 28, 65][[1, 2, 3, 4].idxOf k]!) :=
  ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- ⚠⚠⚠ **`ctxOf` CANNOT CARRY A TABLE.**  Every `Ctx` this file builds has `arrs = []`, so every
    array read in a `resource` line reads `0`.  Stated at two of this file's own contexts so a
    change to `ctxOf` moves this line. -/
theorem ctxOf_has_no_array_channel (dim D cl md w g : Nat) :
    (gCtxD dim D cl md).arrs = [] ∧ (gCtxQ dim w g).arrs = []
  ∧ (gCtxD dim D cl md).lookupArr "Tanf" 7 = 0
  ∧ (gCtxQ dim w g).lookupArr "Tanf" 7 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ⚠⚠ **THE TABLE IS LOAD-BEARING, AND THE EMPTY ONE HIDES IT.**  At `a = 3, W = 5, tOff = 0`
    with `Tanf i = i`, `lookupPP` costs `40` Cliffords; with no table at all it costs `28`.  The
    `12` between them is `Σ_{s<8} popCount(s, 5)` — `cxTable(3, 5, 0)`, to the unit.  ⇒ a column
    proved with `aenv = []` and `arrs = []` would be TRUE and would test NOTHING. -/
theorem lookupPP_table_is_load_bearing :
    Circ.cost? [] [("Tanf", fun i => i)] (elabAt gGadgets [("Tanf", fun i => i)] 60 []
        (Circ.call "lookupPP" [.lit 3, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 40, meas := 4 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 60 []
        (Circ.call "lookupPP" [.lit 3, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 28, meas := 4 }
  ∧ (∑ s ∈ Finset.range 8, popCount s 5) = 12
  ∧ 28 + (∑ s ∈ Finset.range 8, popCount s 5) = 40 :=
  ⟨rfl, rfl, by decide, by decide⟩

/-- ⚠ …and the same at two more widths, so the `12` is not a coincidence of one table:
    `Σ_{s<2} popCount(s,5) = 1` and `Σ_{s<4} popCount(s,5) = 4`, against `5 − 4` and `15 − 11`. -/
theorem lookupPP_cxTable_is_the_only_table_term :
    Circ.cost? [] [("Tanf", fun i => i)] (elabAt gGadgets [("Tanf", fun i => i)] 60 []
        (Circ.call "lookupPP" [.lit 1, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { cliff := 5 }
  ∧ Circ.cost? [] [("Tanf", fun i => i)] (elabAt gGadgets [("Tanf", fun i => i)] 60 []
        (Circ.call "lookupPP" [.lit 2, .lit 5, .lit 0, .lit 100, .lit 200, .lit 1, .lit 0]
          MapExpr.idM)) = some { t := 7, toff := 1, cliff := 15, meas := 1 }
  ∧ (∑ s ∈ Finset.range 2, popCount s 5) = 1
  ∧ (∑ s ∈ Finset.range 4, popCount s 5) = 4 :=
  ⟨rfl, rfl, by decide, by decide⟩


/-! ## §20 ★★★★★★ **`lookupPP` — THE FOURTEENTH COLUMN, AND THE FIRST WITH A REAL TABLE ON BOTH
CHANNELS.  §19's BLOCKER IS DISSOLVED WITHOUT TOUCHING `ctxOf`.**

**2026-08-25.**  §19 above measured this gadget's cost model exactly and named the obstacle:
`Binding.ctxOf` builds `arrs := []`, so a column proved at a plain `ctxOf` context reads
`Tanf[·] = 0` on the SPEC side; with `aenv = []` the CIRCUIT's `GExpr.idx` reads `0` too, and the
two agree ON THE EMPTY TABLE.  `lookupPP_table_is_load_bearing` measured the `12` Cliffords that
agreement hides.

★★ **THE ROUTE TAKEN IS THE SECOND ONE §19 NAMES**, and it needs no rail edit: the column is stated
at `{ ctxOf … with arrs := [("Tanf", …)] }` PAIRED with the matching `ArrEnv`, both generated from
ONE `tb : ℕ → ℕ`.  `gLookupPP_channels_carry_one_table` is the control that the ℂ-valued spec
channel and the ℕ-valued circuit channel carry the SAME table — two obligations, deliberately not
one — and `gLookupPP_column_is_not_table_blind` is the numeric proof that the claim MOVES with the
table (`40` against `28` at `a = 3, W = 5, tOff = 0`).

⚠⚠ **NOTHING IN §19's MEASUREMENT IS RETRACTED.**  The arithmetic came out exactly as §19 said it
would; what §19 did not see is that the `arrs` field is writable AT THE LANE, so `ctxOf`'s hole
never had to be filled to state the column honestly.  ★ A `ctxOf`-only column would still have been
green and worthless; that verdict stands, and §19's numbers stay as the evidence for it.

★ `powerProduct` and `powerProductRelease` are proved at **ABSTRACT** width here, not at the four
literal widths §19 pinned — each is a NESTED loop whose INNER bound is `2^i`, priced by §15a's
BOUNDED rule twice over with the geometric sums `ppGeomFwd` / `ppGeomRev` in between.  **No new
induction**: `cost_unrollAsc_sum_bdd` carries both levels, and §12b's `gMaskCell` /
`gSum_testBit_eq_popCount` are the table loop's cell and sum unchanged.

⚠ `specCostOK` constrains FIVE keys and **all five are proved here** (`toffoli` / `t` / `clifford` /
`rot` / `meas`).  `depth` / `width` / `ops` / `qubits` are not constrained by `specCostOK` at all.

⚠ FAITHFULNESS: `lookupPP`'s `clifford` line is the ONLY `resource` term in `Gidney2025.prog`
that reads an ARRAY.  Gidney 2025 publishes Toffolis and qubits only (`tbl:logical-costs`), so the
`clifford` agreement here is an INTERNAL-CONSISTENCY theorem — circuit against our own line — and
must not be described as paper agreement.  The `toffoli` line `toffLk(a) = 2^a − a − 1` IS the
paper's unary-iteration lookup Toffoli count. -/


qparmspec_def gLkReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "lookupPP"

/-! ### §20a THE ARITHMETIC — two geometric sums, both with a ℕ-monus side condition -/

theorem pp_lt_two_pow (m : Nat) : m < 2 ^ m := Nat.lt_two_pow_self

theorem ppGeomFwd : ∀ m : Nat, ∑ u ∈ Finset.range m, (2 ^ (u + 1) - 1) = 2 ^ (m + 1) - 2 - m := by
  intro m
  induction m with
  | zero => simp
  | succ p ih =>
      have h1 : p + 1 < 2 ^ (p + 1) := pp_lt_two_pow (p + 1)
      have h2 : 2 ^ (p + 1 + 1) = 2 ^ (p + 1) + 2 ^ (p + 1) := by ring
      rw [Finset.sum_range_succ, ih]
      omega

theorem ppGeomRev : ∀ n : Nat, ∑ j ∈ Finset.range n, (2 ^ j - 1) = 2 ^ n - 1 - n := by
  intro n
  induction n with
  | zero => simp
  | succ p ih =>
      have h1 : p < 2 ^ p := pp_lt_two_pow p
      have h2 : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by ring
      rw [Finset.sum_range_succ, ih]
      omega

/-! ### §20b THE COST WITNESSES -/

def ppCost (k : Nat) : Cost :=
  { t := 7 * (2 ^ k - k - 1), toff := 2 ^ k - k - 1, cliff := k + 1 }

def ppRelCost (k : Nat) : Cost :=
  { cliff := 5 * (2 ^ k - k - 1) + k + 1, meas := 2 ^ k - k - 1 }

def cxTableN (a W tOff : Nat) (tb : Nat → Nat) : Nat :=
  ∑ s ∈ Finset.range (2 ^ a), popCount (tb (tOff + s)) W

def lookupPPCost (a W tOff : Nat) (tb : Nat → Nat) : Cost :=
  { t := 7 * (2 ^ a - a - 1), toff := 2 ^ a - a - 1
  , cliff := 5 * (2 ^ a - a - 1) + 2 * a + 2 + cxTableN a W tOff tb
  , meas := 2 ^ a - a - 1 }

/-! ### §20c THE REUSABLE `for`-OVER-A-BODY RULE -/

theorem cost_forRange_body_sum {aenv : ArrEnv} (lenv : VarEnv) (f : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (cell : Circ) (x : Nat → Cost) (nv : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = nv)
    (hcell : ∀ k, k < nv →
      (elabAt gGadgets aenv f ((v, lo.eval env aenv + k) :: env) cell).costN? 0 lenv aenv
        = some (x k)) :
    (elabAt gGadgets aenv (f + 1) env (Circ.forRange v lo hi cell)).costN? 0 lenv aenv
      = some { t     := ∑ k ∈ Finset.range nv, (x k).t
             , toff  := ∑ k ∈ Finset.range nv, (x k).toff
             , cliff := ∑ k ∈ Finset.range nv, (x k).cliff
             , rot   := ∑ k ∈ Finset.range nv, (x k).rot
             , meas  := ∑ k ∈ Finset.range nv, (x k).meas } := by
  rw [FormalRV.QParam.elab_forRange gGadgets aenv f env v lo hi cell, hn]
  exact cost_unrollAsc_sum_bdd lenv aenv 0 x nv hcell

/-! ### §20d THE LEAF PRICES AT THE ELABORATE -/

theorem cost_elab_X {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (q : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.X q)).costN? 0 lenv aenv = some { cliff := 1 } := rfl

theorem cost_elab_CX {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (a b : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.CX a b)).costN? 0 lenv aenv
      = some { cliff := 1 } := rfl

theorem cost_elab_CCX {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat) (a b c : GExpr) :
    (elabAt gGadgets aenv (f + 1) env (Circ.CCX a b c)).costN? 0 lenv aenv
      = some { t := 7, toff := 1 } := rfl

/-- ★ the release cell — `H ⨾ measure ⨾ when c[…]: (ctrl Rz(_,0) ⨾ X)` — is `5` Cliffords and one
    measurement, at ANY wire expressions.  The `3` inside is `crzCost 0`, the frozen leaf price. -/
theorem cost_elab_release_cell {aenv : ArrEnv} (lenv env : VarEnv) (f : Nat)
    (e1 e2 e3 e4 e5 e6 e7 : GExpr) :
    (elabAt gGadgets aenv (f + 6) env
        (Circ.seq (Circ.H e1)
          (Circ.seq (Circ.measure e2 e3)
            (Circ.cif e4
              (Circ.seq (Circ.ctrl e5 (Circ.Rz e6 (.lit 0))) (Circ.X e7)))))).costN? 0 lenv aenv
      = some { cliff := 5, meas := 1 } := rfl

/-! ### §20e `powerProduct` — THE AND-TREE, AT ABSTRACT WIDTH -/

theorem gPowerProduct_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "powerProduct" = some d
      ∧ d.params = ["k", "addrBase", "ppBase"]
      ∧ d.body =
          Circ.seq (Circ.X (.var "ppBase"))
            (Circ.seq (Circ.CX (.var "addrBase") (GExpr.add (.var "ppBase") (.lit 1)))
              (Circ.forRange "i" (.lit 1) (.var "k")
                (Circ.seq
                  (Circ.CX (GExpr.add (.var "addrBase") (.var "i"))
                    (GExpr.add (.var "ppBase") (GExpr.pow (.lit 2) (.var "i"))))
                  (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
                    (Circ.CCX (GExpr.add (.var "ppBase") (.var "S"))
                      (GExpr.add (.var "addrBase") (.var "i"))
                      (GExpr.add (GExpr.add (.var "ppBase") (.var "S"))
                        (GExpr.pow (.lit 2) (.var "i")))))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-- outer trip `u` of `powerProduct` binds `i = 1 + u`: one `CX` and `2^(u+1) − 1` Toffolis. -/
def ppTrip (u : Nat) : Cost :=
  { t := (2 ^ (u + 1) - 1) * 7, toff := 2 ^ (u + 1) - 1, cliff := 1 }

set_option maxHeartbeats 1000000 in
theorem gPowerProduct_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kE abE pbE : GExpr) (m : MapExpr) (hm : m.isId = true) (kv : Nat)
    (hkE : kE.eval eenv aenv = kv) (hk : 1 ≤ kv) :
    (elabAt gGadgets aenv (f + 7) eenv
        (Circ.call "powerProduct" [kE, abE, pbE] m)).costN? 0 lenv aenv
      = some (ppCost kv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPowerProduct_defines
  have hsub : d.body.substE (d.params.zip
      ([kE, abE, pbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq (Circ.X (.lit (pbE.eval eenv aenv)))
          (Circ.seq (Circ.CX (.lit (abE.eval eenv aenv))
              (GExpr.add (.lit (pbE.eval eenv aenv)) (.lit 1)))
            (Circ.forRange "i" (.lit 1) (.lit (kE.eval eenv aenv))
              (Circ.seq
                (Circ.CX (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
                  (GExpr.add (.lit (pbE.eval eenv aenv)) (GExpr.pow (.lit 2) (.var "i"))))
                (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
                  (Circ.CCX (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                    (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
                    (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                      (GExpr.pow (.lit 2) (.var "i")))))))) := by
    rw [hparams, hbody]; rfl
  rw [show f + 7 = (f + 6) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 6) eenv hfind [kE, abE, pbE] hm (by decide),
      hsub,
      show f + 6 = (f + 5) + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 5 = (f + 4) + 1 from rfl, FormalRV.QParam.elab_seq]
  -- the outer loop, trip by trip
  have houter : (elabAt gGadgets aenv (f + 4) eenv
      (Circ.forRange "i" (.lit 1) (.lit (kE.eval eenv aenv))
        (Circ.seq
          (Circ.CX (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
            (GExpr.add (.lit (pbE.eval eenv aenv)) (GExpr.pow (.lit 2) (.var "i"))))
          (Circ.forRange "S" (.lit 1) (GExpr.pow (.lit 2) (.var "i"))
            (Circ.CCX (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
              (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
              (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                (GExpr.pow (.lit 2) (.var "i")))))))).costN? 0 lenv aenv
      = some { t     := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).t
             , toff  := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).toff
             , cliff := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).cliff
             , rot   := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).rot
             , meas  := ∑ u ∈ Finset.range (kv - 1), (ppTrip u).meas } := by
    refine cost_forRange_body_sum lenv (f + 3) eenv "i" (.lit 1) (.lit (kE.eval eenv aenv)) _
      ppTrip (kv - 1) (by simp [nexpr_eval, hkE]) ?_
    intro u _
    -- the inner loop is a CONSTANT-cell `for` of `2^(1+u) − 1` trips
    have hbind : ((GExpr.pow (.lit 2) (.var "i")).eval
        (("i", (GExpr.lit 1).eval eenv aenv + u) :: eenv) aenv)
          - ((GExpr.lit 1).eval (("i", (GExpr.lit 1).eval eenv aenv + u) :: eenv) aenv)
        = 2 ^ (u + 1) - 1 := by
      simp [nexpr_eval, Nat.add_comm]
    have hinner := cost_forRange_body_sum (aenv := aenv) lenv (f + 1)
      (("i", (GExpr.lit 1).eval eenv aenv + u) :: eenv) "S" (.lit 1)
      (GExpr.pow (.lit 2) (.var "i"))
      (Circ.CCX (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
        (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
        (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
          (GExpr.pow (.lit 2) (.var "i"))))
      (fun _ => { t := 7, toff := 1 }) (2 ^ (u + 1) - 1) hbind
      (fun k _ => cost_elab_CCX lenv _ f _ _ _)
    rw [show f + 3 = (f + 2) + 1 from rfl, FormalRV.QParam.elab_seq]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cost_elab_CX lenv _ (f + 1) _ _) hinner) ?_
    congr 1
    simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, ppTrip, Cost.mk.injEq,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (cost_elab_X lenv eenv (f + 4) _)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (cost_elab_CX lenv eenv (f + 3) _ _) houter)) ?_
  have hsum : ∑ u ∈ Finset.range (kv - 1), (2 ^ (u + 1) - 1) = 2 ^ kv - kv - 1 := by
    have h := ppGeomFwd (kv - 1)
    have h1 : kv < 2 ^ kv := pp_lt_two_pow kv
    rw [show kv - 1 + 1 = kv from by omega] at h
    omega
  congr 1
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, ppCost, ppTrip, Cost.mk.injEq,
    Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.sum_mul, hsum]
  refine ⟨by omega, by omega, by omega, by simp, by simp⟩

/-! ### §20f `powerProductRelease` — THE MEASUREMENT-BASED UNCOMPUTE, AT ABSTRACT WIDTH

★ The body is written ONCE, as a function of its four argument expressions, so the parse pin
(`_defines`, at the parameter VARIABLES) and the substitution lemma (at LITERALS) are the same
term and cannot drift apart. -/

/-- the parsed body of `powerProductRelease`, as a function of `k / addrBase / ppBase / cb`. -/
def ppRelBody (K AB PB CB : GExpr) : Circ :=
  Circ.seq
    (Circ.forRange "i" (.lit 0) K
      (Circ.forRange "S" (.lit 1)
        (GExpr.pow (.lit 2) (GExpr.sub (GExpr.sub K (.lit 1)) (.var "i")))
        (Circ.seq
          (Circ.H (GExpr.add (GExpr.add PB (.var "S"))
            (GExpr.pow (.lit 2) (GExpr.sub (GExpr.sub K (.lit 1)) (.var "i")))))
          (Circ.seq
            (Circ.measure
              (GExpr.add (GExpr.add PB (.var "S"))
                (GExpr.pow (.lit 2) (GExpr.sub (GExpr.sub K (.lit 1)) (.var "i"))))
              (GExpr.add
                (GExpr.sub
                  (GExpr.add CB
                    (GExpr.mul (GExpr.sub (GExpr.pow (.lit 2) (.var "i")) (.lit 1))
                      (GExpr.pow (.lit 2) (GExpr.sub K (.var "i")))))
                  (.var "i"))
                (GExpr.sub (.var "S") (.lit 1))))
            (Circ.cif
              (GExpr.add
                (GExpr.sub
                  (GExpr.add CB
                    (GExpr.mul (GExpr.sub (GExpr.pow (.lit 2) (.var "i")) (.lit 1))
                      (GExpr.pow (.lit 2) (GExpr.sub K (.var "i")))))
                  (.var "i"))
                (GExpr.sub (.var "S") (.lit 1)))
              (Circ.seq
                (Circ.ctrl (GExpr.add PB (.var "S"))
                  (Circ.Rz (GExpr.sub (GExpr.sub (GExpr.add AB K) (.lit 1)) (.var "i")) (.lit 0)))
                (Circ.X (GExpr.add (GExpr.add PB (.var "S"))
                  (GExpr.pow (.lit 2) (GExpr.sub (GExpr.sub K (.lit 1)) (.var "i")))))))))))
    (Circ.seq
      (Circ.forRange "i" (.lit 0) K
        (Circ.CX (GExpr.add AB (.var "i")) (GExpr.add PB (GExpr.pow (.lit 2) (.var "i")))))
      (Circ.X PB))

theorem gPowerProductRelease_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "powerProductRelease" = some d
      ∧ d.params = ["k", "addrBase", "ppBase", "cb"]
      ∧ d.body = ppRelBody (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- outer trip `u`: `2^(k−1−u) − 1` release cells, each `5` Cliffords and one measurement. -/
def ppRelTrip (k u : Nat) : Cost :=
  { cliff := (2 ^ (k - 1 - u) - 1) * 5, meas := (2 ^ (k - 1 - u) - 1) * 1 }

/-- ★ `Σ_{u<k} (2^(k−1−u) − 1) = 2^k − 1 − k` — the reflected geometric sum. -/
theorem ppRelSum (k : Nat) : ∑ u ∈ Finset.range k, (2 ^ (k - 1 - u) - 1) = 2 ^ k - 1 - k := by
  rw [Finset.sum_range_reflect (fun j => 2 ^ j - 1) k, ppGeomRev k]

set_option maxHeartbeats 1000000 in
theorem gPowerProductRelease_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kE abE pbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (kv : Nat)
    (hkE : kE.eval eenv aenv = kv) :
    (elabAt gGadgets aenv (f + 13) eenv
        (Circ.call "powerProductRelease" [kE, abE, pbE, cbE] m)).costN? 0 lenv aenv
      = some (ppRelCost kv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPowerProductRelease_defines
  have hsub : d.body.substE (d.params.zip
      ([kE, abE, pbE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = ppRelBody (.lit (kE.eval eenv aenv)) (.lit (abE.eval eenv aenv))
          (.lit (pbE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  rw [show f + 13 = (f + 12) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 12) eenv hfind [kE, abE, pbE, cbE] hm
        (by decide),
      hsub, ppRelBody,
      show f + 12 = (f + 11) + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 11 = (f + 10) + 1 from rfl]
  -- the RELEASE loop
  have hrel : (elabAt gGadgets aenv ((f + 10) + 1) eenv
      (Circ.forRange "i" (.lit 0) (.lit (kE.eval eenv aenv))
        (Circ.forRange "S" (.lit 1)
          (GExpr.pow (.lit 2)
            (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1)) (.var "i")))
          (Circ.seq
            (Circ.H (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
              (GExpr.pow (.lit 2)
                (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1)) (.var "i")))))
            (Circ.seq
              (Circ.measure
                (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                  (GExpr.pow (.lit 2)
                    (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1)) (.var "i"))))
                (GExpr.add
                  (GExpr.sub
                    (GExpr.add (.lit (cbE.eval eenv aenv))
                      (GExpr.mul (GExpr.sub (GExpr.pow (.lit 2) (.var "i")) (.lit 1))
                        (GExpr.pow (.lit 2)
                          (GExpr.sub (.lit (kE.eval eenv aenv)) (.var "i")))))
                    (.var "i"))
                  (GExpr.sub (.var "S") (.lit 1))))
              (Circ.cif
                (GExpr.add
                  (GExpr.sub
                    (GExpr.add (.lit (cbE.eval eenv aenv))
                      (GExpr.mul (GExpr.sub (GExpr.pow (.lit 2) (.var "i")) (.lit 1))
                        (GExpr.pow (.lit 2)
                          (GExpr.sub (.lit (kE.eval eenv aenv)) (.var "i")))))
                    (.var "i"))
                  (GExpr.sub (.var "S") (.lit 1)))
                (Circ.seq
                  (Circ.ctrl (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                    (Circ.Rz (GExpr.sub (GExpr.sub
                      (GExpr.add (.lit (abE.eval eenv aenv)) (.lit (kE.eval eenv aenv)))
                      (.lit 1)) (.var "i")) (.lit 0)))
                  (Circ.X (GExpr.add (GExpr.add (.lit (pbE.eval eenv aenv)) (.var "S"))
                    (GExpr.pow (.lit 2)
                      (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1))
                        (.var "i")))))))))))).costN? 0 lenv aenv
      = some { t     := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).t
             , toff  := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).toff
             , cliff := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).cliff
             , rot   := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).rot
             , meas  := ∑ u ∈ Finset.range kv, (ppRelTrip kv u).meas } := by
    refine cost_forRange_body_sum lenv (f + 10) eenv "i" (.lit 0) (.lit (kE.eval eenv aenv)) _
      (ppRelTrip kv) kv (by simp [nexpr_eval, hkE]) ?_
    intro u _
    have hbind : ((GExpr.pow (.lit 2)
          (GExpr.sub (GExpr.sub (.lit (kE.eval eenv aenv)) (.lit 1)) (.var "i"))).eval
            (("i", (GExpr.lit 0).eval eenv aenv + u) :: eenv) aenv)
          - ((GExpr.lit 1).eval (("i", (GExpr.lit 0).eval eenv aenv + u) :: eenv) aenv)
        = 2 ^ (kv - 1 - u) - 1 := by
      simp [nexpr_eval, hkE]
    refine Eq.trans (cost_forRange_body_sum (aenv := aenv) lenv (f + 9)
      (("i", (GExpr.lit 0).eval eenv aenv + u) :: eenv) "S" (.lit 1) _ _
      (fun _ => ({ cliff := 5, meas := 1 } : Cost)) (2 ^ (kv - 1 - u) - 1) hbind
      (fun j _ => cost_elab_release_cell lenv _ (f + 3) _ _ _ _ _ _ _)) ?_
    congr 1
    simp only [ppRelTrip, Cost.mk.injEq, Finset.sum_const, Finset.card_range, smul_eq_mul]
    simp
  -- the two un-copy pieces
  have hcx : (elabAt gGadgets aenv (f + 10) eenv
      (Circ.forRange "i" (.lit 0) (.lit (kE.eval eenv aenv))
        (Circ.CX (GExpr.add (.lit (abE.eval eenv aenv)) (.var "i"))
          (GExpr.add (.lit (pbE.eval eenv aenv))
            (GExpr.pow (.lit 2) (.var "i")))))).costN? 0 lenv aenv
      = some { cliff := kv } := by
    refine Eq.trans (cost_forRange_body_sum lenv (f + 9) eenv "i" (.lit 0)
      (.lit (kE.eval eenv aenv)) _ (fun _ => ({ cliff := 1 } : Cost)) kv
      (by simp [nexpr_eval, hkE]) (fun j _ => cost_elab_CX lenv _ (f + 8) _ _)) ?_
    congr 1
    simp
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hrel
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hcx (cost_elab_X lenv eenv (f + 9) _))) ?_
  congr 1
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, ppRelCost, ppRelTrip, Cost.mk.injEq,
    ← Finset.sum_mul, ppRelSum kv]
  have h1 : kv < 2 ^ kv := pp_lt_two_pow kv
  refine ⟨by simp, by simp, by omega, by simp, by omega⟩

/-! ### §20g `lookupPP` — THE CIRCUIT HALF, WITH THE TABLE ON THE `ArrEnv` CHANNEL -/

/-- the parsed body of `lookupPP`, written once as a function of its eight arguments. -/
def lookupPPBody (A W AB PB PosB PosS TOff CB : GExpr) : Circ :=
  Circ.seq (Circ.call "powerProduct" [A, AB, PB] MapExpr.idM)
    (Circ.seq
      (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) A)
        (Circ.forRange "jOut" (.lit 0) W
          (Circ.ite (GPred.testBit (GExpr.idx "Tanf" (GExpr.add TOff (.var "S"))) (.var "jOut"))
            (Circ.CX (GExpr.add PB (.var "S"))
              (GExpr.add PosB (GExpr.mul PosS (.var "jOut"))))
            Circ.skip)))
      (Circ.call "powerProductRelease" [A, AB, PB, CB] MapExpr.idM))

theorem gLookupPP_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "lookupPP" = some d
      ∧ d.params = ["a", "W", "addrBase", "ppBase", "posBase", "posStride", "tOff", "cb"]
      ∧ d.body = lookupPPBody (.var "a") (.var "W") (.var "addrBase") (.var "ppBase")
          (.var "posBase") (.var "posStride") (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★ **THE TABLE `for`, AT ABSTRACT WIDTH AND AT A REAL TABLE.**  Trip `S` fires one `CX` per set
    bit of `Tanf[tOff+S]` below `W`; §12b's `gMaskCell` is exactly that cell and
    `gSum_testBit_eq_popCount` exactly that sum. -/
theorem gLookupPP_table_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (av Wv tv pbv posbv possv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb)) :
    (elabAt gGadgets aenv (f + 3) eenv
        (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) (.lit av))
          (Circ.forRange "jOut" (.lit 0) (.lit Wv)
            (Circ.ite
              (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (.lit tv) (.var "S"))) (.var "jOut"))
              (Circ.CX (GExpr.add (.lit pbv) (.var "S"))
                (GExpr.add (.lit posbv) (GExpr.mul (.lit possv) (.var "jOut"))))
              Circ.skip)))).costN? 0 lenv aenv
      = some { cliff := cxTableN av Wv tv tb } := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 2) eenv "S" (.lit 0)
    (GExpr.pow (.lit 2) (.lit av)) _
    (fun s => ({ cliff := popCount (tb (tv + s)) Wv } : Cost)) (2 ^ av)
    (by simp [nexpr_eval]) ?_) ?_
  · intro s _
    refine Eq.trans (cost_forRange_body_sum (aenv := aenv) lenv (f + 1)
      (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) "jOut" (.lit 0) (.lit Wv) _
      (gMaskCell (tb (tv + s))) Wv (by simp [nexpr_eval]) ?_) ?_
    · intro j _
      by_cases hb : (tb (tv + s)).testBit j
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (.lit tv) (.var "S")))
            (GExpr.var "jOut")).eval
              (("jOut", (GExpr.lit 0).eval (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv + j)
                :: ("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = true := by
          simp [GPred.eval, nexpr_eval, haenv, hb]
        rw [show f + 1 = f + 1 from rfl, FormalRV.QParam.elab_ite_true gGadgets aenv f _ hq,
            gMaskCell, if_pos hb]
        cases f with
        | zero => rfl
        | succ g => exact cost_elab_CX lenv _ g _ _
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (.lit tv) (.var "S")))
            (GExpr.var "jOut")).eval
              (("jOut", (GExpr.lit 0).eval (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv + j)
                :: ("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = false := by
          simp [GPred.eval, nexpr_eval, haenv, hb]
        rw [FormalRV.QParam.elab_ite_false gGadgets aenv f _ hq, gMaskCell, if_neg hb]
        cases f with
        | zero => rfl
        | succ g => rfl
    · congr 1
      simp only [gMaskCell, Cost.mk.injEq, apply_ite Cost.t, apply_ite Cost.toff,
        apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
      refine ⟨by simp, by simp, ?_, by simp, by simp⟩
      simpa using gSum_testBit_eq_popCount (tb (tv + s)) Wv
  · congr 1
    simp [cxTableN]

set_option maxHeartbeats 1000000 in
theorem gLookupPP_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (aE WE abE pbE posbE possE tE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (av Wv tv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (haE : aE.eval eenv aenv = av) (hWE : WE.eval eenv aenv = Wv)
    (htE : tE.eval eenv aenv = tv) (ha : 1 ≤ av) :
    (elabAt gGadgets aenv (f + 16) eenv
        (Circ.call "lookupPP" [aE, WE, abE, pbE, posbE, possE, tE, cbE] m)).costN? 0 lenv aenv
      = some (lookupPPCost av Wv tv tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLookupPP_defines
  have hsub : d.body.substE (d.params.zip
      ([aE, WE, abE, pbE, posbE, possE, tE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = lookupPPBody (.lit (aE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
          (.lit (abE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (posbE.eval eenv aenv))
          (.lit (possE.eval eenv aenv)) (.lit (tE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  rw [show f + 16 = (f + 15) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 15) eenv hfind
        [aE, WE, abE, pbE, posbE, possE, tE, cbE] hm (by decide),
      hsub, lookupPPBody,
      show f + 15 = (f + 14) + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 14 = (f + 13) + 1 from rfl]
  have hpp := gPowerProduct_elab_cost (aenv := aenv) eenv lenv (f + 7)
    (.lit (aE.eval eenv aenv)) (.lit (abE.eval eenv aenv)) (.lit (pbE.eval eenv aenv))
    MapExpr.idM rfl av (by simpa using haE) ha
  have htab := gLookupPP_table_cost (aenv := aenv) eenv lenv (f + 10) av Wv tv
    (pbE.eval eenv aenv) (posbE.eval eenv aenv) (possE.eval eenv aenv) tb haenv
  have hrel := gPowerProductRelease_elab_cost (aenv := aenv) eenv lenv f
    (.lit (aE.eval eenv aenv)) (.lit (abE.eval eenv aenv)) (.lit (pbE.eval eenv aenv))
    (.lit (cbE.eval eenv aenv)) MapExpr.idM rfl av (by simpa using haE)
  rw [haE, hWE, htE] at *
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hpp
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq htab hrel)) ?_
  congr 1
  have h1 : av < 2 ^ av := pp_lt_two_pow av
  simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, ppCost, ppRelCost, lookupPPCost,
    Cost.mk.injEq]
  refine ⟨by omega, by omega, by omega, trivial, by omega⟩

/-! ### §20h THE SPEC HALF — AND THE CONTEXT THAT CARRIES THE TABLE

⚠⚠ §19 named the blocker: `Binding.ctxOf` builds `arrs := []`, so a column proved at a plain
`ctxOf` context reads `Tanf[·] = 0` and asserts a SMALLER number.  This context is `ctxOf` PLUS the
table, and `gLookupPP_column_carries_one_table` below is the control that the SPEC channel
(`Ctx.arrs`, ℂ-valued) and the CIRCUIT channel (`ArrEnv`, ℕ-valued) carry the SAME `tb`. -/

noncomputable def gCtxPP (dim a W tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim [("a", a), ("W", W), ("tOff", tOff)] with
    arrs := [("Tanf", fun j => ((tb j : ℕ) : ℂ))] }

theorem gCtxPP_vars (dim a W tOff : Nat) (tb : Nat → Nat) :
    (gCtxPP dim a W tOff tb).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("a", ((a : ℕ) : ℂ)), ("W", ((W : ℕ) : ℂ))
      , ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxPP_arr (dim a W tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxPP dim a W tOff tb).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxPP]

theorem look_ppA (dim a W tOff : Nat) (tb : Nat → Nat) :
    (gCtxPP dim a W tOff tb).lookupVar "a" = ((a : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxPP_vars]

theorem look_ppW (dim a W tOff : Nat) (tb : Nat → Nat) :
    (gCtxPP dim a W tOff tb).lookupVar "W" = ((W : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxPP_vars]

theorem look_ppT (dim a W tOff : Nat) (tb : Nat → Nat) :
    (gCtxPP dim a W tOff tb).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxPP_vars]

theorem toN_of_natCast (n : Nat) : toN (((n : ℕ) : ℂ)) = n := by simp [toN, toI_natCast]

theorem gCxTable_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cxTable") = some ("cxTable", d)
      ∧ d.params = ["a", "W", "tOff"]
      ∧ d.body = SExpr.sum "s" (SExpr.pow (.lit 2) (.var "a"))
          (SExpr.app "popCountBelow"
            [.var "W", SExpr.idx "Tanf" (SExpr.add (.var "tOff") (.var "s"))]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gToffLk_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffLk") = some ("toffLk", d)
      ∧ d.params = ["a"]
      ∧ d.body = SExpr.sub (SExpr.sub (SExpr.pow (.lit 2) (.var "a")) (.var "a")) (.lit 1) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffPPTotal_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffPPTotal") = some ("cliffPPTotal", d)
      ∧ d.params = ["k"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.mul (.lit 5)
              (SExpr.sub (SExpr.sub (SExpr.pow (.lit 2) (.var "k")) (.var "k")) (.lit 1)))
            (SExpr.mul (.lit 2) (.var "k")))
          (.lit 2) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffLk_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffLk") = some ("cliffLk", d)
      ∧ d.params = ["a", "W", "tOff"]
      ∧ d.body = SExpr.add (SExpr.app "cliffPPTotal" [.var "a"])
          (SExpr.app "cxTable" [.var "a", .var "W", .var "tOff"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ★★★★★★ **`cxTable(a, W, tOff)` READS THE TABLE.**  The ONE `resource` term in this file that
    consults an array; `harr` is the only place the lane's `tb` enters the SPEC side. -/
theorem cxTable_app_value (F : Nat) (c : Ctx) (AE WE TE : SExpr) (av Wv tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hA : SExpr.evalF gDefs (F + 2) c AE = ((av : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 2) c WE = ((Wv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 2) c TE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "cxTable" [AE, WE, TE])
      = ((cxTableN av Wv tv tb : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCxTable_lookup
  set c1 : Ctx := calleeCtx gDefs (F + 2) c d [AE, WE, TE] with hc1
  have hva : c1.lookupVar "a" = ((av : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hA]
  have hvW : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hW]
  have hvT : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, hT]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
    rw [hc1]; exact harr
  refine Eq.trans (evalF_app_sum_nat gDefs (F + 2) c "cxTable" "cxTable" [AE, WE, TE] d "s"
    _ _ (2 ^ av) (fun s => popCount (tb (tv + s)) Wv) hfind hbody ?_ ?_) ?_
  · rw [← hc1, evalF_pow_nat gDefs (F + 2) c1 _ _ 2 av (evalF_lit_any _ _ _ _)
      (by rw [evalF_var_any, hva])]
    exact toN_of_natCast _
  · intro i _
    have hsW : (c1.withVar "s" ((i : ℕ) : ℂ)).lookupVar "W" = ((Wv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hvW]; simp [Ctx.lookupVar]
    have hsT : (c1.withVar "s" ((i : ℕ) : ℂ)).lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hvT]; simp [Ctx.lookupVar]
    have hss : (c1.withVar "s" ((i : ℕ) : ℂ)).lookupVar "s" = ((i : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hsarr : ∀ j, (c1.withVar "s" ((i : ℕ) : ℂ)).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) :=
      fun j => harr1 j
    rw [← hc1, show F + 2 = F + 2 from rfl]
    refine gPopCountBelow_app_value F _ (.var "W")
      (SExpr.idx "Tanf" (SExpr.add (.var "tOff") (.var "s"))) Wv (tb (tv + i))
      (by rw [evalF_var_any, hsW]) ?_
    rw [evalF_idx_any, evalF_add_nat gDefs (F + 1) _ _ _ tv i
        (by rw [evalF_var_any, hsT]) (by rw [evalF_var_any, hss]),
      show toN (((tv + i : ℕ) : ℂ)) = tv + i from toN_of_natCast _]
    exact hsarr (tv + i)
  · rw [cxTableN]

/-- ★ `toffLk(a) = 2^a − a − 1`, with the two ℕ-monus side conditions discharged from `a < 2^a`. -/
theorem toffLk_evalF (dim a W tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF gDefs 64 (gCtxPP dim a W tOff tb) (.app "toffLk" [.var "a"])
      = ((2 ^ a - a - 1 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffLk_lookup
  have h1 : a < 2 ^ a := pp_lt_two_pow a
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxPP dim a W tOff tb) "toffLk" "toffLk" [SExpr.var "a"] d hfind,
      hparams, hbody]
  set c1 : Ctx := { gCtxPP dim a W tOff tb with vars :=
      (["a"].zip ([SExpr.var "a"].map (fun e => SExpr.evalF gDefs 63 (gCtxPP dim a W tOff tb) e)))
        ++ (gCtxPP dim a W tOff tb).vars } with hc1
  have hva : c1.lookupVar "a" = ((a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxPP_vars]
  rw [evalF_sub_nat gDefs 63 c1 _ _ (2 ^ a - a) 1 (by omega)
      (evalF_sub_nat gDefs 63 c1 _ _ (2 ^ a) a (by omega)
        (evalF_pow_nat gDefs 63 c1 _ _ 2 a (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hva]))
        (by rw [evalF_var_any, hva]))
      (evalF_lit_any _ _ _ _)]

/-- ★★★★★★ **`cliffLk(a, W, tOff)` = `cliffPPTotal(a) + cxTable(a, W, tOff)`, AT A REAL TABLE.** -/
theorem cliffLk_evalF (dim a W tOff : Nat) (tb : Nat → Nat) :
    SExpr.evalF gDefs 64 (gCtxPP dim a W tOff tb)
        (.app "cliffLk" [.var "a", .var "W", .var "tOff"])
      = (((lookupPPCost a W tOff tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffLk_lookup
  obtain ⟨dp, hfindp, hparamsp, hbodyp⟩ := gCliffPPTotal_lookup
  have h1 : a < 2 ^ a := pp_lt_two_pow a
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxPP dim a W tOff tb) "cliffLk" "cliffLk"
        [SExpr.var "a", SExpr.var "W", SExpr.var "tOff"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxPP dim a W tOff tb with vars :=
      (["a", "W", "tOff"].zip ([SExpr.var "a", SExpr.var "W", SExpr.var "tOff"].map
        (fun e => SExpr.evalF gDefs 63 (gCtxPP dim a W tOff tb) e)))
        ++ (gCtxPP dim a W tOff tb).vars } with hc1
  have hva : c1.lookupVar "a" = ((a : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxPP_vars]
  have hvW : c1.lookupVar "W" = ((W : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxPP_vars]
  have hvT : c1.lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxPP_vars]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
    rw [hc1]; exact gCtxPP_arr dim a W tOff tb
  -- the table half
  have hcx : SExpr.evalF gDefs 63 c1 (SExpr.app "cxTable" [.var "a", .var "W", .var "tOff"])
      = ((cxTableN a W tOff tb : ℕ) : ℂ) :=
    cxTable_app_value 60 c1 _ _ _ a W tOff tb harr1
      (by rw [evalF_var_any, hva]) (by rw [evalF_var_any, hvW]) (by rw [evalF_var_any, hvT])
  -- the table-free half
  have hpp : SExpr.evalF gDefs 63 c1 (SExpr.app "cliffPPTotal" [.var "a"])
      = ((5 * (2 ^ a - a - 1) + 2 * a + 2 : ℕ) : ℂ) := by
    rw [show (63 : Nat) = 62 + 1 from rfl,
        evalF_app_any gDefs 62 c1 "cliffPPTotal" "cliffPPTotal" [SExpr.var "a"] dp hfindp,
        hparamsp, hbodyp]
    set c2 : Ctx := { c1 with vars :=
        (["k"].zip ([SExpr.var "a"].map (fun e => SExpr.evalF gDefs 62 c1 e))) ++ c1.vars }
      with hc2
    have hvk : c2.lookupVar "k" = ((a : ℕ) : ℂ) := by
      have hstep : c2.lookupVar "k" = SExpr.evalF gDefs 62 c1 (SExpr.var "a") := rfl
      rw [hstep, evalF_var_any, hva]
    rw [evalF_add_nat gDefs 62 c2 _ _ (5 * (2 ^ a - a - 1) + 2 * a) 2
        (evalF_add_nat gDefs 62 c2 _ _ (5 * (2 ^ a - a - 1)) (2 * a)
          (evalF_mul_nat gDefs 62 c2 _ _ 5 (2 ^ a - a - 1) (evalF_lit_any _ _ _ _)
            (evalF_sub_nat gDefs 62 c2 _ _ (2 ^ a - a) 1 (by omega)
              (evalF_sub_nat gDefs 62 c2 _ _ (2 ^ a) a (by omega)
                (evalF_pow_nat gDefs 62 c2 _ _ 2 a (evalF_lit_any _ _ _ _)
                  (by rw [evalF_var_any, hvk]))
                (by rw [evalF_var_any, hvk]))
              (evalF_lit_any _ _ _ _)))
          (evalF_mul_nat gDefs 62 c2 _ _ 2 a (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hvk])))
        (evalF_lit_any _ _ _ _)]
  rw [evalF_add_nat gDefs 63 c1 _ _ (5 * (2 ^ a - a - 1) + 2 * a + 2) (cxTableN a W tOff tb)
      hpp hcx]
  rw [lookupPPCost]

/-! ### §20i ★★★★★★ **THE FOURTEENTH COLUMN, WELDED** -/

theorem gLookupPP_resource_is_the_parse :
    gLkReq.resource =
      [ (ResKey.toffoli, .app "toffLk" [.var "a"])
      , (ResKey.t, .mul (.lit 7) (.app "toffLk" [.var "a"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "toffLk" [.var "a"])
      , (ResKey.clifford, .app "cliffLk" [.var "a", .var "W", .var "tOff"]) ] := rfl

theorem gLookupPP_R_count_parsed (dim a W tOff : Nat) (tb : Nat → Nat) :
    specCostOK gLkReq gDefs 64 (gCtxPP dim a W tOff tb) (lookupPPCost a W tOff tb) := by
  intro key val hmem
  rw [gLookupPP_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).toff) (toffLk_evalF dim a W tOff tb)
  · refine toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 (2 ^ a - a - 1) (evalF_lit_any _ _ _ _)
      (toffLk_evalF dim a W tOff tb)]
    rfl
  · refine toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).rot) ?_
    rw [evalF_lit_any]
    rfl
  · exact toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).meas) (toffLk_evalF dim a W tOff tb)
  · exact toI_of_natCast_eq (m := (lookupPPCost a W tOff tb).cliff)
      (cliffLk_evalF dim a W tOff tb)

/-- ★★★★★★ **`lookupPP`'s COLUMN HOLDS** — all five constrained keys, at a REAL table carried on
    BOTH channels.  `haenv` is the circuit's obligation, `gCtxPP`'s `arrs` the spec's; they are the
    same `tb` by construction and `gLookupPP_channels_carry_one_table` says so as a theorem. -/
theorem gLookupPP_R_count_parsed_holds (dim av Wv tv : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (aE WE abE pbE posbE possE tE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (haenv : ([("Tanf", tb)] : ArrEnv).find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (haE : aE.eval env [("Tanf", tb)] = av) (hWE : WE.eval env [("Tanf", tb)] = Wv)
    (htE : tE.eval env [("Tanf", tb)] = tv) (ha : 1 ≤ av) :
    SpecCost env [("Tanf", tb)]
      (elabAt gGadgets [("Tanf", tb)] (off + 16) env
        (Circ.call "lookupPP" [aE, WE, abE, pbE, posbE, possE, tE, cbE] m))
      gLkReq gDefs 64 (gCtxPP dim av Wv tv tb) :=
  Meaning.SpecCost.intro
    (gLookupPP_elab_cost env env off aE WE abE pbE posbE possE tE cbE m hm av Wv tv tb
      haenv haE hWE htE ha)
    (gLookupPP_R_count_parsed dim av Wv tv tb)

/-! ### §20j ⚠⚠ THE CONTROLS — the two channels, the table's weight, and the refusal -/

/-- ⚠⚠ **ONE TABLE, TWO CHANNELS.**  `Ctx.arrs` is ℂ-valued and read by `SExpr.evalF`; `ArrEnv` is
    ℕ-valued and read by `GExpr.eval`.  This says the column's two obligations are about the SAME
    `tb` — the check §19 asked for, as a theorem rather than a convention. -/
theorem gLookupPP_channels_carry_one_table (dim a W tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxPP dim a W tOff tb).lookupArr "Tanf" j
      = (((GExpr.idx "Tanf" (.lit j)).eval [] [("Tanf", tb)] : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxPP, nexpr_eval]

/-- ⚠⚠⚠ **THE EMPTY TABLE IS A DIFFERENT NUMBER, AND THIS COLUMN IS NOT PROVED AT IT.**  §19's
    `lookupPP_table_is_load_bearing` measured `40` vs `28` on the CIRCUIT; this is the same gap on
    the SPEC side of the very cost this column asserts.  A column proved at `arrs = []` would have
    claimed `28` — true of the empty table, and false of every real one. -/
theorem gLookupPP_column_is_not_table_blind :
    (lookupPPCost 3 5 0 (fun i => i)).cliff = 40
  ∧ (lookupPPCost 3 5 0 (fun _ => 0)).cliff = 28
  ∧ (lookupPPCost 3 5 0 (fun i => i)).cliff ≠ (lookupPPCost 3 5 0 (fun _ => 0)).cliff := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [lookupPPCost, cxTableN] <;> decide

/-- ⚠ ANTI-VACUITY, **INSIDE `lookupPP`'s OWN `requires`**, every conjunct checked numerically at
    `a = 3, W = 5, addrBase = 5, ppBase = 8, posBase = 0, posStride = 1, tOff = 0, cb = 0,
    dim = 128`:
      `0 < a`                              → `0 < 3`            ✓
      `0 < W`                              → `0 < 5`            ✓
      `0 < posStride`                      → `0 < 1`            ✓
      `posBase + posStride·W ≤ addrBase`   → `0 + 1·5 = 5 ≤ 5`  ✓
      `addrBase + a ≤ ppBase`              → `5 + 3 = 8 ≤ 8`    ✓
      `ppBase + 2^a ≤ dim`                 → `8 + 8 = 16 ≤ 128` ✓
      `cb + 2^a − a − 1 ≤ dim`             → `0 + 4 = 4 ≤ 128`  ✓
    ★ and the cost is NONZERO in four of the five keys — `gLookupPP_witness_cost_is_nonzero`. -/
theorem gLookupPP_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i)] (0 + 16) []
        (Circ.call "lookupPP"
          [.lit 3, .lit 5, .lit 5, .lit 8, .lit 0, .lit 1, .lit 0, .lit 0] MapExpr.idM))
      gLkReq gDefs 64 (gCtxPP 128 3 5 0 (fun i => i)) :=
  gLookupPP_R_count_parsed_holds 128 3 5 0 (fun i => i) [] 0
    (.lit 3) (.lit 5) (.lit 5) (.lit 8) (.lit 0) (.lit 1) (.lit 0) (.lit 0) MapExpr.idM rfl
    rfl rfl rfl rfl (by norm_num)

/-- ★ …and the witness prices to the number §19 MEASURED on the elaborate, to the unit. -/
theorem gLookupPP_witness_cost_is_nonzero :
    lookupPPCost 3 5 0 (fun i => i) = { t := 28, toff := 4, cliff := 40, meas := 4 } := by
  simp only [lookupPPCost, cxTableN, Cost.mk.injEq]
  refine ⟨by norm_num, by norm_num, by decide, by norm_num⟩

theorem gLookupPP_unelaborated_call_refuses_to_price (env : VarEnv) (tb : Nat → Nat) :
    Circ.cost? env [("Tanf", tb)]
      (Circ.call "lookupPP"
        [.lit 3, .lit 5, .lit 5, .lit 8, .lit 0, .lit 1, .lit 0, .lit 0] MapExpr.idM) = none :=
  rfl


/-! ## §21 ★★★★★★ **`gLoop1` — THE FIFTEENTH COLUMN, AND THE FIRST COMPOSITE OVER `lookupPP`**

**2026-08-25.**  §19 named `lookupPP` "the gate for seven of the twelve columns still open".  §20
opened it; this is the first one through.  `gLoop1` is the windowed-exponent loop: one `for
0 ≤ j < W1` whose cell is TWO `cxCascade`s, one `lookupPP`, one `gidneyAddNoCarry` under an
`@ shift`, and one `mxDescending`.

★ **NOTHING NEW WAS INVENTED.**  §15a's bounded `cost_call_forRange_sum_bdd` takes the loop, §14d's
`cost_embed` takes the `@ shift`, and the four callee cost lemmas (§6b `cxCascade`/`mxDescending`,
§12c `gidneyAddNoCarry`, §20g `lookupPP`) are used AS SHIPPED.

⚠⚠ **THE `min`'s SECOND ARGUMENT IS A MONUS TRAP, AND THE BLOCK'S OWN `requires` IS WHAT SHUTS
IT.**  `cliffL1`'s cell reads `min(w1, m − j·w1)`.  `SExpr.evalF` subtracts in ℂ, where `m − j·w1`
can be NEGATIVE; ℕ clamps it to `0`; the two `min`s then differ.  `requires W1·w1 < m + w1` gives
`(W1−1)·w1 < m`, so on every LIVE trip `j < W1` we have `j·w1 < m` and the two agree.  `l1_trip_lt`
is that step and it is the ONLY place the hypothesis is spent.  ★ The CIRCUIT half needs no window
hypothesis at all — ℕ-monus is exactly what the circuit computes — which is why
`gLoop1_elab_cost` carries `1 ≤ w1` and `2 ≤ D` and nothing else.

⚠ **THE FIVE FUELS INSIDE THE CELL ARE FIVE DIFFERENT NUMBERS**, because the `seq` spine spends one
per level: at cell fuel `f + 21`, `cxCascade` is at `f + 20`, `lookupPP` at `f + 19`, the `@ shift`
at `f + 18` with `gidneyAddNoCarry` at `f + 17`, `mxDescending` at `f + 17` and the closing
`cxCascade` at `f + 17`.  The column is stated at `off + 23`.

★ MEASURED FIRST (`scripts/ProbeG25Loop1Body.lean`), then proved: at
`W1 = 2, w1 = 2, m = 4, D = 3, tOff = 0, Tanf j = j` the elaborate prices to
`t 42, toff 6, cliff 108, meas 12`, and `108 = 52 + 56` — the two trips DIFFER because trip `1`
reads table rows `4..7` where trip `0` reads `0..3`.  `gLoop1_column_is_not_table_blind` is that
gap as a theorem: with the empty table the two trips COLLAPSE to the same number and the total
falls to `96`.

⚠ `specCostOK` constrains FIVE keys and all five are proved here.  FAITHFULNESS: Gidney 2025
publishes Toffolis and qubits only, so `toffoli` (`toffL1 = W1·(2^w1 − w1 − 1 + D − 1)`) is the
paper-facing line; `t` / `clifford` / `meas` are INTERNAL-CONSISTENCY theorems against our own
`resource` line and must not be described as paper agreement. -/


/-! ### §21a THE TWO `lookupPP` SPEC FUNCTIONS AT **ARBITRARY** ARGUMENT EXPRESSIONS

§20 stated `toffLk` / `cliffLk` at `gCtxPP` only, which is enough for `lookupPP`'s own column and
NOT enough for a caller: `gLoop1`'s `clifford` line reads `cliffLk(w1, D, tOff + j·2^w1)` UNDER a
`Σ` binder, at a context that is `gLoop1`'s, not `lookupPP`'s. -/

theorem toffLk_app_value (F : Nat) (c : Ctx) (AE : SExpr) (av : Nat)
    (hA : SExpr.evalF gDefs F c AE = ((av : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "toffLk" [AE]) = ((2 ^ av - av - 1 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffLk_lookup
  have h1 : av < 2 ^ av := pp_lt_two_pow av
  rw [evalF_app_any gDefs F c "toffLk" "toffLk" [AE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with
      vars := (["a"].zip ([AE].map (fun e => SExpr.evalF gDefs F c e))) ++ c.vars } with hc1
  have hva : c1.lookupVar "a" = ((av : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hA]
  exact evalF_sub_nat gDefs F c1 _ _ (2 ^ av - av) 1 (by omega)
    (evalF_sub_nat gDefs F c1 _ _ (2 ^ av) av (by omega)
      (evalF_pow_nat gDefs F c1 _ _ 2 av (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hva]))
      (by rw [evalF_var_any, hva]))
    (evalF_lit_any _ _ _ _)

theorem cliffLk_app_value (F : Nat) (c : Ctx) (AE WE TE : SExpr) (av Wv tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hA : SExpr.evalF gDefs (F + 3) c AE = ((av : ℕ) : ℂ))
    (hW : SExpr.evalF gDefs (F + 3) c WE = ((Wv : ℕ) : ℂ))
    (hT : SExpr.evalF gDefs (F + 3) c TE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "cliffLk" [AE, WE, TE])
      = (((lookupPPCost av Wv tv tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffLk_lookup
  obtain ⟨dp, hfindp, hparamsp, hbodyp⟩ := gCliffPPTotal_lookup
  have h1 : av < 2 ^ av := pp_lt_two_pow av
  rw [evalF_app_any gDefs (F + 3) c "cliffLk" "cliffLk" [AE, WE, TE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["a", "W", "tOff"].zip ([AE, WE, TE].map (fun e => SExpr.evalF gDefs (F + 3) c e)))
        ++ c.vars } with hc1
  have hva : c1.lookupVar "a" = ((av : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hA]
  have hvW : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hW]
  have hvT : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hT]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by rw [hc1]; exact harr
  have hcx : SExpr.evalF gDefs (F + 3) c1
      (SExpr.app "cxTable" [.var "a", .var "W", .var "tOff"])
      = ((cxTableN av Wv tv tb : ℕ) : ℂ) :=
    cxTable_app_value F c1 _ _ _ av Wv tv tb harr1
      (by rw [evalF_var_any, hva]) (by rw [evalF_var_any, hvW]) (by rw [evalF_var_any, hvT])
  have hpp : SExpr.evalF gDefs (F + 3) c1 (SExpr.app "cliffPPTotal" [.var "a"])
      = ((5 * (2 ^ av - av - 1) + 2 * av + 2 : ℕ) : ℂ) := by
    rw [evalF_app_any gDefs (F + 2) c1 "cliffPPTotal" "cliffPPTotal" [SExpr.var "a"] dp hfindp,
        hparamsp, hbodyp]
    set c2 : Ctx := { c1 with
        vars := (["k"].zip ([SExpr.var "a"].map (fun e => SExpr.evalF gDefs (F + 2) c1 e)))
          ++ c1.vars } with hc2
    have hvk : c2.lookupVar "k" = ((av : ℕ) : ℂ) := by
      have hstep : c2.lookupVar "k" = SExpr.evalF gDefs (F + 2) c1 (SExpr.var "a") := rfl
      rw [hstep, evalF_var_any, hva]
    rw [evalF_add_nat gDefs (F + 2) c2 _ _ (5 * (2 ^ av - av - 1) + 2 * av) 2
        (evalF_add_nat gDefs (F + 2) c2 _ _ (5 * (2 ^ av - av - 1)) (2 * av)
          (evalF_mul_nat gDefs (F + 2) c2 _ _ 5 (2 ^ av - av - 1) (evalF_lit_any _ _ _ _)
            (evalF_sub_nat gDefs (F + 2) c2 _ _ (2 ^ av - av) 1 (by omega)
              (evalF_sub_nat gDefs (F + 2) c2 _ _ (2 ^ av) av (by omega)
                (evalF_pow_nat gDefs (F + 2) c2 _ _ 2 av (evalF_lit_any _ _ _ _)
                  (by rw [evalF_var_any, hvk]))
                (by rw [evalF_var_any, hvk]))
              (evalF_lit_any _ _ _ _)))
          (evalF_mul_nat gDefs (F + 2) c2 _ _ 2 av (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hvk])))
        (evalF_lit_any _ _ _ _)]
  rw [evalF_add_nat gDefs (F + 3) c1 _ _ (5 * (2 ^ av - av - 1) + 2 * av + 2)
      (cxTableN av Wv tv tb) hpp hcx]
  rw [lookupPPCost]

/-! ### §21b `gLoop1` — THE WINDOWED-EXPONENT LOOP, AND THE FIRST COMPOSITE OVER `lookupPP` -/

qparmspec_def gL1Req from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop1"

/-- trip `j`'s record base: `cb + j·(2^w1 − w1 + 2D − 2)` -/
def l1Rec (w1 D cb : GExpr) : GExpr :=
  GExpr.add cb (GExpr.mul (.var "j")
    (GExpr.sub (GExpr.add (GExpr.sub (GExpr.pow (.lit 2) w1) w1) (GExpr.mul (.lit 2) D))
      (.lit 2)))

/-- trip `j`'s table cube: `tOff + j·2^w1` -/
def l1Cube (w1 tO : GExpr) : GExpr :=
  GExpr.add tO (GExpr.mul (.var "j") (GExpr.pow (.lit 2) w1))

/-- the window copy of the exponent slice (and its uncopy) -/
def l1Copy (w1 m eb ab : GExpr) : Circ :=
  Circ.call "cxCascade"
    [GExpr.ifLt w1 (GExpr.sub m (GExpr.mul (.var "j") w1)) w1
       (GExpr.sub m (GExpr.mul (.var "j") w1)),
     .lit 1, GExpr.add eb (GExpr.mul (.var "j") w1), .lit 1, ab] MapExpr.idM

/-- the ANF table, written from the live power-product tree into rail 0 -/
def l1Table (w1 D db pb tO : GExpr) : Circ :=
  Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) w1)
    (Circ.forRange "jOut" (.lit 0) D
      (Circ.ite (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (l1Cube w1 tO) (.var "S")))
          (.var "jOut"))
        (Circ.CX (GExpr.add pb (.var "S")) (GExpr.add db (GExpr.mul (.lit 3) (.var "jOut"))))
        Circ.skip))

/-- ★ the vent: for every set readout bit `b`, a `Z` on every product wire whose cube entry has
    bit `b` set — the phase the X-readout of rail 0 left, cancelled on the live tree -/
def l1Vent (w1 D pb tO rec : GExpr) : Circ :=
  Circ.forRange "b" (.lit 0) D
    (Circ.cif (GExpr.add (GExpr.sub (GExpr.add rec D) (.lit 1)) (.var "b"))
      (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) w1)
        (Circ.ite (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (l1Cube w1 tO) (.var "S")))
            (.var "b"))
          (Circ.Rz (GExpr.add pb (.var "S")) (.lit 0)) Circ.skip)))

/-- the parsed cell of `gLoop1` (repair A, 2026-09-15): copy ; power product ; table ; measured
    adder ; X-readout ; vent ; release ; uncopy.  ⚠ `W1` does NOT appear in the cell — it is the
    trip COUNT and nothing else.  The record sub-bands follow the time order the checker demands:
    adder `D−1`, readout `D`, release `2^w1−w1−1`. -/
def l1Cell (w1 m D eb db ab pb tO cb : GExpr) : Circ :=
  Circ.seq (l1Copy w1 m eb ab)
    (Circ.seq (Circ.call "powerProduct" [w1, ab, pb] MapExpr.idM)
      (Circ.seq (l1Table w1 D db pb tO)
        (Circ.seq (Circ.embed db (Circ.call "gidneyAddNoCarry" [D, l1Rec w1 D cb] MapExpr.idM))
          (Circ.seq (Circ.call "mxDescending"
              [D, db, .lit 3, GExpr.sub (GExpr.add (l1Rec w1 D cb) D) (.lit 1)] MapExpr.idM)
            (Circ.seq (l1Vent w1 D pb tO (l1Rec w1 D cb))
              (Circ.seq (Circ.call "powerProductRelease"
                  [w1, ab, pb, GExpr.sub (GExpr.add (l1Rec w1 D cb) (GExpr.mul (.lit 2) D))
                    (.lit 1)] MapExpr.idM)
                (l1Copy w1 m eb ab)))))))

theorem gLoop1_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop1" = some d
      ∧ d.params = ["W1", "w1", "m", "D", "expBase", "dlogBase", "addrBase", "ppBase",
                    "tOff", "cb"]
      ∧ d.body = Circ.forRange "j" (.lit 0) (.var "W1")
          (l1Cell (.var "w1") (.var "m") (.var "D") (.var "expBase") (.var "dlogBase")
            (.var "addrBase") (.var "ppBase") (.var "tOff") (.var "cb")) :=
  ⟨_, rfl, rfl, rfl⟩

/-- trip `j`: one `lookupPP`, one `gidneyAddNoCarry(D)`, one `mxDescending(D)` and TWO
    `cxCascade(min(w1, m − j·w1))`.  ⚠ `D − 1` and `14D − 15` are ℕ-monus; `2 ≤ D` (the block's own
    `requires`) is what makes both the additive numbers the circuit produces. -/
def l1Trip (w1 m D tv : Nat) (tb : Nat → Nat) (j : Nat) : Cost :=
  { t     := 7 * ((2 ^ w1 - w1 - 1) + (D - 1))
  , toff  := (2 ^ w1 - w1 - 1) + (D - 1)
  , cliff := 2 * min w1 (m - j * w1) + (lookupPPCost w1 D (tv + j * 2 ^ w1) tb).cliff
             + (14 * D - 15) + 2 * D + cxTableN w1 D (tv + j * 2 ^ w1) tb
  , meas  := (2 ^ w1 - w1 - 1) + (2 * D - 1) }

def l1Total (W1 w1 m D tv : Nat) (tb : Nat → Nat) : Cost :=
  { t     := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).t
  , toff  := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).toff
  , cliff := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).cliff
  , rot   := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).rot
  , meas  := ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).meas }

/-- ★ the inline ANF table of `gLoop1` (the cube offset is an expression in the trip variable) -/
theorem gLoop1_table_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (av Wv tv dbv pbv : Nat) (tb : Nat → Nat) (toE : GExpr)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hto : ∀ x y : Nat, toE.eval (("jOut", y) :: ("S", x) :: eenv) aenv = tv) :
    (elabAt gGadgets aenv (f + 3) eenv
        (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) (.lit av))
          (Circ.forRange "jOut" (.lit 0) (.lit Wv)
            (Circ.ite
              (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S"))) (.var "jOut"))
              (Circ.CX (GExpr.add (.lit pbv) (.var "S"))
                (GExpr.add (.lit dbv) (GExpr.mul (.lit 3) (.var "jOut"))))
              Circ.skip)))).costN? 0 lenv aenv
      = some { cliff := cxTableN av Wv tv tb } := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 2) eenv "S" (.lit 0)
    (GExpr.pow (.lit 2) (.lit av)) _
    (fun s => ({ cliff := popCount (tb (tv + s)) Wv } : Cost)) (2 ^ av)
    (by simp [nexpr_eval]) ?_) ?_
  · intro s _
    refine Eq.trans (cost_forRange_body_sum (aenv := aenv) lenv (f + 1)
      (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) "jOut" (.lit 0) (.lit Wv) _
      (gMaskCell (tb (tv + s))) Wv (by simp [nexpr_eval]) ?_) ?_
    · intro j _
      by_cases hb : (tb (tv + s)).testBit j
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S")))
            (GExpr.var "jOut")).eval
              (("jOut", (GExpr.lit 0).eval (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv
                + j) :: ("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = true := by
          simp [GPred.eval, nexpr_eval, haenv, hb, hto]
        rw [FormalRV.QParam.elab_ite_true gGadgets aenv f _ hq, gMaskCell, if_pos hb]
        cases f with
        | zero => rfl
        | succ g => exact cost_elab_CX lenv _ g _ _
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S")))
            (GExpr.var "jOut")).eval
              (("jOut", (GExpr.lit 0).eval (("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv
                + j) :: ("S", (GExpr.lit 0).eval eenv aenv + s) :: eenv) aenv = false := by
          simp [GPred.eval, nexpr_eval, haenv, hb, hto]
        rw [FormalRV.QParam.elab_ite_false gGadgets aenv f _ hq, gMaskCell, if_neg hb]
        cases f with
        | zero => rfl
        | succ g => rfl
    · congr 1
      simp only [gMaskCell, Cost.mk.injEq, apply_ite Cost.t, apply_ite Cost.toff,
        apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
      refine ⟨by simp, by simp, ?_, by simp, by simp⟩
      simpa using gSum_testBit_eq_popCount (tb (tv + s)) Wv
  · congr 1
    simp [cxTableN]

/-- ★ the vent of `gLoop1`: one `Z` per table `CX`, under the readout record -/
theorem gLoop1_vent_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (av Wv tv pbv : Nat) (tb : Nat → Nat) (toE recE : GExpr)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hto : ∀ x y : Nat, toE.eval (("S", y) :: ("b", x) :: eenv) aenv = tv) :
    (elabAt gGadgets aenv (f + 4) eenv
        (Circ.forRange "b" (.lit 0) (.lit Wv)
          (Circ.cif recE
            (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) (.lit av))
              (Circ.ite
                (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S"))) (.var "b"))
                (Circ.Rz (GExpr.add (.lit pbv) (.var "S")) (.lit 0))
                Circ.skip))))).costN? 0 lenv aenv
      = some { cliff := cxTableN av Wv tv tb } := by
  refine Eq.trans (cost_forRange_body_sum lenv (f + 3) eenv "b" (.lit 0) (.lit Wv) _
    (fun b => ({ cliff := ∑ s ∈ Finset.range (2 ^ av),
      (if (tb (tv + s)).testBit b then 1 else 0) } : Cost)) Wv
    (by simp [nexpr_eval]) ?_) ?_
  · intro b _
    rw [show f + 3 = f + 2 + 1 from rfl, FormalRV.QParam.elab_cif]
    show (elabAt gGadgets aenv (f + 2) (("b", (GExpr.lit 0).eval eenv aenv + b) :: eenv)
      (Circ.forRange "S" (.lit 0) (GExpr.pow (.lit 2) (.lit av))
        (Circ.ite (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S"))) (.var "b"))
          (Circ.Rz (GExpr.add (.lit pbv) (.var "S")) (.lit 0)) Circ.skip))).costN?
            0 lenv aenv = _
    refine Eq.trans (cost_forRange_body_sum (aenv := aenv) lenv (f + 1)
      (("b", (GExpr.lit 0).eval eenv aenv + b) :: eenv) "S" (.lit 0)
      (GExpr.pow (.lit 2) (.lit av)) _
      (fun s => gMaskCell (tb (tv + s)) b) (2 ^ av) (by simp [nexpr_eval]) ?_) ?_
    · intro s _
      by_cases hb : (tb (tv + s)).testBit b
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S")))
            (GExpr.var "b")).eval
              (("S", (GExpr.lit 0).eval (("b", (GExpr.lit 0).eval eenv aenv + b) :: eenv) aenv
                + s) :: ("b", (GExpr.lit 0).eval eenv aenv + b) :: eenv) aenv = true := by
          simp [GPred.eval, nexpr_eval, haenv, hb, hto]
        show _ = some (gMaskCell (tb (tv + s)) b)
        rw [FormalRV.QParam.elab_ite_true gGadgets aenv f _ hq, gMaskCell, if_pos hb]
        cases f with
        | zero => rfl
        | succ g => rfl
      · have hq : (GPred.testBit (GExpr.idx "Tanf" (GExpr.add toE (.var "S")))
            (GExpr.var "b")).eval
              (("S", (GExpr.lit 0).eval (("b", (GExpr.lit 0).eval eenv aenv + b) :: eenv) aenv
                + s) :: ("b", (GExpr.lit 0).eval eenv aenv + b) :: eenv) aenv = false := by
          simp [GPred.eval, nexpr_eval, haenv, hb, hto]
        show _ = some (gMaskCell (tb (tv + s)) b)
        rw [FormalRV.QParam.elab_ite_false gGadgets aenv f _ hq, gMaskCell, if_neg hb]
        cases f with
        | zero => rfl
        | succ g => rfl
    · congr 1
      simp only [gMaskCell, Cost.mk.injEq, apply_ite Cost.t, apply_ite Cost.toff,
        apply_ite Cost.cliff, apply_ite Cost.rot, apply_ite Cost.meas]
      and_intros <;> first | rfl | simp
  · congr 1
    have hsum : ∑ b ∈ Finset.range Wv, ∑ s ∈ Finset.range (2 ^ av),
        (if (tb (tv + s)).testBit b then 1 else 0) =
        ∑ s ∈ Finset.range (2 ^ av), popCount (tb (tv + s)) Wv := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun s _ => gSum_testBit_eq_popCount (tb (tv + s)) Wv)
    simp only [Cost.mk.injEq, cxTableN]
    and_intros <;> first | exact hsum | simp

set_option maxHeartbeats 1000000 in
theorem gLoop1_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (W1E w1E mE DE ebE dbE abE pbE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (W1v w1v mv Dv tv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hW1E : W1E.eval eenv aenv = W1v) (hw1E : w1E.eval eenv aenv = w1v)
    (hmE : mE.eval eenv aenv = mv) (hDE : DE.eval eenv aenv = Dv)
    (htE : tE.eval eenv aenv = tv) (hw1 : 1 ≤ w1v) (hD : 2 ≤ Dv) :
    (elabAt gGadgets aenv (f + 24) eenv
        (Circ.call "gLoop1" [W1E, w1E, mE, DE, ebE, dbE, abE, pbE, tE, cbE] mm)).costN?
          0 lenv aenv
      = some (l1Total W1v w1v mv Dv tv tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop1_defines
  have hsub : d.body.substE (d.params.zip
      ([W1E, w1E, mE, DE, ebE, dbE, abE, pbE, tE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "j" (.lit 0) (.lit (W1E.eval eenv aenv))
          (l1Cell (.lit (w1E.eval eenv aenv)) (.lit (mE.eval eenv aenv))
            (.lit (DE.eval eenv aenv)) (.lit (ebE.eval eenv aenv)) (.lit (dbE.eval eenv aenv))
            (.lit (abE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (tE.eval eenv aenv))
            (.lit (cbE.eval eenv aenv))) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 22) hfind
    [W1E, w1E, mE, DE, ebE, dbE, abE, pbE, tE, cbE] hm (by decide) hsub
    (l1Trip w1v mv Dv tv tb) W1v ?_ ?_) rfl
  · show W1E.eval eenv aenv - 0 = W1v
    rw [hW1E]; omega
  · intro k _
    rw [hw1E, hmE, hDE, htE]
    have hmin : (GExpr.ifLt (.lit w1v) (GExpr.sub (.lit mv) (GExpr.mul (.var "j") (.lit w1v)))
          (.lit w1v) (GExpr.sub (.lit mv) (GExpr.mul (.var "j") (.lit w1v)))).eval
            (("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = min w1v (mv - k * w1v) := by
      simp only [nexpr_eval, List.find?_cons, beq_self_eq_true, Option.map_some,
        Option.getD_some, Nat.zero_add]
      rcases Nat.lt_or_ge w1v (mv - k * w1v) with h | h
      · rw [if_pos h]; omega
      · rw [if_neg (by omega)]; omega
    have hcube1 : ∀ x y : Nat, (l1Cube (.lit w1v) (.lit tv)).eval
        (("jOut", y) :: ("S", x) :: ("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = tv + k * 2 ^ w1v := by
      intro x y
      simp [l1Cube, nexpr_eval]
    have hcube2 : ∀ x y : Nat, (l1Cube (.lit w1v) (.lit tv)).eval
        (("S", y) :: ("b", x) :: ("j", (GExpr.lit 0).eval eenv aenv + k) :: eenv) aenv
        = tv + k * 2 ^ w1v := by
      intro x y
      simp [l1Cube, nexpr_eval]
    -- the spine spends one fuel per `seq` level: copy `f+21`, power product `f+20`, table
    -- `f+19`, the placed adder `f+18` (its body `f+17`), readout `f+17`, vent `f+16`, release
    -- `f+15`, uncopy `f+15`
    rw [l1Cell]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (cxCascade_elab_cost _ lenv (f + 18) _ _ _ _ _ MapExpr.idM rfl
        (min w1v (mv - k * w1v)) hmin)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (gPowerProduct_elab_cost _ lenv (f + 13) _ _ _ MapExpr.idM rfl w1v ?_ hw1)
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (gLoop1_table_cost _ lenv (f + 16) w1v Dv (tv + k * 2 ^ w1v) (dbE.eval eenv aenv)
            (pbE.eval eenv aenv) tb _ haenv hcube1)
          (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
            (cost_embed _ lenv (f + 17) _ _ _
              (gidneyAddNoCarry_elab_cost _ lenv f _ _ MapExpr.idM rfl (Dv - 2) ?_))
            (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
              (mxDescending_elab_cost _ lenv (f + 10) _ _ _ _ MapExpr.idM rfl Dv ?_)
              (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
                (gLoop1_vent_cost _ lenv (f + 12) w1v Dv (tv + k * 2 ^ w1v)
                  (pbE.eval eenv aenv) tb _ _ haenv hcube2)
                (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
                  (gPowerProductRelease_elab_cost _ lenv (f + 2) _ _ _ _ MapExpr.idM rfl
                    w1v ?_)
                  (cxCascade_elab_cost _ lenv (f + 12) _ _ _ _ _ MapExpr.idM rfl
                    (min w1v (mv - k * w1v)) hmin)))))))) ?_
    · show (GExpr.lit w1v).eval _ aenv = w1v
      rfl
    · show (GExpr.lit Dv).eval _ aenv = Dv - 2 + 2
      simp only [nexpr_eval]; omega
    · show (GExpr.lit Dv).eval _ aenv = Dv
      rfl
    · show (GExpr.lit w1v).eval _ aenv = w1v
      rfl
    · congr 1
      have hlk : w1v < 2 ^ w1v := pp_lt_two_pow w1v
      simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, l1Trip, cxCascadeCost,
        mxDescCost, lookupPPCost, ppCost, ppRelCost, Cost.mk.injEq]
      refine ⟨by omega, by omega, by omega, trivial, by omega⟩

/-! ### §21c THE SPEC HALF — THREE LINES, ONE OF THEM A `Σ` OVER `cliffLk`

⚠⚠ **THE `min`'s SECOND ARGUMENT IS THE MONUS TRAP, AND THE BLOCK'S OWN `requires` IS WHAT SHUTS
IT.**  `SExpr.evalF` subtracts in ℂ, so `m − j·w1` may be NEGATIVE there while ℕ clamps it to `0`;
`min` then reads two different numbers.  `requires W1·w1 < m + w1` gives `(W1−1)·w1 < m`, so on
every LIVE trip `j < W1` we have `j·w1 < m` and the two agree.  Measured, not waved: `l1_trip_lt`
below is that step, and it is the ONLY place `hm2` is spent. -/

noncomputable def gCtxL1 (dim W1 w1 m D tOff : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [("W1", W1), ("w1", w1), ("m", m), ("D", D), ("tOff", tOff)] with
    arrs := [("Tanf", fun j => ((tb j : ℕ) : ℂ))] }

theorem gCtxL1_vars (dim W1 w1 m D tOff : Nat) (tb : Nat → Nat) :
    (gCtxL1 dim W1 w1 m D tOff tb).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("W1", ((W1 : ℕ) : ℂ)), ("w1", ((w1 : ℕ) : ℂ))
      , ("m", ((m : ℕ) : ℂ)), ("D", ((D : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

theorem gCtxL1_arr (dim W1 w1 m D tOff : Nat) (tb : Nat → Nat) (j : Nat) :
    (gCtxL1 dim W1 w1 m D tOff tb).lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, gCtxL1]

/-- ★ **EVERY LIVE TRIP IS INSIDE THE WINDOW.**  `j < W1` and `W1·w1 < m + w1` give `j·w1 < m`,
    which is what makes the ℂ subtraction inside the `min` non-negative. -/
theorem l1_trip_lt (W1 w1 m j : Nat) (hm2 : W1 * w1 < m + w1) (hj : j < W1) : j * w1 ≤ m := by
  have h : (j + 1) * w1 ≤ W1 * w1 := Nat.mul_le_mul_right w1 hj
  have h2 : (j + 1) * w1 = j * w1 + w1 := by ring
  omega

theorem gToffL1_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL1") = some ("toffL1", d)
      ∧ d.params = ["WW", "wW", "DW"]
      ∧ d.body = SExpr.mul (.var "WW")
          (SExpr.sub (SExpr.add (SExpr.app "toffLk" [.var "wW"]) (.var "DW")) (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL1_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL1") = some ("measL1", d)
      ∧ d.params = ["WW", "wW", "DW"]
      ∧ d.body = SExpr.mul (.var "WW")
          (SExpr.sub
            (SExpr.add (SExpr.app "toffLk" [.var "wW"]) (SExpr.mul (.lit 2) (.var "DW")))
            (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL1_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL1") = some ("cliffL1", d)
      ∧ d.params = ["WW", "wW", "mW", "DW", "tOff"]
      ∧ d.body = SExpr.sum "j" (.var "WW")
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.mul (.lit 2)
                    (SExpr.min (.var "wW")
                      (SExpr.sub (.var "mW") (SExpr.mul (.var "j") (.var "wW")))))
                  (SExpr.app "cliffLk"
                    [.var "wW", .var "DW",
                     SExpr.add (.var "tOff")
                       (SExpr.mul (.var "j") (SExpr.pow (.lit 2) (.var "wW")))]))
                (SExpr.app "cliffAdd" [.var "DW"]))
              (SExpr.mul (.lit 2) (.var "DW")))
            (SExpr.app "cxTable"
              [.var "wW", .var "DW",
               SExpr.add (.var "tOff")
                 (SExpr.mul (.var "j") (SExpr.pow (.lit 2) (.var "wW")))])) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem toffL1_evalF (dim W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 1 ≤ D) :
    SExpr.evalF gDefs 64 (gCtxL1 dim W1 w1 m D tv tb)
        (.app "toffL1" [.var "W1", .var "w1", .var "D"])
      = ((∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL1_lookup
  have hlk : w1 < 2 ^ w1 := pp_lt_two_pow w1
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxL1 dim W1 w1 m D tv tb) "toffL1" "toffL1"
        [SExpr.var "W1", SExpr.var "w1", SExpr.var "D"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxL1 dim W1 w1 m D tv tb with vars :=
      (["WW", "wW", "DW"].zip ([SExpr.var "W1", SExpr.var "w1", SExpr.var "D"].map
        (fun e => SExpr.evalF gDefs 63 (gCtxL1 dim W1 w1 m D tv tb) e)))
        ++ (gCtxL1 dim W1 w1 m D tv tb).vars } with hc1
  have hW : c1.lookupVar "WW" = ((W1 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  have hw : c1.lookupVar "wW" = ((w1 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  have hDv : c1.lookupVar "DW" = ((D : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  rw [evalF_mul_nat gDefs 63 c1 _ _ W1 (2 ^ w1 - w1 - 1 + D - 1)
      (by rw [evalF_var_any, hW])
      (evalF_sub_nat gDefs 63 c1 _ _ (2 ^ w1 - w1 - 1 + D) 1 (by omega)
        (evalF_add_nat gDefs 63 c1 _ _ (2 ^ w1 - w1 - 1) D
          (toffLk_app_value 62 c1 _ w1 (by rw [evalF_var_any, hw]))
          (by rw [evalF_var_any, hDv]))
        (evalF_lit_any _ _ _ _))]
  congr 1
  simp only [l1Trip, Finset.sum_const, Finset.card_range, smul_eq_mul]
  congr 1
  omega

set_option maxHeartbeats 1000000 in
theorem measL1_evalF (dim W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 1 ≤ D) :
    SExpr.evalF gDefs 64 (gCtxL1 dim W1 w1 m D tv tb)
        (.app "measL1" [.var "W1", .var "w1", .var "D"])
      = ((∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL1_lookup
  have hlk : w1 < 2 ^ w1 := pp_lt_two_pow w1
  rw [show (64 : Nat) = 63 + 1 from rfl,
      evalF_app_any gDefs 63 (gCtxL1 dim W1 w1 m D tv tb) "measL1" "measL1"
        [SExpr.var "W1", SExpr.var "w1", SExpr.var "D"] d hfind, hparams, hbody]
  set c1 : Ctx := { gCtxL1 dim W1 w1 m D tv tb with vars :=
      (["WW", "wW", "DW"].zip ([SExpr.var "W1", SExpr.var "w1", SExpr.var "D"].map
        (fun e => SExpr.evalF gDefs 63 (gCtxL1 dim W1 w1 m D tv tb) e)))
        ++ (gCtxL1 dim W1 w1 m D tv tb).vars } with hc1
  have hW : c1.lookupVar "WW" = ((W1 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  have hw : c1.lookupVar "wW" = ((w1 : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  have hDv : c1.lookupVar "DW" = ((D : ℕ) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, evalF_var_any, gCtxL1_vars]
  rw [evalF_mul_nat gDefs 63 c1 _ _ W1 (2 ^ w1 - w1 - 1 + 2 * D - 1)
      (by rw [evalF_var_any, hW])
      (evalF_sub_nat gDefs 63 c1 _ _ (2 ^ w1 - w1 - 1 + 2 * D) 1 (by omega)
        (evalF_add_nat gDefs 63 c1 _ _ (2 ^ w1 - w1 - 1) (2 * D)
          (toffLk_app_value 62 c1 _ w1 (by rw [evalF_var_any, hw]))
          (evalF_mul_nat gDefs 63 c1 _ _ 2 D (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hDv])))
        (evalF_lit_any _ _ _ _))]
  congr 1
  simp only [l1Trip, Finset.sum_const, Finset.card_range, smul_eq_mul]
  congr 1
  omega

set_option maxHeartbeats 1000000 in
theorem cliffL1_evalF (dim W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 2 ≤ D)
    (hm2 : W1 * w1 < m + w1) :
    SExpr.evalF gDefs 64 (gCtxL1 dim W1 w1 m D tv tb)
        (.app "cliffL1" [.var "W1", .var "w1", .var "m", .var "D", .var "tOff"])
      = ((∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL1_lookup
  set c0 : Ctx := gCtxL1 dim W1 w1 m D tv tb with hc0
  set c1 : Ctx := calleeCtx gDefs 63 c0 d
    [SExpr.var "W1", SExpr.var "w1", SExpr.var "m", SExpr.var "D", SExpr.var "tOff"] with hc1
  have hW : c1.lookupVar "WW" = ((W1 : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have hw : c1.lookupVar "wW" = ((w1 : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have hmv : c1.lookupVar "mW" = ((m : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have hDv : c1.lookupVar "DW" = ((D : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have htv : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
    rw [hc1]; simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, hc0, gCtxL1_vars]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by
    rw [hc1]; exact gCtxL1_arr dim W1 w1 m D tv tb
  refine Eq.trans (evalF_app_sum_nat gDefs 63 c0 "cliffL1" "cliffL1" _ d "j" _ _
    W1 (fun j => (l1Trip w1 m D tv tb j).cliff) hfind hbody ?_ ?_) rfl
  · rw [← hc1, evalF_var_any, hW]
    exact toN_of_natCast _
  · intro i hi
    have hlt : i * w1 ≤ m := l1_trip_lt W1 w1 m i hm2 hi
    set c2 : Ctx := c1.withVar "j" ((i : ℕ) : ℂ) with hc2
    have hw2 : c2.lookupVar "wW" = ((w1 : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hw]; simp [Ctx.lookupVar]
    have hm2' : c2.lookupVar "mW" = ((m : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hmv]; simp [Ctx.lookupVar]
    have hD2 : c2.lookupVar "DW" = ((D : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hDv]; simp [Ctx.lookupVar]
    have ht2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← htv]; simp [Ctx.lookupVar]
    have hj2 : c2.lookupVar "j" = ((i : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have harr2 : ∀ j, c2.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := fun j => harr1 j
    rw [evalF_add_nat gDefs 63 c2 _ _
        (2 * min w1 (m - i * w1) + (lookupPPCost w1 D (tv + i * 2 ^ w1) tb).cliff
          + (14 * D - 15) + 2 * D) (cxTableN w1 D (tv + i * 2 ^ w1) tb)
        (evalF_add_nat gDefs 63 c2 _ _
          (2 * min w1 (m - i * w1) + (lookupPPCost w1 D (tv + i * 2 ^ w1) tb).cliff
            + (14 * D - 15)) (2 * D)
          (evalF_add_nat gDefs 63 c2 _ _
            (2 * min w1 (m - i * w1) + (lookupPPCost w1 D (tv + i * 2 ^ w1) tb).cliff)
            (14 * D - 15)
            (evalF_add_nat gDefs 63 c2 _ _ (2 * min w1 (m - i * w1))
              ((lookupPPCost w1 D (tv + i * 2 ^ w1) tb).cliff)
              (evalF_mul_nat gDefs 63 c2 _ _ 2 (min w1 (m - i * w1)) (evalF_lit_any _ _ _ _)
                (evalF_min_nat gDefs 63 c2 _ _ w1 (m - i * w1) (by rw [evalF_var_any, hw2])
                  (evalF_sub_nat gDefs 63 c2 _ _ m (i * w1) hlt (by rw [evalF_var_any, hm2'])
                    (evalF_mul_nat gDefs 63 c2 _ _ i w1 (by rw [evalF_var_any, hj2])
                      (by rw [evalF_var_any, hw2])))))
              (cliffLk_app_value 59 c2 _ _ _ w1 D (tv + i * 2 ^ w1) tb harr2
                (by rw [evalF_var_any, hw2]) (by rw [evalF_var_any, hD2])
                (evalF_add_nat gDefs 62 c2 _ _ tv (i * 2 ^ w1) (by rw [evalF_var_any, ht2])
                  (evalF_mul_nat gDefs 62 c2 _ _ i (2 ^ w1) (by rw [evalF_var_any, hj2])
                    (evalF_pow_nat gDefs 62 c2 _ _ 2 w1 (evalF_lit_any _ _ _ _)
                      (by rw [evalF_var_any, hw2]))))))
            (cliffAdd_app_value 62 c2 _ D (by rw [evalF_var_any, hD2]) (by omega)))
          (evalF_mul_nat gDefs 63 c2 _ _ 2 D (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hD2])))
        (cxTable_app_value 60 c2 _ _ _ w1 D (tv + i * 2 ^ w1) tb harr2
          (by rw [evalF_var_any, hw2]) (by rw [evalF_var_any, hD2])
          (evalF_add_nat gDefs 62 c2 _ _ tv (i * 2 ^ w1) (by rw [evalF_var_any, ht2])
            (evalF_mul_nat gDefs 62 c2 _ _ i (2 ^ w1) (by rw [evalF_var_any, hj2])
              (evalF_pow_nat gDefs 62 c2 _ _ 2 w1 (evalF_lit_any _ _ _ _)
                (by rw [evalF_var_any, hw2])))))]
    congr 1

/-! ### §21d ★★★★★★ **THE FIFTEENTH COLUMN, WELDED** -/

theorem gLoop1_resource_is_the_parse :
    gL1Req.resource =
      [ (ResKey.toffoli, .app "toffL1" [.var "W1", .var "w1", .var "D"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL1" [.var "W1", .var "w1", .var "D"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL1" [.var "W1", .var "w1", .var "D"])
      , (ResKey.clifford,
          .app "cliffL1" [.var "W1", .var "w1", .var "m", .var "D", .var "tOff"]) ] := rfl

/-- ★ the `t:` line is `7 × toffoli`, and the CIRCUIT's `t` is `7 ×` its own Toffolis TRIP BY TRIP,
    so the two meet only after `Finset.mul_sum`. -/
theorem l1_t_is_seven_toff (W1 w1 m D tv : Nat) (tb : Nat → Nat) :
    ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).t
      = 7 * ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).toff := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp only [l1Trip])

theorem l1_rot_zero (W1 w1 m D tv : Nat) (tb : Nat → Nat) :
    ∑ j ∈ Finset.range W1, (l1Trip w1 m D tv tb j).rot = 0 := by
  simp [l1Trip]

theorem gLoop1_R_count_parsed (dim W1 w1 m D tv : Nat) (tb : Nat → Nat) (hD : 2 ≤ D)
    (hm2 : W1 * w1 < m + w1) :
    specCostOK gL1Req gDefs 64 (gCtxL1 dim W1 w1 m D tv tb) (l1Total W1 w1 m D tv tb) := by
  intro key val hmem
  rw [gLoop1_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).toff)
      (toffL1_evalF dim W1 w1 m D tv tb (by omega))
  · refine toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (toffL1_evalF dim W1 w1 m D tv tb (by omega))]
    exact congrArg _ (l1_t_is_seven_toff W1 w1 m D tv tb).symm
  · refine toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).rot) ?_
    rw [evalF_lit_any]
    exact congrArg _ (l1_rot_zero W1 w1 m D tv tb).symm
  · exact toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).meas)
      (measL1_evalF dim W1 w1 m D tv tb (by omega))
  · exact toI_of_natCast_eq (m := (l1Total W1 w1 m D tv tb).cliff)
      (cliffL1_evalF dim W1 w1 m D tv tb hD hm2)

/-- ★★★★★★ **`gLoop1`'s COLUMN HOLDS** — five keys, all five constrained, at a REAL table on both
    channels.  ⚠ `W1*w1 < m + w1` is spent on the SPEC half only (`l1_trip_lt`); the circuit half
    needs no window hypothesis at all, because ℕ-monus IS what the circuit computes. -/
theorem gLoop1_R_count_parsed_holds (dim W1v w1v mv Dv tv : Nat) (tb : Nat → Nat)
    (env : VarEnv) (off : Nat)
    (W1E w1E mE DE ebE dbE abE pbE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (haenv : ([("Tanf", tb)] : ArrEnv).find? (fun p => p.1 == "Tanf") = some ("Tanf", tb))
    (hW1E : W1E.eval env [("Tanf", tb)] = W1v) (hw1E : w1E.eval env [("Tanf", tb)] = w1v)
    (hmE : mE.eval env [("Tanf", tb)] = mv) (hDE : DE.eval env [("Tanf", tb)] = Dv)
    (htE : tE.eval env [("Tanf", tb)] = tv)
    (hw1 : 1 ≤ w1v) (hD : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) :
    SpecCost env [("Tanf", tb)]
      (elabAt gGadgets [("Tanf", tb)] (off + 24) env
        (Circ.call "gLoop1" [W1E, w1E, mE, DE, ebE, dbE, abE, pbE, tE, cbE] mm))
      gL1Req gDefs 64 (gCtxL1 dim W1v w1v mv Dv tv tb) :=
  Meaning.SpecCost.intro
    (gLoop1_elab_cost env env off W1E w1E mE DE ebE dbE abE pbE tE cbE mm hm
      W1v w1v mv Dv tv tb haenv hW1E hw1E hmE hDE htE hw1 hD)
    (gLoop1_R_count_parsed dim W1v w1v mv Dv tv tb hD hm2)

/-- A witness for the resource column only, at a nonconstant ANF table.
`SpecCost` does not assert the semantic precondition. In particular, the historical
`cb = 0` call below is not admitted by the semantic record-separation guard.
Use a separate source-guard witness to claim semantic admissibility. -/
theorem gLoop1_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i)] (0 + 24) []
        (Circ.call "gLoop1"
          [.lit 2, .lit 2, .lit 4, .lit 3, .lit 0, .lit 4, .lit 13, .lit 15, .lit 0, .lit 0]
          MapExpr.idM))
      gL1Req gDefs 64 (gCtxL1 128 2 2 4 3 0 (fun i => i)) :=
  gLoop1_R_count_parsed_holds 128 2 2 4 3 0 (fun i => i) [] 0
    (.lit 2) (.lit 2) (.lit 4) (.lit 3) (.lit 0) (.lit 4) (.lit 13) (.lit 15) (.lit 0) (.lit 0)
    MapExpr.idM rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)

/-- ★ …and the witness prices to the number MEASURED on the elaborate
    (`scripts/ProbeG25Loop1Body.lean`, before repair A: `t 42, toff 6, cliff 108, meas 12`; the
    vent adds one `Z` per table `CX`, `4 + 8 = 12`): `t 42, toff 6, cliff 120, meas 12`.  ★ The
    `120` is `56 + 64` — the two trips DIFFER, because trip `1` reads table rows `4..7` where
    trip `0` reads `0..3`.  A table-blind column would have made them equal. -/
theorem gLoop1_witness_cost_is_nonzero :
    l1Total 2 2 4 3 0 (fun i => i) = { t := 42, toff := 6, cliff := 120, meas := 12 }
  ∧ (l1Trip 2 4 3 0 (fun i => i) 0).cliff = 56
  ∧ (l1Trip 2 4 3 0 (fun i => i) 1).cliff = 64 := by
  refine ⟨?_, by simp [l1Trip, lookupPPCost, cxTableN]; decide,
    by simp [l1Trip, lookupPPCost, cxTableN]; decide⟩
  simp only [l1Total, l1Trip, lookupPPCost, cxTableN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- ⚠⚠ THE TABLE IS LOAD-BEARING ONE LEVEL UP TOO — with the empty table the two trips COLLAPSE to
    the same number and the total drops by `2 · Σ_{s<8} popCount(s, 3) = 24`. -/
theorem gLoop1_column_is_not_table_blind :
    (l1Total 2 2 4 3 0 (fun i => i)).cliff = 120
  ∧ (l1Total 2 2 4 3 0 (fun _ => 0)).cliff = 96
  ∧ (l1Trip 2 4 3 0 (fun _ => 0) 0).cliff = (l1Trip 2 4 3 0 (fun _ => 0) 1).cliff
  ∧ (l1Trip 2 4 3 0 (fun i => i) 0).cliff ≠ (l1Trip 2 4 3 0 (fun i => i) 1).cliff := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [l1Total, l1Trip, lookupPPCost, cxTableN] <;> decide

theorem gLoop1_unelaborated_call_refuses_to_price (env : VarEnv) (tb : Nat → Nat) :
    Circ.cost? env [("Tanf", tb)]
      (Circ.call "gLoop1"
        [.lit 2, .lit 2, .lit 4, .lit 3, .lit 0, .lit 4, .lit 13, .lit 15, .lit 0, .lit 0]
        MapExpr.idM) = none :=
  rfl

end FormalRV.Audit.Gidney2025.ResourceProof
