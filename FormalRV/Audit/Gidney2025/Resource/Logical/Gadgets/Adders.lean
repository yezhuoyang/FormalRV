import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Adders.AddBackAndStep

/-!
# Gidney 2025 resource columns: the adder and loop-2 columns

This module proves the welded resource columns of the Gidney 2025 adders and second loops. §12
covers the popcount pair and the adder: the `define` chain `bit` under `popCountBelow` under
`cliffBack`, the popcount leaves `prepMaskedP` and `prepConst`, `gidneyAddNoCarry`,
`conditionalAddPNC`, `addConstNoCarry`, and the column `gidneyModAddBack_R_count_parsed_holds`. §14
welds the step columns `gLoop2Step` and `gUnloop2Step`, with the missing `.pow` arm of the evaluator
(`FormalRV.QParamSpec.BasisRail.valN_pow`) and the `@ shift` block shown transparent to the cost
walk (`embed_is_cost_transparent`). §16 welds `gLoop2` and `gUnloop2`, whose four `Σ`-bodied
`define`s are evaluated in closed ℕ form.

## The bounded loop rules

§15 gives the bounded loop rules `cost_unrollAsc_sum_bdd` and `cost_call_forRange_sum_bdd`, which
the remaining loop columns need: a per-trip cell is priced only for trips inside the loop's range.
`gLoop2_cell_is_wrong_out_of_range` prices three trips of `gLoop2Step` whose costs differ in every
key, so no single cell family can serve an unbounded `∀ k` hypothesis, and
`cost_unrollAsc_sum_bdd_is_satisfiable` shows that the bounded rule fires where the unbounded one
cannot.

`Adders.AddBackAndStep` holds the first part of this development.
-/

open FormalRV.QParamSpec.BasisCostAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Binding
open FormalRV.QParam.GateLang
open FormalRV.Core
open FormalRV.QParam (elabAt)

/-! ## §15 The loop rule for cells priceable only in range

`gLoop2` and `gUnloop2` are one `for` over the step gadget, and their `resource` line is the
matching `Σ`.  `BasisCostAlgebra.cost_unrollAsc_sum` and `cost_call_forRange_sum` demand their cell
hypothesis `∀ k`, which is unsatisfiable for every loop whose cell is only priceable in range.
`gLoop2`'s trip `u` runs `gLoop2Step(D−1−u, …)`, and the step's own `requires` is `2 ≤ n`.  Inside
the loop that always holds (`u < D − cl` and `2 ≤ cl` give `D − 1 − u ≥ cl ≥ 2`); past it,
`D − 1 − u` falls to `1` and then to `0` under ℕ monus, and the cell prices to a different number,
so no `x : Nat → Cost` can satisfy `∀ k` (`gLoop2_cell_is_wrong_out_of_range`).

`Core.Ledger.unrollAsc`, the rule both are built on, is already bounded (`∀ k, k < m → …`); the
two wrappers drop the bound.  §15a states the same instance of `Ledger.unrollAsc` with the bound
passed through, with no new induction.  The bounded rules are a strict weakening of the hypothesis,
so they could replace the unbounded ones in `FormalRV/QParamSpec/Basis/CostAlgebra.lean` without
breaking a consumer. -/

/-! ### §15a The bounded loop rules -/

/-- **The bounded varying-cell loop rule.**  `Grover.cost_unrollAsc_sum` with `∀ k`
    weakened to `∀ k < m` — which is what `Core.Ledger.unrollAsc` already provides. -/
theorem cost_unrollAsc_sum_bdd (env : VarEnv) (aenv : ArrEnv) (n : Nat) (x : Nat → Cost)
    {g : Nat → Circ} (m : Nat)
    (hg : ∀ k, k < m → (g k).costN? n env aenv = some (x k)) :
    (FormalRV.QParam.unrollAsc g m).costN? n env aenv
      = some { t     := ∑ k ∈ Finset.range m, (x k).t
             , toff  := ∑ k ∈ Finset.range m, (x k).toff
             , cliff := ∑ k ∈ Finset.range m, (x k).cliff
             , rot   := ∑ k ∈ Finset.range m, (x k).rot
             , meas  := ∑ k ∈ Finset.range m, (x k).meas } :=
  (FormalRV.QParamSpec.BasisCostAlgebra.costLedger n env aenv).unrollAsc x
    (fun m => { t     := ∑ k ∈ Finset.range m, (x k).t
              , toff  := ∑ k ∈ Finset.range m, (x k).toff
              , cliff := ∑ k ∈ Finset.range m, (x k).cliff
              , rot   := ∑ k ∈ Finset.range m, (x k).rot
              , meas  := ∑ k ∈ Finset.range m, (x k).meas })
    (by
      show ({ t     := ∑ k ∈ Finset.range 0, (x k).t
            , toff  := ∑ k ∈ Finset.range 0, (x k).toff
            , cliff := ∑ k ∈ Finset.range 0, (x k).cliff
            , rot   := ∑ k ∈ Finset.range 0, (x k).rot
            , meas  := ∑ k ∈ Finset.range 0, (x k).meas } : Cost) = {}
      simp)
    (fun m => by
      show ({ t     := ∑ k ∈ Finset.range (m+1), (x k).t
            , toff  := ∑ k ∈ Finset.range (m+1), (x k).toff
            , cliff := ∑ k ∈ Finset.range (m+1), (x k).cliff
            , rot   := ∑ k ∈ Finset.range (m+1), (x k).rot
            , meas  := ∑ k ∈ Finset.range (m+1), (x k).meas } : Cost)
        = { t     := ∑ k ∈ Finset.range m, (x k).t
          , toff  := ∑ k ∈ Finset.range m, (x k).toff
          , cliff := ∑ k ∈ Finset.range m, (x k).cliff
          , rot   := ∑ k ∈ Finset.range m, (x k).rot
          , meas  := ∑ k ∈ Finset.range m, (x k).meas } + x m
      simp [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Finset.sum_range_succ])
    m hg

/-- **…and the call+`for` form**, which is the shape every remaining Gidney loop has. -/
theorem cost_call_forRange_sum_bdd {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    {name : String} {d : GadgetDef} (hfind : GadgetEnv.find gGadgets name = some d)
    (args : List GExpr) {mm : MapExpr} (hm : mm.isId = true)
    (hrev : FormalRV.QParam.GateLang.isRev name = false)
    {v : String} {lo hi : GExpr} {cell : Circ}
    (hbody : d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange v lo hi cell)
    (x : Nat → Cost) (nv : Nat) (hn : hi.eval eenv aenv - lo.eval eenv aenv = nv)
    (hcell : ∀ k, k < nv →
      (elabAt gGadgets aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
        = some (x k)) :
    (elabAt gGadgets aenv (f + 2) eenv (Circ.call name args mm)).costN? 0 lenv aenv
      = some { t     := ∑ k ∈ Finset.range nv, (x k).t
             , toff  := ∑ k ∈ Finset.range nv, (x k).toff
             , cliff := ∑ k ∈ Finset.range nv, (x k).cliff
             , rot   := ∑ k ∈ Finset.range nv, (x k).rot
             , meas  := ∑ k ∈ Finset.range nv, (x k).meas } := by
  show (elabAt gGadgets aenv (f + 1 + 1) eenv (Circ.call name args mm)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM gGadgets aenv (f + 1) eenv hfind args hm hrev, hbody,
      FormalRV.QParam.elab_forRange gGadgets aenv f eenv v lo hi cell, hn]
  exact cost_unrollAsc_sum_bdd lenv aenv 0 x nv hcell

/-! ### §15b The measurement that makes `∀ k` unsatisfiable — not an argument, a number

`gLoop2`'s cell family is `u ↦ gLoop2Step(D−1−u, …)`.  At `D = 6, cl = 2` the four live trips are
`n = 5, 4, 3, 2`; a fifth trip would be `n = 1`, and `n = 1` is outside `gLoop2Step`'s `2 ≤ n`.
The three costs below are pairwise different in every key, so the family a `∀ k` hypothesis would
have to name does not exist: whatever `x` is, it is wrong at some `k`. -/

theorem gLoop2_cell_is_wrong_out_of_range :
    Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gLoop2Step" [.lit 1, .lit 2, .lit 3, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 7, toff := 1, cliff := 18, meas := 1 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gLoop2Step" [.lit 2, .lit 2, .lit 3, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 21, toff := 3, cliff := 48, meas := 3 }
  ∧ Circ.cost? [] [] (elabAt gGadgets [] 40 []
        (Circ.call "gLoop2Step" [.lit 3, .lit 2, .lit 3, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 35, toff := 5, cliff := 76, meas := 5 } :=
  ⟨rfl, rfl, rfl⟩

/-- Anti-vacuity for §15a — the bounded rule is not merely weaker, it fires where the unbounded
    one cannot.  `prepMaskedP`'s loop at `p = 5`, width `4`, priced through the bounded rule at a
    cell family that is only claimed below the trip count. -/
theorem cost_unrollAsc_sum_bdd_is_satisfiable (env : VarEnv) (aenv : ArrEnv) :
    (FormalRV.QParam.unrollAsc
    (fun k => if k < 2 then Circ.X (.lit k) else Circ.CX (.lit 0) (.lit 9))
        2).costN? 0 env aenv
      = some { cliff := 2 } := by
  refine Eq.trans (cost_unrollAsc_sum_bdd env aenv 0 (fun _ => { cliff := 1 }) 2 (fun k hk => ?_))
    ?_
  · rw [ite_eq_left hk]; rfl
  · simp

/-! ## §16 `gLoop2` and `gUnloop2` — the eleventh and twelfth columns, and the first
Σ-shaped pair

The `Σ`-shaped `resource` lines need no new rule.  `QParamEval.evalF_sum_nat` reads a `Σ` whose
body is a ℕ-valued function of the index as that function's ℕ sum, and
`QParamCompose.evalF_app_sum_nat` wraps the one `define` unfold on top of it — the shape these lines
have (`toffL2(D, cl)` is an `.app` whose body is the `Σ`).  Neither `ResourceSumOver` nor
`SpecCost.unrollAscSum` is used below: the ordinary `SpecCost.intro` weld is enough once both
halves are ℕ sums over `Finset.range`.  What the loop needs beyond that is §15a's bound on the loop
rule's cell hypothesis.

The Σ is not left symbolic on either side.  Both halves land on the same
`∑ k ∈ Finset.range (D − cl)` over the same per-trip `Cost`, and the per-trip identity
`cliffL2Step(D−1−k, cl, md) = (l2Trip …).cliff` is ordinary ℕ arithmetic with the monus discharged
(`g_d2_lt`), exactly as §14 did at one trip. -/

qparmspec_def gL2Req from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop2"
qparmspec_def gU2Req from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gUnloop2"

/-! ### §16a The two step lines at arbitrary argument expressions

§14b's `cliffL2Step_evalF`/`cliffU2Step_evalF` are pinned to `gCtxL2` and to three bare `.var`
arguments.  A `Σ` body calls the step at `DW − 1 − u`, in the `Σ`'s own binder context — so neither
matches, and the generalisation is the real (small) cost of going from a step to a loop. -/

/-- `cliffL2Step(nE, clE, mdE)` wherever the three arguments read as ℕ. -/
theorem cliffL2Step_app_value (F : Nat) (c : Ctx) (nE clE mdE : SExpr) (nv clv mdv : Nat)
    (hn : SExpr.evalF gDefs (F + 3) c nE = ((nv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 3) c clE = ((clv : ℕ) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 3) c mdE = ((mdv : ℕ) : ℂ))
    (h2 : 2 ≤ nv) (hcle : clv ≤ nv) (hd2 : mdv * 2 ^ (nv - clv) < 2 ^ nv) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "cliffL2Step" [nE, clE, mdE])
      = ((2 * popCount (2 ^ (nv + 1) - mdv * 2 ^ (nv - clv)) (nv + 1) + 14 * (nv + 1) - 15
          + (2 * popCount (mdv * 2 ^ (nv - clv)) nv + 14 * nv - 15) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL2Step_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "cliffL2Step" "cliffL2Step" [nE, clE, mdE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["n", "clW", "md"].zip ([nE, clE, mdE].map (fun a => SExpr.evalF gDefs (F + 3) c a)))
        ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  have hcl1 : c1.lookupVar "clW" = ((clv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hcl]
  have hmd1 : c1.lookupVar "md" = ((mdv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have hd2E : SExpr.evalF gDefs (F + 2) c1
      (SExpr.mul (.var "md") (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))
        = ((mdv * 2 ^ (nv - clv) : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 2) c1 _ _ _ _ (by rw [evalF_var_any, hmd1])
      (FormalRV.QParamSpec.BasisRail.valN_pow gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs (F + 2) c1 _ _ _ _ hcle
          (by rw [evalF_var_any, hn1]) (by rw [evalF_var_any, hcl1])))
  have hWE : SExpr.evalF gDefs (F + 2) c1 (SExpr.add (.var "n") (.lit 1)) = ((nv + 1 : ℕ) : ℂ) :=
    evalF_add_nat gDefs (F + 2) c1 _ _ _ 1 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hpow : SExpr.evalF gDefs (F + 2) c1 (SExpr.pow (.lit 2) (SExpr.add (.var "n") (.lit 1)))
      = ((2 ^ (nv + 1) : ℕ) : ℂ) :=
    FormalRV.QParamSpec.BasisRail.valN_pow gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _) hWE
  have hlt : mdv * 2 ^ (nv - clv) ≤ 2 ^ (nv + 1) := by
    have : (2 : Nat) ^ nv ≤ 2 ^ (nv + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [evalF_add_any,
      cliffAddConstNC_app_value F c1 _ _ (nv + 1) (2 ^ (nv + 1) - mdv * 2 ^ (nv - clv)) hWE
        (evalF_sub_nat gDefs (F + 2) c1 _ _ _ _ hlt hpow hd2E) (by omega),
      cliffCondAdd_app_value F c1 _ _ nv (mdv * 2 ^ (nv - clv))
        (by rw [evalF_var_any, hn1]) hd2E (by omega),
      ← Nat.cast_add]

/-- `cliffU2Step(nE, clE, mdE)` — the mirror, with the two `.app`s the other way round. -/
theorem cliffU2Step_app_value (F : Nat) (c : Ctx) (nE clE mdE : SExpr) (nv clv mdv : Nat)
    (hn : SExpr.evalF gDefs (F + 3) c nE = ((nv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 3) c clE = ((clv : ℕ) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 3) c mdE = ((mdv : ℕ) : ℂ))
    (h2 : 2 ≤ nv) (hcle : clv ≤ nv) (hd2 : mdv * 2 ^ (nv - clv) < 2 ^ nv) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "cliffU2Step" [nE, clE, mdE])
      = ((2 * popCount (2 ^ nv - mdv * 2 ^ (nv - clv)) nv + 14 * nv - 15
          + (2 * popCount (mdv * 2 ^ (nv - clv)) (nv + 1) + 14 * (nv + 1) - 15) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU2Step_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "cliffU2Step" "cliffU2Step" [nE, clE, mdE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["n", "clW", "md"].zip ([nE, clE, mdE].map (fun a => SExpr.evalF gDefs (F + 3) c a)))
        ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  have hcl1 : c1.lookupVar "clW" = ((clv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hcl]
  have hmd1 : c1.lookupVar "md" = ((mdv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have hd2E : SExpr.evalF gDefs (F + 2) c1
      (SExpr.mul (.var "md") (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (.var "clW"))))
        = ((mdv * 2 ^ (nv - clv) : ℕ) : ℂ) :=
    evalF_mul_nat gDefs (F + 2) c1 _ _ _ _ (by rw [evalF_var_any, hmd1])
      (FormalRV.QParamSpec.BasisRail.valN_pow gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs (F + 2) c1 _ _ _ _ hcle
          (by rw [evalF_var_any, hn1]) (by rw [evalF_var_any, hcl1])))
  have hWE : SExpr.evalF gDefs (F + 2) c1 (SExpr.add (.var "n") (.lit 1)) = ((nv + 1 : ℕ) : ℂ) :=
    evalF_add_nat gDefs (F + 2) c1 _ _ _ 1 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hpow : SExpr.evalF gDefs (F + 2) c1 (SExpr.pow (.lit 2) (.var "n")) = ((2 ^ nv : ℕ) : ℂ) :=
    FormalRV.QParamSpec.BasisRail.valN_pow gDefs (F + 2) c1 _ _ 2 _ (evalF_lit_any _ _ _ _)
      (by rw [evalF_var_any, hn1])
  rw [evalF_add_any,
      cliffCondAdd_app_value F c1 _ _ nv (2 ^ nv - mdv * 2 ^ (nv - clv))
        (by rw [evalF_var_any, hn1])
        (evalF_sub_nat gDefs (F + 2) c1 _ _ _ _ (by omega) hpow hd2E) (by omega),
      cliffAddConstNC_app_value F c1 _ _ (nv + 1) (mdv * 2 ^ (nv - clv)) hWE hd2E (by omega),
      ← Nat.cast_add]

/-! ### §16b The context and the per-trip costs

A third context, and it had to be one: `gLoop2`'s lines name `D`, not `n`.  Same `ctxOf gTopReq`
door, same `rbase` argument as §2. -/

noncomputable def gCtxD (dim D cl md : Nat) : Ctx :=
  ctxOf gTopReq dim [("D", D), ("cl", cl), ("modulus", md)]

theorem gCtxD_vars (dim D cl md : Nat) :
    (gCtxD dim D cl md).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("D", ((D : ℕ) : ℂ)), ("cl", ((cl : ℕ) : ℂ))
      , ("modulus", ((md : ℕ) : ℂ)) ] := rfl

/-- trip `k` of `gLoop2` runs `gLoop2Step` at width `n = D − 1 − k`, i.e. at §14's `j = D − 3 − k`.
    Written in `j`, not in `n`: `gLoop2Step_elab_cost` is stated at `j + 2`, so phrasing the trip
    cost in `j` is what makes the cell obligation `exact`, with no ℕ-monus rewriting inside the
    loop rule where the trip bound is not yet in scope. -/
def l2j (D k : Nat) : Nat := D - 3 - k

def l2Trip (D cl md k : Nat) : Cost :=
  loop2StepCost (l2j D k)
    (popCount (2 ^ (l2j D k + 3) - md * 2 ^ (l2j D k + 2 - cl)) (l2j D k + 3))
    (popCount (md * 2 ^ (l2j D k + 2 - cl)) (l2j D k + 2))

def l2Total (D cl md : Nat) : Cost :=
  { t     := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).t
  , toff  := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).toff
  , cliff := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).cliff
  , rot   := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).rot
  , meas  := ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).meas }

/-- trip `k` of `gUnloop2` runs `gUnloop2Step` at `n = cl + k`, i.e. at `j = cl + k − 2`. -/
def u2j (cl k : Nat) : Nat := cl + k - 2

def u2Trip (cl md k : Nat) : Cost :=
  loop2StepCost (u2j cl k)
    (popCount (2 ^ (u2j cl k + 2) - md * 2 ^ (u2j cl k + 2 - cl)) (u2j cl k + 2))
    (popCount (md * 2 ^ (u2j cl k + 2 - cl)) (u2j cl k + 3))

def u2Total (D cl md : Nat) : Cost :=
  { t     := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).t
  , toff  := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).toff
  , cliff := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).cliff
  , rot   := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).rot
  , meas  := ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).meas }

/-! ### §16c The four Σ-bodied `define`s, pinned off the parse -/

theorem gToffL2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL2") = some ("toffL2", d)
      ∧ d.params = ["DW", "clW"]
      ∧ d.body =
          SExpr.sum "u" (SExpr.sub (.var "DW") (.var "clW"))
            (SExpr.sub
              (SExpr.mul (.lit 2)
                (SExpr.sub (SExpr.sub (.var "DW") (.lit 1)) (.var "u")))
              (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffL2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL2") = some ("cliffL2", d)
      ∧ d.params = ["DW", "clW", "md"]
      ∧ d.body =
          SExpr.sum "u" (SExpr.sub (.var "DW") (.var "clW"))
            (SExpr.app "cliffL2Step"
              [SExpr.sub (SExpr.sub (.var "DW") (.lit 1)) (.var "u"), .var "clW", .var "md"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gToffU2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffU2") = some ("toffU2", d)
      ∧ d.params = ["DW", "clW"]
      ∧ d.body =
          SExpr.sum "u" (SExpr.sub (.var "DW") (.var "clW"))
            (SExpr.sub
              (SExpr.mul (.lit 2) (SExpr.add (.var "clW") (.var "u")))
              (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffU2_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffU2") = some ("cliffU2", d)
      ∧ d.params = ["DW", "clW", "md"]
      ∧ d.body =
          SExpr.sum "u" (SExpr.sub (.var "DW") (.var "clW"))
            (SExpr.app "cliffU2Step"
              [SExpr.add (.var "clW") (.var "u"), .var "clW", .var "md"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §16d The spec half — four `Σ`s in closed ℕ form -/

theorem toffL2_evalF (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) :
    SExpr.evalF gDefs 64 (gCtxD dim D cl md) (.app "toffL2" [.var "D", .var "cl"])
      = ((∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL2_lookup
  have hDW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d [SExpr.var "D", SExpr.var "cl"]).lookupVar
      "DW" = ((D : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hclW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d [SExpr.var "D", SExpr.var "cl"]).lookupVar
      "clW" = ((cl : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  refine evalF_app_sum_nat gDefs 63 (gCtxD dim D cl md) "toffL2" "toffL2" _ d "u" _ _
    (D - cl) (fun k => (l2Trip D cl md k).toff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs 63 _ _ _ D cl hcl (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl"]).withVar "u" ((i : ℕ) : ℂ)).lookupVar "u"
          = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hDW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl"]).withVar "u" ((i : ℕ) : ℂ)).lookupVar "DW"
          = ((D : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDW]; simp [Ctx.lookupVar]
    have hval : (l2Trip D cl md i).toff = 2 * (D - 1 - i) - 1 := by
      simp only [l2Trip, l2j, loop2StepCost]; omega
    rw [hval]
    exact evalF_sub_nat gDefs 63 _ _ _ (2 * (D - 1 - i)) 1 (by omega)
      (evalF_mul_nat gDefs 63 _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs 63 _ _ _ (D - 1) i (by omega)
          (evalF_sub_nat gDefs 63 _ _ _ D 1 (by omega)
            (by rw [evalF_var_any, hDW']) (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hu])))
      (evalF_lit_any _ _ _ _)

theorem cliffL2_evalF (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmd : md < 2 ^ cl) :
    SExpr.evalF gDefs 64 (gCtxD dim D cl md)
        (.app "cliffL2" [.var "D", .var "cl", .var "modulus"])
      = ((∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL2_lookup
  have hDW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "DW" = ((D : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hclW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "clW" = ((cl : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hmdW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "md" = ((md : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  refine evalF_app_sum_nat gDefs 63 (gCtxD dim D cl md) "cliffL2" "cliffL2" _ d "u" _ _
    (D - cl) (fun k => (l2Trip D cl md k).cliff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs 63 _ _ _ D cl hcl (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hDW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "DW" = ((D : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDW]; simp [Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "clW" = ((cl : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hmdW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "md" = ((md : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmdW]; simp [Ctx.lookupVar]
    rw [show (63 : Nat) = 59 + 4 from rfl,
        cliffL2Step_app_value 59 _ _ _ _ (D - 1 - i) cl md
          (evalF_sub_nat gDefs 62 _ _ _ (D - 1) i (by omega)
            (evalF_sub_nat gDefs 62 _ _ _ D 1 (by omega)
              (by rw [evalF_var_any, hDW']) (evalF_lit_any _ _ _ _))
            (by rw [evalF_var_any, hu]))
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hmdW'])
          (by omega) (by omega) (g_d2_lt md cl (D - 1 - i) hmd (by omega))]
    congr 1
    simp only [l2Trip, l2j, loop2StepCost]
    rw [show D - 3 - i + 3 = D - 1 - i + 1 from by omega,
        show D - 3 - i + 2 = D - 1 - i from by omega]
    omega

theorem toffU2_evalF (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) :
    SExpr.evalF gDefs 64 (gCtxD dim D cl md) (.app "toffU2" [.var "D", .var "cl"])
      = ((∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU2_lookup
  have hDW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d [SExpr.var "D", SExpr.var "cl"]).lookupVar
      "DW" = ((D : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hclW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d [SExpr.var "D", SExpr.var "cl"]).lookupVar
      "clW" = ((cl : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  refine evalF_app_sum_nat gDefs 63 (gCtxD dim D cl md) "toffU2" "toffU2" _ d "u" _ _
    (D - cl) (fun k => (u2Trip cl md k).toff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs 63 _ _ _ D cl hcl (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl"]).withVar "u" ((i : ℕ) : ℂ)).lookupVar "u"
          = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl"]).withVar "u" ((i : ℕ) : ℂ)).lookupVar "clW"
          = ((cl : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hval : (u2Trip cl md i).toff = 2 * (cl + i) - 1 := by
      simp only [u2Trip, u2j, loop2StepCost]; omega
    rw [hval]
    exact evalF_sub_nat gDefs 63 _ _ _ (2 * (cl + i)) 1 (by omega)
      (evalF_mul_nat gDefs 63 _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_add_nat gDefs 63 _ _ _ cl i
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hu])))
      (evalF_lit_any _ _ _ _)

theorem cliffU2_evalF (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D) (hmd : md < 2 ^ cl) :
    SExpr.evalF gDefs 64 (gCtxD dim D cl md)
        (.app "cliffU2" [.var "D", .var "cl", .var "modulus"])
      = ((∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU2_lookup
  have hDW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "DW" = ((D : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hclW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "clW" = ((cl : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  have hmdW : (calleeCtx gDefs 63 (gCtxD dim D cl md) d
      [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).lookupVar "md" = ((md : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, evalF_var_any, gCtxD_vars]
  refine evalF_app_sum_nat gDefs 63 (gCtxD dim D cl md) "cliffU2" "cliffU2" _ d "u" _ _
    (D - cl) (fun k => (u2Trip cl md k).cliff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs 63 _ _ _ D cl hcl (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "clW" = ((cl : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hmdW' : ((calleeCtx gDefs 63 (gCtxD dim D cl md) d
        [SExpr.var "D", SExpr.var "cl", SExpr.var "modulus"]).withVar "u"
          ((i : ℕ) : ℂ)).lookupVar "md" = ((md : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmdW]; simp [Ctx.lookupVar]
    rw [show (63 : Nat) = 59 + 4 from rfl,
        cliffU2Step_app_value 59 _ _ _ _ (cl + i) cl md
          (evalF_add_nat gDefs 62 _ _ _ cl i
            (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hu]))
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hmdW'])
          (by omega) (by omega) (g_d2_lt md cl (cl + i) hmd (by omega))]
    congr 1
    simp only [u2Trip, u2j, loop2StepCost]
    rw [show cl + i - 2 + 2 = cl + i from by omega,
        show cl + i - 2 + 3 = cl + i + 1 from by omega]
    omega

/-! ### §16e The circuit half — one `for` over a call, through §15a's bounded rule -/

theorem gLoop2_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gLoop2" = some d
      ∧ d.params = ["D", "cl", "modulus", "dlogBase", "cb"]
      ∧ d.body =
          Circ.forRange "u" (.lit 0) (GExpr.sub (.var "D") (.var "cl"))
            (Circ.call "gLoop2Step"
              [GExpr.sub (GExpr.sub (.var "D") (.lit 1)) (.var "u"),
               .var "cl", .var "modulus", .var "dlogBase",
               GExpr.add (.var "cb")
                 (GExpr.mul (.var "u")
                   (GExpr.sub (GExpr.sub (GExpr.mul (.lit 2) (.var "D")) (.lit 2))
                     (.var "u")))] MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gUnloop2_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gUnloop2" = some d
      ∧ d.params = ["D", "cl", "modulus", "dlogBase", "cb"]
      ∧ d.body =
          Circ.forRange "u" (.lit 0) (GExpr.sub (.var "D") (.var "cl"))
            (Circ.call "gUnloop2Step"
              [GExpr.add (.var "cl") (.var "u"),
               .var "cl", .var "modulus", .var "dlogBase",
               GExpr.add (.var "cb")
                 (GExpr.mul (.var "u")
                   (GExpr.sub (GExpr.add (GExpr.mul (.lit 2) (.var "cl")) (.var "u"))
                     (.lit 2)))] MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gLoop2_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (Dv clv mdv : Nat)
    (hDE : DE.eval eenv aenv = Dv) (hclE : clE.eval eenv aenv = clv)
    (hmdE : mdE.eval eenv aenv = mdv) (hcl2 : 2 ≤ clv) :
    (elabAt gGadgets aenv (f + 25) eenv
        (Circ.call "gLoop2" [DE, clE, mdE, dbE, cbE] m)).costN? 0 lenv aenv
      = some (l2Total Dv clv mdv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLoop2_defines
  have hsub : d.body.substE (d.params.zip
      ([DE, clE, mdE, dbE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "u" (.lit 0)
          (GExpr.sub (.lit (DE.eval eenv aenv)) (.lit (clE.eval eenv aenv)))
          (Circ.call "gLoop2Step"
            [GExpr.sub (GExpr.sub (.lit (DE.eval eenv aenv)) (.lit 1)) (.var "u"),
             .lit (clE.eval eenv aenv), .lit (mdE.eval eenv aenv), .lit (dbE.eval eenv aenv),
             GExpr.add (.lit (cbE.eval eenv aenv))
               (GExpr.mul (.var "u")
                 (GExpr.sub (GExpr.sub (GExpr.mul (.lit 2) (.lit (DE.eval eenv aenv))) (.lit 2))
                   (.var "u")))] MapExpr.idM) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 23) hfind
    [DE, clE, mdE, dbE, cbE] hm (by decide) hsub (l2Trip Dv clv mdv) (Dv - clv) ?_ ?_) rfl
  · show DE.eval eenv aenv - clE.eval eenv aenv - 0 = Dv - clv
    rw [hDE, hclE]; omega
  · intro k hk
    have hkey : (0 : Nat) + k = k := by omega
    refine Eq.trans (gLoop2Step_elab_cost (("u", (0 : Nat) + k) :: eenv) lenv f _ _ _ _ _
      MapExpr.idM rfl (l2j Dv k) clv mdv ?_ ?_ ?_) rfl
    · show DE.eval eenv aenv - 1 - ((0 : Nat) + k) = l2j Dv k + 2
      rw [hDE, hkey, l2j]; omega
    · exact hclE
    · exact hmdE

theorem gUnloop2_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (Dv clv mdv : Nat)
    (hDE : DE.eval eenv aenv = Dv) (hclE : clE.eval eenv aenv = clv)
    (hmdE : mdE.eval eenv aenv = mdv) (hcl2 : 2 ≤ clv) :
    (elabAt gGadgets aenv (f + 25) eenv
        (Circ.call "gUnloop2" [DE, clE, mdE, dbE, cbE] m)).costN? 0 lenv aenv
      = some (u2Total Dv clv mdv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gUnloop2_defines
  have hsub : d.body.substE (d.params.zip
      ([DE, clE, mdE, dbE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "u" (.lit 0)
          (GExpr.sub (.lit (DE.eval eenv aenv)) (.lit (clE.eval eenv aenv)))
          (Circ.call "gUnloop2Step"
            [GExpr.add (.lit (clE.eval eenv aenv)) (.var "u"),
             .lit (clE.eval eenv aenv), .lit (mdE.eval eenv aenv), .lit (dbE.eval eenv aenv),
             GExpr.add (.lit (cbE.eval eenv aenv))
               (GExpr.mul (.var "u")
                 (GExpr.sub (GExpr.add (GExpr.mul (.lit 2) (.lit (clE.eval eenv aenv)))
                     (.var "u")) (.lit 2)))] MapExpr.idM) := by
    rw [hparams, hbody]; rfl
  refine Eq.trans (cost_call_forRange_sum_bdd eenv lenv (f + 23) hfind
    [DE, clE, mdE, dbE, cbE] hm (by decide) hsub (u2Trip clv mdv) (Dv - clv) ?_ ?_) rfl
  · show DE.eval eenv aenv - clE.eval eenv aenv - 0 = Dv - clv
    rw [hDE, hclE]; omega
  · intro k hk
    have hkey : (0 : Nat) + k = k := by omega
    refine Eq.trans (gUnloop2Step_elab_cost (("u", (0 : Nat) + k) :: eenv) lenv f _ _ _ _ _
      MapExpr.idM rfl (u2j clv k) clv mdv ?_ ?_ ?_) rfl
    · show clE.eval eenv aenv + ((0 : Nat) + k) = u2j clv k + 2
      rw [hclE, hkey, u2j]; omega
    · exact hclE
    · exact hmdE

/-! ### §16f The eleventh and twelfth columns, welded -/

theorem gLoop2_resource_is_the_parse :
    gL2Req.resource =
      [ (ResKey.toffoli, .app "toffL2" [.var "D", .var "cl"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL2" [.var "D", .var "cl"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "toffL2" [.var "D", .var "cl"])
      , (ResKey.clifford, .app "cliffL2" [.var "D", .var "cl", .var "modulus"]) ] := rfl

theorem gUnloop2_resource_is_the_parse :
    gU2Req.resource =
      [ (ResKey.toffoli, .app "toffU2" [.var "D", .var "cl"])
      , (ResKey.t, .mul (.lit 7) (.app "toffU2" [.var "D", .var "cl"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "toffU2" [.var "D", .var "cl"])
      , (ResKey.clifford, .app "cliffU2" [.var "D", .var "cl", .var "modulus"]) ] := rfl

/-- the `t:` line is `7 × toffoli`, and the CIRCUIT's `t` is `7 ×` its own Toffolis trip by trip
    — so the two meet only after `Finset.mul_sum`.  Stated once and used on both sides. -/
theorem l2_t_is_seven_toff (D cl md : Nat) :
    ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).t
      = 7 * ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).toff := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by simp only [l2Trip, loop2StepCost]; omega)

theorem u2_t_is_seven_toff (D cl md : Nat) :
    ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).t
      = 7 * ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).toff := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by simp only [u2Trip, loop2StepCost]; omega)

theorem l2_rot_zero (D cl md : Nat) :
    ∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).rot = 0 := by
  simp [l2Trip, loop2StepCost]

theorem u2_rot_zero (D cl md : Nat) :
    ∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).rot = 0 := by
  simp [u2Trip, loop2StepCost]

theorem gLoop2_R_count_parsed (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D)
    (hmd : md < 2 ^ cl) :
    specCostOK gL2Req gDefs 64 (gCtxD dim D cl md) (l2Total D cl md) := by
  intro key val hmem
  rw [gLoop2_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l2Total D cl md).toff) (toffL2_evalF dim D cl md hcl2 hcl)
  · refine toI_of_natCast_eq (m := (l2Total D cl md).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (toffL2_evalF dim D cl md hcl2 hcl)]
    exact congrArg _ (l2_t_is_seven_toff D cl md).symm
  · refine toI_of_natCast_eq (m := (l2Total D cl md).rot) ?_
    rw [evalF_lit_any]
    exact congrArg _ (l2_rot_zero D cl md).symm
  · exact toI_of_natCast_eq (m := (l2Total D cl md).meas) (toffL2_evalF dim D cl md hcl2 hcl)
  · exact toI_of_natCast_eq (m := (l2Total D cl md).cliff)
      (cliffL2_evalF dim D cl md hcl2 hcl hmd)

theorem gUnloop2_R_count_parsed (dim D cl md : Nat) (hcl2 : 2 ≤ cl) (hcl : cl ≤ D)
    (hmd : md < 2 ^ cl) :
    specCostOK gU2Req gDefs 64 (gCtxD dim D cl md) (u2Total D cl md) := by
  intro key val hmem
  rw [gUnloop2_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (u2Total D cl md).toff) (toffU2_evalF dim D cl md hcl2 hcl)
  · refine toI_of_natCast_eq (m := (u2Total D cl md).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (toffU2_evalF dim D cl md hcl2 hcl)]
    exact congrArg _ (u2_t_is_seven_toff D cl md).symm
  · refine toI_of_natCast_eq (m := (u2Total D cl md).rot) ?_
    rw [evalF_lit_any]
    exact congrArg _ (u2_rot_zero D cl md).symm
  · exact toI_of_natCast_eq (m := (u2Total D cl md).meas) (toffU2_evalF dim D cl md hcl2 hcl)
  · exact toI_of_natCast_eq (m := (u2Total D cl md).cliff)
      (cliffU2_evalF dim D cl md hcl2 hcl hmd)

/-- **`gLoop2`'s column holds** — five keys, all five constrained. -/
theorem gLoop2_R_count_parsed_holds (dim Dv clv mdv : Nat) (env : VarEnv) (off : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hDE : DE.eval env [] = Dv) (hclE : clE.eval env [] = clv) (hmdE : mdE.eval env [] = mdv)
    (hcl2 : 2 ≤ clv) (hcl : clv ≤ Dv) (hmd : mdv < 2 ^ clv) :
    SpecCost env []
      (elabAt gGadgets [] (off + 25) env (Circ.call "gLoop2" [DE, clE, mdE, dbE, cbE] m))
      gL2Req gDefs 64 (gCtxD dim Dv clv mdv) :=
  Meaning.SpecCost.intro
    (gLoop2_elab_cost env env off DE clE mdE dbE cbE m hm Dv clv mdv hDE hclE hmdE hcl2)
    (gLoop2_R_count_parsed dim Dv clv mdv hcl2 hcl hmd)

/-- **`gUnloop2`'s column holds.** -/
theorem gUnloop2_R_count_parsed_holds (dim Dv clv mdv : Nat) (env : VarEnv) (off : Nat)
    (DE clE mdE dbE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hDE : DE.eval env [] = Dv) (hclE : clE.eval env [] = clv) (hmdE : mdE.eval env [] = mdv)
    (hcl2 : 2 ≤ clv) (hcl : clv ≤ Dv) (hmd : mdv < 2 ^ clv) :
    SpecCost env []
      (elabAt gGadgets [] (off + 25) env (Circ.call "gUnloop2" [DE, clE, mdE, dbE, cbE] m))
      gU2Req gDefs 64 (gCtxD dim Dv clv mdv) :=
  Meaning.SpecCost.intro
    (gUnloop2_elab_cost env env off DE clE mdE dbE cbE m hm Dv clv mdv hDE hclE hmdE hcl2)
    (gUnloop2_R_count_parsed dim Dv clv mdv hcl2 hcl hmd)

/-- Anti-vacuity, **inside the block's own `requires`.**  `gLoop2` requires
    `2 ≤ cl ∧ cl ≤ D ∧ 0 < modulus ∧ modulus < 2^cl ∧ cb + (D−cl)·(D+cl−2) ≤ dim`.
    At `D = 5, cl = 3, modulus = 5, cb = 0, dim = 128`: `2 ≤ 3`, `3 ≤ 5`, `0 < 5`,
    `5 < 8`, `0 + 2·6 = 12 ≤ 128` — **every conjunct**, checked numerically. -/
theorem gLoop2_column_is_satisfiable :
    SpecCost [("D", 5)] []
      (elabAt gGadgets [] (0 + 25) [("D", 5)]
        (Circ.call "gLoop2" [.var "D", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      gL2Req gDefs 64 (gCtxD 128 5 3 5) :=
  gLoop2_R_count_parsed_holds 128 5 3 5 [("D", 5)] 0
    (.var "D") (.lit 3) (.lit 5) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)

/-- Anti-vacuity for `gUnloop2`, whose `requires` drops the `0 < modulus` conjunct:
    `2 ≤ 3`, `3 ≤ 5`, `5 < 8`, `0 + 2·6 = 12 ≤ 128`. -/
theorem gUnloop2_column_is_satisfiable :
    SpecCost [("D", 5)] []
      (elabAt gGadgets [] (0 + 25) [("D", 5)]
        (Circ.call "gUnloop2" [.var "D", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      gU2Req gDefs 64 (gCtxD 128 5 3 5) :=
  gUnloop2_R_count_parsed_holds 128 5 3 5 [("D", 5)] 0
    (.var "D") (.lit 3) (.lit 5) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num)

theorem gLoop2_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "gLoop2" [.var "D", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

theorem gUnloop2_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt gGadgets [] 0 env
        (Circ.call "gUnloop2" [.var "D", .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

/-- The negative control — **the two loops are not the same number.**  At `D = 5, cl = 3,
    modulus = 5` they agree in `t`, `toff` and `meas` (the two Σ's are reflections of each other)
    and differ in `clifford` — so a `clifford` key reading the wrong `cliff*` would be caught here
    and nowhere else, exactly as §14's step-level control is. -/
theorem gLoop2_and_gUnloop2_differ :
    Circ.cost? [] [] (elabAt gGadgets [] 45 []
        (Circ.call "gLoop2" [.lit 5, .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM))
      ≠ Circ.cost? [] [] (elabAt gGadgets [] 45 []
        (Circ.call "gUnloop2" [.lit 5, .lit 3, .lit 5, .lit 0, .lit 0] MapExpr.idM) ) := by
  decide

end FormalRV.Audit.Gidney2025.ResourceProof
