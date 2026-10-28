import FormalRV.QParamSpec.Cost.CostEnvCongr
import FormalRV.QParamSpec.Basis.CostAlgebra

/-!
# Loop costs from a called gadget's own cost lemma

This module lets a loop whose cell is a gadget call be priced from the callee's own `<g>_cost` lemma,
which is stated with one environment where the loop rule's cell hypothesis uses two.
`cost_cell_transport` turns a one-environment cost fact into the two-environment form, and
`cost_call_forRange_sum_env` and `cost_call_forRange_const_env` restate the loop rules at the cell's own
environment. `transport_needs_groundness` shows that the groundness hypothesis is needed.

The loop rule `cost_call_forRange_sum` elaborates the cell under the loop's extended environment but
prices it under a second environment `lenv`, while every `<g>_cost` lemma uses one environment in both
places, `Circ.cost? env aenv (elabAt genv aenv f env …)`. A primitive cell prices by `rfl` at any
environment, so the mismatch only matters when the cell is a call with a proved cost lemma.

## Groundness

`costN?_env_congr` says `costN?` does not read its `VarEnv` on a ground circuit. Groundness of a cell
that contains calls is certified by `groundAfter` (`FormalRV/QParam/Elab.lean` §7b′), a decidable check
whose `.call` arm looks up the callee and recurses into its body; `isGround_of_groundAfter` is its
soundness and `elab_ge_of_groundAfter` saturates its fuel up to the row's fuel. The certificate never
evaluates an index, loop bound or predicate, so it closes by `rfl` at symbolic width, provided its fuel
`fc` is a numeral. A lane writes

```
cost_call_forRange_sum_env eenv lenv f fc hfind args rfl rfl hbody (by omega) rfl x
  (fun k => <callee>_cost …)
```

with `hfc` by `omega`, `hga` by `rfl`, and `hcell` the callee's own lemma at the loop's extended
environment; nothing is unrolled and the callee is cited, not inlined.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CostCallLoop

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.CostEnvCongr (costN?_env_congr)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_call_forRange_sum cost_call_forRange_const)

/-! ## §1 THE TRANSPORT — a one-environment cost fact becomes a two-environment `hcell` -/

/-- **THE RAIL LEMMA.**  A `<g>_cost` lemma is stated at ONE environment; the loop rules
    need the price at a DIFFERENT one.  On a ground circuit those agree, and `groundAfter`
    certifies groundness by `rfl` through the call.

    `fc` must be a NUMERAL — `groundAfter` recurses on fuel and `F + fc` leaves the match stuck.
    `fc` must exceed the cell's CALL DEPTH, not its cost fuel; it is usually far smaller than
    the fuel the cost lemma needs. -/
theorem cost_cell_transport {genv : GadgetEnv} {aenv : ArrEnv} (f fc : Nat) (cell : Circ)
    (hga : groundAfter genv fc cell = true) (hfc : fc ≤ f)
    (e1 e2 : VarEnv) (x : Cost)
    (h : Circ.cost? e1 aenv (elabAt genv aenv f e1 cell) = some x) :
    (elabAt genv aenv f e1 cell).costN? 0 e2 aenv = some x := by
  rw [elab_ge_of_groundAfter genv aenv fc e1 cell hga hfc] at h ⊢
  rw [costN?_env_congr _ (isGround_of_groundAfter genv aenv fc cell hga e1) 0 e2 e1 aenv]
  exact h

/-! ## §2 The two loop rules, re-stated at the cell's own environment -/

/-- **A `for` LOOP WITH A CALL CELL, PRICED FROM THE CALLEE'S LEMMA.**

    Identical to `Grover.cost_call_forRange_sum` except that `hcell` now prices the cell at the
    SAME environment it is elaborated under — the shape every `<g>_cost` lemma in this tree has.
    `hga`/`hfc` are the groundness certificate and its saturation; both are mechanical. -/
theorem cost_call_forRange_sum_env {genv : GadgetEnv} {aenv : ArrEnv} (eenv lenv : VarEnv)
    (f fc : Nat) {name : String} {d : GadgetDef}
    (hfind : GadgetEnv.find genv name = some d)
    (args : List GExpr) {m : MapExpr} (hm : m.isId = true)
    (hrev : FormalRV.Shor.Program.GateLang.isRev name = false)
    {v : String} {lo hi : GExpr} {cell : Circ}
    (hbody : d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange v lo hi cell)
    (hfc : fc ≤ f) (hga : groundAfter genv fc cell = true)
    (x : Nat → Cost)
    (hcell : ∀ k, Circ.cost? ((v, lo.eval eenv aenv + k) :: eenv) aenv
      (elabAt genv aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell) = some (x k)) :
    (elabAt genv aenv (f + 2) eenv (Circ.call name args m)).costN? 0 lenv aenv
      = some { t     := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).t
             , toff  := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).toff
             , cliff := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).cliff
             , rot   := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).rot
             , meas  := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).meas } :=
  cost_call_forRange_sum eenv lenv f hfind args hm hrev hbody x
    (fun k => cost_cell_transport f fc cell hga hfc _ lenv (x k) (hcell k))

/-- **THE CONSTANT-CELL INSTANCE.**  Same transport; `hn` names the trip count. -/
theorem cost_call_forRange_const_env {genv : GadgetEnv} {aenv : ArrEnv} (eenv lenv : VarEnv)
    (f fc : Nat) {name : String} {d : GadgetDef}
    (hfind : GadgetEnv.find genv name = some d)
    (args : List GExpr) {m : MapExpr} (hm : m.isId = true)
    (hrev : FormalRV.Shor.Program.GateLang.isRev name = false)
    {v : String} {lo hi : GExpr} {cell : Circ}
    (hbody : d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange v lo hi cell)
    (hfc : fc ≤ f) (hga : groundAfter genv fc cell = true)
    (c : Cost) (nv : Nat) (hn : hi.eval eenv aenv - lo.eval eenv aenv = nv)
    (hcell : ∀ k, Circ.cost? ((v, lo.eval eenv aenv + k) :: eenv) aenv
      (elabAt genv aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell) = some c) :
    (elabAt genv aenv (f + 2) eenv (Circ.call name args m)).costN? 0 lenv aenv
      = some { t := nv * c.t, toff := nv * c.toff, cliff := nv * c.cliff, rot := nv * c.rot,
               meas := nv * c.meas } :=
  cost_call_forRange_const eenv lenv f hfind args hm hrev hbody c nv hn
    (fun k => cost_cell_transport f fc cell hga hfc _ lenv c (hcell k))

/-! ## §3 THE NEGATIVE CONTROL — the groundness hypothesis is LOAD-BEARING

`cost_cell_transport` without `hga` is FALSE, and the counterexample is one gate: `Rz` reads
its angle out of the `VarEnv`, so a NON-ground cell genuinely prices differently at two
environments.  Without this, `hga` reads as bureaucracy that a future consolidation would delete. -/

/-- **THE TRANSPORT IS FALSE WITHOUT GROUNDNESS.**  `Circ.Rz q (GExpr.var "θ")` costs a rotation
    whose class is read from the environment; at `θ = 0` it is free and at `θ = 3` it is a genuine
    `rot`.  So `costN? 0 e1 ≠ costN? 0 e2` for the very same circuit. -/
theorem transport_needs_groundness :
    ∃ (c : Circ) (e1 e2 : VarEnv),
      c.costN? 0 e1 [] ≠ c.costN? 0 e2 [] := by
  refine ⟨Circ.Rz (GExpr.lit 0) (GExpr.var "θ"), [("θ", 0)], [("θ", 3)], ?_⟩
  decide

/-- **AND `groundAfter` REFUSES EXACTLY THAT CELL** — `Rz` at a variable angle is not `isGround`,
    so the certificate cannot be handed the counterexample. -/
theorem groundAfter_refuses_the_counterexample (genv : GadgetEnv) :
    groundAfter genv 0 (Circ.Rz (GExpr.lit 0) (GExpr.var "θ")) = false := rfl

/-! ## §4 The axiom gate -/

#print axioms cost_cell_transport
#print axioms cost_call_forRange_sum_env
#print axioms cost_call_forRange_const_env
#print axioms transport_needs_groundness
#print axioms groundAfter_refuses_the_counterexample

end FormalRV.QParamSpec.CostCallLoop
