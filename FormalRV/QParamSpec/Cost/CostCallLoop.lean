/-
  FormalRV.QParamSpec.CostCallLoop — ★★★★★★
  **A LOOP WHOSE CELL IS A GADGET CALL PRICES FROM THE CALLEE'S OWN `<g>_cost` LEMMA.**

  ## What was in the way

  `Grover.cost_call_forRange_sum` — the rule for a `for` loop with a VARYING cell — takes TWO
  environments, and its cell hypothesis prices under one while elaborating under the other:

      hcell : ∀ k, (elabAt genv aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
                = some (x k)

  Every `<g>_cost` lemma in this tree is stated with ONE environment in both positions —
  `Circ.cost? env aenv (elabAt genv aenv f env …)` — so **none of them can instantiate `hcell`**.
  That is invisible while the cell is a PRIMITIVE (an `X`/`CX` cell prices by `rfl` at any
  environment, so it never meets the mismatch) and bites the moment the cell is A CALL WITH A
  PROVED COST LEMMA: `maModMultConst`, `maModMultInPlace`, `mmInPlace`, the `Windowed` /
  `UnaryLookup` fold rows, and the paper lanes' `Σ`-valued blocks.

  `CostEnvCongr.costN?_env_congr` closes the semantic half — `costN?` does not read its `VarEnv`
  on a GROUND circuit.  This file closes the *usable* half: it discharges the groundness side
  condition and re-states both loop rules with `hcell` in the shape the tree already writes.

  ## ⚠⚠ THE GROUNDNESS SIDE CONDITION IS NOT A NEW INDUCTION — IT IS A `rfl`

  The refusal recorded against these rows said groundness needs "a chain mirroring the cost chain,
  `isGround_unrollAsc` as the loop step — mechanical, not free", because `ground_of_elab` demands
  `hasCall = false` and a call-celled loop is exactly the case that fails it.  **That is wrong, and
  the machine that overturns it predates the problem.**  `Elab.lean` §7b′ ships `groundAfter`, a
  DECIDABLE certificate whose `.call` arm looks the callee up and recurses into its body, plus
  `isGround_of_groundAfter` (soundness) and `elab_ge_of_groundAfter` (fuel saturation).

  ★ The certificate never evaluates an index, a loop bound or a predicate, so it closes by `rfl`
  **at symbolic width** — which is precisely what §7b′ says the `isGround` *decision procedure*
  cannot do there.  The one real constraint is that `groundAfter` recurses on FUEL, so its fuel
  must be a NUMERAL (a symbolic `F + 28` leaves the `Nat` match stuck).  Hence `fc`/`hfc`:
  certify at a numeral `fc`, then `elab_ge_of_groundAfter` saturates it up to the row's `F + fc`.
  The whole transport is four lines and it is `cost_cell_transport` below.

  ## The shape a lane writes now

      cost_call_forRange_sum_env eenv lenv f fc hfind args rfl rfl hbody (by omega) rfl x
        (fun k => <callee>_cost … )

  `hga` is `rfl`; `hfc` is `omega`; `hcell` is the callee's own lemma, verbatim, at the loop's
  extended environment.  Nothing is unrolled, no cost induction is written, and the callee is
  CITED rather than inlined.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Cost.CostEnvCongr
import FormalRV.Examples.Grover.GadgetSpec
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CostCallLoop

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.CostEnvCongr (costN?_env_congr)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_call_forRange_sum cost_call_forRange_const)

/-! ## §1 THE TRANSPORT — a one-environment cost fact becomes a two-environment `hcell` -/

/-- ★★★★★★ **THE RAIL LEMMA.**  A `<g>_cost` lemma is stated at ONE environment; the loop rules
    need the price at a DIFFERENT one.  On a ground circuit those agree, and `groundAfter`
    certifies groundness by `rfl` through the call.

    ⚠ `fc` must be a NUMERAL — `groundAfter` recurses on fuel and `F + fc` leaves the match stuck.
    ⚠ `fc` must exceed the cell's CALL DEPTH, not its cost fuel; it is usually far smaller than
    the fuel the cost lemma needs. -/
theorem cost_cell_transport {genv : GadgetEnv} {aenv : ArrEnv} (f fc : Nat) (cell : Circ)
    (hga : groundAfter genv fc cell = true) (hfc : fc ≤ f)
    (e1 e2 : VarEnv) (x : Cost)
    (h : Circ.cost? e1 aenv (elabAt genv aenv f e1 cell) = some x) :
    (elabAt genv aenv f e1 cell).costN? 0 e2 aenv = some x := by
  rw [elab_ge_of_groundAfter genv aenv fc e1 cell hga hfc] at h ⊢
  rw [costN?_env_congr _ (isGround_of_groundAfter genv aenv fc cell hga e1) 0 e2 e1 aenv]
  exact h

/-! ## §2 THE TWO LOOP RULES, RE-STATED AT THE CELL'S OWN ENVIRONMENT -/

/-- ★★★★★ **A `for` LOOP WITH A CALL CELL, PRICED FROM THE CALLEE'S LEMMA.**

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

/-- ★★★★ **THE CONSTANT-CELL INSTANCE.**  Same transport; `hn` names the trip count. -/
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

⚠⚠ `cost_cell_transport` without `hga` is FALSE, and the counterexample is one gate: `Rz` reads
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

/-! ## §4 THE AXIOM GATE -/

#print axioms cost_cell_transport
#print axioms cost_call_forRange_sum_env
#print axioms cost_call_forRange_const_env
#print axioms transport_needs_groundness
#print axioms groundAfter_refuses_the_counterexample

end FormalRV.QParamSpec.CostCallLoop
