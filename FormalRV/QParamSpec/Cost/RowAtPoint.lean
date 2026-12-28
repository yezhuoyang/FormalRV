import FormalRV.QParamSpec.ProgramSatisfiesItsSpec

/-!
# The `resource` row of a program at concrete sizes

For one program at one point, such as `n = 4, a = 5`, the row of its specification is a fact that
Lean can compute. This module gives

* `cost_value% e`: the literal value of a closed `e : Option Cost`;
* `row_at_point spec functions`: the tactic that proves `specCostOK` and `specLayeringOK` at a
  point, where `spec` and `functions` are the constants of `qparmspec_def` and `qparmspec_defs`.

A row that holds for all sizes needs a proof by induction; see `FormalRV.QParamSpec.Cost`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open Lean Elab Term
open FormalRV.QParamSpec.QParamSpec FormalRV.Shor.Program.GateLang

/-- The context of a block has the sizes as its variables, over some record base. -/
theorem blockCtx_eq (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (env : VarEnv) :
    ∃ base, blockCtx b de fuel dim env =
      { vars := ("dim", (dim : ℂ)) :: env.map (fun p ↦ (p.1, ((p.2 : Nat) : ℂ))), rbase := base } :=
  ⟨_, rfl⟩

/-- A row is checked entry by entry. -/
theorem forall_entries {P : ResKey → SExpr → Prop} {entries : List (ResKey × SExpr)}
    (h : ∀ e ∈ entries, P e.1 e.2) : ∀ k v, (k, v) ∈ entries → P k v :=
  fun k v ↦ h (k, v)

/-- `cost_value% e` is the literal value of the closed term `e : Option Cost`. -/
elab "cost_value% " e:term : term => do
  let type := mkApp (mkConst ``Option [.zero]) (mkConst ``Cost)
  let e ← elabTermEnsuringType e type
  synthesizeSyntheticMVarsNoPostponing
  match ← unsafe Meta.evalExpr (Option Cost) type (← instantiateMVars e) with
  | none => return mkApp (mkConst ``Option.none [.zero]) (mkConst ``Cost)
  | some c =>
      let counts := #[c.t, c.toff, c.cliff, c.rot, c.meas].map mkNatLit
      return mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Cost) (mkAppN (mkConst ``Cost.mk) counts)

/-- `row_at_point spec functions` proves `specCostOK spec functions … cost` and
`specLayeringOK spec functions …` at concrete sizes. -/
macro "row_at_point " spec:ident functions:ident : tactic => `(tactic| (
  obtain ⟨base, h⟩ := blockCtx_eq $spec $functions _ _ _
  rw [h]
  clear h
  first | delta specCostOK | delta specLayeringOK
  refine forall_entries ?_
  delta $spec
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    true_and]
  try repeat' apply And.intro
  all_goals
    refine toI_of_natCast_eq ?_
    delta $functions
    simp [SExpr.evalF, cmpHolds, CmpOp.rel, CmpOp.relR, Ctx.lookupVar, Ctx.withVar, List.range_succ, toN, toI,
      show ∀ a b : ℤ, a.emod b = a % b from fun _ _ ↦ rfl]
  all_goals try norm_num
  all_goals try norm_cast
  all_goals rfl))

end FormalRV.QParamSpec.QParamSpec.Meaning
