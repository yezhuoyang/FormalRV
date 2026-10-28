import FormalRV.Compile.Admission.RecursiveResourceEnvelope
import FormalRV.Compile.Lowering.Records.CallSubstitution
import FormalRV.Compile.Index.ScalarEnvironmentAgreement
import FormalRV.Compile.Lowering.Calls.FramedOperandNormalization
import FormalRV.Compile.Lowering.Calls.CallConvention

/-!
# Checking recursive resource summaries from the OCaml lowering

This module checks resource summaries exported from the actual OCaml lowering. A `Report` of `Row`s is
checked into a `Certificate` (`generate`, `ofAccepted`), whose conclusions are the numerical recurrence and
its preservation under full callee entry: `Certificate.width`, `Certificate.cost_preserved`,
`Certificate.rank_decreases` (the rank drops by one at every recursive call), `Certificate.child_width`
and `Certificate.reserved_step`. `LayoutCertificate` and `checkLayout` check the cursor layout
(`LayoutCertificate.cursor`, `LayoutCertificate.all_cursors`). Source admission, local probe adequacy,
emission placement and artifact association are separate obligations.
-/

namespace FormalRV.Compile.RecursiveResourceCheck

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open FramedOperandNormalization (index index_eval)
open ValidationTraversal (hiddenScalarFormals)

structure Row where
  localCost : IdxExpr
  solved : IdxExpr
  deriving DecidableEq

structure Report where
  name : String
  formals : List String
  rank : String
  children : Nat
  actuals : List (List IdxExpr)
  rows : List Row
  deriving DecidableEq

def levels (children : Nat) (rank : String) : IdxExpr :=
  if children = 1 then .add (.var rank) (.lit 1)
  else .sub (.pow (.lit 2) (.add (.var rank) (.lit 1))) (.lit 1)

structure Certificate (r : Report) : Type where
  branching : r.children = 1 ∨ r.children = 2
  rankFree : OperandEnvironmentAgreement.Free hiddenScalarFormals (.var r.rank)
  fresh : ∀ row ∈ r.rows, OperandEnvironmentAgreement.Free hiddenScalarFormals row.localCost
  formula : ∀ row ∈ r.rows,
    index row.solved = index (.mul (levels r.children r.rank) row.localCost)
  edges : ∀ args ∈ r.actuals,
    r.formals.length = args.length ∧
    index (CallSubstitution.raw (r.formals.zip args) (.var r.rank)) =
      index (.sub (.var r.rank) (.lit 1)) ∧
    ∀ row ∈ r.rows, index (CallSubstitution.raw (r.formals.zip args) row.localCost) =
      index row.localCost

def generate (r : Report) : Option (Certificate r) :=
  if branching : r.children = 1 ∨ r.children = 2 then
    if rankFree : OperandEnvironmentAgreement.Free hiddenScalarFormals (.var r.rank) then
      if fresh : ∀ row ∈ r.rows,
          OperandEnvironmentAgreement.Free hiddenScalarFormals row.localCost then
        if formula : ∀ row ∈ r.rows,
            index row.solved = index (.mul (levels r.children r.rank) row.localCost) then
          if edges : ∀ args ∈ r.actuals,
              r.formals.length = args.length ∧
              index (CallSubstitution.raw (r.formals.zip args) (.var r.rank)) =
                index (.sub (.var r.rank) (.lit 1)) ∧
              ∀ row ∈ r.rows, index (CallSubstitution.raw (r.formals.zip args) row.localCost) =
                index row.localCost then
            some ⟨branching, rankFree, fresh, formula, edges⟩
          else none
        else none
      else none
    else none
  else none

def ofAccepted (r : Report) (accepted : (generate r).isSome = true) : Certificate r :=
  (generate r).get accepted

theorem normalized_equal (same : index a = index b) (env : Environment) :
    env.eval a = env.eval b := by
  rw [← index_eval env a, ← index_eval env b, same]

theorem levels_eval (branching : children = 1 ∨ children = 2) (env : Environment) :
    env.eval (levels children rank) = RecursiveResourceEnvelope.nodes children
      (env.eval (.var rank)) := by
  rcases branching with rfl | rfl
  · simp [levels, Environment.eval, nexpr_eval, RecursiveResourceEnvelope.unary]
  · simp [levels, Environment.eval, nexpr_eval, RecursiveResourceEnvelope.binary]

theorem Certificate.width (c : Certificate r) (row : Row) (member : row ∈ r.rows)
    (env : Environment) : env.eval row.solved = RecursiveResourceEnvelope.width
      (env.eval row.localCost) r.children (env.eval (.var r.rank)) := by
  rw [normalized_equal (c.formula row member) env]
  change env.eval (levels r.children r.rank) * env.eval row.localCost = _
  rw [levels_eval c.branching]
  exact Nat.mul_comm _ _

theorem user_binding (env : Environment) (params : List String) (args : List IdxExpr)
    (bases : CallConvention.Bases) (e : IdxExpr)
    (free : OperandEnvironmentAgreement.Free hiddenScalarFormals e) :
    (CallConvention.environment env params args bases).eval e =
      (CallSubstitution.bind env (params.zip args)).eval e := by
  apply OperandEnvironmentAgreement.Agrees.index (names := hiddenScalarFormals) _ e free
  refine ⟨rfl, ?_⟩
  intro name ordinary
  have absent : (hiddenScalarFormals.zip (bases.indices.map env.eval)).lookup name = none := by
    apply List.lookup_eq_none_iff.mpr
    intro pair member
    have present := (List.of_mem_zip member).1
    simp only [bne_iff_ne]
    exact fun equal ↦ ordinary (equal ▸ present)
  have zipped : params.zip (args.map env.eval) =
      (params.zip args).map (fun x ↦ (x.1, env.eval x.2)) := by
    induction params generalizing args with
    | nil => rfl
    | cons p ps ih => cases args <;> simp [ih]
  simp only [CallConvention.environment, CallSubstitution.bind, List.lookup_append, absent,
    zipped, Option.or_none]

theorem Certificate.cost_preserved (c : Certificate r) (args : List IdxExpr)
    (edge : args ∈ r.actuals) (row : Row) (member : row ∈ r.rows)
    (env : Environment) (bases : CallConvention.Bases) :
    (CallConvention.environment env r.formals args bases).eval row.localCost =
      env.eval row.localCost := by
  rw [user_binding env r.formals args bases row.localCost (c.fresh row member),
    ← CallSubstitution.raw_eval]
  exact normalized_equal ((c.edges args edge).2.2 row member) env

theorem Certificate.rank_decreases (c : Certificate r) (args : List IdxExpr)
    (edge : args ∈ r.actuals) (env : Environment) (bases : CallConvention.Bases) :
    (CallConvention.environment env r.formals args bases).eval (.var r.rank) =
      env.eval (.var r.rank) - 1 := by
  rw [user_binding env r.formals args bases (.var r.rank) c.rankFree,
    ← CallSubstitution.raw_eval]
  exact normalized_equal ((c.edges args edge).2.1) env

theorem Certificate.child_width (c : Certificate r) (args : List IdxExpr)
    (edge : args ∈ r.actuals) (row : Row) (member : row ∈ r.rows)
    (env : Environment) (bases : CallConvention.Bases) :
    (CallConvention.environment env r.formals args bases).eval row.solved =
      RecursiveResourceEnvelope.width (env.eval row.localCost) r.children
        (env.eval (.var r.rank) - 1) := by
  rw [c.width row member, c.cost_preserved args edge row member,
    c.rank_decreases args edge]

/-- The caller-rank guard used by `Rules1.lower_in` for self-call reservations.
At zero depth the call cannot run; reserving its positive base-case width is unsound
when a subsequent operation lands beyond the caller's frame. -/
def reserve (rank width : IdxExpr) : IdxExpr :=
  .mul (.sub (.lit 1) (.sub (.lit 1) rank)) width

theorem reserve_eval (env : Environment) (rank width : IdxExpr) :
    env.eval (reserve rank width) =
      if env.eval rank = 0 then 0 else env.eval width := by
  change (1 - (1 - env.eval rank)) * env.eval width = _
  split_ifs with zero
  · simp [zero]
  · have h : 1 - env.eval rank = 0 := by omega
    simp [h]

theorem Certificate.reserved_step (c : Certificate r) (args : List IdxExpr)
    (edge : args ∈ r.actuals) (row : Row) (member : row ∈ r.rows)
    (env : Environment) :
    env.eval row.localCost + r.children * env.eval (reserve (.var r.rank)
      (CallSubstitution.raw (r.formals.zip args) row.solved)) = env.eval row.solved := by
  have cost : (CallSubstitution.bind env (r.formals.zip args)).eval row.localCost =
      env.eval row.localCost := by
    rw [← CallSubstitution.raw_eval]
    exact normalized_equal ((c.edges args edge).2.2 row member) env
  have rank : (CallSubstitution.bind env (r.formals.zip args)).eval (.var r.rank) =
      env.eval (.var r.rank) - 1 := by
    rw [← CallSubstitution.raw_eval]
    exact normalized_equal ((c.edges args edge).2.1) env
  have child : (CallSubstitution.bind env (r.formals.zip args)).eval row.solved =
      RecursiveResourceEnvelope.width (env.eval row.localCost) r.children
        (env.eval (.var r.rank) - 1) := by
    rw [c.width row member, cost, rank]
  rw [reserve_eval, CallSubstitution.raw_eval, child, c.width row member]
  cases depth : env.eval (.var r.rank) with
  | zero => simp [depth, RecursiveResourceEnvelope.width, RecursiveResourceEnvelope.nodes]
  | succ d => simp [depth, RecursiveResourceEnvelope.step]

#verify_clean generate
#verify_clean ofAccepted
#verify_clean Certificate.width
#verify_clean user_binding
#verify_clean Certificate.cost_preserved
#verify_clean Certificate.rank_decreases
#verify_clean Certificate.child_width
#verify_clean reserve_eval
#verify_clean Certificate.reserved_step

/-- Final cursors captured from the successful OCaml body lowering, in the same
syndrome/physical/logical/record order as the numerical report's rows. -/
structure Layout where
  report : Report
  finish : List IdxExpr
  deriving DecidableEq

def cursorFormula (r : Report) (args : List IdxExpr) (row : Row) : IdxExpr :=
  .add row.localCost (.mul (.lit r.children)
    (reserve (.var r.rank) (CallSubstitution.raw (r.formals.zip args) row.solved)))

def sumAgreement (a b : IdxExpr) : Prop :=
  (IndexNormalization.terms (index a)).Perm (IndexNormalization.terms (index b))

instance (a b : IdxExpr) : Decidable (sumAgreement a b) :=
  inferInstanceAs (Decidable (List.Perm _ _))

theorem sumAgreement_eval (agreement : sumAgreement a b) (env : Environment) :
    env.eval a = env.eval b := by
  have sums := (agreement.map fun e ↦ env.eval e).sum_eq
  have terms (e : IdxExpr) :
      ((IndexNormalization.terms (index e)).map env.eval).sum = env.eval e := by
    rw [← index_eval env e]
    exact IndexNormalization.terms_correct _ _ _
  exact (terms a).symm.trans (sums.trans (terms b))

structure LayoutCertificate (l : Layout) : Type where
  numerical : Certificate l.report
  args : List IdxExpr
  edge : args ∈ l.report.actuals
  shape : l.report.rows.length = l.finish.length
  agreement : ∀ pair ∈ l.report.rows.zip l.finish,
    sumAgreement pair.2 (cursorFormula l.report args pair.1)

def checkLayout (l : Layout) : Option (LayoutCertificate l) := do
  let numerical ← generate l.report
  match h : l.report.actuals with
  | [] => none
  | args :: rest =>
    if shape : l.report.rows.length = l.finish.length then
      if agreement : ∀ pair ∈ l.report.rows.zip l.finish,
          sumAgreement pair.2 (cursorFormula l.report args pair.1) then
        some ⟨numerical, args, by simp [h], shape, agreement⟩
      else none
    else none

theorem LayoutCertificate.cursor (c : LayoutCertificate l) (row : Row) (finish : IdxExpr)
    (member : (row, finish) ∈ l.report.rows.zip l.finish) (env : Environment) :
    env.eval finish = env.eval row.solved := by
  rw [sumAgreement_eval (c.agreement (row, finish) member) env]
  exact c.numerical.reserved_step c.args c.edge row (List.of_mem_zip member).1 env

theorem LayoutCertificate.all_cursors (c : LayoutCertificate l) (env : Environment) :
    l.finish.map env.eval = l.report.rows.map (fun row ↦ env.eval row.solved) := by
  have go (rows : List Row) (finish : List IdxExpr) (shape : rows.length = finish.length)
      (same : ∀ row value, (row, value) ∈ rows.zip finish →
        env.eval value = env.eval row.solved) :
      finish.map env.eval = rows.map (fun row ↦ env.eval row.solved) := by
    induction rows generalizing finish with
    | nil => cases finish <;> simp_all
    | cons row rows ih =>
      cases finish with
      | nil => simp at shape
      | cons value rest =>
        simp only [List.length_cons, Nat.succ.injEq] at shape
        simp only [List.map_cons]
        congr 1
        · exact same row value (by simp)
        · apply ih rest shape
          intro r v member
          exact same r v (by simp [member])
  exact go l.report.rows l.finish c.shape (fun row finish member ↦ c.cursor row finish member env)

#verify_clean checkLayout
#verify_clean sumAgreement_eval
#verify_clean LayoutCertificate.cursor
#verify_clean LayoutCertificate.all_cursors

end FormalRV.Compile.RecursiveResourceCheck
