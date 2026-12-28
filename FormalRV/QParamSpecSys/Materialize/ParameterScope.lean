import FormalRV.QParamSpecSys.Materialize.Materialize

/-!
# Structural parameter-scope checking

This module checks structural scope, including unused gadgets and zero-trip bodies: `check` and
`checkFile` decide it, `Scoped` is the relation (`check_sound`), and `closure_transfer`,
`every_witness_substitution`, `every_operation_payload` and `every_declared_body` transfer closure
to every supplied witness, not just zero values. Expression closure uses the canonical materializer.
This supplements finite trace admission; it does not infer parameters from free variables and does
not establish numerical storage disjointness.
-/
namespace FormalRV.QParamSpecSys.ParameterScope
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

def names (scope : List String) : Bindings := scope.map (fun name ↦ (name, 0))

def expressions (scope : List String) (xs : List IdxExpr) : Bool :=
  xs.all (exprClosed (names scope))

def check (gadgets : List SysGadget) (scope : List String) : SysProg → Bool
  | .skip => true
  | .op op => opClosed (names scope) op
  | .seq a b => check gadgets scope a && check gadgets scope b
  | .guard records body =>
      expressions scope (records.flatMap recordExprs) && check gadgets scope body
  | .forRange binder lo hi period body =>
      !scope.contains binder && expressions scope [lo, hi, period.value] &&
        check gadgets (binder :: scope) body
  | .call name args time =>
      match gadgets.find? (fun gadget ↦ gadget.name == name) with
      | none => false
      | some gadget => args.length == gadget.formals.length &&
          expressions scope (time.value :: args)

def totalExprs (totals : Totals) : List IdxExpr :=
  [totals.data, totals.ancilla, totals.c, totals.syndrome]

def checkFile (globals : List String) (gadgets : List SysGadget) (body : SysProg)
    (totals : Totals) : Bool :=
  decide globals.Nodup && decide (gadgets.map SysGadget.name).Nodup &&
    expressions globals (totalExprs totals) && check gadgets globals body &&
    gadgets.all (fun gadget ↦ decide gadget.formals.Nodup &&
      expressions (gadget.formals ++ globals)
        (gadget.span.value :: gadget.totals.toList.flatMap totalExprs) &&
      check gadgets (gadget.formals ++ globals) gadget.body)

/-- A declarative lexical contract: every loop body is checked, even when it never runs. -/
inductive Scoped (gadgets : List SysGadget) : List String → SysProg → Prop
  | skip {scope} : Scoped gadgets scope .skip
  | op {scope op} (closed : opClosed (names scope) op = true) : Scoped gadgets scope (.op op)
  | seq {scope a b} (left : Scoped gadgets scope a) (right : Scoped gadgets scope b) :
      Scoped gadgets scope (.seq a b)
  | guard {scope records body}
      (closed : expressions scope (records.flatMap recordExprs) = true)
      (inside : Scoped gadgets scope body) : Scoped gadgets scope (.guard records body)
  | loop {scope binder lo hi period body}
      (fresh : scope.contains binder = false)
      (closed : expressions scope [lo, hi, period.value] = true)
      (inside : Scoped gadgets (binder :: scope) body) :
      Scoped gadgets scope (.forRange binder lo hi period body)
  | call {scope name args time gadget}
      (found : gadgets.find? (fun g ↦ g.name == name) = some gadget)
      (arity : args.length = gadget.formals.length)
      (closed : expressions scope (time.value :: args) = true) :
      Scoped gadgets scope (.call name args time)

theorem check_sound {gadgets : List SysGadget} {scope : List String} {body : SysProg}
    (accepted : check gadgets scope body = true) : Scoped gadgets scope body := by
  induction body generalizing scope with
  | skip => exact .skip
  | op op => exact .op accepted
  | seq a b ia ib =>
      simp only [check, Bool.and_eq_true] at accepted
      exact .seq (ia accepted.1) (ib accepted.2)
  | guard records body ih =>
      simp only [check, Bool.and_eq_true] at accepted
      exact .guard accepted.1 (ih accepted.2)
  | forRange binder lo hi period body ih =>
      simp only [check, Bool.and_eq_true] at accepted
      have fresh : scope.contains binder = false := by
        cases value : scope.contains binder <;> simp_all
      exact .loop fresh accepted.1.2 (ih accepted.2)
  | call name args time =>
      cases found : gadgets.find? (fun g ↦ g.name == name) with
      | none => simp [check, found] at accepted
      | some gadget =>
          simp only [check, found, Bool.and_eq_true, beq_iff_eq] at accepted
          exact .call found accepted.1 accepted.2

/-- Every declared scalar name has a binding; its actual numeric value is unrestricted. -/
def Supplies (scope : List String) (bindings : Bindings) : Prop :=
  ∀ name, bound (names scope) name = true → bound bindings name = true

theorem closure_transfer {reference bindings : Bindings} {expr : IdxExpr}
    (supplied : ∀ name, bound reference name = true → bound bindings name = true)
    (closed : exprClosed reference expr = true) : exprClosed bindings expr = true := by
  induction expr with
  | lit n => rfl
  | var name => exact supplied name closed
  | idx name index ih | tableMax name index ih => simp [exprClosed] at closed
  | ifLt _ _ _ _ _ _ _ _ | recBand _ _ _ _ _ _ => simp [exprClosed] at closed
  | add a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at closed ⊢
      exact ⟨ia closed.1, ib closed.2⟩
  | sub a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at closed ⊢
      exact ⟨ia closed.1, ib closed.2⟩
  | mul a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at closed ⊢
      exact ⟨ia closed.1, ib closed.2⟩
  | pow a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at closed ⊢
      exact ⟨ia closed.1, ib closed.2⟩
  | div a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at closed ⊢
      exact ⟨ia closed.1, ib closed.2⟩
  | mod a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at closed ⊢
      exact ⟨ia closed.1, ib closed.2⟩

/-- Accepted expressions never consult an unbound default at any supplied scalar witness. -/
theorem every_witness_substitution {scope : List String} {bindings : Bindings} {expr : IdxExpr}
    (hscope : exprClosed (names scope) expr = true) (supplied : Supplies scope bindings)
    (later : String → Nat) :
    (substIdx (literalBindings bindings) expr).eval later = expr.eval (envOf bindings) :=
  substIdx_closed_eval (closure_transfer supplied hscope) later

theorem every_operation_payload {scope : List String} {bindings : Bindings} {op : SysOp}
    (hscope : opClosed (names scope) op = true) (supplied : Supplies scope bindings) :
    opClosed bindings op = true := by
  simp only [opClosed, List.all_eq_true] at hscope ⊢
  intro expr member
  exact closure_transfer supplied (hscope expr member)

theorem every_declared_body {globals : List String} {gadgets : List SysGadget}
    {body : SysProg} {totals : Totals}
    (accepted : checkFile globals gadgets body totals = true) :
    Scoped gadgets globals body ∧
      ∀ gadget ∈ gadgets, Scoped gadgets (gadget.formals ++ globals) gadget.body := by
  simp only [checkFile, Bool.and_eq_true, List.all_eq_true] at accepted
  refine ⟨check_sound accepted.1.2, ?_⟩
  intro gadget member
  exact check_sound (accepted.2 gadget member).2

#verify_clean check_sound
#verify_clean closure_transfer
#verify_clean every_witness_substitution
#verify_clean every_operation_payload
#verify_clean every_declared_body
end FormalRV.QParamSpecSys.ParameterScope
