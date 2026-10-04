import FormalRV.QParamSpecSys.Materialize.ParameterScope
import FormalRV.QParamSpecSys.Materialize.OperationSubstitution

/-! Extend caller scopes without changing any existing lookup. Closure is preserved before
evaluating or substituting expressions, so agreement of default zero values is insufficient.
Calls still snapshot actual arguments and discard caller locals at the callee boundary.
-/
namespace FormalRV.QParamSpecSys.BindingExtension
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

def Extends (source target : Bindings) : Prop :=
  ∀ name entry, source.find? (fun item ↦ item.1 == name) = some entry →
    target.find? (fun item ↦ item.1 == name) = some entry

theorem empty (target : Bindings) : Extends [] target := by
  intro name entry impossible
  cases impossible

theorem refl (bindings : Bindings) : Extends bindings bindings := fun _ _ found ↦ found

theorem append (bindings extra : Bindings) : Extends bindings (bindings ++ extra) := by
  intro name entry found
  simp [List.find?_append, found]

theorem cons {source target : Bindings} (same : Extends source target) (entry : String × Nat) :
    Extends (entry :: source) (entry :: target) := by
  intro name value found
  by_cases head : (entry.1 == name) = true
  · simpa [List.find?, head] using found
  · have headFalse : (entry.1 == name) = false := Bool.eq_false_iff.mpr head
    simp only [List.find?, headFalse] at found ⊢
    exact same name value found

theorem prepend {source target : Bindings} (same : Extends source target) (before : Bindings) :
    Extends (before ++ source) (before ++ target) := by
  induction before with
  | nil => exact same
  | cons entry rest ih => exact cons ih entry

theorem bound {source target : Bindings} (same : Extends source target) (name : String)
    (closed : Materialize.bound source name = true) : Materialize.bound target name = true := by
  obtain ⟨entry, found, _⟩ := bound_lookup closed
  simp [Materialize.bound, same name entry found]

theorem closed {source target : Bindings} (same : Extends source target) {expr : IdxExpr}
    (original : exprClosed source expr = true) : exprClosed target expr = true :=
  ParameterScope.closure_transfer (bound same) original

theorem substitute {source target : Bindings} (same : Extends source target) {expr : IdxExpr}
    (original : exprClosed source expr = true) :
    substIdx (literalBindings source) expr = substIdx (literalBindings target) expr := by
  induction expr with
  | lit n => rfl
  | var name =>
      obtain ⟨entry, found, _⟩ := bound_lookup original
      simp [substIdx, literalBindings, List.find?_map, Function.comp_def, found,
        same name entry found]
  | idx _ _ _ | tableMax _ _ _ => simp [exprClosed] at original
  | ifLt _ _ _ _ _ _ _ _ | recBand _ _ _ _ _ _ => simp [exprClosed] at original
  | add a b ia ib | sub a b ia ib | mul a b ia ib | pow a b ia ib
  | div a b ia ib | mod a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at original
      simp only [substIdx, ia original.1, ib original.2]

theorem value {source target : Bindings} (same : Extends source target) {expr : IdxExpr}
    (original : exprClosed source expr = true) : expr.eval (envOf source) =
      expr.eval (envOf target) := by
  rw [← substIdx_closed_eval original (envOf source), substitute same original]
  exact substIdx_closed_eval (closed same original) (envOf source)

theorem operation_closed {source target : Bindings} (same : Extends source target) {op : SysOp}
    (original : opClosed source op = true) : opClosed target op = true := by
  apply List.all_eq_true.mpr
  intro expr member
  exact closed same (List.all_eq_true.mp original expr member)

theorem instantiate {source target : Bindings} (same : Extends source target) {op : SysOp}
    (original : opClosed source op = true) (offset : Nat) :
    instantiateOp source offset op = instantiateOp target offset op := by
  have substituted := SystemPathReification.operation_congr
    (literalBindings source) (literalBindings target) op
    (fun expr member ↦ substitute same (List.all_eq_true.mp original expr member))
  have start := value same (List.all_eq_true.mp original op.startAt.value (by simp [opExprs]))
  simp only [instantiateOp, substituted, Time.toNs, start]

/-- Every accepted scalar becomes closed arithmetic after simultaneous substitution. -/
theorem substituted_closed {bindings : Bindings} {expr : IdxExpr}
    (original : exprClosed bindings expr = true) :
    exprClosed [] (substIdx (literalBindings bindings) expr) = true := by
  induction expr with
  | lit n => rfl
  | var name =>
      obtain ⟨entry, found, _⟩ := bound_lookup original
      simp [substIdx, literalBindings, List.find?_map, Function.comp_def, found, exprClosed]
  | idx _ _ _ | tableMax _ _ _ => simp [exprClosed] at original
  | ifLt _ _ _ _ _ _ _ _ | recBand _ _ _ _ _ _ => simp [exprClosed] at original
  | add a b ia ib | sub a b ia ib | mul a b ia ib | pow a b ia ib
  | div a b ia ib | mod a b ia ib =>
      simp only [exprClosed, Bool.and_eq_true] at original
      simp only [substIdx, exprClosed, ia original.1, ib original.2, Bool.and_self]

theorem instantiate_closed {bindings : Bindings} {op : SysOp}
    (original : opClosed bindings op = true) (offset : Nat) :
    opClosed [] (instantiateOp bindings offset op) = true := by
  have substituted : opClosed [] (substOp (literalBindings bindings) op) = true := by
    simp only [opClosed, opExprs_subst, List.all_map, Function.comp_def]
    exact List.all_eq_true.mpr (fun expr member ↦
      substituted_closed (List.all_eq_true.mp original expr member))
  change (exprClosed [] (.lit (offset + op.startAt.toNs (envOf bindings))) && _) = true
  change (exprClosed [] (substOp (literalBindings bindings) op).startAt.value && _) = true
    at substituted
  simp only [Bool.and_eq_true] at substituted
  simpa only [exprClosed, Bool.true_and] using substituted.2

#verify_clean empty
#verify_clean refl
#verify_clean append
#verify_clean cons
#verify_clean prepend
#verify_clean bound
#verify_clean closed
#verify_clean substitute
#verify_clean value
#verify_clean operation_closed
#verify_clean instantiate
#verify_clean substituted_closed
#verify_clean instantiate_closed

end FormalRV.QParamSpecSys.BindingExtension
