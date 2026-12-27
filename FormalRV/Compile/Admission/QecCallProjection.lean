import FormalRV.Compile.Lowering.Records.CallSubstitution

/-!
# Scalar argument projection at the QEC-to-system calling boundary

This module pairs full signatures with full actuals before erasing family positions. The reference rule
`project` checks arity and family argument syntax (`Valid`: every family argument is a variable);
`project_sound` and `project_complete` relate it to `Valid`, `scalar_bindings_unique` and `project_names`
give exact positional coverage, and `projected_environment` / `substitution_correct` give simultaneous
caller-environment substitution using the existing index theorem. `emitted_position` shows that
administrative syndrome replacement indexes the emitted scalar list (`scalarNames`), never the full QEC
list. It does not resolve family aliases, prove callee bodies, or assert universal refinement of the OCaml
executable.
-/

namespace FormalRV.Compile.QecCallProjection
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

def project : List Formal → List IdxExpr → Option (List (String × IdxExpr))
  | [], [] => some []
  | .idx name :: fs, arg :: args => do return (name, arg) :: (← project fs args)
  | .fam _ _ _ :: fs, .var _ :: args => project fs args
  | _, _ => none

def Valid (fs : List Formal) (args : List IdxExpr) : Prop :=
  List.Forall₂ (fun f arg ↦ match f with
    | .idx _ => True
    | .fam _ _ _ => ∃ name, arg = .var name) fs args

def scalarPair : Formal × IdxExpr → Option (String × IdxExpr)
  | (.idx name, arg) => some (name, arg)
  | (.fam _ _ _, _) => none

def pairs (fs : List Formal) (args : List IdxExpr) : List (String × IdxExpr) :=
  (fs.zip args).filterMap scalarPair

def scalarNames (fs : List Formal) : List String :=
  fs.filterMap (fun f ↦ match f with | .idx name => some name | .fam _ _ _ => none)

def formalName : Formal → String
  | .idx name | .fam _ _ name => name

theorem scalar_names_sublist (fs : List Formal) : (scalarNames fs).Sublist (fs.map formalName) := by
  induction fs with
  | nil => exact .slnil
  | cons f fs ih =>
      cases f with
      | idx name => exact .cons_cons name ih
      | fam code count name => exact .cons name ih

theorem project_sound {fs : List Formal} {args : List IdxExpr}
    {bindings : List (String × IdxExpr)} (accepted : project fs args = some bindings) :
    Valid fs args ∧ bindings = pairs fs args := by
  induction fs generalizing args bindings with
  | nil =>
      cases args with
      | nil => cases Option.some.inj accepted; exact ⟨.nil, rfl⟩
      | cons => contradiction
  | cons f fs ih =>
      cases args with
      | nil => cases f <;> contradiction
      | cons arg args =>
          cases f with
          | idx name =>
              obtain ⟨tail, ht, equal⟩ := Option.bind_eq_some_iff.mp accepted
              cases Option.some.inj equal
              obtain ⟨valid, exact⟩ := ih ht
              exact ⟨.cons trivial valid, by simp [pairs, scalarPair, exact]⟩
          | fam code count name =>
              cases arg <;> try contradiction
              obtain ⟨valid, exact⟩ := ih accepted
              exact ⟨.cons ⟨_, rfl⟩ valid, by simpa [pairs, scalarPair] using! exact⟩

theorem project_complete {fs : List Formal} {args : List IdxExpr} (valid : Valid fs args) :
    project fs args = some (pairs fs args) := by
  induction valid with
  | nil => rfl
  | @cons f arg fs args head tail ih =>
      cases f with
      | idx name => simp [project, pairs, scalarPair, ih]
      | fam code count name =>
          obtain ⟨actual, rfl⟩ := head
          simpa [project, pairs, scalarPair] using! ih

theorem project_names {fs : List Formal} {args : List IdxExpr}
    {bindings : List (String × IdxExpr)} (accepted : project fs args = some bindings) :
    bindings.map Prod.fst = scalarNames fs := by
  obtain ⟨valid, rfl⟩ := project_sound accepted
  clear accepted
  induction valid with
  | nil => rfl
  | cons head tail ih =>
      rename_i f arg fs args
      cases f <;> simpa [pairs, scalarPair, scalarNames] using! ih

theorem scalar_bindings_unique {fs : List Formal} {args : List IdxExpr}
    {bindings : List (String × IdxExpr)} (accepted : project fs args = some bindings)
    (unique : (fs.map formalName).Nodup) : (bindings.map Prod.fst).Nodup := by
  rw [project_names accepted]
  exact unique.sublist (scalar_names_sublist fs)

/-- Independent source binding reads each scalar actual in the original caller environment. -/
def sourceEnvironment (env : Environment) (fs : List Formal) (args : List IdxExpr) : Environment :=
  { env with vars := (fs.zip args).filterMap (fun pair ↦ match pair.1 with
      | .idx name => some (name, env.eval pair.2)
      | .fam _ _ _ => none) ++ env.vars }

theorem projected_environment (env : Environment) {fs : List Formal} {args : List IdxExpr}
    {bindings : List (String × IdxExpr)} (accepted : project fs args = some bindings) :
    CallSubstitution.bind env bindings = sourceEnvironment env fs args := by
  obtain ⟨valid, rfl⟩ := project_sound accepted
  clear accepted
  have mapped : (pairs fs args).map (fun (name, e) ↦ (name, env.eval e)) =
      (fs.zip args).filterMap (fun pair ↦ match pair.1 with
        | .idx name => some (name, env.eval pair.2)
        | .fam _ _ _ => none) := by
    induction valid with
    | nil => rfl
    | cons head tail ih =>
        rename_i f arg fs args
        cases f <;> simpa [pairs, scalarPair] using! ih
  simp only [CallSubstitution.bind, sourceEnvironment, mapped]

/-- Width, span and address expressions use the same proved simultaneous substitution. -/
theorem substitution_correct (env : Environment) (expression : IdxExpr)
    {fs : List Formal} {args : List IdxExpr} {bindings : List (String × IdxExpr)}
    (accepted : project fs args = some bindings) :
    env.eval (CallSubstitution.index bindings expression) =
      (sourceEnvironment env fs args).eval expression := by
  rw [CallSubstitution.index_eval, projected_environment env accepted]

def findName (name : String) : List String → Option Nat
  | [] => none
  | current :: rest => if current == name then some 0 else (findName name rest).map Nat.succ

def scalarPosition (fs : List Formal) (name : String) : Option Nat := findName name (scalarNames fs)

theorem findName_sound {name : String} {names : List String} {i : Nat}
    (accepted : findName name names = some i) : names[i]? = some name := by
  induction names generalizing i with
  | nil => contradiction
  | cons current rest ih =>
      simp only [findName] at accepted
      split at accepted
      · rename_i equal
        cases Option.some.inj accepted
        simp [beq_iff_eq.mp equal]
      · obtain ⟨j, hj, equal⟩ := Option.map_eq_some_iff.mp accepted
        cases equal
        simpa using! ih hj

/-- Administrative syndrome replacement indexes the emitted scalar list, never the full QEC list. -/
theorem emitted_position {fs : List Formal} {args : List IdxExpr}
    {bindings : List (String × IdxExpr)} {name : String} {i : Nat}
    (accepted : project fs args = some bindings) (position : scalarPosition fs name = some i) :
    (bindings.map Prod.fst)[i]? = some name := by
  rw [project_names accepted]
  exact findName_sound position

#verify_clean project_sound
#verify_clean project_complete
#verify_clean project_names
#verify_clean scalar_names_sublist
#verify_clean scalar_bindings_unique
#verify_clean projected_environment
#verify_clean substitution_correct
#verify_clean findName_sound
#verify_clean emitted_position
end FormalRV.Compile.QecCallProjection
