import FormalRV.Compile.Lowering.Records.CallSubstitution
import FormalRV.Compile.Admission.QecScalarScope
import FormalRV.Compile.Index.IndexScope

/-!
# Global register dimensions are stable across every call

Global register dimensions are implicit inputs to every gadget, including compiler-added
maintenance, and a smaller captured dimension can pass family containment while omitting work. This
module checks that the file's capacities (`capacities`) are `stable` under every call binding and
loop binder, so call substitution and loops leave them unchanged (`call_preserves`,
`loop_preserves`). `check` and `checkFile` are sound for the predicate `Safe` (`check_sound`,
`file_safe`), which gives the dimensions at every call (`Safe.call_dimensions`,
`Safe.declared_call_dimensions`). This mirrors the OCaml check on the final R1 artifact and before
R2 inserts maintenance.
-/

namespace FormalRV.Compile.QecGlobalCapacity
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

def capacities (file : File) : List IdxExpr :=
  file.progQ.toList ++ QecScalarScope.extents file.progFormals

def stable (bindings : List (String × IdxExpr)) : IdxExpr → Bool
  | .lit _ => true
  | .var name => (bindings.lookup name).getD (.var name) == .var name
  | .arr _ i | .tableMax _ i => stable bindings i
  | .ifLt x y a b => stable bindings x && stable bindings y && stable bindings a &&
    stable bindings b
  | .recBand lo hi st => stable bindings lo && stable bindings hi && stable bindings st
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .pow a b =>
      stable bindings a && stable bindings b

theorem raw_fixed {bindings : List (String × IdxExpr)} {e : IdxExpr}
    (accepted : stable bindings e = true) : CallSubstitution.raw bindings e = e := by
  induction e <;> simp_all [stable, CallSubstitution.raw]

theorem call_preserves {bindings : List (String × IdxExpr)} {e : IdxExpr}
    (accepted : stable bindings e = true) (env : Environment) :
    (CallSubstitution.bind env bindings).eval e = env.eval e := by
  rw [← CallSubstitution.raw_eval, raw_fixed accepted]

theorem loop_absent {binder : String} {e : IdxExpr}
    (accepted : stable [(binder, .lit 0)] e = true) : IndexScope.absent binder e = true := by
  induction e with
  | var name =>
      by_cases same : name = binder
      · subst name
        simp [stable, List.lookup] at accepted
      · simp [IndexScope.absent, same]
  | _ => simp_all [stable, IndexScope.absent]

theorem loop_preserves {binder : String} {e : IdxExpr}
    (accepted : stable [(binder, .lit 0)] e = true)
    (env : String → Nat) (arrays : FormalRV.Core.Symbolic.ArrEnv) (value : Nat) :
    e.eval (Core.Symbolic.Env.update env binder value) arrays = e.eval env arrays :=
  IndexScope.independent binder e (loop_absent accepted) env arrays value

def bindingsCheck (sizes : List IdxExpr) (bindings : List (String × IdxExpr)) : Bool :=
  sizes.all (stable bindings)

def check (sizes : List IdxExpr) (gadgets : List Gadget) : Prog → Bool
  | .skip | .stmt _ => true
  | .seq a b => check sizes gadgets a && check sizes gadgets b
  | .guard _ b => check sizes gadgets b
  | .forRange v _ _ b => bindingsCheck sizes [(v, .lit 0)] && check sizes gadgets b
  | .call name args => match gadgets.find? (fun g ↦ g.gname == name) with
      | none => false
      | some g => match QecFamilyScope.project g.gformals args with
          | none => false
          | some bindings => bindingsCheck sizes bindings

inductive Safe (sizes : List IdxExpr) (gadgets : List Gadget) : Prog → Prop
  | skip : Safe sizes gadgets .skip
  | stmt {s} : Safe sizes gadgets (.stmt s)
  | seq {a b} : Safe sizes gadgets a → Safe sizes gadgets b → Safe sizes gadgets (.seq a b)
  | guard {ss b} : Safe sizes gadgets b → Safe sizes gadgets (.guard ss b)
  | loop {v lo hi b} : bindingsCheck sizes [(v, .lit 0)] = true →
      Safe sizes gadgets b → Safe sizes gadgets (.forRange v lo hi b)
  | call {name args g bindings} :
      gadgets.find? (fun g ↦ g.gname == name) = some g →
      QecFamilyScope.project g.gformals args = some bindings →
      bindingsCheck sizes bindings = true → Safe sizes gadgets (.call name args)

theorem check_sound {sizes : List IdxExpr} {gadgets : List Gadget} {p : Prog}
    (accepted : check sizes gadgets p = true) : Safe sizes gadgets p := by
  induction p with
  | skip => exact .skip
  | stmt s => exact .stmt
  | seq a b ia ib =>
      exact .seq (ia (Bool.and_eq_true_iff.mp accepted).1)
        (ib (Bool.and_eq_true_iff.mp accepted).2)
  | guard ss b ih => exact .guard (ih accepted)
  | forRange v lo hi b ih =>
      exact .loop (Bool.and_eq_true_iff.mp accepted).1
        (ih (Bool.and_eq_true_iff.mp accepted).2)
  | call name args =>
      unfold check at accepted
      split at accepted
      · contradiction
      · rename_i g found
        split at accepted
        · contradiction
        · exact .call found (by assumption) accepted

theorem Safe.call_dimensions {sizes : List IdxExpr} {gadgets : List Gadget}
    {name : String} {args : List IdxExpr} (safe : Safe sizes gadgets (.call name args)) :
    ∃ g bindings, gadgets.find? (fun g ↦ g.gname == name) = some g ∧
      QecFamilyScope.project g.gformals args = some bindings ∧
      ∀ e ∈ sizes, ∀ env : Environment,
        (CallSubstitution.bind env bindings).eval e = env.eval e := by
  cases safe with
  | call found projected accepted =>
      exact ⟨_, _, found, projected, fun e member env ↦
        call_preserves (List.all_eq_true.mp accepted e member) env⟩

def checkFile (file : File) : Bool :=
  file.gadgets.all (fun g ↦ check (capacities file) file.gadgets g.gbody) &&
    check (capacities file) file.gadgets file.body

theorem file_safe {file : File} (accepted : checkFile file = true) :
    Safe (capacities file) file.gadgets file.body ∧
      ∀ g ∈ file.gadgets, Safe (capacities file) file.gadgets g.gbody := by
  obtain ⟨gadgets, body⟩ := Bool.and_eq_true_iff.mp accepted
  exact ⟨check_sound body, fun g member ↦ check_sound (List.all_eq_true.mp gadgets g member)⟩

theorem Safe.declared_call_dimensions {sizes : List IdxExpr} {gadgets : List Gadget}
    {name : String} {args : List IdxExpr} (safe : Safe sizes gadgets (.call name args)) :
    ∃ g, gadgets.find? (fun g ↦ g.gname == name) = some g ∧
      ∀ e ∈ sizes, ∀ env : Environment,
        (QecCallProjection.sourceEnvironment env g.gformals args).eval e = env.eval e := by
  obtain ⟨g, bindings, found, projected, kept⟩ := safe.call_dimensions
  refine ⟨g, found, fun e member env ↦ ?_⟩
  rw [← QecCallProjection.projected_environment env (QecFamilyScope.project_sound projected).2]
  exact kept e member env

#verify_clean raw_fixed
#verify_clean call_preserves
#verify_clean loop_absent
#verify_clean loop_preserves
#verify_clean check_sound
#verify_clean Safe.call_dimensions
#verify_clean file_safe
#verify_clean Safe.declared_call_dimensions
end FormalRV.Compile.QecGlobalCapacity
