import FormalRV.Compile.Admission.QecCallProjection

/-!
# Structural family admission before the calls lose their family arguments

This ABI has no family relocation operand, so family arguments must be identity bindings: `identity`
decides `IdentityBinding` (`identity_iff`), and on such calls the family-aware `project` agrees with
the scalar projection (`project_sound`, `project_complete`, `project_substitution`). `checkCalls`
walks all source call occurrences (`Occurs`), including unexecuted guards and loops and unused
gadgets (`checkCalls_sound`, `checkCalls_complete`), and `check` admits a file (`checked_program`,
`checked_gadget`, `checked_declarations`). It does not prove family extent bounds, body addressing,
or quantum semantics.
-/

namespace FormalRV.Compile.QecFamilyScope
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

def identity : List Formal → List IdxExpr → Bool
  | [], [] => true
  | .idx _ :: fs, _ :: args => identity fs args
  | .fam _ _ name :: fs, .var actual :: args => (name == actual) && identity fs args
  | _, _ => false

def IdentityBinding (fs : List Formal) (args : List IdxExpr) : Prop :=
  List.Forall₂ (fun f arg ↦ match f with
    | .idx _ => True
    | .fam _ _ name => arg = .var name) fs args

theorem identity_iff (fs : List Formal) (args : List IdxExpr) :
    identity fs args = true ↔ IdentityBinding fs args := by
  induction fs generalizing args with
  | nil => cases args <;> simp [identity, IdentityBinding]
  | cons f fs ih =>
      cases args with
      | nil => simp [identity, IdentityBinding]
      | cons arg args =>
          cases f with
          | idx name => simpa [identity, IdentityBinding] using ih args
          | fam code count name =>
              have tail := ih args
              unfold IdentityBinding at tail
              cases arg <;>
                simp only [identity, IdentityBinding, List.forall₂_cons, Bool.and_eq_true,
                  beq_iff_eq, FormalRV.Core.Symbolic.NExpr.var.injEq, reduceCtorEq, false_and,
                  Bool.false_eq_true]
              simpa only [eq_comm] using and_congr Iff.rfl tail

theorem identity_valid {fs : List Formal} {args : List IdxExpr}
    (accepted : identity fs args = true) : QecCallProjection.Valid fs args := by
  have valid := (identity_iff fs args).mp accepted
  clear accepted
  induction valid with
  | nil => exact .nil
  | @cons f arg fs args head tail ih =>
      apply List.Forall₂.cons _ ih
      cases f with
      | idx => trivial
      | fam code count name => exact ⟨name, head⟩

def project (fs : List Formal) (args : List IdxExpr) : Option (List (String × IdxExpr)) :=
  if identity fs args then QecCallProjection.project fs args else none

theorem project_sound {fs : List Formal} {args : List IdxExpr}
    {bindings : List (String × IdxExpr)} (accepted : project fs args = some bindings) :
    IdentityBinding fs args ∧ QecCallProjection.project fs args = some bindings := by
  unfold project at accepted
  split at accepted
  · exact ⟨(identity_iff fs args).mp (by assumption), accepted⟩
  · contradiction

theorem project_complete {fs : List Formal} {args : List IdxExpr}
    (valid : IdentityBinding fs args) :
    project fs args = some (QecCallProjection.pairs fs args) := by
  have accepted := (identity_iff fs args).mpr valid
  simp only [project, accepted, ↓reduceIte]
  exact QecCallProjection.project_complete (identity_valid accepted)

theorem project_substitution (env : TranslationValidation.Environment) (expression : IdxExpr)
    {fs : List Formal} {args : List IdxExpr} {bindings : List (String × IdxExpr)}
    (accepted : project fs args = some bindings) :
    env.eval (CallSubstitution.index bindings expression) =
      (QecCallProjection.sourceEnvironment env fs args).eval expression :=
  QecCallProjection.substitution_correct env expression (project_sound accepted).2

def families (fs : List Formal) : List String :=
  fs.filterMap (fun f ↦ match f with | .idx _ => none | .fam _ _ name => some name)

def declared (code : String) (fs : List Formal) : Bool :=
  decide ((fs.map QecCallProjection.formalName).Nodup) &&
    fs.all (fun f ↦ match f with | .idx _ => true | .fam name _ _ => name == code)

theorem declared_sound {code : String} {fs : List Formal} (accepted : declared code fs = true) :
    (fs.map QecCallProjection.formalName).Nodup ∧
      ∀ supplied count name, .fam supplied count name ∈ fs → supplied = code := by
  obtain ⟨unique, each⟩ := Bool.and_eq_true_iff.mp accepted
  refine ⟨of_decide_eq_true unique, ?_⟩
  intro supplied count name member
  exact beq_iff_eq.mp (List.all_eq_true.mp each (.fam supplied count name) member)

def call (scope : List Formal) (gadgets : List Gadget) (name : String)
    (args : List IdxExpr) : Bool :=
  match gadgets.find? (fun g ↦ g.gname == name) with
  | none => false
  | some g => identity g.gformals args &&
      (families g.gformals).all (fun family ↦ (families scope).contains family)

def checkCalls (admitCall : String → List IdxExpr → Bool) : Prog → Bool
  | .skip | .stmt _ => true
  | .seq a b => checkCalls admitCall a && checkCalls admitCall b
  | .forRange _ _ _ body | .guard _ body => checkCalls admitCall body
  | .call name args => admitCall name args

/-- A syntactic occurrence exists independently of loop bounds or runtime predicates. -/
inductive Occurs (name : String) (args : List IdxExpr) : Prog → Prop
  | here : Occurs name args (.call name args)
  | left {a b} : Occurs name args a → Occurs name args (.seq a b)
  | right {a b} : Occurs name args b → Occurs name args (.seq a b)
  | loop {binder lo hi body} : Occurs name args body →
      Occurs name args (.forRange binder lo hi body)
  | guard {reads body} : Occurs name args body → Occurs name args (.guard reads body)

theorem checkCalls_sound {admitCall : String → List IdxExpr → Bool} {p : Prog}
    (accepted : checkCalls admitCall p = true) {name : String} {args : List IdxExpr}
    (occurrence : Occurs name args p) : admitCall name args = true := by
  induction occurrence with
  | here => exact accepted
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp accepted).1
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp accepted).2
  | loop _ ih | guard _ ih => exact ih accepted

theorem checkCalls_complete {admitCall : String → List IdxExpr → Bool} {p : Prog}
    (valid : ∀ name args, Occurs name args p → admitCall name args = true) :
    checkCalls admitCall p = true := by
  induction p with
  | skip | stmt => rfl
  | call name args => exact valid name args .here
  | seq a b ihA ihB =>
      exact Bool.and_eq_true_iff.mpr ⟨ihA (fun n a h ↦ valid n a (.left h)),
        ihB (fun n a h ↦ valid n a (.right h))⟩
  | forRange binder lo hi body ih => exact ih (fun n a h ↦ valid n a (.loop h))
  | guard reads body ih => exact ih (fun n a h ↦ valid n a (.guard h))

def check (code : String) (file : File) : Bool :=
  decide ((file.gadgets.map Gadget.gname).Nodup) && declared code file.progFormals &&
    file.gadgets.all (fun g ↦ declared code g.gformals &&
      checkCalls (call g.gformals file.gadgets) g.gbody) &&
    checkCalls (call file.progFormals file.gadgets) file.body

theorem call_sound {scope : List Formal} {gadgets : List Gadget} {name : String}
    {args : List IdxExpr} (accepted : call scope gadgets name args = true) :
    ∃ g, gadgets.find? (fun g ↦ g.gname == name) = some g ∧
      IdentityBinding g.gformals args ∧
      project g.gformals args = some (QecCallProjection.pairs g.gformals args) ∧
      ∀ family ∈ families g.gformals, family ∈ families scope := by
  unfold call at accepted
  split at accepted
  · contradiction
  · rename_i g found
    obtain ⟨identical, visible⟩ := Bool.and_eq_true_iff.mp accepted
    have same := (identity_iff _ _).mp identical
    exact ⟨g, found, same, project_complete same, by simpa using visible⟩

theorem checked_program {code : String} {file : File} (accepted : check code file = true)
    {name : String} {args : List IdxExpr} (occurrence : Occurs name args file.body) :
    call file.progFormals file.gadgets name args = true :=
  checkCalls_sound (Bool.and_eq_true_iff.mp accepted).2 occurrence

theorem checked_gadget {code : String} {file : File} (accepted : check code file = true)
    {g : Gadget} (member : g ∈ file.gadgets) {name : String} {args : List IdxExpr}
    (occurrence : Occurs name args g.gbody) : call g.gformals file.gadgets name args = true := by
  have every := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
  have localCheck := (List.all_eq_true.mp every) g member
  exact checkCalls_sound (Bool.and_eq_true_iff.mp localCheck).2 occurrence

theorem checked_declarations {code : String} {file : File} (accepted : check code file = true) :
    (file.gadgets.map Gadget.gname).Nodup ∧ declared code file.progFormals = true ∧
      ∀ g ∈ file.gadgets, declared code g.gformals = true := by
  obtain ⟨head, _⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨head, each⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨unique, root⟩ := Bool.and_eq_true_iff.mp head
  exact ⟨of_decide_eq_true unique, root,
    fun g member ↦ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each g member)).1⟩

#verify_clean identity_iff
#verify_clean identity_valid
#verify_clean project_sound
#verify_clean project_complete
#verify_clean project_substitution
#verify_clean declared_sound
#verify_clean checkCalls_sound
#verify_clean checkCalls_complete
#verify_clean call_sound
#verify_clean checked_program
#verify_clean checked_gadget
#verify_clean checked_declarations
end FormalRV.Compile.QecFamilyScope
