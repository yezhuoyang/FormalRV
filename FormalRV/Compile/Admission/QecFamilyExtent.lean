import FormalRV.Compile.Admission.QecFamilyScope

/-! Family extent admission at the identity-family call boundary. Scalar actuals are
substituted simultaneously before comparing the callee demand with the caller declaration.
The comparison proves an inequality for every environment, not just a selected witness.
Unresolved inequalities are refused. Body addressing and allocation ownership stay separate.
-/
namespace FormalRV.Compile.QecFamilyExtent
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

def fits (bindings : List (String × IdxExpr)) (required available : IdxExpr) : Bool :=
  ArtifactSurface.foldIndex (.sub (CallSubstitution.index bindings required) available) == .lit 0

theorem fits_sound {bindings : List (String × IdxExpr)} {required available : IdxExpr}
    (accepted : fits bindings required available = true) (env : Environment) :
    (CallSubstitution.bind env bindings).eval required ≤ env.eval available := by
  have equal := beq_iff_eq.mp accepted
  have evaluated := congrArg env.eval equal
  simp only [Environment.eval, ArtifactSurface.foldIndex_correct, nexpr_eval] at evaluated
  have substituted := CallSubstitution.index_eval env bindings required
  exact Nat.sub_eq_zero_iff_le.mp (by simpa only [← substituted] using evaluated)

def family (scope : List Formal) (bindings : List (String × IdxExpr)) : Formal → Bool
  | .idx _ => true
  | .fam code required name => scope.any (fun f ↦ match f with
      | .idx _ => false
      | .fam supplied available actual =>
          code == supplied && name == actual && fits bindings required available)

/-- A locally bounded physical operand also fits the caller's complete family extent. -/
theorem physical_address {bindings : List (String × IdxExpr)} {required available : IdxExpr}
    (accepted : fits bindings required available = true) (env : Environment)
    {block localIndex blockSize : Nat}
    (localBlock : block < (CallSubstitution.bind env bindings).eval required)
    (localQubit : localIndex < blockSize) :
    block * blockSize + localIndex < env.eval available * blockSize := by
  have hb := localBlock.trans_le (fits_sound accepted env)
  calc
    block * blockSize + localIndex < block * blockSize + blockSize :=
      Nat.add_lt_add_left localQubit _
    _ = (block + 1) * blockSize := by simp [Nat.add_mul]
    _ ≤ env.eval available * blockSize := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)

theorem family_sound {scope : List Formal} {bindings : List (String × IdxExpr)}
    {code name : String} {required : IdxExpr}
    (accepted : family scope bindings (.fam code required name) = true) :
    ∃ available, .fam code available name ∈ scope ∧
      ∀ env, (CallSubstitution.bind env bindings).eval required ≤ env.eval available := by
  obtain ⟨f, member, good⟩ := List.any_eq_true.mp accepted
  cases f with
  | idx => contradiction
  | fam supplied available actual =>
      obtain ⟨names, bound⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨hc, hn⟩ := Bool.and_eq_true_iff.mp names
      cases beq_iff_eq.mp hc
      cases beq_iff_eq.mp hn
      exact ⟨available, member, fits_sound bound⟩

def call (scope : List Formal) (gadgets : List Gadget) (name : String)
    (args : List IdxExpr) : Bool :=
  match gadgets.find? (fun g ↦ g.gname == name) with
  | none => false
  | some g => match QecFamilyScope.project g.gformals args with
      | none => false
      | some bindings => g.gformals.all (family scope bindings)

theorem call_sound {scope : List Formal} {gadgets : List Gadget} {name : String}
    {args : List IdxExpr} (accepted : call scope gadgets name args = true) :
    ∃ g, gadgets.find? (fun g ↦ g.gname == name) = some g ∧
      QecFamilyScope.IdentityBinding g.gformals args ∧
      ∀ code required familyName, .fam code required familyName ∈ g.gformals →
        ∃ available, .fam code available familyName ∈ scope ∧
          ∀ env, (QecCallProjection.sourceEnvironment env g.gformals args).eval required ≤
            env.eval available := by
  unfold call at accepted
  split at accepted
  · contradiction
  · rename_i g found
    split at accepted
    · contradiction
    · rename_i bindings projected
      obtain ⟨identical, projection⟩ := QecFamilyScope.project_sound projected
      refine ⟨g, found, identical, ?_⟩
      intro code required familyName member
      obtain ⟨available, supplied, fitsAll⟩ :=
        family_sound (List.all_eq_true.mp accepted _ member)
      refine ⟨available, supplied, fun env ↦ ?_⟩
      rw [← QecCallProjection.projected_environment env projection]
      exact fitsAll env

def check (code : String) (file : File) : Bool :=
  QecFamilyScope.check code file &&
    file.gadgets.all (fun g ↦ QecFamilyScope.checkCalls
      (call g.gformals file.gadgets) g.gbody) &&
    QecFamilyScope.checkCalls (call file.progFormals file.gadgets) file.body

theorem scope_preserved {code : String} {file : File} (accepted : check code file = true) :
    QecFamilyScope.check code file = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1

theorem checked_program {code : String} {file : File} (accepted : check code file = true)
    {name : String} {args : List IdxExpr} (occurrence : QecFamilyScope.Occurs name args file.body) :
    call file.progFormals file.gadgets name args = true :=
  QecFamilyScope.checkCalls_sound (Bool.and_eq_true_iff.mp accepted).2 occurrence

theorem checked_gadget {code : String} {file : File} (accepted : check code file = true)
    {g : Gadget} (member : g ∈ file.gadgets) {name : String} {args : List IdxExpr}
    (occurrence : QecFamilyScope.Occurs name args g.gbody) :
    call g.gformals file.gadgets name args = true := by
  have every := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
  exact QecFamilyScope.checkCalls_sound (List.all_eq_true.mp every g member) occurrence

#verify_clean fits_sound
#verify_clean physical_address
#verify_clean family_sound
#verify_clean call_sound
#verify_clean scope_preserved
#verify_clean checked_program
#verify_clean checked_gadget
end FormalRV.Compile.QecFamilyExtent
