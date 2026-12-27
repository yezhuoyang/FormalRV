import FormalRV.Compile.Lowering.Scoped.Recursive.ScopedRecursiveLowering

/-!
# Semantic obligations extracted from scoped lowering

This module extracts first-order semantic obligations from the same scoped lowering receipt: a plan is a list
of `Requirement`s, with `Requirement.Holds` and `Holds`, built by `leaf`, `sequence`, `control` and
`recursive`. The plan retains measurement declarations, rotation bands, moved operands and lexical ranges, and
its soundness theorems (`leaf_sound`, `sequence_sound`, `control_sound`, `recursive_sound`) avoid unfolding a
concrete proof-carrying receipt at each use site.
-/

namespace FormalRV.Compile.ScopedConditionPlan

open FormalRV.QParamQEC.Syntax (Band LTarget)
open TranslationValidation (Environment)

inductive Requirement where
  | measurement (declaration : String × String × Nat) (target : LTarget)
  | rotation (ancillas records : Band) (target : LTarget)
  | scope (bounds : List SymbolicSelectorRange.Bound)

def Requirement.Holds (env : Environment) (decls : List (String × String × Nat)) :
    Requirement → Prop
  | .measurement declaration target =>
      target ≠ [] ∧ declaration ∈ decls ∧
        (TranslationValidation.groundTarget env target).Pairwise
          TranslationValidation.factorsCommute
  | .rotation ancillas records target =>
      env.eval ancillas.lo ≤ env.eval ancillas.hi ∧ env.eval records.lo ≤ env.eval records.hi ∧
        TranslationValidation.groundTarget env target ≠ [] ∧
        (TranslationValidation.groundTarget env target).Pairwise
          TranslationValidation.factorsCommute
  | .scope bounds => SymbolicSelectorRange.Holds env bounds

def Holds (env : Environment) (decls : List (String × String × Nat))
    (plan : List Requirement) : Prop := ∀ item ∈ plan, item.Holds env decls

theorem holds_append : Holds env decls (first ++ second) ↔
    Holds env decls first ∧ Holds env decls second := by
  simp [Holds, List.mem_append, or_imp, forall_and]

def leaf (cfg : LocalLowering.Config) (offset : ProgramRelocation.Offsets) (above : Nat) :
    LocalLowering.Op → List Requirement
  | .measure target _ _ =>
      [.measurement (LocalLowering.typeName target, cfg.code.name, target.length)
        (LogicalRelocation.target offset.logical above target)]
  | .rotation spec => [.rotation spec.ranc spec.rbits
      (LogicalRelocation.target offset.logical above spec.raxis)]
  | _ => []

theorem leaf_sound (valid : Holds env decls (leaf cfg offset above op)) :
    ScopedLeafReplay.Conditions cfg env offset above decls op := by
  cases op with
  | measure target reg index =>
      have actual := valid _ (List.mem_singleton_self _)
      exact ⟨by simpa [LogicalRelocation.target] using! actual.1, actual.2.1, actual.2.2⟩
  | rotation spec => exact valid _ (List.mem_singleton_self _)
  | frame | conditional | prepare => trivial

def sequence (d : ScopedSequenceRecords.Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) : List Requirement :=
  match d with
  | .nop _ | .conditional _ => []
  | .familyConditional scope _ => [.scope scope]
  | .leaf result _ => leaf cfg offset above result.op
  | .seq a b => sequence a offset above ++ sequence b offset above

theorem sequence_sound (d : ScopedSequenceRecords.Lowered cfg depth before source output)
    (valid : Holds env decls (sequence d offset above)) :
    d.Conditions env offset above decls := by
  induction d with
  | nop | conditional => trivial
  | familyConditional => exact valid _ (List.mem_singleton_self _)
  | leaf => exact leaf_sound valid
  | seq a b ia ib => exact ⟨ia (holds_append.mp valid).1, ib (holds_append.mp valid).2⟩

def control (d : ScopedControlLowering.Lowered cfg depth before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) : List Requirement :=
  match d with
  | .sequence body => sequence body offset above
  | .embed _ body | .guard _ _ body => control body offset above
  | .seq a b => control a offset above ++ control b offset above

theorem control_sound (d : ScopedControlLowering.Lowered cfg depth before source output)
    (valid : Holds env decls (control d offset above)) :
    d.Conditions env offset above decls := by
  induction d with
  | sequence body => exact sequence_sound body valid
  | embed indexed body ih | guard indexed selected body ih => exact ih valid
  | seq a b ia ib => exact ⟨ia (holds_append.mp valid).1, ib (holds_append.mp valid).2⟩

def recursive (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (offset : ProgramRelocation.Offsets) (above : Nat) : List Requirement :=
  match d with
  | .basic body => control body offset above
  | .embed _ body | .guard _ _ body => recursive body offset above
  | .familyGuard scope _ _ body => .scope scope :: recursive body offset above
  | .seq a b | .choice _ a b => recursive a offset above ++ recursive b offset above

theorem recursive_sound (d : ScopedRecursiveLowering.Lowered cfg depth serial before source output)
    (valid : Holds env decls (recursive d offset above)) :
    d.Conditions env offset above decls := by
  induction d with
  | basic body => exact control_sound body valid
  | embed indexed body ih | guard indexed selected body ih => exact ih valid
  | familyGuard scope indexed selected body ih =>
      exact ⟨valid _ (List.mem_cons_self), ih (fun item member ↦
        valid item (List.mem_cons_of_mem _ member))⟩
  | seq a b ia ib | choice indexed a b ia ib =>
      exact ⟨ia (holds_append.mp valid).1, ib (holds_append.mp valid).2⟩

#verify_clean holds_append
#verify_clean leaf_sound
#verify_clean sequence_sound
#verify_clean control_sound
#verify_clean recursive_sound

end FormalRV.Compile.ScopedConditionPlan
