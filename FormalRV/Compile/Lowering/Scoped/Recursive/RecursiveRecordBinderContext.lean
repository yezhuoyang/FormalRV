import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveContextTransport
import FormalRV.Compile.Lowering.Walk.RecordFamilyBinderContext

/-!
# Recursive record imports across a checked rebinding

Recursive record imports survive a checked rebinding. `free` checks that a summary does not mention the
rebound binder; range bounds are evaluated in their enclosing scope, and an inner binder shadows the changed
name only inside its body (`shadow`, `commute`). `remove`, `represented` and `tracks` show that the summary's
meaning is unchanged by the rebinding.
-/

namespace FormalRV.Compile.RecursiveRecordBinderContext

open TranslationValidation (Environment)
open EnvironmentTransport (bind Equivalent)
open RecursiveRecordSummary (Summary Represents Tracks)

def free (binder : String) : Summary → Bool
  | .empty => true
  | .barrier _ => true
  | .leaf entry => RecordFamilyBinderContext.free binder entry
  | .seq a b => free binder a && free binder b
  | .range inner lo hi body =>
      IndexScope.absent binder lo && IndexScope.absent binder hi &&
        (inner == binder || free binder body)
  | .optional body => free binder body
  | .shift base body => IndexScope.absent binder base && free binder body

theorem shadow (env : Environment) (binder : String) (first second : Nat) :
    Equivalent (bind (bind env binder first) binder second) (bind env binder second) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  funext name
  by_cases equal : name = binder
  · subst name; simp [EnvironmentTransport.bind]
  · simp [EnvironmentTransport.bind, List.lookup, beq_eq_false_iff_ne.mpr equal]

theorem commute (env : Environment) (binder inner : String) (value iteration : Nat)
    (different : inner ≠ binder) :
    Equivalent (bind (bind env binder value) inner iteration)
      (bind (bind env inner iteration) binder value) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  funext name
  by_cases first : name = binder
  · subst name
    simp [EnvironmentTransport.bind, List.lookup, beq_eq_false_iff_ne.mpr different.symm]
  · by_cases second : name = inner
    · subst name
      simp [EnvironmentTransport.bind, List.lookup, beq_eq_false_iff_ne.mpr different]
    · simp [EnvironmentTransport.bind, List.lookup, beq_eq_false_iff_ne.mpr first,
        beq_eq_false_iff_ne.mpr second]

theorem remove (env : Environment) (binder : String) (value : Nat) (summary : Summary)
    (unused : free binder summary = true)
    (valid : Represents (bind env binder value) summary actual) :
    Represents env summary actual := by
  induction summary generalizing env actual with
  | empty => cases valid; exact .empty
  | barrier registers => cases valid with
    | barrier allowed => exact .barrier allowed
  | leaf entry =>
      cases valid with
      | leaf valid => exact .leaf ((RecordFamilyBinderContext.represents env binder value
          entry _ unused).mp valid)
  | seq a b ia ib =>
      obtain ⟨aFree, bFree⟩ := Bool.and_eq_true_iff.mp unused
      cases valid with
      | seq left right => exact .seq (ia _ aFree left) (ib _ bFree right)
  | optional body ih =>
      cases valid with
      | taken valid => exact .taken (ih _ unused valid)
      | skipped => exact .skipped
  | shift base body ih =>
      obtain ⟨baseFree, bodyFree⟩ := Bool.and_eq_true_iff.mp unused
      cases valid with
      | shift valid =>
          rw [LoopBinderContext.eval_free env binder value base baseFree]
          exact .shift (ih _ bodyFree valid)
  | range inner lo hi body ih =>
      obtain ⟨bounds, bodyFree⟩ := Bool.and_eq_true_iff.mp unused
      obtain ⟨loFree, hiFree⟩ := Bool.and_eq_true_iff.mp bounds
      have lower := LoopBinderContext.eval_free env binder value lo loFree
      have upper := LoopBinderContext.eval_free env binder value hi hiFree
      cases valid with
      | range chunks steps =>
          simp only [lower, upper] at steps ⊢
          apply Represents.range chunks
          intro i inside
          have current := steps i inside
          by_cases equal : inner = binder
          · subst inner
            exact RecursiveContextTransport.represents (shadow env binder value _) current
          · have bodyFree : free binder body = true := by
              simpa only [beq_eq_false_iff_ne.mpr equal, Bool.false_or] using! bodyFree
            exact ih _ bodyFree (RecursiveContextTransport.represents
              (commute env binder inner value _ equal) current)

theorem represented (env : Environment) (binder : String) (value : Nat) (summary : Summary)
    (unused : free binder summary = true) :
    Represents (bind env binder value) summary actual ↔ Represents env summary actual := by
  constructor
  · exact remove env binder value summary unused
  · intro valid
    let old := (env.vars.lookup binder).getD 0
    have restored := RecursiveContextTransport.represents
      (EnvironmentTransport.bind_equivalent env binder old rfl).symm valid
    have twice := RecursiveContextTransport.represents (shadow env binder value old).symm restored
    exact remove (bind env binder value) binder old summary unused twice

theorem tracks (env : Environment) (binder : String) (value : Nat) (summary : Summary)
    (unused : free binder summary = true) :
    Tracks (bind env binder value) summary records ↔ Tracks env summary records := by
  constructor <;> rintro ⟨actual, initial, valid, same⟩
  · exact ⟨actual, initial, (represented env binder value summary unused).mp valid, same⟩
  · exact ⟨actual, initial, (represented env binder value summary unused).mpr valid, same⟩

#verify_clean shadow
#verify_clean commute
#verify_clean remove
#verify_clean represented
#verify_clean tracks

end FormalRV.Compile.RecursiveRecordBinderContext
