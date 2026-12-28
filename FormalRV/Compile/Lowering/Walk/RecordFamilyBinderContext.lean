import FormalRV.Compile.Lowering.Records.RecordFamilies
import FormalRV.Compile.Lowering.Walk.Loop.LoopBinderContext

/-!
# Record families across rebinding a loop variable

Retained record histories survive rebinding an unrelated loop variable. The checks `familyFree` and
`free` cover family bounds, pitch, base and every body row. A family's own binder shadows the outer
value, so its bound occurrences in body rows do not falsely invalidate an imported family
(`under_inner`). `family_writes`, `known`, `writes_eq`, `represents` and `tracks` show that the
records are unchanged.
-/

namespace FormalRV.Compile.RecordFamilyBinderContext

open FormalRV.Core
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecordFamilies (Family Export Known writes Represents Tracks)
open EnvironmentTransport (bind)

def familyFree (binder : String) (family : Family) : Bool :=
  IndexScope.absent binder family.lower && IndexScope.absent binder family.upper &&
    IndexScope.absent binder family.pitch && IndexScope.absent binder family.base &&
      family.sites.all (fun s ↦ family.binder == binder ||
        LoopBinderContext.recordFree binder (family.entry s))

def free (binder : String) : Export → Bool
  | .scalar entry => LoopBinderContext.recordFree binder entry
  | .loop family => familyFree binder family

theorem scalars (env : Environment) (binder : String) (value : Nat) :
    (fun name ↦ ((bind env binder value).vars.lookup name).getD 0) =
      Symbolic.Env.update (fun name ↦ (env.vars.lookup name).getD 0) binder value := by
  funext name
  by_cases equal : name = binder
  · subst name
    simp [EnvironmentTransport.bind, Symbolic.Env.update]
  · simp [EnvironmentTransport.bind, Symbolic.Env.update, List.lookup, equal,
      beq_eq_false_iff_ne.mpr equal]

theorem under_inner (vars : String → Nat) (tables : FormalRV.Core.Symbolic.ArrEnv)
    (binder inner : String) (value iteration : Nat) (index : IdxExpr)
    (unused : (inner == binder || IndexScope.absent binder index) = true) :
    index.eval (Symbolic.Env.update (Symbolic.Env.update vars binder value) inner iteration)
    tables = index.eval (Symbolic.Env.update vars inner iteration) tables := by
  rcases Bool.or_eq_true_iff.mp unused with shadowed | absent
  · have equal := beq_iff_eq.mp shadowed
    subst inner
    have same : Symbolic.Env.update (Symbolic.Env.update vars binder value) binder iteration =
        Symbolic.Env.update vars binder iteration := by
      funext name
      by_cases equal : name = binder <;> simp [Symbolic.Env.update, equal]
    rw [same]
  · by_cases equal : inner = binder
    · subst inner
      congr 1
      funext name
      by_cases same : name = binder <;> simp [Symbolic.Env.update, same]
    · have commute : Symbolic.Env.update (Symbolic.Env.update vars binder value) inner iteration =
          Symbolic.Env.update (Symbolic.Env.update vars inner iteration) binder value := by
        funext name
        by_cases first : name = binder <;> by_cases second : name = inner <;>
          simp_all [Symbolic.Env.update]
      rw [commute]
      exact IndexScope.independent binder index absent _ tables value

theorem family_writes (env : Environment) (binder : String) (value : Nat)
    (family : Family) (taken : RecordFamilies.Outcomes)
    (unused : familyFree binder family = true) :
    writes (bind env binder value) (.loop family) taken = writes env (.loop family) taken := by
  obtain ⟨head, rows⟩ := Bool.and_eq_true_iff.mp unused
  obtain ⟨head, base⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨head, pitch⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨lower, upper⟩ := Bool.and_eq_true_iff.mp head
  simp only [writes, Family.context,
    LoopBinderContext.eval_free env binder value family.lower lower,
    LoopBinderContext.eval_free env binder value family.upper upper,
    LoopBinderContext.eval_free env binder value family.pitch pitch,
    LoopBinderContext.eval_free env binder value family.base base]
  congr 1
  apply List.flatMap_congr
  intro i _
  apply List.flatMap_congr
  intro s member
  have row := List.all_eq_true.mp rows s member
  have indexFree : (family.binder == binder ||
      IndexScope.absent binder (family.entry s).index) = true := by
    rcases Bool.or_eq_true_iff.mp row with same | fields
    · exact Bool.or_eq_true_iff.mpr (.inl same)
    · exact Bool.or_eq_true_iff.mpr (.inr
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fields).1).1)
  have lowFree : (family.binder == binder ||
      IndexScope.absent binder (family.entry s).band.lo) = true := by
    rcases Bool.or_eq_true_iff.mp row with same | fields
    · exact Bool.or_eq_true_iff.mpr (.inl same)
    · exact Bool.or_eq_true_iff.mpr (.inr
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fields).1).2)
  have highFree : (family.binder == binder ||
      IndexScope.absent binder (family.entry s).band.hi) = true := by
    rcases Bool.or_eq_true_iff.mp row with same | fields
    · exact Bool.or_eq_true_iff.mpr (.inl same)
    · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mp fields).2)
  simp only [SymbolicLoopRecords.cell, SymbolicLoopRecords.pairs, scalars,
    under_inner _ _ binder family.binder value _ _ indexFree,
    under_inner _ _ binder family.binder value _ _ lowFree,
    under_inner _ _ binder family.binder value _ _ highFree]
  rfl

theorem known (env : Environment) (binder : String) (value : Nat) (entry : Export)
    (taken : RecordFamilies.Outcomes) (unused : free binder entry = true) :
    Known (bind env binder value) entry taken ↔ Known env entry taken := by
  cases entry with
  | scalar entry => rfl
  | loop family =>
      obtain ⟨head, _⟩ := Bool.and_eq_true_iff.mp unused
      obtain ⟨head, _⟩ := Bool.and_eq_true_iff.mp head
      obtain ⟨head, _⟩ := Bool.and_eq_true_iff.mp head
      obtain ⟨lower, upper⟩ := Bool.and_eq_true_iff.mp head
      simp only [Known, Family.context,
        LoopBinderContext.eval_free env binder value family.lower lower,
        LoopBinderContext.eval_free env binder value family.upper upper]

theorem writes_eq (env : Environment) (binder : String) (value : Nat) (entry : Export)
    (taken : RecordFamilies.Outcomes) (unused : free binder entry = true) :
    writes (bind env binder value) entry taken = writes env entry taken := by
  cases entry with
  | loop family => exact family_writes env binder value family taken unused
  | scalar entry =>
      obtain ⟨head, high⟩ := Bool.and_eq_true_iff.mp unused
      obtain ⟨index, low⟩ := Bool.and_eq_true_iff.mp head
      simp only [writes, SymbolicRecordLookup.writes, FormalRV.QParamQEC.Syntax.Band.at,
        LoopBinderContext.eval_free env binder value entry.index index,
        LoopBinderContext.eval_free env binder value entry.band.lo low,
        LoopBinderContext.eval_free env binder value entry.band.hi high]

theorem represents (env : Environment) (binder : String) (value : Nat) (entry : Export)
    (actual : List RecordLedger.Write) (unused : free binder entry = true) :
    Represents (bind env binder value) entry actual ↔ Represents env entry actual := by
  simp only [Represents, known env binder value entry _ unused,
    writes_eq env binder value entry _ unused]

theorem tracks (env : Environment) (binder : String) (value : Nat) (entries : List Export)
    (records : ExecutionSimulation.Records) (unused : entries.all (free binder) = true) :
    Tracks (bind env binder value) entries records ↔ Tracks env entries records := by
  constructor <;> rintro ⟨actual, initial, shape, valid, history⟩
  all_goals
    refine ⟨actual, initial, shape, ?_, history⟩
    intro item member
    have checked := List.all_eq_true.mp unused item.1
      (shape ▸ List.mem_map.mpr ⟨item, member, rfl⟩)
    first
    | exact (represents env binder value item.1 item.2 checked).mp (valid item member)
    | exact (represents env binder value item.1 item.2 checked).mpr (valid item member)

#verify_clean scalars
#verify_clean under_inner
#verify_clean family_writes
#verify_clean known
#verify_clean writes_eq
#verify_clean represents
#verify_clean tracks

end FormalRV.Compile.RecordFamilyBinderContext
