import FormalRV.QParamSpecSys.Instrument.SystemInstrumentOutcomes
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentPaths
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSuccess

/-! Full-outcome commutation of guarded computations. A guard snapshots its decision once.
Moving another computation across that boundary requires preservation of the decision on every
actual outcome. Quantum-disjoint operands alone do not establish this classical obligation.
The rules retain branch multiplicities, records, zero-weight branches and exact errors. -/
namespace FormalRV.QParamSpecSys.SystemGuardCommutation
open FormalRV.QParamPPM.Instrument SystemInstrumentSequence SystemInstrumentOutcomes
set_option autoImplicit false
variable {α : Type*}

def guarded (test : State α → Bool) (body : Step α) : Step α :=
  fun state ↦ if test state then body state else pureStep state

def Stable (test : State α → Bool) (step : Step α) : Prop :=
  ∀ state outputs, step state = .ok outputs → ∀ next ∈ outputs, test next = test state

theorem collect_congr (a b : Step α) (states : List (State α))
    (same : ∀ state ∈ states, a state = b state) : collect a states = collect b states := by
  induction states with
  | nil => rfl
  | cons state states ih =>
      simp only [collect, same state (by simp), ih (fun s h ↦ same s (by simp [h]))]

theorem pure_before (step : Step α) (state : State α) :
    follow (pureStep state) step = step state := by
  cases result : step state <;> simp [pureStep, follow, collect, result]

theorem pure_after (step : Step α) (state : State α) :
    follow (step state) pureStep = step state := by
  cases result : step state <;> simp [follow, collect_pure]

theorem stable_pure (test : State α → Bool) : Stable test pureStep := by
  intro state outputs ran next member
  cases ran
  simp only [List.mem_singleton] at member
  subst next
  rfl

theorem stable_guard (test selector : State α → Bool) (body : Step α)
    (stable : Stable test body) : Stable test (guarded selector body) := by
  intro state outputs ran next member
  unfold guarded at ran
  split at ran
  · exact stable state outputs ran next member
  · exact stable_pure test state outputs ran next member

theorem stable_sequence (test : State α → Bool) (a b : Step α)
    (first : Stable test a) (second : Stable test b) :
    Stable test (fun state ↦ follow (a state) b) := by
  intro state outputs ran next member
  cases start : a state with
  | error reason => simp [start, follow] at ran
  | ok middle =>
      have finish : collect b middle = .ok outputs := by simpa [start, follow] using ran
      obtain ⟨before, found, after, stepped, selected⟩ :=
        SystemInstrumentPaths.collect_member b middle outputs finish next member
      exact (second before after stepped next selected).trans
        (first state middle start before found)

/-- A stable decision can be taken before traversing the other computation's outcome list. -/
theorem follow_guard (test : State α → Bool) (body other : Step α)
    (stable : Stable test other) (state : State α) :
    follow (other state) (guarded test body) =
      if test state then follow (other state) body else other state := by
  cases result : other state with
  | error reason => cases chosen : test state <;> simp [follow]
  | ok outputs =>
      have uniform := stable state outputs result
      cases chosen : test state
      · simp only [Bool.false_eq_true, ↓reduceIte, follow]
        rw [collect_congr _ pureStep outputs (by
          intro next member
          simp only [guarded, uniform next member, chosen, Bool.false_eq_true, ↓reduceIte])]
        exact collect_pure outputs
      · simp only [↓reduceIte, follow]
        apply collect_congr
        intro next member
        simp only [guarded, uniform next member, chosen, ↓reduceIte]

theorem guard_left (test : State α → Bool) (body other : Step α)
    (stable : Stable test other) (commutes : Commutes body other) :
    Commutes (guarded test body) other := by
  intro state
  rw [follow_guard test body other stable]
  cases chosen : test state
  · simp only [guarded, chosen, Bool.false_eq_true, ↓reduceIte, pure_before]
  · simpa only [guarded, chosen, ↓reduceIte] using commutes state

/-- When the unguarded swap preserves enumeration order, the guarded swap does too. -/
theorem guard_left_exact (test : State α → Bool) (body other : Step α)
    (stable : Stable test other)
    (commutes : ∀ state, follow (body state) other = follow (other state) body)
    (state : State α) :
    follow (guarded test body state) other = follow (other state) (guarded test body) := by
  rw [follow_guard test body other stable]
  cases chosen : test state
  · simp only [guarded, chosen, Bool.false_eq_true, ↓reduceIte, pure_before]
  · simpa only [guarded, chosen, ↓reduceIte] using commutes state

theorem guard_both (leftTest rightTest : State α → Bool) (left right : Step α)
    (leftStable : Stable leftTest right) (rightStable : Stable rightTest left)
    (commutes : Commutes left right) :
    Commutes (guarded leftTest left) (guarded rightTest right) := by
  apply guard_left leftTest left (guarded rightTest right)
    (stable_guard leftTest rightTest right leftStable)
  intro state
  exact (guard_left rightTest right left rightStable (fun s ↦ (commutes s).symm) state).symm

theorem guarded_succeeds (test : State α → Bool) (body : Step α) (success : Succeeds body) :
    Succeeds (guarded test body) := by
  intro state
  unfold guarded
  split
  · exact success state
  · exact ⟨[state], rfl⟩

theorem unordered_step (step : Step α) (success : Succeeds step) (state : State α) :
    unordered (step state) = advance step success (.ok {state}) := by
  rw [outputs_spec step success]
  simp [advance, unordered]

/-- Opaque sequential bodies export full-outcome commutation from their local child contracts. -/
theorem sequence_left (a b other : Step α) (ha : Succeeds a) (hb : Succeeds b)
    (ho : Succeeds other) (first : Commutes a other) (second : Commutes b other) :
    Commutes (fun state ↦ follow (a state) b) other := by
  intro state
  rw [← follow_assoc (other state) a b ha]
  simp only [unordered_follow other ho, unordered_follow b hb, unordered_follow a ha]
  rw [unordered_step a ha state, unordered_step other ho state]
  rw [← advance_commute b other hb ho second, ← advance_commute a other ha ho first]

/-- This is exactly the existing SysProg guard, with its original grouped-parity selector. -/
theorem source_guard (leaf : SystemInstrument.Leaf α) (calls : SystemInstrument.Calls α)
    (env : SystemInstrument.Environment) (offset : Nat)
    (bands : List FormalRV.System.SysProg.RecordBand) (body : FormalRV.System.SysProg.SysProg) :
    SystemInstrument.run leaf calls env offset (.guard bands body) =
      guarded (fun state ↦ SystemInstrument.selected env bands state.records)
        (SystemInstrument.run leaf calls env offset body) := rfl

theorem pure_commutes (step : Step α) : Commutes pureStep step := by
  intro state
  rw [pure_before, pure_after]

/-- Local contracts retain success so reassociation cannot silently change the first error. -/
def Independent (other step : Step α) : Prop := Succeeds step ∧ Commutes step other

theorem independent_sequence (other a b : Step α) (success : Succeeds other)
    (first : Independent other a) (second : Independent other b) :
    Independent other (fun state ↦ follow (a state) b) :=
  ⟨SystemInstrumentSuccess.sequence first.1 second.1,
    sequence_left a b other first.1 second.1 success first.2 second.2⟩

theorem independent_indices (other : Step α) (steps : Nat → Step α) (indices : List Nat)
    (success : Succeeds other) (localProof : ∀ i ∈ indices, Independent other (steps i)) :
    Independent other (runIndices steps indices) := by
  induction indices with
  | nil => exact ⟨fun state ↦ ⟨[state], rfl⟩, pure_commutes other⟩
  | cons i indices ih =>
      exact independent_sequence other _ _ success (localProof i (by simp))
        (ih (fun j member ↦ localProof j (by simp [member])))

/-- Requirements refer to actual scoped primitives/calls and original grouped guard selectors.
The external computation may be another opaque gadget with its own exported proof. -/
def Requirements (other : Step α) (leaf : SystemInstrument.Leaf α)
    (calls : SystemInstrument.Calls α) (env : SystemInstrument.Environment) (offset : Nat) :
    FormalRV.System.SysProg.SysProg → Prop
  | .skip => True
  | .op op => Independent other (leaf env offset op)
  | .seq a b => Requirements other leaf calls env offset a ∧
      Requirements other leaf calls env offset b
  | .guard bands body => Requirements other leaf calls env offset body ∧
      Stable (fun state ↦ SystemInstrument.selected env bands state.records) other
  | .forRange name lo hi period body =>
      ∀ j ∈ List.range (hi.eval env - lo.eval env),
        Requirements other leaf calls (SystemInstrument.bind env name (lo.eval env + j))
          (offset + j * period.toNs env) body
  | .call name args start => Independent other
      (calls name (args.map (fun arg ↦ arg.eval env)) (offset + start.toNs env))

/-- Universal source-structural lifting; guard bodies and loop paths are never enumerated. -/
theorem run_independent (other : Step α) (success : Succeeds other)
    (leaf : SystemInstrument.Leaf α) (calls : SystemInstrument.Calls α)
    (env : SystemInstrument.Environment) (offset : Nat)
    (program : FormalRV.System.SysProg.SysProg)
    (localProof : Requirements other leaf calls env offset program) :
    Independent other (SystemInstrument.run leaf calls env offset program) := by
  induction program generalizing env offset with
  | skip => exact ⟨fun state ↦ ⟨[state], rfl⟩, pure_commutes other⟩
  | op op => exact localProof
  | seq a b ia ib =>
      exact independent_sequence other _ _ success
        (ia env offset localProof.1) (ib env offset localProof.2)
  | guard bands body ih =>
      have child := ih env offset localProof.1
      rw [source_guard]
      exact ⟨guarded_succeeds _ _ child.1, guard_left _ _ _ localProof.2 child.2⟩
  | forRange name lo hi period body ih =>
      exact independent_indices other _ _ success (fun j member ↦ ih _ _ (localProof j member))
  | call name args start => exact localProof

theorem execute_independent (other : Step α) (success : Succeeds other)
    (leaf : SystemInstrument.Leaf α) (gadgets : List FormalRV.System.SysProg.SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat)
    (env : SystemInstrument.Environment) (offset : Nat)
    (program : FormalRV.System.SysProg.SysProg)
    (localProof : Requirements other leaf
      (SystemInstrumentConservation.dispatch leaf gadgets globals fuel) env offset program) :
    Independent other (SystemInstrument.execute leaf gadgets globals fuel env offset program) := by
  rw [SystemInstrumentConservation.execute_eq_run_dispatch]
  exact run_independent other success leaf _ env offset program localProof

#verify_clean collect_congr
#verify_clean pure_before
#verify_clean pure_after
#verify_clean stable_pure
#verify_clean stable_guard
#verify_clean stable_sequence
#verify_clean follow_guard
#verify_clean guard_left
#verify_clean guard_left_exact
#verify_clean guard_both
#verify_clean guarded_succeeds
#verify_clean unordered_step
#verify_clean sequence_left
#verify_clean source_guard
#verify_clean pure_commutes
#verify_clean independent_sequence
#verify_clean independent_indices
#verify_clean run_independent
#verify_clean execute_independent
end FormalRV.QParamSpecSys.SystemGuardCommutation
