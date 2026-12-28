import FormalRV.Compile.NativePlan.Resource.NativeResourceRelocation
import FormalRV.Compile.NativePlan.NativePlanLoopWindows

/-!
# Emitted native ranges from placement and pitch

This module constructs an emitted native range (`range`) from its accepted placement and pitch, plus
the body induction hypothesis. Iteration windows and unused pitch are derived here, not supplied by
each example (`free`, `pitch_eval`, `pitches_eval`, `placement`, `placement_eval`,
`placement_room`). Bounds, tables, nonzero lower endpoints and outer call frames remain arbitrary.
-/

namespace FormalRV.Compile.NativeResourceLoops
open FormalRV.QParamQEC.Syntax TranslationValidation NativeLoweringPlan
open NativePlanWindows NativeResourceComposition ReservationTraversal
open NativePlanReservations (zero offsets advance sameResources pitches loopCheck)
open FormalRV.QEC.Parametric (IdxExpr)

def free (v : String) (r : Resources) : Bool :=
  IndexScope.absent v r.physical && IndexScope.absent v r.records &&
    IndexScope.absent v r.syndrome && IndexScope.absent v r.logical

theorem free_eval (accepted : free v r = true) (env : Environment) (value : Nat)
    (outer : ValidationTraversal.CallFrame) :
    bases (EnvironmentTransport.bind env v value) outer r = bases env outer r := by
  simp only [free, Bool.and_eq_true] at accepted
  simp only [bases, LoopBinderContext.eval_free env v value _ accepted.1.1.1,
    LoopBinderContext.eval_free env v value _ accepted.1.1.2,
    LoopBinderContext.eval_free env v value _ accepted.1.2,
    LoopBinderContext.eval_free env v value _ accepted.2]

theorem pitch_eval (accepted : NativePlanReservations.pitchCheck v lo hi demand pitch = true)
    (env : Environment) (value : Nat) :
    (EnvironmentTransport.bind env v value).eval pitch = env.eval pitch := by
  cases found : SymbolicBoundWalk.boundOver v lo hi demand with
  | none => simp [NativePlanReservations.pitchCheck, found] at accepted
  | some ceiling =>
    have same : NativePlanReservations.equalIndex pitch ceiling = true := by
      simpa [NativePlanReservations.pitchCheck, found] using accepted
    rw [CallBinderSubstitution.bound_eval]
    simp only [Environment.eval]
    rw [NativePlanReservations.equalIndex_eval same,
      NativePlanReservations.equalIndex_eval same]
    exact IndexScope.independent v ceiling
      (SymbolicBoundWalk.sound v lo hi demand ceiling found).1 _ _ value

theorem pitches_eval (accepted : pitches v lo hi demand pitch = true)
    (env : Environment) (value : Nat) :
    bases (EnvironmentTransport.bind env v value) {} pitch = bases env {} pitch := by
  simp only [pitches, Bool.and_eq_true] at accepted
  simp only [bases, pitch_eval accepted.1.1.1 env value,
    pitch_eval accepted.1.1.2 env value, pitch_eval accepted.1.2 env value,
    pitch_eval accepted.2 env value]

def cursor (env : Environment) (outer : ValidationTraversal.CallFrame)
    (start pitch : Resources) (i : Nat) : Bases :=
  NativePlanLoopWindows.advance (bases env outer start) (bases env {} pitch) i

def placement (start pitch : Resources) (v : String) (lo : IdxExpr) :
    ProgramRelocation.Offsets := offsets (advance start pitch (.sub (.var v) lo))

theorem placement_eval (baseFree : free v start = true)
    (loFree : IndexScope.absent v lo = true)
    (bounded : pitches v lo hi demand pitch = true)
    (env : Environment) (outer : ValidationTraversal.CallFrame) (i : Nat) :
    bases (EnvironmentTransport.bind env v (env.eval lo + i))
      (NativeResourceRelocation.frame (EnvironmentTransport.bind env v (env.eval lo + i))
        outer (placement start pitch v lo)) zero = cursor env outer start pitch i := by
  have hf := free_eval baseFree env (env.eval lo + i) outer
  have hp := pitches_eval bounded env (env.eval lo + i)
  have hl := LoopBinderContext.eval_free env v (env.eval lo + i) lo loFree
  have hv : (EnvironmentTransport.bind env v (env.eval lo + i)).eval (.var v) =
      env.eval lo + i := by simp [EnvironmentTransport.bind, Environment.eval, nexpr_eval]
  simp only [bases, Bases.mk.injEq, Nat.zero_add, Environment.eval] at hf hp
  simp only [bases, NativeResourceRelocation.frame, placement, offsets, advance, zero,
    cursor, NativePlanLoopWindows.advance, Environment.eval, ArtifactSurface.foldIndex_correct,
    nexpr_eval, Nat.add_zero, Nat.zero_add] at hl hv ⊢
  simp only [hl, hv, Nat.add_sub_cancel_left, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  simp only [Nat.add_assoc] at hf ⊢
  simp only [← Nat.add_assoc, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]

theorem placement_room (baseFree : free v start = true)
    (loFree : IndexScope.absent v lo = true)
    (bounded : pitches v lo hi demand pitch = true)
    (env : Environment) (outer : ValidationTraversal.CallFrame) (i : Nat)
    (inside : i < env.eval hi - env.eval lo) :
    Ordered (bases (EnvironmentTransport.bind env v (env.eval lo + i))
      (NativeResourceRelocation.frame (EnvironmentTransport.bind env v (env.eval lo + i))
        outer (placement start pitch v lo)) demand)
      (cursor env outer start pitch (i + 1)) := by
  have atStart := placement_eval baseFree loFree bounded env outer i
  have room := NativePlanLoopWindows.pitch_room bounded env i inside
  simp only [bases, zero, Environment.eval, nexpr_eval, Nat.add_zero,
    cursor, NativePlanLoopWindows.advance, Nat.zero_add, Bases.mk.injEq] at atStart
  simp only [Ordered, bases, Nat.zero_add] at room
  simp only [Ordered, bases, cursor, NativePlanLoopWindows.advance,
    Nat.add_mul, Nat.one_mul, Nat.zero_add]
  simp only [Environment.eval] at room ⊢
  omega

/-- The emitted body and final cursor are read from admission. The sole recursive input is
the certificate for the child at its actual relocation and rebound scalar environment. -/
def range (s : Step) (child : Plan) (v : String) (lo hi : IdxExpr) (body : Prog)
    (pitch : Resources) (found : s.loopPitch = some pitch)
    (accepted : loopCheck s child v lo hi (.sub (.var v) lo) (.sub hi lo) body = true)
    (baseFree : free v s.before.resources = true) (loFree : IndexScope.absent v lo = true)
    (steps : ∀ i < ctx.environment.eval hi - ctx.environment.eval lo,
      let env := EnvironmentTransport.bind ctx.environment v (ctx.environment.eval lo + i)
      let offset := placement s.before.resources pitch v lo
      Certificate gadgets budget fuel { ctx with environment := env }
        (ProgramRelocation.program offset s.before.depth child.step.target).spine
        (bases env (NativeResourceRelocation.frame env ctx.frame offset)
          child.step.before.resources)
        (bases env (NativeResourceRelocation.frame env ctx.frame offset)
          child.step.after.resources))
    (tail : Certificate gadgets budget fuel ctx rest
      (bases ctx.environment ctx.frame s.after.resources) finish) :
    Certificate gadgets (budget + 1) fuel ctx (.forRange v lo hi body :: rest)
      (bases ctx.environment ctx.frame s.before.resources) finish := by
  simp only [loopCheck, found, Option.any_some, Bool.and_eq_true, beq_iff_eq] at accepted
  have last := same_bases accepted.1.2 ctx.environment ctx.frame
  have lastCursor : bases ctx.environment ctx.frame s.after.resources =
      cursor ctx.environment ctx.frame s.before.resources pitch
        (ctx.environment.eval hi - ctx.environment.eval lo) := by
    rw [last]
    simp [bases, advance, cursor, NativePlanLoopWindows.advance, Environment.eval,
      ArtifactSurface.foldIndex_correct, nexpr_eval, Nat.add_assoc]
  have startCursor : cursor ctx.environment ctx.frame s.before.resources pitch 0 =
      bases ctx.environment ctx.frame s.before.resources := by
    simp [cursor, NativePlanLoopWindows.advance]
  rw [← startCursor]
  apply NativeResourceComposition.range (cursor ctx.environment ctx.frame s.before.resources pitch)
    (tail := by simpa only [lastCursor] using tail)
  intro i inside
  let env := EnvironmentTransport.bind ctx.environment v (ctx.environment.eval lo + i)
  let offset := placement s.before.resources pitch v lo
  let c := steps i inside
  refine ⟨c.tree, ?_, .reserve c.resources ?_ ?_⟩
  · simpa only [accepted.2, placement, EnvironmentTransport.bind] using c.decoded
  · have atStart := same_bases accepted.1.1.1.1 env
      (NativeResourceRelocation.frame env ctx.frame offset)
    rw [atStart, placement_eval baseFree loFree accepted.1.1.2]
    exact Ordered.refl _
  · exact placement_room baseFree loFree accepted.1.1.2 ctx.environment ctx.frame i inside

#verify_clean free_eval
#verify_clean pitch_eval
#verify_clean pitches_eval
#verify_clean placement_eval
#verify_clean placement_room
#verify_clean range
end FormalRV.Compile.NativeResourceLoops
