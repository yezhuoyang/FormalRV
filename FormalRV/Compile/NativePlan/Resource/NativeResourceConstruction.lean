import FormalRV.Compile.NativePlan.Resource.NativeResourceRelocation
import FormalRV.Compile.Target.TargetContinuation

/-!
# Resource certificates from the native sequence tree

This module builds resource certificates by walking the actual native sequence tree. A `Segment` is a checked
native segment that can precede any already certified continuation; `join`, `transparent`, `guarded`, `frame`
and `conditional` build segments, and `generate` follows the exported source tree, including skipped no-ops.
No intermediate cursor equalities or instruction schedule are supplied by the caller. Primitive receipts use
the existing admission checks, and sequence seams use native coverage. Unsupported controls return `none`;
this constructor does not claim whole-plan completeness.
-/

namespace FormalRV.Compile.NativeResourceConstruction
open FormalRV.QParamQEC.Syntax TranslationValidation NativeLoweringPlan
open NativePlanWindows NativeResourceComposition ReservationTraversal

/-- A checked native segment can precede any already certified continuation. -/
structure Segment (p : Plan) where
  cost : Nat
  append : ∀ (gadgets : List Gadget) (fuel : Nat) (ctx : TargetExecution.Context)
    (offset : ProgramRelocation.Offsets) (above : Nat) {budget rest finish},
    Certificate gadgets budget fuel ctx rest
      (bases ctx.environment (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
        p.step.after.resources) finish →
    Certificate gadgets (budget + cost) fuel ctx
      ((ProgramRelocation.program offset above p.step.target).spine ++ rest)
      (bases ctx.environment (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
        p.step.before.resources) finish

theorem sequence_spine (a b : Prog) :
    (NativePlanCoverage.sequence a b).spine = a.spine ++ b.spine := by
  cases a <;> cases b <;> simp [NativePlanCoverage.sequence, Prog.spine]

def join (s : Step) (a b : Plan)
    (source : s.source = .app left right)
    (accepted : NativePlanCoverage.emitted s [a, b] = true)
    (first : Segment a) (second : Segment b) : Segment (.node s [a, b]) := by
  have seams : s.target = NativePlanCoverage.sequence a.step.target b.step.target ∧
      s.before = a.step.before ∧ a.step.after = b.step.before ∧ s.after = b.step.after ∧
      s.serialBefore = a.step.serialBefore ∧ a.step.serialAfter = b.step.serialBefore ∧
      s.serialAfter = b.step.serialAfter := by
    simpa only [NativePlanCoverage.emitted, source, decide_eq_true_eq] using! accepted
  refine ⟨second.cost + first.cost, ?_⟩
  intro gadgets fuel ctx offset above budget rest finish tail
  have last := second.append gadgets fuel ctx offset above
    (by simpa only [Plan.step, seams.2.2.2.1] using! tail)
  have result := first.append gadgets fuel ctx offset above
    (by simpa only [seams.2.2.1] using! last)
  simpa only [Plan.step, seams.1, seams.2.1, ProgramRelocation.spine, sequence_spine,
    List.map_append, List.append_assoc, Nat.add_assoc] using! result

noncomputable def grow (c : Certificate gadgets budget fuel ctx input start finish) (extra : Nat) :
    Certificate gadgets (budget + extra) fuel ctx input start finish :=
  ⟨c.tree, TargetContinuation.budget c.decoded extra, c.resources⟩

def transparent (s : Step) (child : Plan) (actual : s.target = child.step.target)
    (entered : NativePlanReservations.sameResources
      s.before.resources child.step.before.resources = true)
    (returned : NativePlanReservations.sameResources
      s.after.resources child.step.after.resources = true)
    (inside : Segment child) : Segment (.node s [child]) := by
  refine ⟨inside.cost, ?_⟩
  intro gadgets fuel ctx offset above budget rest finish tail
  have first := same_bases entered ctx.environment
    (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
  have last := same_bases returned ctx.environment
    (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
  have result := inside.append gadgets fuel ctx offset above
    (by simpa only [Plan.step, last] using! tail)
  simpa only [Plan.step, actual, first] using! result

/-- Reserve the complete body on both outcomes, while retaining the actual runtime selector. -/
noncomputable def guarded (s : Step) (children : List Plan) (child : Plan)
    (band : Band) (depth : Nat)
    (actual : s.target = .guard [.bits .cRec band depth] child.step.target)
    (entered : NativePlanReservations.sameResources
      s.before.resources child.step.before.resources = true)
    (returned : NativePlanReservations.sameResources
      s.after.resources child.step.after.resources = true)
    (inside : Segment child) : Segment (.node s children) := by
  refine ⟨inside.cost + 2, ?_⟩
  intro gadgets fuel ctx offset above budget rest finish tail
  let outer := NativeResourceRelocation.frame ctx.environment ctx.frame offset
  have first := same_bases entered ctx.environment outer
  have last := same_bases returned ctx.environment outer
  let body := inside.append gadgets fuel ctx offset above
    (empty gadgets budget fuel ctx (bases ctx.environment outer child.step.after.resources))
  let next := grow tail (1 + inside.cost)
  let selected := ProgramRelocation.selector offset above (.bits .cRec band depth)
  have decoded : [selected].mapM ctx.selector = .ok
      [(ValidationTraversal.offsetBand ctx.frame.record
        (if above < depth then ProgramRelocation.band offset.record band else band)).at
          ctx.environment] := by
    simp [selected, ProgramRelocation.selector, TargetExecution.Context.selector]
    rfl
  have result := NativeResourceComposition.guard decoded
    (body := ProgramRelocation.program offset above child.step.target)
    (by simpa only [List.append_nil, Nat.add_assoc] using! body)
    (by simpa only [Plan.step, last, outer] using! next)
  simpa only [Plan.step, actual, ProgramRelocation.program, List.map_cons, List.map_nil,
    Prog.spine, List.cons_append, List.nil_append, selected, first, outer,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using! result

def frame (s : Step) (factors : LTarget) (actual : s.target = .stmt (.frame factors))
    (unchanged : NativePlanReservations.sameResources
      s.before.resources s.after.resources = true) : Segment (.node s []) := by
  refine ⟨1, ?_⟩
  intro gadgets fuel ctx offset above budget rest finish tail
  have equal := same_bases unchanged ctx.environment
    (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
  rw [show (Plan.node s []).step = s from rfl, actual]
  refine ⟨.seq (.atom (.frame
    (ctx.target (LogicalRelocation.target offset.logical above factors)))) tail.tree,
    .primitive (.frame _) ?_ tail.decoded, .seq (.atom ?_) tail.resources⟩
  · simp [ProgramRelocation.statement,
      GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
      Except.bind, Bind.bind, Except.pure, Pure.pure]
  · rw [equal]
    exact Windows.empty _

def conditional (s : Step) (band : Band) (depth : Nat) (factors : LTarget)
    (actual : s.target = .stmt (.condFrame [.bits .cRec band depth] factors))
    (unchanged : NativePlanReservations.sameResources
      s.before.resources s.after.resources = true) : Segment (.node s []) := by
  refine ⟨1, ?_⟩
  intro gadgets fuel ctx offset above budget rest finish tail
  have equal := same_bases unchanged ctx.environment
    (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
  rw [show (Plan.node s []).step = s from rfl, actual]
  refine ⟨.seq (.atom (.conditional
    ((ValidationTraversal.offsetBand ctx.frame.record
      (if above < depth then ProgramRelocation.band offset.record band else band)).at
        ctx.environment)
    (ctx.target (LogicalRelocation.target offset.logical above factors)))) tail.tree,
    .primitive (.conditional _ _) ?_ tail.decoded, .seq (.atom ?_) tail.resources⟩
  · simp [ProgramRelocation.statement, ProgramRelocation.selector,
      ProgramRelocation.Offsets.classical,
      GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
      TargetExecution.Context.selector, Except.bind, Bind.bind, Except.pure, Pure.pure]
  · rw [equal]
    exact Windows.empty _

/-- Certificate generation follows the exported source tree, including skipped no-ops.
The environment and relocation are arbitrary, so the same constructor works inside loops. -/
noncomputable def generate (code : CodeBlock) (decls : List (String × String × Nat))
    (p : Plan) : Option (Segment p) := by
  cases p with
  | node s children =>
    if admitted : NativePlanCoverage.localCheck (.node s children) = true then
      have emitted : NativePlanCoverage.emitted s children = true := by
        simp only [NativePlanCoverage.localCheck, Plan.step, Plan.children,
          Bool.and_eq_true] at admitted
        exact admitted.1.1.2
      match source : s.source, kids : children with
      | .app left right, [a, b] =>
        exact do
          let first ← generate code decls a
          let second ← generate code decls b
          return join s a b source (by simpa only [kids] using! emitted) first second
      | .nop, [] =>
        have facts : s.target = .skip ∧ s.before = s.after := by
          simpa [NativePlanCoverage.emitted, source, kids] using! emitted
        exact some ⟨0, fun _ _ _ _ _ {_ _ _} tail ↦ by
          simpa only [Plan.step, facts.1, facts.2, ProgramRelocation.program, Prog.spine,
            List.nil_append, Nat.add_zero] using! tail⟩
      | .prepMagic species _, [] =>
        if reserved : NativePlanReservations.preparationCheck s
            (match species with | .cczState => 3 | _ => 1) = true then
          have shape : NativePlanCoverage.preparationShape species s.target = true := by
            simpa only [NativePlanCoverage.emitted, source, kids] using! emitted
          exact some ⟨1, fun _ _ _ offset above {_ _ _} tail ↦
            NativeResourceRelocation.preparation species shape
              (by cases species <;> exact reserved) offset above tail⟩
        else exact none
      | .meas _ _, [] | .measP _ _, [] =>
        if measured : NativePlanMeasurements.bodyCheck code decls s s.target = true then
          exact some ⟨1, fun _ _ _ offset above {_ _ _} tail ↦
            NativeResourceRelocation.measurement measured offset above tail⟩
        else exact none
      | .ppmRot _ _ _ _ _ _ _ _, [] =>
        match actual : s.target with
        | .stmt (.ppmRot r) =>
          if allocated : NativePlanAllocation.localCheck (.node s []) = true then
            exact some ⟨1, fun _ _ _ offset above {_ _ _} tail ↦
              NativeResourceRelocation.rotation s r actual allocated offset above tail⟩
          else exact none
        | _ => exact none
      | .cond _ _, [child] =>
        match actual : s.target with
        | .guard [.bits .cRec band depth] body =>
          if reserved : NativePlanReservations.localCheck (.node s [child]) = true then
            have equal : body = child.step.target := by
              simpa [NativePlanCoverage.emitted, source, kids, actual] using! emitted
            have seams : NativePlanReservations.sameResources
                s.before.resources child.step.before.resources = true ∧
                NativePlanReservations.sameResources
                s.after.resources child.step.after.resources = true := by
              simpa [NativePlanReservations.localCheck, Plan.step, Plan.children, source]
                using! reserved
            exact (generate code decls child).map fun inside ↦
              guarded s [child] child band depth (by simpa only [equal] using! actual)
                seams.1 seams.2 inside
          else exact none
        | _ => exact none
      | .embed _ _, [child] | .ite _ _ _, [child] =>
        if actual : s.target = child.step.target then
          if reserved : NativePlanReservations.localCheck (.node s [child]) = true then
            have seams : NativePlanReservations.sameResources
                s.before.resources child.step.before.resources = true ∧
                NativePlanReservations.sameResources
                s.after.resources child.step.after.resources = true := by
              simpa [NativePlanReservations.localCheck, Plan.step, Plan.children, source]
                using! reserved
            exact (generate code decls child).map fun inside ↦
              transparent s child actual seams.1 seams.2 inside
          else exact none
        else exact none
      | .cond _ (.measP _ _), [] =>
        match actual : s.target with
        | .guard [.bits .cRec band depth] body =>
          if measured : NativePlanMeasurements.bodyCheck code decls s body = true then
            -- This leaf has no exported child; reuse the segment interface for its protocol.
            let child : Plan := .node { s with target := body } []
            let inside : Segment child := ⟨1, fun _ _ _ offset above {_ _ _} tail ↦
              NativeResourceRelocation.measurement measured offset above tail⟩
            exact some (guarded s [] child band depth actual
              (by simp [child, Plan.step, NativePlanReservations.sameResources,
                NativePlanReservations.equalIndex])
              (by simp [child, Plan.step, NativePlanReservations.sameResources,
                NativePlanReservations.equalIndex]) inside)
          else exact none
        | _ => exact none
      | .frameP _, [] =>
        match actual : s.target with
        | .stmt (.frame factors) =>
          if unchanged : NativePlanReservations.sameResources
              s.before.resources s.after.resources = true then
            exact some (frame s factors actual unchanged)
          else exact none
        | _ => exact none
      | .cond _ (.frameP _), [] =>
        match actual : s.target with
        | .stmt (.condFrame [.bits .cRec band depth] factors) =>
          if unchanged : NativePlanReservations.sameResources
              s.before.resources s.after.resources = true then
            exact some (conditional s band depth factors actual unchanged)
          else exact none
        | _ => exact none
      | _, _ => exact none
    else exact none
termination_by structural p

def Segment.certificate (segment : Segment p) (gadgets : List Gadget) (fuel : Nat)
    (ctx : TargetExecution.Context) (offset : ProgramRelocation.Offsets) (above : Nat) :
    Certificate gadgets (1 + segment.cost) fuel ctx
      (ProgramRelocation.program offset above p.step.target).spine
      (bases ctx.environment (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
        p.step.before.resources)
      (bases ctx.environment (NativeResourceRelocation.frame ctx.environment ctx.frame offset)
        p.step.after.resources) := by
  simpa only [List.append_nil] using! segment.append gadgets fuel ctx offset above
    (empty gadgets 0 fuel ctx (bases ctx.environment
      (NativeResourceRelocation.frame ctx.environment ctx.frame offset) p.step.after.resources))

#verify_clean sequence_spine
#verify_clean join
#verify_clean grow
#verify_clean transparent
#verify_clean guarded
#verify_clean frame
#verify_clean conditional
#verify_clean generate
#verify_clean Segment.certificate
end FormalRV.Compile.NativeResourceConstruction
