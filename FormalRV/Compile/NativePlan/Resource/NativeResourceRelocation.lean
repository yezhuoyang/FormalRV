import FormalRV.Compile.NativePlan.Resource.NativeResourceComposition

/-!
# Resource receipts for relocated native instructions

This module constructs R3 resource receipts for the actual relocated native instructions (`measurement`,
`preparation`, `rotation`). The resource `frame` adds the four placement offsets (`band`,
`measurement_bands`); logical operands retain their scoped relocation rules. No equality of logical operands
with an indiscriminately shifted frame is assumed.
-/

namespace FormalRV.Compile.NativeResourceRelocation
open FormalRV.QParamQEC.Syntax TranslationValidation NativeLoweringPlan
open NativePlanWindows NativeResourceComposition ReservationTraversal
set_option maxHeartbeats 2000000

def frame (env : Environment) (outer : ValidationTraversal.CallFrame)
    (offset : ProgramRelocation.Offsets) : ValidationTraversal.CallFrame :=
  { outer with physical := outer.physical + env.eval offset.physical
               record := outer.record + env.eval offset.record
               syndrome := outer.syndrome + env.eval offset.syndrome
               logical := outer.logical + env.eval offset.logical }

theorem band (env : Environment) (outer : Nat) (offset : FormalRV.QEC.Parametric.IdxExpr)
    (b : Band) :
    (ValidationTraversal.offsetBand outer (ProgramRelocation.band offset b)).at env =
      (ValidationTraversal.offsetBand (outer + env.eval offset) b).at env := by
  simp [ValidationTraversal.offsetBand, ProgramRelocation.band, Band.at, Environment.eval,
    nexpr_eval, Nat.add_assoc]

theorem measurement_bands (env : Environment) (outer : ValidationTraversal.CallFrame)
    (offset : ProgramRelocation.Offsets) (above : Nat) (family : String) (p : Protocol) :
    DynamicFileScope.collect [.measurement env
      (outer.protocol family (ProgramRelocation.protocol offset above p))] =
    DynamicFileScope.collect [.measurement env ((frame env outer offset).protocol family p)] := by
  cases h : p.extraction.eanc <;>
    simp [DynamicFileScope.collect, ValidationTraversal.CallFrame.protocol,
      ProgramRelocation.protocol, ProgramRelocation.merged, ProgramRelocation.extraction,
      frame, h, band]

variable {code : CodeBlock}

def measurement
    (accepted : NativePlanMeasurements.bodyCheck code decls s body = true)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (tail : Certificate gadgets budget fuel ctx rest
      (bases ctx.environment (frame ctx.environment ctx.frame offset) s.after.resources) finish) :
    Certificate gadgets (budget + 1) fuel ctx
      ((ProgramRelocation.program offset above body).spine ++ rest)
      (bases ctx.environment (frame ctx.environment ctx.frame offset) s.before.resources) finish := by
  cases parsed : read body with
  | none => simp [NativePlanMeasurements.bodyCheck, parsed] at accepted
  | some p =>
    cases generated : NativePlanMeasurements.generate code decls
        s.before.resources s.after.resources p with
    | none => simp [NativePlanMeasurements.bodyCheck, parsed, generated] at accepted
    | some valid =>
      rw [ProgramRelocation.spine, read_sound body p parsed,
        ProgramRelocation.protocol_instructions]
      refine ⟨.seq (.atom (.measurement ctx.environment
        (ctx.frame.protocol ctx.logicalFamily (ProgramRelocation.protocol offset above p))))
          tail.tree, .protocol _ tail.decoded, .seq (.atom ?_) tail.resources⟩
      rw [measurement_bands]
      exact measurement_windows valid ctx.environment (frame ctx.environment ctx.frame offset)
        ctx.logicalFamily

theorem preparation_instructions (species : FormalRV.QParamPPM.MagicSpecies)
    (offset : ProgramRelocation.Offsets) (above : Nat) (b : Band) :
    (preparationInstructions species b).map (ProgramRelocation.program offset above) =
      preparationInstructions species (ProgramRelocation.band offset.logical b) := by
  cases species <;> rfl

noncomputable def preparation (species : FormalRV.QParamPPM.MagicSpecies)
    (shape : NativePlanCoverage.preparationShape species s.target = true)
    (reserved : NativePlanReservations.preparationCheck s
      (match species with | .cczState => 3 | _ => 1) = true)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (tail : Certificate gadgets budget fuel ctx rest
      (bases ctx.environment (frame ctx.environment ctx.frame offset) s.after.resources) finish) :
    Certificate gadgets (budget + 1) fuel ctx
      ((ProgramRelocation.program offset above s.target).spine ++ rest)
      (bases ctx.environment (frame ctx.environment ctx.frame offset) s.before.resources) finish := by
  let b := Classical.choose (preparation_band shape)
  have actual := Classical.choose_spec (preparation_band shape)
  change s.target.spine = preparationInstructions species b at actual
  rw [ProgramRelocation.spine, actual, preparation_instructions]
  refine ⟨.seq (.atom (.preparation species ctx.logicalFamily
    ((ValidationTraversal.offsetBand ctx.frame.logical
      (ProgramRelocation.band offset.logical b)).at ctx.environment))) tail.tree,
    ?_, .seq (.atom ?_) tail.resources⟩
  · cases species <;> refine .preparation ?_ tail.decoded
    all_goals
      simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
        Environment.eval, nexpr_eval,
        Except.bind, Bind.bind, Except.pure, Pure.pure]
      rfl
  · rw [band]
    exact preparation_windows _ reserved actual ctx.environment
      (frame ctx.environment ctx.frame offset) species ctx.logicalFamily

def rotation (s : Step) (r : PpmRotSpec) (actual : s.target = .stmt (.ppmRot r))
    (admitted : NativePlanAllocation.localCheck (.node s []) = true)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (tail : Certificate gadgets budget fuel ctx rest
      (bases ctx.environment (frame ctx.environment ctx.frame offset) s.after.resources) finish) :
    Certificate gadgets (budget + 1) fuel ctx
      ((ProgramRelocation.program offset above s.target).spine ++ rest)
      (bases ctx.environment (frame ctx.environment ctx.frame offset) s.before.resources) finish := by
  simp only [NativePlanAllocation.localCheck, Plan.step, actual, Bool.and_eq_true] at admitted
  rw [actual]
  let moved : PpmRotSpec := { r with
    raxis := LogicalRelocation.target offset.logical above r.raxis
    ranc := ProgramRelocation.band offset.physical r.ranc
    rbits := ProgramRelocation.band offset.record r.rbits }
  refine ⟨.seq (.atom (.rotation {
    negative := moved.rneg, exponent := ctx.environment.eval moved.rexp,
    magic := ctx.environment.eval moved.rmagic,
    ancilla := (ValidationTraversal.offsetBand ctx.frame.physical moved.ranc).at ctx.environment,
    records := (ValidationTraversal.offsetBand ctx.frame.record moved.rbits).at ctx.environment,
    rounds := ctx.environment.eval moved.rrounds, commuting := moved.rcommuting,
    factors := ctx.target moved.raxis })) tail.tree,
    .primitive (.rotation moved) ?_ tail.decoded, .seq (.atom ?_) tail.resources⟩
  · simp [ProgramRelocation.statement, moved,
      GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
      Except.bind, Bind.bind, Except.pure, Pure.pure]
  · have valid := rotation_windows r admitted.1 admitted.2.1 admitted.2.2 ctx.environment
      (frame ctx.environment ctx.frame offset) ctx.logicalFamily
    simpa only [DynamicFileScope.collect, moved, band, frame] using! valid

#verify_clean frame
#verify_clean band
#verify_clean measurement_bands
#verify_clean measurement
#verify_clean preparation_instructions
#verify_clean preparation
#verify_clean rotation
end FormalRV.Compile.NativeResourceRelocation
