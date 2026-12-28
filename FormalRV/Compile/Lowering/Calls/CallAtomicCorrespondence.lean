import FormalRV.Compile.Lowering.Calls.CallLocalOperands
import FormalRV.Compile.Lowering.Walk.Local.LocalLowering

/-!
# Decoding correspondence for call-local atomic primitives

This module proves the exact decoding correspondence for call-local preparation, frame and rotation
primitives: under the root target context (`CheckedExecution.targetContext`), `preparation`,
`frame`, `rotation` and `conditional` decode the relocated primitive as the original one, and
`target`, `selector` and `selectors` move the operands and record selectors. Delivery species and
bands remain explicit in both syntaxes.
-/

namespace FormalRV.Compile.CallAtomicCorrespondence

open FormalRV.QParamQEC.Syntax
open TranslationValidation ValidationTraversal
open FormalRV.QEC.Parametric (IdxExpr)
open CheckedExecution (targetContext)

def context (env : Environment) (offset : ProgramRelocation.Offsets) : TargetExecution.Context :=
  { environment := env, frame := CallLocalOperands.frame env offset,
    logicalFamily := "LogicalAncilla" }

theorem target (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (fs : LTarget) (held : CallLocalOperands.Local above fs) :
    (targetContext env).target (LogicalRelocation.target offset.logical above fs) =
      (context env offset).target fs :=
  (ZeroFrame.target env "LogicalAncilla" _).trans
    (CallLocalOperands.target env offset above fs held)

theorem selector (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (site : CSel) (held : ∀ reg band depth, site = .bits reg band depth → above < depth) :
    (targetContext env).selector (ProgramRelocation.selector offset above site) =
      (context env offset).selector site := by
  cases site with
  | seam => rfl
  | src _ _ => rfl
  | not _ => rfl
  | bits reg band depth =>
      have fresh := held reg band depth rfl
      cases reg <;> simp [TargetExecution.Context.selector, ProgramRelocation.selector, fresh,
        targetContext, context, CallLocalOperands.frame, offsetBand, ProgramRelocation.band,
        ProgramRelocation.Offsets.classical, Band.at, Environment.eval, nexpr_eval]

theorem preparation (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (species : FormalRV.QParamPPM.MagicSpecies) (band : Band) :
    GuardedTargetExecution.atomic (targetContext env)
      ([.stmt (.alloc .logical band), .stmt (LocalLowering.delivery species band)].map
        (ProgramRelocation.program offset above)) =
      GuardedTargetExecution.atomic (context env offset)
        [.stmt (.alloc .logical band), .stmt (LocalLowering.delivery species band)] := by
  cases species <;>
    simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
      LocalLowering.delivery, ProgramRelocation.program, ProgramRelocation.statement,
      ProgramRelocation.band, targetContext, context, CallLocalOperands.frame, offsetBand, Band.at,
      Environment.eval, nexpr_eval]

theorem frame (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (fs : LTarget) (held : CallLocalOperands.Local above fs) :
    GuardedTargetExecution.atomic (targetContext env)
      [.stmt (ProgramRelocation.statement offset above (.frame fs))] =
      GuardedTargetExecution.atomic (context env offset) [.stmt (.frame fs)] := by
  simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
    ProgramRelocation.statement, target env offset above fs held]

theorem rotation (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (spec : PpmRotSpec) (held : CallLocalOperands.Local above spec.raxis) :
    GuardedTargetExecution.atomic (targetContext env)
      [.stmt (ProgramRelocation.statement offset above (.ppmRot spec))] =
      GuardedTargetExecution.atomic (context env offset) [.stmt (.ppmRot spec)] := by
  simp only [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
    ProgramRelocation.statement]
  simp only [target env offset above spec.raxis held]
  simp [targetContext, context, CallLocalOperands.frame, offsetBand, ProgramRelocation.band,
    Band.at, Environment.eval, nexpr_eval]

theorem conditional (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (fs : LTarget) (site : CSel) (held : CallLocalOperands.Local above fs)
    (fresh : ∀ reg band depth, site = .bits reg band depth → above < depth) :
    GuardedTargetExecution.atomic (targetContext env)
      [.stmt (ProgramRelocation.statement offset above (.condFrame [site] fs))] =
      GuardedTargetExecution.atomic (context env offset) [.stmt (.condFrame [site] fs)] := by
  simp [GuardedTargetExecution.atomic, TargetExecution.expand, readPrefix,
    ProgramRelocation.statement, target env offset above fs held,
    selector env offset above site fresh]

theorem selectors (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (sites : List CSel)
    (fresh : ∀ site ∈ sites, ∀ reg band depth, site = .bits reg band depth → above < depth) :
    (sites.map (ProgramRelocation.selector offset above)).mapM (targetContext env).selector =
      sites.mapM (context env offset).selector := by
  induction sites with
  | nil => rfl
  | cons site rest ih =>
      simp only [List.map_cons, List.mapM_cons]
      rw [selector env offset above site (fresh site (by simp)),
        ih (fun s member ↦ fresh s (by simp [member]))]

#verify_clean target
#verify_clean selector
#verify_clean preparation
#verify_clean frame
#verify_clean rotation
#verify_clean conditional
#verify_clean selectors

end FormalRV.Compile.CallAtomicCorrespondence
