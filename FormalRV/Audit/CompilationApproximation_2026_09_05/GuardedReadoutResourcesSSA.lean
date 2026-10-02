import FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedGuardedReadout
import FormalRV.QParamSpecPPM.SSAReservation
import FormalRV.QParamSpecPPM.ResourceDerivationSoundness
import FormalRV.QParamSpecPPM.BoundContract
import FormalRV.QParamSpec.Core.ProgramSource

/-! Resource and written-handle proofs for the actual Cain/Xu readout. `m` counts emitted
outcomes; the existing channel proof separately reserves preparation-reset records. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedGuardedReadout

open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang (GExpr VarEnv ArrEnv)
open FormalRV.QParamSpec.QParamSpec

/- Reflect all four operation fields of the unique saved row with the existing readers. -/
open Lean Lean.Elab.Command in
elab "read_saved_cain_counts " nm:ident : command => do
  let text ← liftM (m := IO) (FormalRV.ProgramSource.readText "FormalRV/Audit/CainXu2026/CainXu2026.qppm")
  let .ok file := FormalRV.QParamPPM.Parser.parseFile text | throwError "invalid saved PPM"
  let .ok fields := BoundContract.resourceFieldsOf file "cxExpMeasure"
    | throwError "invalid selected resource row"
  unless fields.map Prod.fst == ["meas", "frame", "magicT", "synthEps"] do
    throwError "the saved row changed; review all its fields"
  let .ok pc := SpecParse.pctxOf file | throwError "invalid specification context"
  let values : List SExpr ← fields.mapM fun (field : String × String) => do
    let .ok value := Parser.parseExpr pc (SpecParse.normOps field.2)
      | throwError "invalid resource expression: {field.2}"
    pure value
  let [meas, frame, magicT, synthEps] := values | throwError "incomplete resource row"
  liftTermElabM do
    let name := (← getCurrNamespace) ++ nm.getId
    Lean.addAndCompile (.defnDecl {
      name := name, levelParams := [],
      type := mkConst ``ResourceExpressions.Counts,
      value := toExpr (ResourceExpressions.Counts.mk meas frame magicT synthEps),
      hints := .abbrev, safety := .safe })
    Lean.enableRealizationsForConst name

read_saved_cain_counts savedCounts

def generatedCounts : ResourceExpressions.Counts :=
  ((ResourceExpressions.derive [] none cain_target.body).toOption).get (by rfl)

theorem counts_generated : ResourceExpressions.derive [] none cain_target.body =
    .ok generatedCounts := rfl

/-- The general emitter theorem is instantiated directly, with no per-program induction. -/
theorem generated_counts_correct (de : DefEnv) (fuel : Nat) (env : VarEnv) (ae : ArrEnv)
    (context : Ctx) (hc : ResourceExpressions.IndexContext env ae context) :
    ResourceUsage.supported cain_target.body = true ∧
      generatedCounts.Value de fuel context (ResourceUsage.reserved env ae cain_target.body) :=
  ResourceExpressions.derive_value _ _ counts_generated de fuel env ae context hc

theorem actual_counts (w nm base rec cb : Nat) :
    ResourceUsage.reserved (parameters w nm base rec cb) [] cain_target.body =
      ⟨7*(nm*w), 9*(nm*w), 0⟩ := by
  rw [ReservedCostFold.reserved_eq]
  simp [cain_target, ReservedCostFold.fold, ResourceUsage.Cost.add, parameters, nexpr_eval]
  omega

/-- No field of the saved four-field row is silently dropped. Compiler error is separately
proved zero by `zero_error`; the resource generator's zero is not used to infer that fact. -/
theorem saved_counts_correct (de : DefEnv) (fuel : Nat) (context : Ctx)
    (w nm base rec cb : Nat) (hw : context.lookupVar "wExp" = (w : ℂ))
    (hn : context.lookupVar "numMults" = (nm : ℂ)) :
    savedCounts.Value de fuel context
      (ResourceUsage.reserved (parameters w nm base rec cb) [] cain_target.body) := by
  rw [actual_counts]
  simp [ResourceExpressions.Counts.Value, savedCounts, evalF_mul_any, evalF_var_any,
    evalF_lit_any, hw, hn, Nat.cast_mul]
  constructor <;> ring

def namespaceBase (cb : Nat) : SSAReservation.Register → Nat
  | .c => cb
  | .anc | .m => 0

theorem ssa_conditions (w nm base rec cb : Nat) (r : SSAReservation.Register) :
    SSAReservation.conditions r (parameters w nm base rec cb) [] (namespaceBase cb r)
      cain_target.body := by
  cases r <;>
    simp [cain_target, SSAReservation.conditions, SSAReservation.width,
      SSAReservation.destination, namespaceBase, parameters, ToCirc.recordPitch,
      FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval]

theorem namespace_widths (w nm base rec cb : Nat) :
    (SSAReservation.width .anc cain_target.body).eval (parameters w nm base rec cb) [] =
      3*(nm*w) ∧
    (SSAReservation.width .m cain_target.body).eval (parameters w nm base rec cb) [] =
      6*(nm*w) ∧
    (SSAReservation.width .c cain_target.body).eval (parameters w nm base rec cb) [] = nm*w := by
  simp [cain_target, SSAReservation.width, SSAReservation.destination, parameters,
    ToCirc.recordPitch, FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval]
  omega

/-- Actual printed handles are unique, including across all symbolic loop iterations. -/
theorem written_ssa (w nm base rec cb : Nat) (r : SSAReservation.Register) :
    SSAReservation.Within (namespaceBase cb r)
      ((SSAReservation.width r cain_target.body).eval (parameters w nm base rec cb) [])
      (SSAReservation.writes r (parameters w nm base rec cb) [] cain_target.body) :=
  SSAReservation.conditions_sound r _ _ _ _ (ssa_conditions w nm base rec cb r)

theorem zero_origin_ssa (w nm base rec : Nat) :
    SSAReservation.Verified cain_target.body (parameters w nm base rec 0) [] := by
  refine ⟨rfl, ?_⟩
  intro r
  have h := ssa_conditions w nm base rec 0 r
  have hb : namespaceBase 0 r = 0 := by cases r <;> rfl
  rw [hb] at h
  exact h

theorem joint_nonvacuous : (generated 31 6 2).draft.conditions (parameters 1 2 0 2 4) ∧
    ∀ r, SSAReservation.conditions r (parameters 1 2 0 2 4) [] (namespaceBase 4 r)
      cain_target.body := ⟨nonvacuous, ssa_conditions 1 2 0 2 4⟩

#verify_clean counts_generated
#verify_clean generated_counts_correct
#verify_clean actual_counts
#verify_clean saved_counts_correct
#verify_clean ssa_conditions
#verify_clean namespace_widths
#verify_clean written_ssa
#verify_clean zero_origin_ssa
#verify_clean joint_nonvacuous

end FormalRV.Audit.CompilationApproximation_2026_09_05.GeneratedGuardedReadout
