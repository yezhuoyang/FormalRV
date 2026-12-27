import FormalRV.QParamSpecPPM.Resources.ResourceUsage

/-!
# Reservation-only fold of the resource semantics

This module gives `fold`, a reservation-only fold for the resource semantics. Reserving all branches does
not depend on an execution's outcome choices, so the recursive computation need not accumulate
choice-path functions; loops keep their actual evaluated binders and execution order. The results are
`costAt_eq_fold`, `reserved_eq` and `execution_le_fold`, and `recordWidth` with `mWidth_eval_eq` for the
record width.

## Scope

The equivalence covers every AST constructor, including the zero-cost treatment of unsupported
instructions. Admission through `ResourceUsage.supported` is separate; this optimization does not assign
a supported resource meaning to a refused instruction.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ReservedCostFold

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.ResourceUsage

/-- The reservation counter with no outcome-choice argument or growing choice-path closures. -/
def fold (env : VarEnv) (ae : ArrEnv) : QParamPPMAST → ResourceUsage.Cost
  | .meas _ _ | .measP _ _ => ⟨1, 0, 0⟩
  | .frameP _ => ⟨0, 1, 0⟩
  | .prepMagic sp _ => ⟨0, 0, if sp == .tState then 1 else 0⟩
  | .prepAutoCcz _ => {}
  | .app a b | .ite _ a b => (fold env ae a).add (fold env ae b)
  | .cond _ b | .embed _ b => fold env ae b
  | .condNot _ b => fold env ae b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      ResourceUsage.Cost.sum ((List.range (hi.eval env ae - lo.eval env ae)).map fun k ↦
        fold ((v, lo.eval env ae + k) :: env) ae b)
  | .forRangeDown v hi b =>
      ResourceUsage.Cost.sum ((List.range (hi.eval env ae)).reverse.map fun k ↦
        fold ((v, k) :: env) ae b)
  | .nop | .gate _ | .rot _ | .frameC _ | .ppmRot .. | .call .. | .parityC .. => {}

/-- Every outcome-choice function yields the same reservation-only structural fold. -/
theorem costAt_eq_fold (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (choose : List Nat → Bool) : costAt true choose env ae p = fold env ae p := by
  induction p generalizing env choose with
  | app a b iha ihb => exact congrArg₂ ResourceUsage.Cost.add (iha env _) (ihb env _)
  | cond c p ih => simpa only [costAt, fold, Bool.true_or, ite_true] using! ih env _
  | condNot c p ih => simpa only [costAt, fold, Bool.true_or, ite_true] using! ih env _
  | embed off p ih => exact ih env choose
  | ite c a b iha ihb => exact congrArg₂ ResourceUsage.Cost.add (iha env _) (ihb env _)
  | forRange v lo hi p ih | forRangeH v lo hi p ih =>
      simp only [costAt, fold]
      congr 1
      apply List.map_congr_left
      intro k hk
      exact ih _ _
  | forRangeDown v hi p ih =>
      simp only [costAt, fold]
      congr 1
      apply List.map_congr_left
      intro k hk
      exact ih _ _
  | _ => rfl

/-- Rewrite the actual reservation semantics before reducing a concrete compiled AST. -/
theorem reserved_eq (env : VarEnv) (ae : ArrEnv) (p : QParamPPMAST) :
    reserved env ae p = fold env ae p := costAt_eq_fold p env ae (fun _ ↦ false)

/-- The optimized counter retains the existing bound on every selected execution. -/
theorem execution_le_fold (p : QParamPPMAST) (env : VarEnv) (ae : ArrEnv)
    (choose : List Nat → Bool) : (costAt false choose env ae p).LE (fold env ae p) := by
  rw [← reserved_eq]
  exact execution_le_reserved p env ae choose

/-- Evaluate nonloop record-width arithmetic directly. Loop cases retain the existing
symbolic allocation ceiling, including its binder-dependent `recordPitch` calculation. -/
def recordWidth (env : VarEnv) (ae : ArrEnv) : QParamPPMAST → Nat
  | .measP _ dst => match dst.reg with | .m => 1 | .c => 0
  -- as `ToCirc.mWidth`: each prepared site's reset takes one slot (`|CCZ>` 3, `|AutoCCZ>` 9)
  | .prepMagic sp _ => if sp == .cczState then 3 else 1
  | .prepAutoCcz _ => 9
  -- a record parity's destination takes one fresh record, as a measurement's does
  | .parityC _ _ _ _ dst => match dst.reg with | .m => 1 | .c => 0
  | .app a b | .ite _ a b => recordWidth env ae a + recordWidth env ae b
  | .cond _ b | .embed _ b => recordWidth env ae b
  | .condNot _ b => recordWidth env ae b
  | .forRange v lo hi b => (ToCirc.mWidth (.forRange v lo hi b)).eval env ae
  | .forRangeH v lo hi b => (ToCirc.mWidth (.forRangeH v lo hi b)).eval env ae
  | .forRangeDown v hi b => (ToCirc.mWidth (.forRangeDown v hi b)).eval env ae
  | .nop | .gate _ | .rot _ | .frameC _ | .ppmRot .. | .call .. | .meas .. | .frameP _ => 0

/-- The direct evaluator is the original record width at the same parameter environment. -/
theorem mWidth_eval_eq (env : VarEnv) (ae : ArrEnv) (p : QParamPPMAST) :
    (ToCirc.mWidth p).eval env ae = recordWidth env ae p := by
  induction p with
  | app a b iha ihb => exact congrArg₂ Nat.add iha ihb
  | ite c a b iha ihb => exact congrArg₂ Nat.add iha ihb
  | cond c p ih | embed off p ih => exact ih
  | condNot c p ih => exact ih
  | prepMagic sp a => cases sp <;> rfl
  | measP ps dst =>
      cases hr : dst.reg <;> simp only [ToCirc.mWidth, recordWidth, hr, nexpr_eval]
  | parityC v n s q dst =>
      cases hr : dst.reg <;> simp only [ToCirc.mWidth, recordWidth, hr, nexpr_eval]
  | _ => rfl

#verify_clean costAt_eq_fold
#verify_clean reserved_eq
#verify_clean execution_le_fold
#verify_clean mWidth_eval_eq

end FormalRV.QParamSpecPPM.ReservedCostFold
