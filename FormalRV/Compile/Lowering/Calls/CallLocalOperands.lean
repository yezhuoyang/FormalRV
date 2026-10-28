import FormalRV.Compile.Lowering.Resources.ProgramRelocation
import FormalRV.Compile.Lowering.Walk.ZeroFrame

/-!
# Call-local logical-ancilla operands

This module defines `Local`, with the executable `check` and `check_iff`: a callee frame may shift a
logical-ancilla operand exactly when lexical relocation marks it local. `factor`, `target`, `parents` and
`logical` show that grounding a relocated operand under the call frame `frame` retains the complete logical
operand metadata.
-/

namespace FormalRV.Compile.CallLocalOperands

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation ValidationTraversal

def Local (above : Nat) (target : LTarget) : Prop :=
  ∀ f ∈ target, f.lfam = "LogicalAncilla" → above < f.boundDepth

instance (above : Nat) (target : LTarget) : Decidable (Local above target) := by
  unfold Local
  infer_instance

def check (above : Nat) (target : LTarget) : Bool := decide (Local above target)

theorem check_iff : check above target = true ↔ Local above target := decide_eq_true_iff

def frame (env : Environment) (offset : ProgramRelocation.Offsets) : CallFrame :=
  ⟨env.eval offset.physical, env.eval offset.logical, env.eval offset.syndrome,
    env.eval offset.record⟩

theorem factor (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (f : LFactor) (held : f.lfam = "LogicalAncilla" → above < f.boundDepth) :
    groundFactor env (LogicalRelocation.factor offset.logical above f) =
      groundFactor env ((frame env offset).factor "LogicalAncilla" f) := by
  by_cases family : f.lfam = "LogicalAncilla"
  · simp [LogicalRelocation.factor, CallFrame.factor, family, held family, groundFactor,
      frame, Environment.eval, nexpr_eval]
  · simp [LogicalRelocation.factor, CallFrame.factor, family]

theorem target (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (fs : LTarget) (held : Local above fs) :
    groundTarget env (LogicalRelocation.target offset.logical above fs) =
      groundTarget env ((frame env offset).target "LogicalAncilla" fs) := by
  simp only [groundTarget, LogicalRelocation.target, CallFrame.target, List.map_map,
    Function.comp_def]
  exact List.map_congr_left (fun f member ↦ factor env offset above f (held f member))

theorem parents (env : Environment) (offset : ProgramRelocation.Offsets) (above : Nat)
    (fs : LTarget) (held : Local above fs) :
    TranslationValidation.parents env (LogicalRelocation.target offset.logical above fs) =
      TranslationValidation.parents env ((frame env offset).target "LogicalAncilla" fs) := by
  unfold TranslationValidation.parents
  apply congrArg List.eraseDups
  simp only [LogicalRelocation.target, CallFrame.target, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro f member
  exact congrArg (fun g : GroundFactor ↦ (g.1, g.2.1))
    (factor env offset above f (held f member))

theorem logical (env : Environment) (offset : ProgramRelocation.Offsets) (above k : Nat)
    (fs : LTarget) :
    (∀ f ∈ LogicalRelocation.target offset.logical above fs, env.eval f.logical < k) ↔
      ∀ f ∈ (frame env offset).target "LogicalAncilla" fs, env.eval f.logical < k := by
  have same (f : LFactor) : ((frame env offset).factor "LogicalAncilla" f).logical = f.logical := by
    unfold CallFrame.factor
    split <;> rfl
  simp only [LogicalRelocation.target, CallFrame.target, List.forall_mem_map,
    (LogicalRelocation.metadata offset.logical above _).1, same]

#verify_clean check_iff
#verify_clean factor
#verify_clean target
#verify_clean parents
#verify_clean logical

end FormalRV.Compile.CallLocalOperands
