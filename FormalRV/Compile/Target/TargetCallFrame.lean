import FormalRV.Compile.Execution.TargetExecution
import FormalRV.Compile.Validation.FrameComposition

/-!
# Outer allocation frames commute with target call resolution

This module proves that adding an outer virtual allocation frame (`reframe`) commutes with the actual
target call resolver (`called`, `resolved`). Scalar actuals and hidden bases are still evaluated in the
caller before binding formals. This equality is about contexts, not equality of differently framed raw
protocol syntax.
-/

namespace FormalRV.Compile.TargetCallFrame

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open ValidationTraversal (CallFrame)
open TargetExecution (Context)

def reframe (outer : CallFrame) (ctx : Context) : Context :=
  { ctx with frame := FrameComposition.combine outer ctx.frame }

private theorem map_bind (x : Except ε α) (f : α → Except ε β) (g : β → γ) :
    (x.bind f).map g = x.bind (fun a ↦ (f a).map g) := by
  cases x <;> rfl

theorem called (gadgets : List Gadget) (ctx : Context) (name : String) (args : List IdxExpr)
    (outer : CallFrame) :
    TargetExecution.called gadgets (reframe outer ctx) name args =
      (TargetExecution.called gadgets ctx name args).map
        (fun (inside, gadget) ↦ (reframe outer inside, gadget)) := by
  unfold TargetExecution.called reframe
  simp only [Bind.bind, Pure.pure, Except.pure]
  split
  · simp only [map_bind]
    congr 1
    funext validArity
    congr 1
    funext scalarNames
    congr 1
    funext validHidden
    split
    · simp only [map_bind]
      congr 1
      funext validFamilies
      split
      · simp only [map_bind]
        congr 1
        funext validActuals
        simp [Except.map, FrameComposition.combine, Nat.add_assoc]
      · rfl
    · rfl
  · rfl

theorem resolved (gadgets : List Gadget) (ctx inside : Context) (name : String)
    (args : List IdxExpr) (gadget : Gadget)
    (accepted : TargetExecution.called gadgets ctx name args = .ok (inside, gadget))
    (outer : CallFrame) :
    TargetExecution.called gadgets (reframe outer ctx) name args =
      .ok (reframe outer inside, gadget) := by
  rw [called, accepted]
  rfl

#verify_clean called
#verify_clean resolved

end FormalRV.Compile.TargetCallFrame
