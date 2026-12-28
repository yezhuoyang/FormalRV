import FormalRV.Compile.Lowering.Resources.ResourceFrame
import FormalRV.Compile.Execution.ExecutionMatch

/-!
# Prepared-port moves preserve source operand matching

This module proves that moving prepared logical ports preserves the independent source interpreter's
operand matching. `addressing` applies a call frame to one family's addressing, and `factor`,
`source` and `matching` lift it through operand matching. Data addressing and placement remain
fixed, and invalid or missing source ports remain errors. This is uniform in the scalar and
placement context.
-/

namespace FormalRV.Compile.SourceResourceFrame

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation ValidationTraversal ExecutionMatch

def addressing (frame : CallFrame) (family : String) (a : Addressing) : Addressing :=
  { a with ancilla := fun i ↦ (a.ancilla i).map (ResourceFrame.port frame.logical family) }

theorem factor (code : CodeBlock) (a : Addressing) (ctx : Instrument.Context)
    (frame : CallFrame) (family : String) (f : PFactorS) (dataName : a.dataFamily ≠ family) :
    groundSourceFactor code (addressing frame family a) ctx f =
      (groundSourceFactor code a ctx f).map (ResourceFrame.factor frame.logical family) := by
  unfold groundSourceFactor
  by_cases zero : code.k = 0
  · simp [zero]
  simp only [zero, ↓reduceIte]
  cases site : (ctx.site f.reg f.qubit).toOption with
  | none => simp
  | some wire =>
      cases reg : f.reg with
      | q => simp [addressing, ResourceFrame.factor, ResourceFrame.parent, dataName]
      | anc =>
          cases port : a.ancilla wire with
          | none => simp [addressing, port]
          | some p =>
              rcases p with ⟨fam, block, logical⟩
              simp [addressing, port, ResourceFrame.port, ResourceFrame.factor]

theorem source (code : CodeBlock) (a : Addressing) (ctx : Instrument.Context)
    (frame : CallFrame) (family : String) (fs : List PFactorS) (dataName : a.dataFamily ≠ family) :
    groundSource code (addressing frame family a) ctx fs =
      (groundSource code a ctx fs).map (List.map (ResourceFrame.factor frame.logical family)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [groundSource, List.mapM_cons] at ih ⊢
      rw [factor code a ctx frame family f dataName, ih]
      cases head : groundSourceFactor code a ctx f <;>
        cases tail : List.mapM (groundSourceFactor code a ctx) fs <;> rfl

theorem matching (code : CodeBlock) (a : Addressing) (ctx : Instrument.Context)
    (env : Environment) (frame : CallFrame) (family : String)
    (fs : List PFactorS) (target : LTarget) (dataName : a.dataFamily ≠ family)
    (matched : groundSource code a ctx fs = some (groundTarget env target)) :
    groundSource code (addressing frame family a) ctx fs =
      some (groundTarget (ResourceFrame.environment frame family env)
        (frame.target family target)) := by
  rw [source code a ctx frame family fs dataName, matched, Option.map_some,
    ResourceFrame.ground_target]

#verify_clean factor
#verify_clean source
#verify_clean matching

end FormalRV.Compile.SourceResourceFrame
