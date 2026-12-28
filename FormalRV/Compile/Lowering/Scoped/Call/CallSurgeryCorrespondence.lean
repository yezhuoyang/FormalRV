import FormalRV.Compile.Lowering.Calls.CallLocalOperands
import FormalRV.Compile.Lowering.Scoped.TargetReplayTransport

/-!
# Surgery correspondence between symbolic relocation and a call frame

This module proves a generic canonical surgery correspondence between symbolic relocation and a
resolved call frame: `symbolic` and `concrete` give the two forms, and `operands`, `validity` and
`compatible` show that they agree. The code, operands, parameter environment and four offsets are
arbitrary.
-/

namespace FormalRV.Compile.CallSurgeryCorrespondence

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation ValidationTraversal

variable (code : CodeBlock) (fs : LTarget) (typeName blockName : String)
  (physical syndrome record parentWidth : IdxExpr) (offset : ProgramRelocation.Offsets)
  (above : Nat) (env : Environment)

def symbolic : Protocol := ({} : CallFrame).protocol "LogicalAncilla"
  (ProgramRelocation.protocol offset above
    (SurgeryEmission.emit code fs typeName blockName physical syndrome record parentWidth))

def concrete : Protocol := (CallLocalOperands.frame env offset).protocol "LogicalAncilla"
  (SurgeryEmission.emit code fs typeName blockName physical syndrome record parentWidth)

theorem operands (held : CallLocalOperands.Local above fs) :
    groundTarget env (symbolic code fs typeName blockName physical syndrome record parentWidth
      offset above).target =
      groundTarget env (concrete code fs typeName blockName physical syndrome record parentWidth
        offset env).target := by
  exact (ZeroFrame.target env "LogicalAncilla" _).trans
    (CallLocalOperands.target env offset above fs held)

theorem validity (decls : List (String × String × Nat))
    (held : CallLocalOperands.Local above fs) (name : blockName ≠ "LogicalAncilla") :
    (symbolic code fs typeName blockName physical syndrome record parentWidth offset above).Valid
      code decls env ↔
    (concrete code fs typeName blockName physical syndrome record parentWidth offset env).Valid
      code decls env := by
  have ground := CallLocalOperands.target env offset above fs held
  have parents := CallLocalOperands.parents env offset above fs held
  have logical := CallLocalOperands.logical env offset above code.k fs
  simp only [Protocol.Valid, symbolic, concrete, CallFrame.protocol, ProgramRelocation.protocol,
    ProgramRelocation.merged, ProgramRelocation.extraction, ProgramRelocation.splitting,
    SurgeryEmission.emit]
  simp only [ZeroFrame.target, ZeroFrame.parent, ZeroFrame.logical, ground, parents, logical]
  simp [CallFrame.target, LogicalRelocation.target, CallFrame.address, name, CallFrame.classical,
    offsetBand, ProgramRelocation.band, ProgramRelocation.Offsets.classical,
    CallLocalOperands.frame, SurgeryEmission.span, Band.at, Environment.eval, nexpr_eval,
    Nat.add_assoc]

theorem compatible (decls : List (String × String × Nat))
    (held : CallLocalOperands.Local above fs) (name : blockName ≠ "LogicalAncilla") :
    TargetReplayTransport.AtomCompatible code decls
      (.measurement env
        (symbolic code fs typeName blockName physical syndrome record parentWidth offset above))
      (.measurement env
        (concrete code fs typeName blockName physical syndrome record parentWidth offset env)) := by
  refine ⟨?_, operands code fs typeName blockName physical syndrome record parentWidth offset above
    env held, ?_, ?_⟩
  · apply decide_eq_decide.mpr
    exact validity code fs typeName blockName physical syndrome record parentWidth offset above env
      decls held name
  · simp [ExecutionMatch.finalPair, symbolic, concrete, ProgramRelocation.protocol,
      ProgramRelocation.merged, CallFrame.protocol, CallLocalOperands.frame, offsetBand,
      ProgramRelocation.band, SurgeryEmission.emit, SurgeryEmission.span, Band.at, Environment.eval,
      nexpr_eval]
  · simp [TargetReplayTransport.footprint, symbolic, concrete, ProgramRelocation.protocol,
      ProgramRelocation.merged, ProgramRelocation.extraction, CallFrame.protocol,
      CallLocalOperands.frame, offsetBand, ProgramRelocation.band, SurgeryEmission.emit,
      SurgeryEmission.span, Band.at,
      Environment.eval, nexpr_eval, ProgramRelocation.Offsets.classical, CallFrame.classical,
      Nat.add_assoc]

#verify_clean operands
#verify_clean validity
#verify_clean compatible

end FormalRV.Compile.CallSurgeryCorrespondence
