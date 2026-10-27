import FormalRV.Compile.Lowering.Calls.CallAtomicCorrespondence
import FormalRV.Compile.Lowering.Scoped.Call.CallSurgeryCorrespondence

/-!
# Framed decoding of scoped leaf emission

This module constructs framed decoding and replay correspondence from actual scoped leaf emission: `construct`
builds a `Certificate` for operands that are call-`Local`, with `reflexive` giving the atom compatibility. No
target-decoder success or semantic compatibility proof is supplied by the caller.
-/

namespace FormalRV.Compile.ScopedLeafFraming

open FormalRV.QParamQEC.Syntax
open TranslationValidation (Environment)
open LocalLowering (Config State Op)
open CallAtomicCorrespondence (context)

def Local (above : Nat) : Op → Prop
  | .prepare _ _ => True
  | .measure target _ _ | .frame target | .conditional _ target =>
      CallLocalOperands.Local above target
  | .rotation spec => CallLocalOperands.Local above spec.raxis

instance (above : Nat) (op : Op) : Decidable (Local above op) := by
  cases op <;> unfold Local <;> infer_instance

theorem reflexive (code : CodeBlock) (decls : List (String × String × Nat))
    (action : TargetExecution.Action) : TargetReplayTransport.AtomCompatible code decls
      action action := by
  cases action <;> simp [TargetReplayTransport.AtomCompatible]

structure Certificate (cfg : Config) (state : State) (op : Op)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) (decls : List (String × String × Nat)) where
  action : TargetExecution.Action
  decoding : TargetComposition.Derivation gadgets 2 fuel (context env offset)
    (ScopedLeafEmission.instructions cfg state op) (.seq (.atom action) .skip)
  compatible : TargetReplayTransport.AtomCompatible cfg.code decls
    (ScopedLeafSyntax.action cfg state offset above env op) action

def construct (cfg : Config) (state : State) (op : Op)
    (plain : ScopedSequenceRecords.Plain op) (held : Local above op)
    (name : cfg.dataFamily ++ "Merged" ++ toString state.serial ≠ "LogicalAncilla")
    (offset : ProgramRelocation.Offsets) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) (decls : List (String × String × Nat)) :
    Certificate cfg state op offset above env gadgets fuel decls := by
  cases op with
  | prepare species index =>
      refine ⟨ScopedLeafSyntax.action cfg state offset above env (.prepare species index),
        .preparation ?_ .nil, reflexive _ _ _⟩
      rw [← CallAtomicCorrespondence.preparation env offset above species
        (LocalLowering.preparationBand state species)]
      exact ScopedLeafSyntax.preparation cfg state offset above env species index
  | frame target =>
      refine ⟨ScopedLeafSyntax.action cfg state offset above env (.frame target),
        .primitive (.frame _) ?_ .nil, reflexive _ _ _⟩
      rw [← CallAtomicCorrespondence.frame env offset above target held]
      exact ScopedLeafSyntax.frame cfg state offset above env target
  | rotation spec =>
      refine ⟨ScopedLeafSyntax.action cfg state offset above env (.rotation spec),
        .primitive (.rotation _) ?_ .nil, reflexive _ _ _⟩
      rw [← CallAtomicCorrespondence.rotation env offset above
        (LocalLowering.rotationSpec cfg state spec) held]
      exact ScopedLeafSyntax.rotation_atomic cfg state offset above env spec
  | measure target reg index =>
      refine ⟨.measurement env ((context env offset).frame.protocol "LogicalAncilla"
        (ScopedLeafEmission.protocol cfg state target)),
        .protocol (ScopedLeafEmission.protocol cfg state target) .nil, ?_⟩
      exact CallSurgeryCorrespondence.compatible cfg.code target (LocalLowering.typeName target)
        (cfg.dataFamily ++ "Merged" ++ toString state.serial) state.physical state.syndrome
        state.record (LogicalRelocation.width cfg.code target) offset above env decls held name
  | conditional band target => exact False.elim plain

#verify_clean reflexive
#verify_clean construct

end FormalRV.Compile.ScopedLeafFraming
