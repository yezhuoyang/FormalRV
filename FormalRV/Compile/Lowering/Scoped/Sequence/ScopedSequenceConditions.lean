import FormalRV.Compile.Lowering.Scoped.Leaf.ScopedLeafReplay

/-!
# Local instruction conditions of scoped sequences

This module defines `Lowered.Conditions`, the local instruction conditions on a scoped sequence
lowering that the scoped sequence replay interfaces share.
-/

namespace FormalRV.Compile.ScopedSequenceRecords

open TranslationValidation (Environment)

def Lowered.Conditions (d : Lowered cfg depth before source output) (env : Environment)
    (offset : ProgramRelocation.Offsets) (above : Nat)
    (decls : List (String × String × Nat)) : Prop :=
  match d with
  | .nop _ | .conditional _ => True
  | .familyConditional scope _ => SymbolicSelectorRange.Holds env scope
  | .leaf result _ => ScopedLeafReplay.Conditions cfg env offset above decls result.op
  | .seq a b => a.Conditions env offset above decls ∧ b.Conditions env offset above decls

end FormalRV.Compile.ScopedSequenceRecords
