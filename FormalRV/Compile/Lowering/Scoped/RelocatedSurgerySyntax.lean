import FormalRV.Compile.Lowering.Scoped.RelocatedSurgery

/-!
# Relocated surgery replay versus the decoded action

This module joins relocated surgery replay to the exact action produced by the target decoder at the root
context `CheckedExecution.targetContext` (`decoded`, `atom`, `matched`, `replay`, `decoding`,
`relocated_decoding`, `replay_spine`). Its zero call frame adds syntactic zero offsets, which must not
change the record or operands.
-/

namespace FormalRV.Compile.RelocatedSurgerySyntax

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open TranslationValidation
open GuardedPreparationCursor (Cursor)
open CheckedExecution (targetContext)

def decoded (p : Protocol) : Protocol :=
  ({} : ValidationTraversal.CallFrame).protocol "LogicalAncilla" p

variable {code : CodeBlock}

theorem atom (p : Protocol) (name : p.merged.mname ≠ "LogicalAncilla")
    (h : ExecutionMatch.Atom code decls addressing before (.leaf ctx (.measP source destination))
      (.measurement env p) after) :
    ExecutionMatch.Atom code decls addressing before (.leaf ctx (.measP source destination))
      (.measurement env (decoded p)) after := by
  cases h with
  | measP valid factors fresh =>
      have pair := LocalLowering.framed_final_pair env "LogicalAncilla" p
      rw [← pair]
      apply ExecutionMatch.Atom.measP
      · exact (Protocol.check_iff _ _ _ _).mpr
          (ZeroFrame.valid env "LogicalAncilla" p code decls name
            ((Protocol.check_iff _ _ _ _).mp valid))
      · simpa only [decoded, ValidationTraversal.CallFrame.protocol, ZeroFrame.target]
          using! factors
      · simpa only [decoded, pair] using! fresh

theorem matched (p : Protocol) (name : p.merged.mname ≠ "LogicalAncilla")
    (h : PreparationMatch.Atom code decls before (.leaf ctx (.measP source destination))
      (.measurement env p) after) :
    PreparationMatch.Atom code decls before (.leaf ctx (.measP source destination))
      (.measurement env (decoded p)) after := by
  cases h with
  | ordinary h => exact .ordinary (atom p name h)

def replay (p : Protocol) (name : p.merged.mname ≠ "LogicalAncilla")
    (d : SourceComposition.Derivation code decls gadgets fuel ctx (.measP source destination)
      before [.atom (.measurement env p)] after) :
    SourceComposition.Derivation code decls gadgets fuel ctx (.measP source destination)
      before [.atom (.measurement env (decoded p))] after := by
  cases d with
  | leaf leaf pairs =>
      exact .leaf leaf (pairs.imp (fun _ _ h ↦ matched p name h))

def decoding (p : Protocol) (env : Environment) (gadgets : List Gadget) (fuel budget : Nat)
    (rest : List Prog) (tail : GuardedTargetExecution.Action)
    (continuation : TargetComposition.Derivation gadgets budget fuel (targetContext env) rest tail) :
    TargetComposition.Derivation gadgets (budget + 1) fuel (targetContext env)
      (p.instructions ++ rest) (.seq (.atom (.measurement env (decoded p))) tail) :=
  .protocol p continuation

def relocated_decoding (p : Protocol) (offset : ProgramRelocation.Offsets) (above : Nat)
    (env : Environment) (gadgets : List Gadget) (fuel budget : Nat) (rest : List Prog)
    (tail : GuardedTargetExecution.Action)
    (continuation : TargetComposition.Derivation gadgets budget fuel (targetContext env)
      (rest.map (ProgramRelocation.program offset above)) tail) :
    TargetComposition.Derivation gadgets (budget + 1) fuel (targetContext env)
      ((p.instructions ++ rest).map (ProgramRelocation.program offset above))
      (.seq (.atom (.measurement env (decoded (ProgramRelocation.protocol offset above p))))
        tail) := by
  rw [List.map_append, ProgramRelocation.protocol_instructions]
  exact decoding _ env gadgets fuel budget _ tail continuation

theorem replay_spine (p : Protocol) (name : p.merged.mname ≠ "LogicalAncilla")
    (d : SourceComposition.Derivation code decls gadgets fuel ctx (.measP source destination)
      before [.atom (.measurement env p)] after) :
    Nonempty (SourceComposition.Derivation code decls gadgets fuel ctx (.measP source destination)
      before (DynamicPreparationMatch.spine
        (.seq (.atom (.measurement env (decoded p))) .skip)) after) := by
  exact ⟨replay p name d⟩

#verify_clean atom
#verify_clean matched
#verify_clean replay
#verify_clean decoding
#verify_clean relocated_decoding
#verify_clean replay_spine

end FormalRV.Compile.RelocatedSurgerySyntax
