import FormalRV.Compile.Register.Cursor.CursorRegisterActions
import FormalRV.Compile.Execution.CanonicalSourceExecution

/-!
# Source factors resolved to cursor observation ports

Independently interpreted source factors resolve to the exact ports used by the generated cursor
observation (`resolved`). Successful source bounds and target grounding are syntactic evidence.
-/

namespace FormalRV.Compile.CursorSourceFactors

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open TranslationValidation (GroundFactor)
open ExecutionMatch (groundSourceFactor)
open CanonicalSourceExecution (Word sourceWord)

theorem resolved (code : CodeBlock) (dataCapacity sourceWidth : Nat)
    (ports : PreparationExecution.Ports) (ctx : Instrument.Context) (f : PFactorS)
    (word : Word) (target : GroundFactor)
    (hs : sourceWord dataCapacity sourceWidth ctx f = some word)
    (ht : groundSourceFactor code ports.addressing ctx f = some target) :
    ∃ (wire : Fin sourceWidth) (port : PreparationOutput.Port),
      word = (f.kind, wire.val) ∧
      PreparationOutput.resolve code dataCapacity ports wire.val = some port ∧
      target = PreparationOutput.factor port f.kind := by
  unfold sourceWord at hs
  unfold groundSourceFactor at ht
  split at ht
  · simp at ht
  · cases he : (ctx.site f.reg f.qubit).toOption with
    | none => simp [he] at hs
    | some index =>
      simp only [he, Option.bind_eq_bind, Option.bind_some] at hs ht
      cases hr : f.reg with
      | q =>
        simp only [hr] at hs ht
        split at hs
        · rename_i hw
          have hb : index < dataCapacity := hw.2 trivial
          cases Option.some.inj hs
          cases Option.some.inj ht
          exact ⟨⟨index, hw.1⟩, (ports.addressing.dataFamily, index / code.k, index % code.k),
            rfl, PreparationOutput.resolve_data code dataCapacity ports index hb, rfl⟩
        · simp at hs
      | anc =>
        simp only [hr] at hs ht
        split at hs
        · rename_i hw
          cases Option.some.inj hs
          cases hp : ports.addressing.ancilla index with
          | none => simp [hp] at ht
          | some port =>
            simp only [hp, Option.bind_some] at ht
            split at ht
            · cases Option.some.inj ht
              exact ⟨⟨dataCapacity + index, hw.1⟩, port, rfl,
                (PreparationOutput.resolve_ancilla code dataCapacity ports index).trans hp, rfl⟩
            · simp at ht
        · simp at hs

#verify_clean resolved

end FormalRV.Compile.CursorSourceFactors
