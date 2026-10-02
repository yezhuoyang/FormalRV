import FormalRV.Compile.TargetBodyProduction
import FormalRV.Compile.DeclaredCallSignature
import FormalRV.Compile.CallSyntaxComparison

/-! Admission of raw recursive QEC syntax. Only a parameter-positive range establishes the
strict decrease needed by a self call. Runtime guards do not, and loop binders cannot shadow
the first parameter. Protocol decoding here does not assert quantum validity. -/
namespace FormalRV.Compile.RankedTargetSyntax

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

def positiveUpper (rank : String) : IdxExpr := .sub (.lit 1) (.sub (.lit 1) (.var rank))

inductive Admitted (name rank family : String) (arity : Nat) : Bool → List Prog → Type where
  | nil : Admitted name rank family arity active []
  | protocol (p : TranslationValidation.Protocol)
      (tail : Admitted name rank family arity active rest) :
      Admitted name rank family arity active (p.instructions ++ rest)
  | primitive (d : PrimitiveSyntaxComparison.Data)
      (tail : Admitted name rank family arity active rest) :
      Admitted name rank family arity active (.stmt d.statement :: rest)
  | preparation (species : FormalRV.QParamPPM.MagicSpecies) (band : Band)
      (tail : Admitted name rank family arity active rest) :
      Admitted name rank family arity active
        (.stmt (.alloc .logical band) :: .stmt (LocalLowering.delivery species band) :: rest)
  | guard (selectors : SelectorSyntaxComparison.Certificate ss ss)
      (body : Admitted name rank family arity active p.spine)
      (tail : Admitted name rank family arity active rest) :
      Admitted name rank family arity active (.guard ss p :: rest)
  | range (fresh : binder ≠ rank) (body : Admitted name rank family arity active p.spine)
      (tail : Admitted name rank family arity active rest) :
      Admitted name rank family arity active (.forRange binder lo hi p :: rest)
  | positive (fresh : binder ≠ rank)
      (lower : FramedOperandNormalization.index lo = .lit 0)
      (upper : FramedOperandNormalization.index hi = positiveUpper rank)
      (body : Admitted name rank family arity true p.spine)
      (tail : Admitted name rank family arity active rest) :
      Admitted name rank family arity active
        (.forRange binder lo hi p :: rest)
  | call (args : List IdxExpr) (bases : CallConvention.Bases) (length : args.length + 1 = arity)
      (tail : Admitted name rank family arity true rest) :
      Admitted name rank family arity true (.call name (CallConvention.actuals
        (.sub (.var rank) (.lit 1) :: args) bases family "LogicalAncilla") :: rest)

def generate (name rank family : String) (arity : Nat) :
    (fuel : Nat) → (active : Bool) → (input : List Prog) →
      Option (Admitted name rank family arity active input)
  | 0, _, _ => none
  | _ + 1, _, [] => some .nil
  | fuel + 1, active, input => do
      match found : TranslationValidation.readPrefix input with
      | some (p, rest) =>
          let tail ← generate name rank family arity fuel active rest
          return (TranslationValidation.readPrefix_sound input p rest found ▸ .protocol p tail)
      | none =>
          match input with
          | .stmt (.alloc .logical band) :: .stmt delivery :: rest =>
              let species ← FlatBodyComparison.preparation band delivery
              let tail ← generate name rank family arity fuel active rest
              return (by rw [species.2.down]; exact .preparation species.1 band tail)
          | .stmt stmt :: rest =>
              let d ← PrimitiveSyntaxComparison.read stmt
              let tail ← generate name rank family arity fuel active rest
              return (by rw [d.equal]; exact .primitive d.data tail)
          | .guard ss p :: rest =>
              let selectors ← SelectorSyntaxComparison.generate ss ss
              let body ← generate name rank family arity fuel active p.spine
              let tail ← generate name rank family arity fuel active rest
              return .guard selectors body tail
          | .forRange binder lo hi p :: rest =>
              if fresh : binder ≠ rank then do
                let tail ← generate name rank family arity fuel active rest
                if lower : FramedOperandNormalization.index lo = .lit 0 then
                  if upper : FramedOperandNormalization.index hi = positiveUpper rank then do
                    let body ← generate name rank family arity fuel true p.spine
                    return .positive fresh lower upper body tail
                  else do
                    let body ← generate name rank family arity fuel active p.spine
                    return .range fresh body tail
                else do
                  let body ← generate name rank family arity fuel active p.spine
                  return .range fresh body tail
              else none
          | .call callee actuals :: rest =>
              let parsed ← CallSyntaxComparison.read actuals
              match arguments : parsed.data.args with
              | [] => none
              | arg :: args =>
                  if same : callee = name then
                    if decreasing : arg = .sub (.var rank) (.lit 1) then
                      if positive : active = true then
                        if data : parsed.data.dataFamily = family then
                          if logical : parsed.data.logicalFamily = "LogicalAncilla" then
                            if length : args.length + 1 = arity then do
                              let tail ← generate name rank family arity fuel true rest
                              return (by
                                rw [same, positive, parsed.equal, CallSyntaxComparison.Data.actuals,
                                  arguments, decreasing, data, logical]
                                exact .call args parsed.data.bases length tail)
                            else none
                          else none
                        else none
                      else none
                    else none
                  else none
          | _ => none

#verify_clean generate

end FormalRV.Compile.RankedTargetSyntax
