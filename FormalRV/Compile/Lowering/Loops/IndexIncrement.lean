import FormalRV.Compile.Lowering.Records.SymbolicLoopAffine

/-! Recover the resource increment in an emitted cursor expression. Acceptance proves an
additive identity over naturals; subtraction is never cancelled without such an identity. -/
namespace FormalRV.Compile.IndexIncrement

open FormalRV.QEC.Parametric (IdxExpr)

structure Certificate (before after : IdxExpr) where
  amount : IdxExpr
  exact : ∀ vars tables, after.eval vars tables = before.eval vars tables + amount.eval vars tables

def generate (before after : IdxExpr) : Option (Certificate before after) :=
  if same : SymbolicLoopAffine.normal after = SymbolicLoopAffine.normal before then
    some ⟨.lit 0, by
      intro vars tables
      have equal := congrArg (fun e ↦ e.eval vars tables) same
      simpa only [SymbolicLoopAffine.normal_eval, nexpr_eval, Nat.add_zero] using equal⟩
  else match after with
  | .add left right => do
      let earlier ← generate before left
      return ⟨.add earlier.amount right, by
        intro vars tables
        simp only [nexpr_eval, earlier.exact, Nat.add_assoc]⟩
  | _ => none

#verify_clean generate

end FormalRV.Compile.IndexIncrement
