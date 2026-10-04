import FormalRV.Compile.Lowering.Calls.CallArgumentNormalization

/-! A finite comparison for the published call syntax. Only numeric positions are normalized;
the last two actuals must already be literal family identifiers. -/
namespace FormalRV.Compile.CallSyntaxComparison

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

structure Data where
  args : List IdxExpr
  bases : CallConvention.Bases
  dataFamily : String
  logicalFamily : String

def Data.actuals (d : Data) : List IdxExpr :=
  CallConvention.actuals d.args d.bases d.dataFamily d.logicalFamily

def Data.normal (d : Data) : List IdxExpr :=
  CallConvention.actuals (d.args.map FramedOperandNormalization.index)
    (CallArgumentNormalization.bases d.bases) d.dataFamily d.logicalFamily

structure Parsed (input : List IdxExpr) where
  data : Data
  equal : input = data.actuals

def read (input : List IdxExpr) : Option (Parsed input) :=
  let arity := input.length - 7
  match found : input.drop arity with
  | [database, physical, logical, syndrome, record, .var df, .var lf] =>
      some ⟨⟨input.take arity, ⟨database, physical, logical, syndrome, record⟩, df, lf⟩, by
        have reconstructed := (List.take_append_drop arity input).symm
        rw [found] at reconstructed
        simpa only [Data.actuals, CallConvention.actuals, CallConvention.Bases.indices,
          List.append_assoc, List.cons_append, List.nil_append] using reconstructed⟩
  | _ => none

structure Certificate (left right : List IdxExpr) where
  first : Parsed left
  second : Parsed right
  normal : first.data.normal = second.data.normal

def generate (left right : List IdxExpr) : Option (Certificate left right) := do
  let first ← read left
  let second ← read right
  if equal : first.data.normal = second.data.normal then return ⟨first, second, equal⟩
  else none

theorem Certificate.called (c : Certificate left right) (gadgets : List Gadget)
    (ctx : TargetExecution.Context) (name : String) :
    TargetExecution.called gadgets ctx name left = TargetExecution.called gadgets ctx name right :=
  by
    apply (congrArg (TargetExecution.called gadgets ctx name) c.first.equal).trans
    apply Eq.trans _ (congrArg (TargetExecution.called gadgets ctx name) c.second.equal.symm)
    exact (CallArgumentNormalization.called gadgets ctx name c.first.data.args
      c.first.data.bases c.first.data.dataFamily c.first.data.logicalFamily).symm.trans
      ((congrArg (TargetExecution.called gadgets ctx name) c.normal).trans
        (CallArgumentNormalization.called gadgets ctx name c.second.data.args
          c.second.data.bases c.second.data.dataFamily c.second.data.logicalFamily))

#verify_clean read
#verify_clean generate
#verify_clean Certificate.called

end FormalRV.Compile.CallSyntaxComparison
