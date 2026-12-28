import FormalRV.Compile.Lowering.Calls.FramedOperandNormalization
import FormalRV.Compile.SyntaxComparison.TargetReplayEquivalence

/-!
# Syntax comparison of frame updates and symbolic rotations

This module compares frame updates, decoded conditional frames and symbolic rotations at syntax
level. Each primitive is read into `Data` (`read`, `Read`), normalized by `Data.normal` with
`Data.normal_action`, and `generate` returns a `Certificate` whose `Certificate.actions` gives equal
target actions. Every interpreted field is retained; only arithmetic and lexical depth are
normalized.
-/

namespace FormalRV.Compile.PrimitiveSyntaxComparison

open FormalRV.QParamQEC.Syntax
open TranslationValidation ValidationTraversal
open FramedOperandNormalization (index band target)

inductive Data where
  | frame (factors : LTarget)
  | conditional (pair : Band) (depth : Nat) (factors : LTarget)
  | rotation (spec : PpmRotSpec)
  deriving DecidableEq

def Data.statement : Data → Stmt
  | .frame factors => .frame factors
  | .conditional pair depth factors => .condFrame [.bits .cRec pair depth] factors
  | .rotation spec => .ppmRot spec

def Data.normal : Data → Data
  | .frame factors => .frame (target factors)
  | .conditional pair _ factors => .conditional (band pair) 0 (target factors)
  | .rotation spec => .rotation { spec with
      raxis := target spec.raxis, rexp := index spec.rexp, rmagic := index spec.rmagic
      ranc := band spec.ranc, rbits := band spec.rbits, rrounds := index spec.rrounds }

def Data.action (ctx : TargetExecution.Context) : Data → TargetExecution.Action
  | .frame factors => .frame (ctx.target factors)
  | .conditional pair _ factors =>
      .conditional ((offsetBand ctx.frame.record pair).at ctx.environment) (ctx.target factors)
  | .rotation spec => .rotation {
      negative := spec.rneg, exponent := ctx.environment.eval spec.rexp
      magic := ctx.environment.eval spec.rmagic
      ancilla := (offsetBand ctx.frame.physical spec.ranc).at ctx.environment
      records := (offsetBand ctx.frame.record spec.rbits).at ctx.environment
      rounds := ctx.environment.eval spec.rrounds, commuting := spec.rcommuting
      factors := ctx.target spec.raxis }

theorem Data.normal_action (d : Data) (ctx : TargetExecution.Context) :
    d.normal.action ctx = d.action ctx := by
  cases d <;> simp [Data.normal, Data.action, TargetExecution.Context.target,
    FramedOperandNormalization.ground_target, FramedOperandNormalization.band_at,
    FramedOperandNormalization.index_eval]

theorem Data.kind (d : Data) : TargetComposition.Primitive d.statement := by
  cases d
  · exact .frame _
  · exact .conditional _ _
  · exact .rotation _

theorem Data.decoded (d : Data) (ctx : TargetExecution.Context) :
    GuardedTargetExecution.atomic ctx [.stmt d.statement] = .ok (.atom (d.action ctx)) := by
  cases d <;> rfl

structure Read (s : Stmt) where
  data : Data
  equal : s = data.statement

def read : (s : Stmt) → Option (Read s)
  | .frame factors => some ⟨.frame factors, rfl⟩
  | .condFrame [.bits .cRec pair depth] factors => some ⟨.conditional pair depth factors, rfl⟩
  | .ppmRot spec => some ⟨.rotation spec, rfl⟩
  | _ => none

structure Certificate (a b : Stmt) where
  left : Read a
  right : Read b
  normal : left.data.normal = right.data.normal

def generate (a b : Stmt) : Option (Certificate a b) := do
  let left ← read a
  let right ← read b
  if normal : left.data.normal = right.data.normal then return ⟨left, right, normal⟩
  else none

theorem Certificate.actions (c : Certificate a b) (ctx : TargetExecution.Context) :
    c.left.data.action ctx = c.right.data.action ctx :=
  (c.left.data.normal_action ctx).symm.trans
    ((congrArg (fun d ↦ d.action ctx) c.normal).trans (c.right.data.normal_action ctx))

#verify_clean Data.normal_action
#verify_clean Data.kind
#verify_clean Data.decoded
#verify_clean read
#verify_clean generate
#verify_clean Certificate.actions

end FormalRV.Compile.PrimitiveSyntaxComparison
