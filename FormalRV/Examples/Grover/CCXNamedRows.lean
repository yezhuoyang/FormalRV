import FormalRV.Examples.Grover.CCXCompact
import FormalRV.Examples.Grover.CCXLayoutParameters
import FormalRV.QParamSpecPPM.AllocatorTransport.NamedTAllocation

set_option autoImplicit false

namespace FormalRV.Examples.Grover.CCXNamedSyntax

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation

abbrev Row := RotSym × Nat × Nat

def row (S R : Nat → GExpr) (x : Row) : List QParamPPMAST :=
  let m := 2 * (x.2.2 / 3)
  match PrimitiveRotation.depth x.1 with
  | 1 => [.frameP x.1.axis]
  | 2 => NamedQuarterAllocation.instructions (S x.2.1) (R m) (R (m+1)) x.1
  | 3 => NamedTAllocation.instructions (S x.2.1) (S (x.2.1+1)) (S (x.2.1+2))
      (R m) (R (m+1)) (R (m+2)) (R (m+3)) (R (m+4)) (R (m+5)) x.1
  | _ => []

def instructions (S R : Nat → GExpr) (a b t : GExpr) : List QParamPPMAST :=
  (CCXCompact.layout a b t).flatMap (row S R)

end FormalRV.Examples.Grover.CCXNamedSyntax
