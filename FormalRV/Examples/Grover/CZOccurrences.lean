import FormalRV.Examples.Grover.CZAllocated
import FormalRV.Examples.Grover.CCXLayoutParameters

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.Grover.CZOccurrences

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation

def block (diffusion central : Bool) : QParamPPMAST :=
  if central then CCXLayout.central diffusion else CCXLayout.small diffusion

def a (central : Bool) : GExpr :=
  if central then .sub (.add (.var "anc") (.var "n")) (.lit 3) else .lit 0
def b (central : Bool) : GExpr :=
  if central then .sub (.var "n") (.lit 1) else .lit 1

def site (diffusion central : Bool) (i : Nat) : GExpr :=
  (CCXLayout.preparations (block diffusion central)).getD i (.lit 0)

theorem pin (diffusion central : Bool) : CZLayout.pieces (block diffusion central) =
    NamedQuarterAllocation.instructions (site diffusion central 0) (.lit 0) (.lit 1) (CZLocal.r0 (a central)) ++
    NamedQuarterAllocation.instructions (site diffusion central 1) (.lit 2) (.lit 3) (CZLocal.r1 (b central)) ++
    NamedQuarterAllocation.instructions (site diffusion central 2) (.lit 4) (.lit 5) (CZLocal.r2 (a central) (b central)) := by
  cases diffusion <;> cases central <;> decide

theorem site1 (diffusion central : Bool) :
    site diffusion central 1 = .add (site diffusion central 0) (.lit 1) := by
  cases diffusion <;> cases central <;> decide

theorem site2 (diffusion central : Bool) :
    site diffusion central 2 = .add (.add (site diffusion central 0) (.lit 1)) (.lit 1) := by
  cases diffusion <;> cases central <;> decide

theorem allocated (cfg : Placement) (st : Cursor) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (diffusion central : Bool) :
    AllocatedAs cfg st (NamedCXAllocation.after cfg st (.lit 0) (.lit 1) (.lit 2) (.lit 3) (.lit 4) (.lit 5))
      ae dim env (block diffusion central)
      (CZCompiled.threeCommand cfg st env ae dim (site diffusion central 0) (a central) (b central)) := by
  apply AllocatedAs.of_appPieces
  rw [CCXLayout.appPieces_eq, pin]
  apply CZAllocated.named_allocated <;> try decide
  · rw [site1]; simp only [nexpr_eval]
  · rw [site2]; simp only [nexpr_eval, Nat.add_assoc]

theorem record_width (diffusion central : Bool) (env : VarEnv) (ae : ArrEnv) :
    (ToCirc.mWidth (block diffusion central)).eval env ae = 9 := by
  cases diffusion <;> cases central <;> rfl

#verify_clean FormalRV.Examples.Grover.CZOccurrences.allocated
#verify_clean FormalRV.Examples.Grover.CZOccurrences.record_width

end FormalRV.Examples.Grover.CZOccurrences
