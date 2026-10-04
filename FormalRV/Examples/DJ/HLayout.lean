import FormalRV.Examples.DJ.ScopedArtifact
import FormalRV.QParamSpecPPM.AllocatorTransport.NamedHAllocation

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Examples.DJ.HLayout

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.NamedHAllocation
open FormalRV.Examples.DJ.ScopedArtifact

def loopCell : QParamPPMAST → QParamPPMAST
  | .forRange _ _ _ b => b
  | _ => .nop
def firstCell := loopCell firstLayer
def finalCell := loopCell finalLayer
def middleCell : QParamPPMAST := .seqAll (((pieces body).drop 2).take 15)
def middleX : QParamPPMAST := (pieces body)[1]'(by decide)

structure Names where
  s0 : GExpr
  s1 : GExpr
  s2 : GExpr
  m0 : GExpr
  m1 : GExpr
  m2 : GExpr
  m3 : GExpr
  m4 : GExpr
  m5 : GExpr
  deriving Repr, DecidableEq

def prepName : QParamPPMAST → GExpr
  | .prepMagic _ a => a
  | _ => .lit 0
def recordName : QParamPPMAST → GExpr
  | .measP _ c => c.idx
  | _ => .lit 0
def names (p : QParamPPMAST) : Names :=
  let xs := pieces p
  ⟨prepName (xs[0]?.getD .nop), prepName (xs[5]?.getD .nop),
    prepName (xs[10]?.getD .nop),
    recordName (xs[1]?.getD .nop), recordName (xs[2]?.getD .nop),
    recordName (xs[6]?.getD .nop), recordName (xs[7]?.getD .nop),
    recordName (xs[11]?.getD .nop), recordName (xs[12]?.getD .nop)⟩
def firstNames := names firstCell
def finalNames := names finalCell
def middleNames := names middleCell
def cell (q : GExpr) (ns : Names) : QParamPPMAST :=
  .seqAll (instructions q ns.s0 ns.s1 ns.s2 ns.m0 ns.m1 ns.m2 ns.m3 ns.m4 ns.m5)
def Distinct (ns : Names) : Prop :=
  ns.m0 ≠ ns.m1 ∧ ns.m2 ≠ ns.m3 ∧ ns.m4 ≠ ns.m5

theorem first_shape : firstLayer = .forRange "i" (.lit 0) (.var "n") firstCell := by decide
theorem final_shape : finalLayer = .forRange "i" (.lit 0) (.var "n") finalCell := by decide
theorem first_pin : firstCell = cell (.var "i") firstNames := by decide
theorem final_pin : finalCell = cell (.var "i") finalNames := by decide
theorem middle_pin : middleCell = cell (.var "n") middleNames := by decide
theorem middle_x_pin : middleX = .frameP [⟨.var "n", .x, .q⟩] := by decide
theorem before_oracle_pin : beforeOracle = .seqAll [firstLayer, middleX, middleCell] := by decide
theorem first_distinct : Distinct firstNames := by unfold Distinct; decide
theorem final_distinct : Distinct finalNames := by unfold Distinct; decide
theorem middle_distinct : Distinct middleNames := by unfold Distinct; decide

theorem first_width (env : VarEnv) (ae : ArrEnv) :
    (ToCirc.mWidth firstCell).eval env ae = 9 := by rw [first_pin]; rfl
theorem final_width (env : VarEnv) (ae : ArrEnv) :
    (ToCirc.mWidth finalCell).eval env ae = 9 := by rw [final_pin]; rfl

theorem first_sites (env : VarEnv) (ae : ArrEnv) :
    firstNames.s0.eval env ae = 3 * (GExpr.var "i").eval env ae ∧
    firstNames.s1.eval env ae = firstNames.s0.eval env ae + 1 ∧
    firstNames.s2.eval env ae = firstNames.s0.eval env ae + 2 := by
  simp [firstNames, names, firstCell, loopCell, firstLayer, pieces, body, prepName, nexpr_eval] <;> omega
theorem middle_sites (env : VarEnv) (ae : ArrEnv) :
    middleNames.s0.eval env ae = 3 * (GExpr.var "n").eval env ae ∧
    middleNames.s1.eval env ae = middleNames.s0.eval env ae + 1 ∧
    middleNames.s2.eval env ae = middleNames.s0.eval env ae + 2 := by
  simp [middleNames, names, middleCell, QParamPPMAST.seqAll, pieces, body, prepName, nexpr_eval] <;> omega
theorem final_sites (env : VarEnv) (ae : ArrEnv) :
    finalNames.s0.eval env ae = 6 * (GExpr.var "n").eval env ae + 3 +
      3 * (GExpr.var "i").eval env ae ∧
    finalNames.s1.eval env ae = finalNames.s0.eval env ae + 1 ∧
    finalNames.s2.eval env ae = finalNames.s0.eval env ae + 2 := by
  simp [finalNames, names, finalCell, loopCell, finalLayer, pieces, body, prepName, nexpr_eval] <;> omega

#verify_clean first_pin
#verify_clean middle_pin
#verify_clean final_pin
#verify_clean first_sites
#verify_clean middle_sites
#verify_clean final_sites

end FormalRV.Examples.DJ.HLayout
