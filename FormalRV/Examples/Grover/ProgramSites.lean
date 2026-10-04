import FormalRV.Examples.Grover.ProgramLayout
import FormalRV.Examples.Grover.CCXLayoutParameters
import FormalRV.Examples.Grover.CZOccurrences
import FormalRV.QParamSpecPPM.Allocator.UniformAllocation

/-! Evaluated fresh-resource sites in the actual scoped Grover artifact. Loop positions
are iteration ordinals, and the statically reserved MCZ arms have explicit separate ranges. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Examples.Grover.ProgramSites

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Grover.ScopedArtifact FormalRV.Examples.Grover.CZLayout
open FormalRV.Examples.Grover.ProgramLayout

def width (n : Nat) : Nat := 42*(n-3)+48
def pitch (n : Nat) : Nat := 6*n+84*(n-3)+96
def value (env : VarEnv) (ae : ArrEnv) (v : String) : Nat := (GExpr.var v).eval env ae
def iterateBase (env : VarEnv) (ae : ArrEnv) : Nat :=
  3*value env ae "n"+value env ae "r"*pitch (value env ae "n")
def mczBase (env : VarEnv) (ae : ArrEnv) (d : Bool) : Nat :=
  iterateBase env ae + if d then width (value env ae "n")+3*value env ae "n" else 0

theorem ccx_width (d : Bool) (w : Fin 4) (env : VarEnv) (ae : ArrEnv) :
    (ToCirc.mWidth (CCXLayout.block d w)).eval env ae = 63 := by
  cases d <;> fin_cases w <;>
    simp [CCXLayout.block,CCXLayout.head,CCXLayout.tail,CCXLayout.loopBody,
      CCXLayout.forward,CCXLayout.reverse,CCXLayout.large,CCXLayout.mcz,
      pieces,iterate,loop,body,QParamPPMAST.seqAll,ToCirc.mWidth,nexpr_eval]

theorem h_site (w : Fin 3) (env : VarEnv) (ae : ArrEnv) :
    (hNames w).s0.eval env ae =
      (match w.val with
       | 0 => 0
       | 1 => iterateBase env ae+width (value env ae "n")
       | _ => iterateBase env ae+2*width (value env ae "n")+3*value env ae "n")+
      3*value env ae "i" := by
  fin_cases w <;>
    simp [hNames, FormalRV.Examples.DJ.HLayout.names, hCell, hLayer, firstLayer,
      FormalRV.Examples.DJ.HLayout.loopCell, FormalRV.Examples.DJ.HLayout.prepName,
      FormalRV.Examples.DJ.ScopedArtifact.pieces, pieces, iterate, loop, body,
      nexpr_eval, value, iterateBase, pitch, width, Nat.sub_sub] <;> ring

theorem ccx_site (d : Bool) (w : Fin 4) (env : VarEnv) (ae : ArrEnv) :
    (CCXLayout.firstSite d w).eval env ae = mczBase env ae d +
      match w.val with
      | 0 => 0
      | 1 => 21+21*(value env ae "j"-1)
      | 2 => 24+21*(value env ae "n"-3)+21*(value env ae "j"-1)
      | _ => 24+42*(value env ae "n"-3) := by
  cases d <;> fin_cases w <;>
    simp [CCXLayout.firstSite, CCXLayout.preparations, CCXLayout.block, CCXLayout.head,
      CCXLayout.tail, CCXLayout.forward, CCXLayout.reverse, CCXLayout.loopBody,
      CCXLayout.large, CCXLayout.mcz, pieces, iterate, loop, body, QParamPPMAST.seqAll,
      nexpr_eval, value, mczBase, iterateBase, pitch, width, Nat.sub_sub] <;> ring

theorem cz_site (d central : Bool) (env : VarEnv) (ae : ArrEnv) :
    (CZOccurrences.site d central 0).eval env ae = mczBase env ae d +
      if central then 21+21*(value env ae "n"-3) else 45+42*(value env ae "n"-3) := by
  cases d <;> cases central <;>
    simp [CZOccurrences.site, CZOccurrences.block, CCXLayout.preparations,
      CCXLayout.central, CCXLayout.small, CCXLayout.large, CCXLayout.mcz,
      pieces, iterate, loop, body, QParamPPMAST.seqAll,
      nexpr_eval, value, mczBase, iterateBase, pitch, width, Nat.sub_sub] <;> ring

theorem mcz_width (d : Bool) (env : VarEnv) (ae : ArrEnv) :
    (ToCirc.mWidth (CCXLayout.mcz d)).eval env ae = 3*width (value env ae "n") := by
  cases d <;>
    simp [CCXLayout.mcz, pieces, iterate, loop, body, ToCirc.mWidth,
      FormalRV.Symbolic.NExpr.freeVars, nexpr_eval, width, value, Nat.sub_sub] <;> ring

theorem iterate_width (env : VarEnv) (ae : ArrEnv) :
    (ToCirc.mWidth iterate).eval env ae = 3*pitch (value env ae "n") := by
  simp [iterate, loop, pieces, body, ToCirc.mWidth,
    FormalRV.Symbolic.NExpr.freeVars, nexpr_eval, pitch, value, Nat.sub_sub]
  ring

#verify_clean h_site
#verify_clean ccx_width
#verify_clean ccx_site
#verify_clean cz_site
#verify_clean mcz_width
#verify_clean iterate_width

end FormalRV.Examples.Grover.ProgramSites
