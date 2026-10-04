import FormalRV.Examples.Grover.CCXLayout
import FormalRV.Examples.DJ.HLayout
import FormalRV.QParamSpecPPM.ScopedPackets.RecordedReadout

/-! Structural views of the actual scoped Grover file. The first H layer, both diffuser
H layers, parameter-controlled frames and final measured-and-corrected readout remain
inside their original parameter loops. These are exact syntax pins, not replacement code. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Examples.Grover.ProgramLayout

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang FormalRV.QParamSpecPPM
open FormalRV.Examples.Grover.ScopedArtifact FormalRV.Examples.Grover.CZLayout
open FormalRV.Examples.DJ.HLayout

def firstLayer : QParamPPMAST := (pieces body)[0]'(by decide)
def readout : QParamPPMAST := (pieces body)[2]'(by decide)
def hLayer (which : Fin 3) : QParamPPMAST :=
  match which.val with
  | 0 => firstLayer
  | 1 => (pieces iterate)[3]'(by decide)
  | _ => (pieces iterate)[7]'(by decide)
def hCell (which : Fin 3) : QParamPPMAST := loopCell (hLayer which)
def hNames (which : Fin 3) : Names := names (hCell which)

def xLayer (which : Fin 4) : QParamPPMAST :=
  (pieces iterate)[([0, 2, 4, 6] : List Nat)[which.val]'(by simpa using which.isLt)]'(by
    fin_cases which <;> decide)
def xCell (which : Fin 4) : QParamPPMAST := loopCell (xLayer which)
def xGuard : GPred := match xCell 0 with
  | .ite g _ _ => g
  | _ => .nonzero (.lit 0)
def xFrame : QParamPPMAST := .frameP [⟨.var "i", .x, .q⟩]
def readoutCell : QParamPPMAST := loopCell readout
def readoutRecord : GExpr := .add (.add (.var "rec") (.var "n")) (.var "i")

theorem program_shape : body = .seqAll [firstLayer, loop, readout] := by decide
theorem iterate_shape : pieces iterate =
    [xLayer 0, CCXLayout.mcz false, xLayer 1, hLayer 1, xLayer 2,
      CCXLayout.mcz true, xLayer 3, hLayer 2] := by decide
theorem h_shape (which : Fin 3) : hLayer which =
    .forRange "i" (.lit 0) (.var "n") (hCell which) := by
  fin_cases which <;> decide
theorem h_pin (which : Fin 3) : hCell which = cell (.var "i") (hNames which) := by
  fin_cases which <;> decide
theorem h_distinct (which : Fin 3) : Distinct (hNames which) := by
  fin_cases which <;> unfold Distinct <;> decide
theorem h_width (which : Fin 3) (env : VarEnv) (ae : ArrEnv) :
    (ToCirc.mWidth (hCell which)).eval env ae = 9 := by
  rw [h_pin]; rfl
theorem h_sites (which : Fin 3) (env : VarEnv) (ae : ArrEnv) :
    (hNames which).s1.eval env ae = (hNames which).s0.eval env ae+1 ∧
    (hNames which).s2.eval env ae = (hNames which).s0.eval env ae+2 := by
  fin_cases which <;>
    simp [hNames, names, hCell, hLayer, firstLayer, loopCell, prepName,
      pieces, FormalRV.Examples.DJ.ScopedArtifact.pieces, iterate, loop, body, nexpr_eval] <;> omega
theorem x_shape (which : Fin 4) : xLayer which =
    .forRange "i" (.lit 0) (.var "n") (xCell which) := by
  fin_cases which <;> decide
theorem x_pin (which : Fin 4) : xCell which =
    if which.val < 2 then .ite xGuard .nop xFrame else xFrame := by
  fin_cases which <;> decide
theorem x_width (which : Fin 4) (env : VarEnv) (ae : ArrEnv) :
    (ToCirc.mWidth (xCell which)).eval env ae = 0 := by
  rw [x_pin]; split <;> rfl
theorem readout_shape : readout =
    .forRange "i" (.lit 0) (.var "n") readoutCell := by decide
theorem readout_pin : readoutCell =
    RecordedReadout.body (.var "i") readoutRecord := by decide

#verify_clean program_shape
#verify_clean iterate_shape
#verify_clean h_pin
#verify_clean h_distinct
#verify_clean h_sites
#verify_clean x_pin
#verify_clean readout_pin

end FormalRV.Examples.Grover.ProgramLayout
