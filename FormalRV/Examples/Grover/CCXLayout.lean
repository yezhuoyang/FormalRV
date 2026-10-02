import FormalRV.Examples.Grover.CZLayout

/-! Actual scoped Grover CCX blocks. Both oracle and diffuser occurrences, including
their parametric forward/reverse loop bodies, are retained from the parsed artifact. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.Grover.CCXLayout

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.Examples.Grover.CZLayout

def mcz (diffusion : Bool) : QParamPPMAST :=
  (pieces iterate)[if diffusion then 5 else 1]'(by cases diffusion <;> decide)

def large (diffusion : Bool) : QParamPPMAST := match mcz diffusion with
  | .ite _ p _ => p
  | _ => .nop

def small (diffusion : Bool) : QParamPPMAST := match mcz diffusion with
  | .ite _ _ p => p
  | _ => .nop

def head (diffusion : Bool) : QParamPPMAST := .seqAll ((pieces (large diffusion)).take 74)
def forward (diffusion : Bool) : QParamPPMAST :=
  (pieces (large diffusion))[74]'(by cases diffusion <;> decide)
def central (diffusion : Bool) : QParamPPMAST :=
  .seqAll (((pieces (large diffusion)).drop 75).take 17)
def reverse (diffusion : Bool) : QParamPPMAST :=
  (pieces (large diffusion))[92]'(by cases diffusion <;> decide)
def tail (diffusion : Bool) : QParamPPMAST := .seqAll ((pieces (large diffusion)).drop 93)

def loopBody : QParamPPMAST → QParamPPMAST
  | .forRange _ _ _ p => p
  | _ => .nop

def block (diffusion : Bool) (which : Fin 4) : QParamPPMAST :=
  match which.val with
  | 0 => head diffusion
  | 1 => loopBody (forward diffusion)
  | 2 => loopBody (reverse diffusion)
  | _ => tail diffusion

def preparations : QParamPPMAST → List GExpr
  | .app a b => preparations a ++ preparations b
  | .cond _ p => preparations p
  | .prepMagic _ a => [a]
  | _ => []

def measurements : QParamPPMAST → List GExpr
  | .app a b => measurements a ++ measurements b
  | .cond _ p => measurements p
  | .measP _ c => [c.idx]
  | _ => []

def firstSite (diffusion : Bool) (which : Fin 4) : GExpr :=
  (preparations (block diffusion which)).getD 0 (.lit 0)

def addOnes : GExpr → Nat → GExpr
  | a, 0 => a
  | a, n+1 => .add (addOnes a n) (.lit 1)

theorem addOnes_eval (a : GExpr) (n : Nat) (env : VarEnv) (ae : ArrEnv) :
    (addOnes a n).eval env ae = a.eval env ae+n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [addOnes, nexpr_eval, ih, Nat.add_assoc]

theorem mcz_shape (diffusion : Bool) : mcz diffusion =
    .ite (.nonzero (.sub (.var "n") (.lit 2))) (large diffusion) (small diffusion) := by
  cases diffusion <;> decide

theorem forward_shape (diffusion : Bool) : forward diffusion =
    .forRange "j" (.lit 1) (.sub (.var "n") (.lit 2)) (block diffusion 1) := by
  cases diffusion <;> decide

theorem reverse_shape (diffusion : Bool) : reverse diffusion =
    .forRange "j" (.lit 1) (.sub (.var "n") (.lit 2)) (block diffusion 2) := by
  cases diffusion <;> decide

theorem large_shape (diffusion : Bool) : pieces (large diffusion) =
    pieces (head diffusion) ++ [forward diffusion] ++ pieces (central diffusion) ++
      [reverse diffusion] ++ pieces (tail diffusion) := by
  cases diffusion <;> decide

theorem preparations_shape (diffusion : Bool) (which : Fin 4) :
    preparations (block diffusion which) =
      (List.range 21).map (addOnes (firstSite diffusion which)) := by
  cases diffusion <;> fin_cases which <;> decide

theorem records_distinct (diffusion : Bool) (which : Fin 4) :
    (measurements (block diffusion which)).Nodup := by
  cases diffusion <;> fin_cases which <;> decide

theorem record_count (diffusion : Bool) (which : Fin 4) :
    (measurements (block diffusion which)).length = 42 := by
  cases diffusion <;> fin_cases which <;> decide

#verify_clean FormalRV.Examples.Grover.CCXLayout.large_shape
#verify_clean FormalRV.Examples.Grover.CCXLayout.preparations_shape
#verify_clean FormalRV.Examples.Grover.CCXLayout.records_distinct

end FormalRV.Examples.Grover.CCXLayout
