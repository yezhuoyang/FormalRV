import FormalRV.Examples.Grover.CCXLayout
import FormalRV.Examples.Grover.AllocationFlatten

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Examples.Grover.CCXLayout

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.Examples.Grover.CZLayout
open FormalRV.QParamSpecPPM.ContextualAllocation

def site (diffusion : Bool) (which : Fin 4) (i : Nat) : GExpr :=
  (preparations (block diffusion which)).getD i (.lit 0)

def record (diffusion : Bool) (which : Fin 4) (i : Nat) : GExpr :=
  (measurements (block diffusion which)).getD i (.lit 0)

def controlA (which : Fin 4) : GExpr := match which.val with
  | 1 => .add (.var "j") (.lit 1)
  | 2 => .sub (.sub (.var "n") (.lit 1)) (.var "j")
  | _ => .lit 0

def controlB (which : Fin 4) : GExpr := match which.val with
  | 1 => .sub (.add (.var "anc") (.var "j")) (.lit 1)
  | 2 => .sub (.sub (.add (.var "anc") (.var "n")) (.lit 3)) (.var "j")
  | _ => .lit 1

def target (which : Fin 4) : GExpr := match which.val with
  | 1 => .add (.var "anc") (.var "j")
  | 2 => .sub (.sub (.add (.var "anc") (.var "n")) (.lit 2)) (.var "j")
  | _ => .var "anc"

theorem site_eval (diffusion : Bool) (which : Fin 4) (i : Nat) (hi : i < 21)
    (env : VarEnv) (ae : ArrEnv) :
    (site diffusion which i).eval env ae = (firstSite diffusion which).eval env ae+i := by
  unfold site
  rw [preparations_shape]
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simpa using addOnes_eval (firstSite diffusion which) i env ae

theorem record_ne (diffusion : Bool) (which : Fin 4) (i j : Nat)
    (hi : i < 42) (hj : j < 42) (hij : i ≠ j) :
    record diffusion which i ≠ record diffusion which j := by
  unfold record
  have hi' : i < (measurements (block diffusion which)).length := by rwa [record_count]
  have hj' : j < (measurements (block diffusion which)).length := by rwa [record_count]
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
  exact fun h => hij ((records_distinct diffusion which).getElem_inj_iff.mp h)

theorem appPieces_eq (p : QParamPPMAST) : appPieces p = pieces p := by
  induction p <;> simp_all [appPieces, pieces]

#verify_clean FormalRV.Examples.Grover.CCXLayout.site_eval
#verify_clean FormalRV.Examples.Grover.CCXLayout.record_ne

end FormalRV.Examples.Grover.CCXLayout
