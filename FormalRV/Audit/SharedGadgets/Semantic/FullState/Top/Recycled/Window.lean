import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Lower

/-!
# One window of the recycled-window driver

The parts of a recycled-window driver that depend on no program: window `m`'s start and width
(`zStart`, `zWidth`), the record and wire of a readout bit (`zRec`, `zQ`), the environment of a
window (`winEnv`, `win_var`), the lowered readout of a window (`zWinCells`) and the lowered loop over
the windows (`zLoopCom`). Zhou2025's and Beverland2022's drivers are lowered to these commands.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Zhou2025.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Shared.Semiclassical (windowCells qpeAngle rdRec rdQ)
open FormalRV.QParam.Ex1 (hBandCom)

/-! ## The readout of a window -/

/-- The window's width, `min(wExp, nA + ehL − m·wExp)`. -/
def zWidth : GExpr :=
  .ifLt (.var "wExp") (.sub (.add (.var "nA") (.var "ehL")) (.mul (.var "m") (.var "wExp")))
    (.var "wExp") (.sub (.add (.var "nA") (.var "ehL")) (.mul (.var "m") (.var "wExp")))

/-- Window `m`'s start, `m·wExp`. -/
def zStart : GExpr := .mul (.var "m") (.var "wExp")

/-- The record of readout bit `i` of window `m`. -/
abbrev zRec (cbE : GExpr) : GExpr := rdRec cbE zStart

abbrev zQ : GExpr := rdQ

/-! ## The environment of a window -/

/-- The window `m = k`'s environment: the loop binder over the program's. -/
abbrev winEnv (env0 : VarEnv) (k : Nat) : VarEnv := ("m", k) :: env0

theorem win_var (env0 : VarEnv) (aenv : ArrEnv) (v : String → Nat) (k : Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name)
    (s : String) (hs : s ≠ "dim") (hm : s ≠ "m") :
    (GExpr.var s).eval (winEnv env0 k) aenv = v s := by
  have hb : ("m" == s) = false := by simpa using Ne.symm hm
  have h1 : (GExpr.var s).eval (winEnv env0 k) aenv = (GExpr.var s).eval env0 aenv := by
    simp only [winEnv, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv,
      List.find?, hb]
  rw [h1, hargs s hs]

/-! ## The lowered loop -/

/-- The readout of window `k`, as the shared window of stages. -/
noncomputable def zWinCells (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (c0 k : Nat) :
    BaseCom dim :=
  windowCells dim (zWidth.eval (winEnv env0 k) aenv)
    (fun i ↦ (zQ).eval (("i", i) :: winEnv env0 k) aenv)
    (fun i ↦ (zRec (.lit c0)).eval (("i", i) :: winEnv env0 k) aenv)
    (fun i ↦ (GExpr.mod (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "nA")).eval
      (("i", i) :: winEnv env0 k) aenv)
    (fun i t ↦ (zRec (.lit c0)).eval (("i", i) :: winEnv env0 k) aenv - (1 + t)) (fun _ ↦ qpeAngle)

/-- The lowered window loop, from each window's Hadamards and multiplication. -/
noncomputable def zLoopCom (dim nM xw : Nat) (aenv : ArrEnv) (env0 : VarEnv) (c0 : Nat)
    (Mf : Nat → BaseCom dim) : BaseCom dim :=
  (List.range nM).foldl (fun acc k ↦ Com.useq acc
    (Com.useq (hBandCom dim xw (zWidth.eval (winEnv env0 k) aenv))
      (Com.useq (Mf k) (zWinCells dim aenv env0 c0 k)))) Com.cskip

end FormalRV.Audit.Zhou2025.Driver
