import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Branch
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircMeasuredRailBridge
import FormalRV.Verifier.ProofGate

/-!
# A window's semiclassical readout, as parsed and as lowered

The readout of a recycled exponent window, as Zhou2025's and Jacinto2026's drivers write it: for
`0 ≤ i < w`, the rotations `Rz(expWire + i, d)` for `1 ≤ d < (s + i) mod nA + 1`, each guarded
by the record `d` places below, a Hadamard, the measurement of `expWire + i` into record
`cb + readBase + s + i` and the reset.  `rdRead cbE sE wE` is that text for the record base `cbE`,
the window start `sE` and the width `wE`.

`rdRead_lower`: in any gadget table, the readout lowers to the shared window of stages
(`windowCells`), stage `i` evaluated with `i` bound; `rdRead_qpe`: with the variables evaluated,
it is `qpeRead`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.Semiclassical

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.BasisRail (toBaseCom_seq toBaseCom_unrollAsc)

/-! ## The text -/

/-- The record of readout bit `i` of the window starting at `sE`. -/
def rdRec (cbE sE : GExpr) : GExpr :=
  .add (.add (.add cbE (.var "readBase")) sE) (.var "i")

/-- The window wire of readout bit `i`. -/
def rdQ : GExpr := .add (.var "expWire") (.var "i")

/-- The rotations of readout bit `i`, guarded by the earlier records. -/
def rdRot (cbE sE : GExpr) : Circ :=
  .forRange "d" (.lit 1) (.add (.mod (.add sE (.var "i")) (.var "nA")) (.lit 1))
    (.cif (.sub (rdRec cbE sE) (.var "d")) (.Rz rdQ (.var "d")))

/-- One readout stage: the rotations, a Hadamard, the measurement and the reset. -/
def rdStage (cbE sE : GExpr) : Circ :=
  .seq (rdRot cbE sE) (.seq (.H rdQ)
    (.seq (.measure rdQ (rdRec cbE sE)) (.cif (rdRec cbE sE) (.X rdQ))))

/-- The readout of a window of width `wE`. -/
def rdRead (cbE sE wE : GExpr) : Circ := .forRange "i" (.lit 0) wE (rdStage cbE sE)

/-! ## The lowering -/

section Lower

variable (genv : GadgetEnv) (dim N : Nat) (aenv : ArrEnv) (env venv : VarEnv) (c0 : Nat)
  (sE : GExpr)

/-- One guarded rotation, lowered. -/
theorem rdRot_cell_lower (t : Nat) (hsd : sE.eval (("d", 1 + t) :: env) aenv = sE.eval env aenv) :
    (elabAt genv aenv (N + 2) (("d", 1 + t) :: env)
      (Circ.cif (.sub (rdRec (.lit c0) sE) (.var "d")) (.Rz rdQ (.var "d")))).toBaseCom aenv dim
        venv 0 =
      some (Com.meas ((rdRec (.lit c0) sE).eval env aenv - (1 + t))
        (Com.embedU (BaseUCom.Rz (qpeAngle t) (rdQ.eval env aenv))) Com.cskip) := by
  show (Circ.cif (.lit ((GExpr.sub (rdRec (.lit c0) sE) (.var "d")).eval
    (("d", 1 + t) :: env) aenv)) (.Rz (.lit (rdQ.eval (("d", 1 + t) :: env) aenv))
        (.lit ((GExpr.var "d").eval (("d", 1 + t) :: env) aenv)))).toBaseCom aenv dim venv 0 = _
  simp [Circ.toBaseCom, rdRec, rdQ, qpeAngle, FormalRV.Core.Symbolic.NExpr.eval,
    FormalRV.Core.Symbolic.ScalarEnv.get_varEnv, hsd]

/-- The guarded rotations of a stage, lowered. -/
theorem rdRot_lower (hsd : ∀ t, sE.eval (("d", 1 + t) :: env) aenv = sE.eval env aenv) :
    (elabAt genv aenv (N + 3) env (rdRot (.lit c0) sE)).toBaseCom aenv dim venv 0 =
      some (rotCells dim (rdQ.eval env aenv)
        ((GExpr.mod (.add sE (.var "i")) (.var "nA")).eval env aenv)
        (fun t ↦ (rdRec (.lit c0) sE).eval env aenv - (1 + t)) qpeAngle) := by
  rw [show N + 3 = (N + 2) + 1 by rfl, rdRot, FormalRV.QParam.elab_forRange]
  have h := toBaseCom_unrollAsc aenv dim venv 0
    (fun k ↦ elabAt genv aenv (N + 2) (("d", (GExpr.lit 1).eval env aenv + k) :: env)
      (Circ.cif (.sub (rdRec (.lit c0) sE) (.var "d")) (.Rz rdQ (.var "d"))))
    (fun t ↦ Com.meas ((rdRec (.lit c0) sE).eval env aenv - (1 + t))
      (Com.embedU (BaseUCom.Rz (qpeAngle t) (rdQ.eval env aenv))) Com.cskip)
    (fun t ↦ rdRot_cell_lower genv dim N aenv env venv c0 sE t (hsd t))
  rw [h]
  simp [rotCells, FormalRV.Core.Symbolic.NExpr.eval]

/-- **A readout stage lowers to the shared stage cell.** -/
theorem rdStage_lower (hsd : ∀ t, sE.eval (("d", 1 + t) :: env) aenv = sE.eval env aenv) :
    (elabAt genv aenv (N + 5) env (rdStage (.lit c0) sE)).toBaseCom aenv dim venv 0 =
      some (stageCell dim (rdQ.eval env aenv) ((rdRec (.lit c0) sE).eval env aenv)
        ((GExpr.mod (.add sE (.var "i")) (.var "nA")).eval env aenv)
        (fun t ↦ (rdRec (.lit c0) sE).eval env aenv - (1 + t)) qpeAngle) := by
  rw [show N + 5 = (N + 1 + 3) + 1 by rfl, rdStage, FormalRV.QParam.elab_seq]
  refine (toBaseCom_seq aenv venv 0 _ _ _ _
    (rdRot_lower genv dim (N + 1) aenv env venv c0 sE hsd) ?_).trans rfl
  show (Circ.seq (.H (.lit (rdQ.eval env aenv)))
      (Circ.seq (.measure (.lit (rdQ.eval env aenv)) (.lit ((rdRec (.lit c0) sE).eval env aenv)))
        (.cif (.lit ((rdRec (.lit c0) sE).eval env aenv))
        (.X (.lit (rdQ.eval env aenv)))))).toBaseCom
      aenv dim venv 0 = _
  simp [Circ.toBaseCom, writeCell, FormalRV.Core.Symbolic.NExpr.eval]

/-- **A window's readout lowers to the shared window of stages**: stage `i` is evaluated at
`i` bound in the environment. -/
theorem rdRead_lower (wE : GExpr)
    (hsd : ∀ i t, sE.eval (("d", 1 + t) :: ("i", i) :: env) aenv = sE.eval (("i", i) :: env) aenv) :
    (elabAt genv aenv (N + 6) env (rdRead (.lit c0) sE wE)).toBaseCom aenv dim venv 0 =
      some (windowCells dim (wE.eval env aenv)
        (fun i ↦ rdQ.eval (("i", i) :: env) aenv)
        (fun i ↦ (rdRec (.lit c0) sE).eval (("i", i) :: env) aenv)
        (fun i ↦ (GExpr.mod (.add sE (.var "i")) (.var "nA")).eval (("i", i) :: env) aenv)
        (fun i t ↦ (rdRec (.lit c0) sE).eval (("i", i) :: env) aenv - (1 + t))
        (fun _ ↦ qpeAngle)) := by
  rw [show N + 6 = (N + 5) + 1 by rfl, rdRead, FormalRV.QParam.elab_forRange]
  have h := toBaseCom_unrollAsc aenv dim venv 0
    (fun k ↦ elabAt genv aenv (N + 5) (("i", (GExpr.lit 0).eval env aenv + k) :: env)
      (rdStage (.lit c0) sE))
    (fun i ↦ stageCell dim (rdQ.eval (("i", i) :: env) aenv)
      ((rdRec (.lit c0) sE).eval (("i", i) :: env) aenv)
      ((GExpr.mod (.add sE (.var "i")) (.var "nA")).eval (("i", i) :: env) aenv)
      (fun t ↦ (rdRec (.lit c0) sE).eval (("i", i) :: env) aenv - (1 + t)) qpeAngle)
    (fun k ↦ by
      simp only [show (GExpr.lit 0).eval env aenv = 0 from rfl, Nat.zero_add]
      exact rdStage_lower genv dim N aenv (("i", k) :: env) venv c0 sE (hsd k))
  rw [h]
  simp [windowCells, FormalRV.Core.Symbolic.NExpr.eval]

/-- **The lowered readout, evaluated, is `qpeRead`**: the window wires from `xw`, the records
from `c0 + rb`, read position `s`, width `w`. -/
theorem rdRead_qpe (wE : GExpr) {xw rb nA s w : Nat} (hw : wE.eval env aenv = w)
    (hx : ∀ i, (GExpr.var "expWire").eval (("i", i) :: env) aenv = xw)
    (hrb : ∀ i, (GExpr.var "readBase").eval (("i", i) :: env) aenv = rb)
    (hnA : ∀ i, (GExpr.var "nA").eval (("i", i) :: env) aenv = nA)
    (hs : ∀ i, sE.eval (("i", i) :: env) aenv = s) :
    windowCells dim (wE.eval env aenv)
        (fun i ↦ rdQ.eval (("i", i) :: env) aenv)
        (fun i ↦ (rdRec (.lit c0) sE).eval (("i", i) :: env) aenv)
        (fun i ↦ (GExpr.mod (.add sE (.var "i")) (.var "nA")).eval (("i", i) :: env) aenv)
        (fun i t ↦ (rdRec (.lit c0) sE).eval (("i", i) :: env) aenv - (1 + t))
        (fun _ ↦ qpeAngle) =
      qpeRead dim xw (c0 + rb) nA s w := by
  have hi : ∀ i, (GExpr.var "i").eval (("i", i) :: env) aenv = i := by
    intro i; simp [FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.ScalarEnv.get_varEnv]
  have hq : (fun i ↦ rdQ.eval (("i", i) :: env) aenv) = fun i ↦ xw + i := by
    funext i
    have h1 := hx i
    have h2 := hi i
    simp only [rdQ, FormalRV.Core.Symbolic.NExpr.eval] at h1 h2 ⊢
    rw [h1, h2]
  have hr : (fun i ↦ (rdRec (.lit c0) sE).eval (("i", i) :: env) aenv) =
      fun i ↦ c0 + rb + s + i := by
    funext i
    have h1 := hrb i
    have h3 := hs i
    have h4 := hi i
    simp only [rdRec, FormalRV.Core.Symbolic.NExpr.eval] at h1 h3 h4 ⊢
    rw [h1, h3, h4]
  have hd : (fun i ↦ (GExpr.mod (.add sE (.var "i")) (.var "nA")).eval (("i", i) :: env) aenv) =
      fun i ↦ (s + i) % nA := by
    funext i
    have h1 := hnA i
    have h3 := hs i
    have h4 := hi i
    simp only [FormalRV.Core.Symbolic.NExpr.eval] at h1 h3 h4 ⊢
    rw [h1, h3, h4]
  have hr' := fun i ↦ congrFun hr i
  beta_reduce at hr'
  unfold qpeRead
  rw [hw, hq, hr, hd]
  simp only [hr']

end Lower

#verify_clean rdRot_cell_lower
#verify_clean rdRot_lower
#verify_clean rdStage_lower
#verify_clean rdRead_lower
#verify_clean rdRead_qpe

end FormalRV.Audit.Shared.Semiclassical
