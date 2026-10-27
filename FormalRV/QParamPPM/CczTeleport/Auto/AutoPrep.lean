import FormalRV.QParamPPM.CczTeleport.Auto.AutoSteps

/-!
# The `|AutoCCZ>` preparation as emitted gates

`autoPrepP` is the preparation the ground semantics of `prepare |AutoCCZ>` emits, on the clean
projector of its nine sites: `H x; H y; CCX x y z; H z`, then for each routing pair `(p, q)` linked
from `(u, v)`: `H p; CNOT p q; H q; CNOT u p; CNOT v q`.  Through the bit-reversal bridge it is the
wire-operator preparation `autoPrepW` (`rv_autoPrepW`), hence the diagonal state of `auto_prep`.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework
open FormalRV.Compile.Passes.Fusion FormalRV.Compile.Passes.WireView

variable {n : Nat}

theorem rv_cxW (u t : Fin n) : rv n (cxW u t) = uc_eval (BaseUCom.CNOT u t : BaseUCom n) := by
  show _ = pad_ctrl n u t σx
  simp only [cxW, pad_ctrl, rv_add, rv_mul, rv_wireOp]

/-- One routing pair's emitted preparation, then `M`. -/
noncomputable def pairPrepP (p q u v : Fin n) (M : Square n) : Square n :=
  uc_eval (BaseUCom.CNOT v q : BaseUCom n) * (uc_eval (BaseUCom.CNOT u p : BaseUCom n) *
    (uc_eval (BaseUCom.H q : BaseUCom n) * (uc_eval (BaseUCom.CNOT p q : BaseUCom n) *
      (uc_eval (BaseUCom.H p : BaseUCom n) *
        (BaseUCom.proj p n false * (BaseUCom.proj q n false * M))))))

/-- The emitted `|AutoCCZ>` preparation. -/
noncomputable def autoPrepP (x y z p1 q1 p2 q2 p3 q3 : Fin n) : Square n :=
  pairPrepP p3 q3 x y (pairPrepP p2 q2 x z (pairPrepP p1 q1 y z (prepP x y z)))

/-- ★ **The emitted preparation is the wire-operator one.** -/
theorem rv_autoPrepW {x y z p1 q1 p2 q2 p3 q3 : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    rv n (autoPrepW x y z p1 q1 p2 q2 p3 q3) = autoPrepP x y z p1 q1 p2 q2 p3 q3 := by
  have hH : ∀ w : Fin n, rv n (wireOp n w hMatrix) = uc_eval (BaseUCom.H w : BaseUCom n) := by
    intro w
    rw [rv_wireOp]
    show _ = pad_u n w (rotation (Real.pi / 2) 0 Real.pi)
    rw [rotation_H]
  have hP : ∀ w : Fin n, rv n (wireOp n w proj0) = BaseUCom.proj w n false := by
    intro w; rw [rv_wireOp]; rfl
  simp only [autoPrepW, autoPrepP, pairPrepW, pairPrepP, rv_mul, hH, hP, rv_cxW,
    rv_prepW hxy hxz hyz]

end FormalRV.QParamPPM.CczTeleport
