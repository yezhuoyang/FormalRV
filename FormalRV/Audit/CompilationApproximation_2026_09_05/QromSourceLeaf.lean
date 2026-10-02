import FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceSpine

/-! Pin the source leaf loop and its table-selected CX directly to the parsed source. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceLeaf

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters

def index (p : Parameters) : GExpr := .sub (.sub p.width.1 (.lit 1)) (.var "j")

def wire (p : Parameters) : GExpr :=
  .add (.add p.pos.1 (.mul p.segStride.1 (.div (index p) p.segLen.1)))
    (.mul p.stride.1 (.mod (index p) p.segLen.1))

def guard (p : Parameters) : GPred := match QromSourceSpine.leaf p with
  | .forRange _ _ _ (.ite g _ _) => g
  | _ => .nonzero (.lit 0)

def body (p : Parameters) : Circ := .ite (guard p) (.CX p.ctl.1 (wire p)) .skip

theorem leaf_pin (p : Parameters) : QromSourceSpine.leaf p =
    .forRange "j" (.lit 0) p.width.1 (body p) := by qppm_kernel_rfl

#verify_clean leaf_pin

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceLeaf
