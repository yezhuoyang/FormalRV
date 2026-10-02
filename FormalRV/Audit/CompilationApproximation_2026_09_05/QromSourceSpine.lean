import FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetParameters

/-! Source-side cuts at the same two retained recursive calls as the saved PPM target.
Every component is extracted from the independently parsed source and pinned in the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceSpine

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ClosedQromData QromTargetParameters

structure Parts where
  guard : GPred
  front : Circ
  first : Circ
  middle : Circ
  second : Circ
  suffix : Circ
  leaf : Circ

def split : Circ → Option Parts
  | .ite g (.seq a (.seq b (.seq c (.seq d e)))) f => some ⟨g,a,b,c,d,e,f⟩
  | _ => none

def parts : Parts := (split lookup_source.body).get (by decide +kernel)

def body (p : Parameters) : Circ := lookup_source.body.substE p.sigma
def front (p : Parameters) : Circ := parts.front.substE p.sigma
def middle (p : Parameters) : Circ := parts.middle.substE p.sigma
def suffix (p : Parameters) : Circ := parts.suffix.substE p.sigma
def leaf (p : Parameters) : Circ := parts.leaf.substE p.sigma

def address (p : Parameters) : GExpr := .add p.addr.1 (.sub p.depth.1 (.lit 1))
def scratch (p : Parameters) : GExpr := .add p.anc.1 (.sub p.depth.1 (.lit 1))
def outcome (p : Parameters) : GExpr := .sub (.add p.cb.1 (.pow (.lit 2) p.depth.1)) (.lit 2)
def correction (p : Parameters) : Circ := .seq (.H (address p))
  (.seq (.CX p.ctl.1 (address p)) (.seq (.H (address p)) (.X (scratch p))))

theorem suffix_pin (p : Parameters) : suffix p = .seq (.CX p.ctl.1 (scratch p))
    (.seq (.H (scratch p)) (.seq (.measure (scratch p) (outcome p))
      (.cif (outcome p) (correction p)))) := by qppm_kernel_rfl

theorem body_pin (p : Parameters) : body p = .ite (.nonzero p.depth.1)
    (.seq (front p) (.seq (.call lookup_source.name p.high.args MapExpr.idM)
      (.seq (middle p) (.seq (.call lookup_source.name p.low.args MapExpr.idM) (suffix p)))))
    (leaf p) := by
  qppm_kernel_rfl

theorem front_pin (p : Parameters) : front p =
    .CCX p.ctl.1 (.add p.addr.1 (.sub p.depth.1 (.lit 1)))
      (.add p.anc.1 (.sub p.depth.1 (.lit 1))) := by qppm_kernel_rfl

theorem middle_pin (p : Parameters) : middle p =
    .CX p.ctl.1 (.add p.anc.1 (.sub p.depth.1 (.lit 1))) := by qppm_kernel_rfl

#verify_clean body_pin
#verify_clean front_pin
#verify_clean middle_pin
#verify_clean suffix_pin

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceSpine
