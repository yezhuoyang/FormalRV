import FormalRV.QParamSpecPPM.CertifiedPacket

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedPacket
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

/-- Empty scalar substitution preserves an expression, including conditional and record reads. -/
theorem scalar_subst_nil (e : GExpr) : e.subst [] = e := by
  induction e <;> simp_all [FormalRV.Symbolic.NExpr.subst]

/-- A retained call has no local binder to rename when entering an embedding. -/
theorem call_subst_nil (avoid : List String) (name : String) (args : List GExpr) :
    (QParamPPMAST.call name args MapExpr.idM).substEWithAvoid avoid [] =
      .call name args MapExpr.idM := by
  simp [QParamPPMAST.substEWithAvoid, scalar_subst_nil, MapExpr.subst, MapExpr.idM]


/-- Equality transport keeps allocation and error metadata visible to later composition. -/
def retargetDraft {ctx sf tf s0 r0 off src target target'}
    (d : CitedPacketDraft.Draft ctx sf tf s0 r0 off src target) (h : target = target') :
    CitedPacketDraft.Draft ctx sf tf s0 r0 off src target' where
  after := d.after
  records := d.records
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions := d.conditions
  isExact := d.isExact
  error_zero := d.error_zero
  produced env hc := by subst target'; exact d.produced env hc

def retarget {ctx sf tf s0 r0 off src target target'}
    (c : Certificate ctx sf tf s0 r0 off src target) (h : target = target') :
    Certificate ctx sf tf s0 r0 off src target' where
  packet := retargetDraft c.packet h
  out := c.out
  circ := c.circ
  width := c.width
  scope_eq := by subst target'; exact c.scope_eq
  allocated := c.allocated
  width_eq := c.width_eq

/-- Embed a retained identity-placed call without expanding its callee. -/
def embedCall {ctx sf tf s0 r0 off src name args} (shift : GExpr)
    (c : Certificate ctx sf tf s0 r0 (.add off shift) src
      (.call name args MapExpr.idM)) :
    Certificate ctx (sf + 1) (tf + 1) s0 r0 off
      (.embed shift src) (.embed shift (.call name args MapExpr.idM)) :=
  embed shift (retarget c (call_subst_nil (shift.freeVars []) name args).symm)

#verify_clean retargetDraft
#verify_clean retarget
#verify_clean embedCall

#verify_clean scalar_subst_nil
#verify_clean call_subst_nil
end FormalRV.QParamSpecPPM.CertifiedPacket
