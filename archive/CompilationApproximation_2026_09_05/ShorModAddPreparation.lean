import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCtrlCompareContracts

/-! The modular-adder caller's initial masked preparation, with ctrl in the flag slot. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAdd

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def parameters (bits base N cst ctrl flag control scratch : Nat) : VarEnv :=
  [("bits", bits), ("base", base), ("N", N), ("cst", cst), ("ctrl", ctrl), ("flag", flag),
    ("__cw", control), ("__anc", scratch)]

def prepArgs : List GExpr := ShorMaskedFamily.args .ctrl (.var "cst")

def prepSource : Circ := .call "!ctl!prepMasked" prepArgs MapExpr.idM

def prepTarget : QParamPPMAST := .call "!ctl!prepMasked" prepArgs MapExpr.idM

noncomputable def prepFirst (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 26 136
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0) prepSource prepTarget :=
  ShorMaskedFamily.called (ShorMaskedFamily.modularAddition []) .ctrl dim D R M
    (.var "cst") (.lit 0) (.lit 0)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem prefix_conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hx : ctrl < D) (hc : control < D)
    (hxc : ctrl ≠ control)
    (hctrl : ctrl < base ∨ base + 2 * bits < ctrl)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hanc : D + 21 * bits ≤ R) (hrec : R + 63 * bits ≤ M) (hfit : M < dim) :
    (prepFirst dim D R M).conditions
      (parameters bits base N cst ctrl flag control scratch) := by
  qppm_solve_closed [context, parameters, prepArgs, ShorMaskedFamily.args,
    ShorMaskedFamily.cell, ShorMaskedFamily.wire, GExpr.subst,
    ScopedRunAllocation.empty_preparations]

#verify_clean prepFirst
#verify_clean prefix_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModAdd
