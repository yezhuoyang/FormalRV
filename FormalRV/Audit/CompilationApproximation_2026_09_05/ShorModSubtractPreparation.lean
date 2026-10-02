import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCompareContracts

/-! The modular caller's subtraction preparation loads the complement of N under flag. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtract

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def parameters (bits base N cst ctrl flag control scratch : Nat) : VarEnv :=
  [("bits", bits), ("base", base), ("N", N), ("cst", cst), ("ctrl", ctrl), ("flag", flag),
    ("__cw", control), ("__anc", scratch)]

def complement : GExpr := .sub (.pow (.lit 2) (.var "bits")) (.var "N")

def prepCapacity (cmap : ToCirc.CMap) : ShorMaskedFamily.Capacity where
  sf := 20
  tf := 130
  cmap := cmap
  runScope := by intro role site; cases role <;> qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

def prepArgs : List GExpr := ShorMaskedFamily.args .flag complement

def prepSource : Circ := .call "!ctl!prepMasked" prepArgs MapExpr.idM

def prepTarget : QParamPPMAST := .call "!ctl!prepMasked" prepArgs MapExpr.idM

noncomputable def prepFirst (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 23 133
      (ShorModCompare.called dim D R M).after (ShorModCompare.called dim D R M).records
      (.lit 0) prepSource prepTarget :=
  CitedCallDraft.atEntry
    (ShorMaskedFamily.called (prepCapacity (ShorModCompare.called dim D R M).records.cmap)
      .flag dim D R M complement (ShorModCompare.called dim D R M).after.next
      (ShorModCompare.called dim D R M).records.base
      (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem prefix_conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hx : flag < D) (hc : control < D)
    (hxc : flag ≠ control)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hanc : D + 481 * bits + 21 ≤ R) (hrec : R + 1443 * bits + 63 ≤ M) (hfit : M < dim) :
    (prepFirst dim D R M).conditions
      (parameters bits base N cst ctrl flag control scratch) := by
  qppm_solve_closed [context, parameters, prepArgs, complement, ShorMaskedFamily.args,
    ShorMaskedFamily.cell, ShorMaskedFamily.wire, GExpr.subst,
    ScopedRunAllocation.empty_preparations]

#verify_clean prepCapacity
#verify_clean prepFirst
#verify_clean prefix_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModSubtract
