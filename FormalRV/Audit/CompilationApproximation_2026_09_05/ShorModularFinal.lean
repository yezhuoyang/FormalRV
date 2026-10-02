import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModCtrlCompareContracts

/-! The actual final controlled copy after all four modular-adder children. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModular

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def parameters (bits base N cst ctrl flag control scratch : Nat) : VarEnv :=
  [("bits", bits), ("base", base), ("N", N), ("cst", cst), ("ctrl", ctrl), ("flag", flag),
    ("__cw", control), ("__anc", scratch)]

def copySource : Circ := .CCX (.var "__cw") (.var "ctrl") (.var "flag")

def copyTarget : QParamPPMAST :=
  (match ShorModAdd.targetCaller.body with
    | .ite (.isZero (.var "cst")) .nop (.app _ block) => some block
    | _ => none).get (by qppm_kernel_rfl)

noncomputable def copyFlag (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 25 139
      (ShorModCtrlCompare.called dim D R M).after
      (ShorModCtrlCompare.called dim D R M).records (.lit 0) copySource copyTarget :=
  (CitedCallFrontend.localDraft (context dim D R M) 25 139
    (ShorModCtrlCompare.called dim D R M).after
    (ShorModCtrlCompare.called dim D R M).records (.lit 0) copySource copyTarget).get
      (by qppm_kernel_rfl)

theorem copy_conditions (dim D R M bits base N cst ctrl flag control scratch : Nat)
    (hx : ctrl < D) (hf : flag < D) (hc : control < D)
    (hxf : ctrl ≠ flag) (hxc : ctrl ≠ control) (hfc : flag ≠ control)
    (hanc : D + 956 * bits + 63 ≤ R) (hrec : R + 2868 * bits + 189 ≤ M)
    (hfit : M < dim) :
    (copyFlag dim D R M).conditions (parameters bits base N cst ctrl flag control scratch) := by
  qppm_solve_closed [context, parameters, copySource]

theorem previous_boundary (dim D R M bits base N cst ctrl flag control scratch : Nat) :
    (ShorModCtrlCompare.called dim D R M).hi
        (parameters bits base N cst ctrl flag control scratch) =
      (copyFlag dim D R M).lo (parameters bits base N cst ctrl flag control scratch) := by
  qppm_prepare_closed [context, parameters]

theorem caller_final_source :
    (match ShorModAdd.caller.body with
      | .ite (.isZero (.var "cst")) .skip (.seq _ (.seq _ (.seq _ (.seq _ last)))) => some last
      | _ => none) = some copySource := by
  qppm_kernel_rfl

#verify_clean copyFlag
#verify_clean copy_conditions
#verify_clean previous_boundary
#verify_clean caller_final_source

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorModular
