import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorAdderContracts

/-! Actual initial masked preparation for the controlled conditional-adder caller. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondAdd

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

noncomputable def prepFirst (dim D R M : Nat) :
    CitedCallDraft.Draft (context dim D R M) 21 131
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
      (ShorControlledPrep.source .masked) (ShorControlledPrep.target .masked) :=
  CitedCallDraft.call (ShorControlledPrep.source_lookup .masked)
    (ShorControlledPrep.target_lookup .masked)
    ((CitedCallFrontend.localDraft (context dim D R M) 20 130
      ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ (.lit 0)
      (ShorControlledPrep.gadget .masked).body
      (ShorControlledPrep.targetGadget .masked).body).get (by qppm_kernel_rfl))

def parameters (bits base cst flag control scratch : Nat) : VarEnv :=
  [("bits", bits), ("base", base), ("cst", cst), ("flag", flag),
    ("__cw", control), ("__anc", scratch)]

theorem prefix_conditions (dim D R M bits base cst flag control scratch : Nat)
    (hdata : base + 2 * bits < D) (hf : flag < D) (hc : control < D)
    (hfc : flag ≠ control)
    (hflag : flag < base ∨ base + 2 * bits < flag)
    (hcontrol : control < base ∨ base + 2 * bits < control)
    (hanc : D + 21 * bits ≤ R) (hrec : R + 63 * bits ≤ M) (hfit : M < dim) :
    (prepFirst dim D R M).conditions (parameters bits base cst flag control scratch) := by
  qppm_solve_closed [context, parameters, ShorControlledPrep.args, GExpr.subst]

#verify_clean prepFirst
#verify_clean prefix_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCondAdd
