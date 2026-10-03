import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedQft
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorStatements

/-! The inverse-QFT call with the actual whole-program arguments m and zero. Its complete
bound is stated for an arbitrary parameter environment, so a later source-spec row can reuse it. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedActualQft
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore
open ShorPrintedReadout (printedContext printedRawGs printed_library)

def target : QParamPPMAST := .call "qftInv" [.var "m", .lit 0] MapExpr.idM

noncomputable def generated (dim D R M : Nat) :
    CertifiedSavedFrontend.Generated (printedContext dim D R M) 33
      ShorStatements.qftInvStmt printedRawGs target :=
  (CertifiedSavedFrontend.build (printedContext dim D R M)
    (CertifiedPrintedFrontend.bodies (printedContext dim D R M)
      (fun _ _ _ _ _ _ _ _ ↦ none) 3) 33
    ShorStatements.qftInvStmt printedRawGs target printed_library).get (by qppm_kernel_rfl)

attribute [local irreducible] generated

theorem bounds_shape (dim D R M : Nat) (env : VarEnv) :
    (generated dim D R M).draft.bounds env = Bounds.seq
      (Bounds.loop (fun i ↦ Bounds.seq
        (Bounds.loop (fun s ↦ ⟨RzTruncationPacket.error ((0 + i) - (0 + s)), 1, 1, 1⟩)
          ((0 + i) - 0)) Bounds.exact) ((GExpr.var "m").eval env [] - 0))
      (Bounds.loop (fun _ ↦ Bounds.exact) (((GExpr.var "m").eval env [] / 2) - 0)) := by
  qppm_kernel_rfl

theorem full_bounds (dim D R M : Nat) (env : VarEnv) :
    (generated dim D R M).draft.bounds env =
      ⟨ShorQftError.phaseError ((GExpr.var "m").eval env []), 1, 1, 1⟩ := by
  rw [bounds_shape]
  simp [Bounds.loop_unit, Bounds.seq, Bounds.exact, ShorQftError.phaseError]

theorem conditions (dim D R M : Nat) (env : VarEnv)
    (hdata : (GExpr.var "m").eval env [] ≤ D)
    (hanc : D + 3 * (GExpr.var "m").eval env [] +
      9 * ((GExpr.var "m").eval env [] / 2) ≤ R)
    (hrec : R + 9 * (GExpr.var "m").eval env [] +
      27 * ((GExpr.var "m").eval env [] / 2) ≤ M) (hfit : M < dim) :
    (generated dim D R M).draft.conditions env := by
  qppm_prepare_closed [printedContext, ShorLocalCallees.context]

#verify_clean generated
#verify_clean bounds_shape
#verify_clean full_bounds
#verify_clean conditions
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedActualQft
