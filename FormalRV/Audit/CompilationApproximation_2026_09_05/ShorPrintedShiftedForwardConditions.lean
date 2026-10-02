import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardCarry
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarryIntervals

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ContextualAllocation
open ShorControlledCarry (Kind)
open ShorPrintedShiftedCarry (certificate)
attribute [local irreducible] certificate loopCertificate

noncomputable def recordStep (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off record : GExpr) : GExpr :=
  recordPitch "k" (.var "bits") (count kind dim D R M cmap off record).records

theorem record_step_eval (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off record : GExpr) (env : VarEnv) :
    (recordStep kind dim D R M cmap off record).eval env [] = 309 := by
  cases kind <;> qppm_kernel_rfl

theorem loop_conditions (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (loopCertificate kind dim D R M cmap off site record hs).packet.conditions env ↔
      let step := recordStep kind dim D R M cmap off record
      let c := certificate kind dim D R M cmap off
        (addIndex site (mulIndex (loopOrdinal "k" (.lit 0)) (.lit 103)))
        (.add record (.mul (.sub (.var "k") (.lit 0)) step))
      let start := R + record.eval env []
      D ≤ start ∧ start + step.eval env [] * (GExpr.var "bits").eval env [] ≤ M ∧
        M < dim ∧ ∀ k < (GExpr.var "bits").eval env [],
          let inner := ("k", 0 + k) :: env
          off.eval inner [] = off.eval env [] ∧
          c.packet.lo inner = start + step.eval env [] * k ∧
          c.packet.hi inner = start + step.eval env [] * (k + 1) ∧
          c.packet.conditions inner := by
  have hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  let c := certificate kind dim D R M cmap off
    (addIndex site (mulIndex (loopOrdinal "k" (.lit 0)) (.lit 103)))
    (.add record (.mul (.sub (.var "k") (.lit 0))
      (recordStep kind dim D R M cmap off record)))
  refine CertifiedPacket.deriveLoopH_conditions
    (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
    "k" (.lit 0) (.var "bits") (count kind dim D R M cmap off record)
    (child kind dim D R M off) (.lit 103) ?_ hy c.forget ?_ ?_ ?_
    (loopCertificate kind dim D R M cmap off site record hs) ?_ env
  · cases kind <;> qppm_kernel_rfl
  · simp only [child]
    rfl
  · cases kind <;> qppm_kernel_rfl
  · cases kind <;> qppm_kernel_rfl
  · unfold loopCertificate
    exact (Option.some_get _).symm
#verify_clean record_step_eval
#verify_clean loop_conditions
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardCarry

