import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorShiftedCarryContracts
import FormalRV.QParamSpecPPM.CertifiedUnitBounds

/-! Full unit bounds for Shor's three shifted carry chains. These refer to the actual
certificates with symbolic offset, scope and record entries, including their retained calls. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ContextualAllocation ScopedProductionCore
open ShorControlledCarry (Kind)

namespace ShorShiftedCarry

theorem certificate_unit_bounds (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (env : VarEnv) :
    (certificate kind dim D R M cmap off site record).packet.bounds env = Bounds.exact := by
  cases kind <;> qppm_kernel_rfl

attribute [local irreducible] certificate loopCertificate

theorem loop_unit_bounds (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (loopCertificate kind dim D R M cmap off site record hs).packet.bounds env =
      Bounds.exact := by
  have hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  let c := certificate kind dim D R M cmap off
    (addIndex site (mulIndex (.var "k") (.lit 103)))
    (.add record (.mul (.var "k")
      (recordPitch "k" (.var "bits") (count kind dim D R M cmap off record).records)))
  trans Bounds.down (fun k ↦ c.packet.bounds (("k", k) :: env))
    ((GExpr.var "bits").eval env [])
  · refine CertifiedBackwardLocal.deriveLoop_bounds
      (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
      "k" (.var "bits") (count kind dim D R M cmap off record)
      (child kind dim D R M off) (.lit 103) ?_ hy c ?_ ?_ ?_
      (loopCertificate kind dim D R M cmap off site record hs) ?_ env
    · cases kind <;> qppm_kernel_rfl
    · simp only [child, dif_pos rfl]
      rfl
    · cases kind <;> qppm_kernel_rfl
    · cases kind <;> qppm_kernel_rfl
    · unfold loopCertificate
      exact (Option.some_get _).symm
  · exact Bounds.down_exact _ _ (fun _ ↦ certificate_unit_bounds kind dim D R M cmap _ _ _ _)

#verify_clean certificate_unit_bounds
#verify_clean loop_unit_bounds
end ShorShiftedCarry

namespace ShorShiftedForwardCarry
attribute [local irreducible] ShorShiftedCarry.certificate loopCertificate

theorem loop_unit_bounds (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (loopCertificate kind dim D R M cmap off site record hs).packet.bounds env =
      Bounds.exact := by
  have hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  let c := ShorShiftedCarry.certificate kind dim D R M cmap off
    (addIndex site (mulIndex (loopOrdinal "k" (.lit 0)) (.lit 103)))
    (.add record (.mul (.sub (.var "k") (.lit 0))
      (recordPitch "k" (.var "bits") (count kind dim D R M cmap off record).records)))
  trans Bounds.loop (fun k ↦ c.forget.packet.bounds (("k", 0 + k) :: env))
    ((GExpr.var "bits").eval env [] - 0)
  · refine CertifiedPacket.deriveLoop_bounds
      (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
      true "k" (.lit 0) (.var "bits") (count kind dim D R M cmap off record)
      (child kind dim D R M off) (.lit 103) ?_ hy c.forget ?_ ?_ ?_
      (loopCertificate kind dim D R M cmap off site record hs) ?_ env
    · cases kind <;> qppm_kernel_rfl
    · simp only [child, dif_pos rfl]
      rfl
    · cases kind <;> qppm_kernel_rfl
    · cases kind <;> qppm_kernel_rfl
    · unfold loopCertificate
      exact (Option.some_get _).symm
  · apply Bounds.loop_exact
    intro k
    exact ShorShiftedCarry.certificate_unit_bounds kind dim D R M cmap _ _ _ _

#verify_clean loop_unit_bounds
end ShorShiftedForwardCarry

namespace ShorShiftedDescendingClosed
attribute [local irreducible] ShorShiftedCarry.loopCertificate

theorem unit_bounds (kind : ShorCarryChain.Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called kind dim D R M cmap off site record hs).packet.bounds env = Bounds.exact := by
  unfold called
  rw [CertifiedPacket.callWithEntryBodies_bounds, CertifiedBackwardLocal.forget_bounds]
  exact ShorShiftedCarry.loop_unit_bounds (leafKind kind) dim D R M cmap off site record hs env

#verify_clean unit_bounds
end ShorShiftedDescendingClosed

namespace ShorShiftedMajorityClosed
attribute [local irreducible] ShorShiftedForwardCarry.loopCertificate

theorem unit_bounds (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) (env : VarEnv) :
    (called dim D R M cmap off site record hs).packet.bounds env = Bounds.exact := by
  unfold called
  rw [CertifiedPacket.callWithEntryBodies_bounds]
  exact ShorShiftedForwardCarry.loop_unit_bounds .maj dim D R M cmap off site record hs env

#verify_clean unit_bounds
end ShorShiftedMajorityClosed
end FormalRV.Audit.CompilationApproximation_2026_09_05
