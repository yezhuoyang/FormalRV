import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedCarryIntervals
import FormalRV.QParamSpecPPM.CertifiedRightLoopRules

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardCarry
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ToCirc ContextualAllocation
open ShorPrintedReadout (printedContext)
open ShorControlledCarry (Kind)
open ShorPrintedShiftedCarry (source target certificate)

noncomputable def count (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off record : GExpr) :=
  (certificate kind dim D R M cmap off (.lit 0) record).forget.scopeSummary

noncomputable def child (kind : Kind) (dim D R M : Nat) (off : GExpr)
    (s : CitedCallSemantics.Scope) (r : Cursor) :
    Option (CertifiedPacket.Certificate (printedContext dim D R M) 16 2049 s r off
      (source kind) (target kind)) :=
  if hs : s.names = [] then
    some (CertifiedPacket.atEntry
      (certificate kind dim D R M r.cmap off s.next r.base).forget
      (by cases s; cases hs; rfl) rfl)
  else none

noncomputable def loopBuild (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) :=
  CertifiedPacket.deriveLoop (s0 := ⟨site, []⟩) (r0 := ⟨record, cmap⟩)
    true "k" (.lit 0) (.var "bits") (count kind dim D R M cmap off record)
    (child kind dim D R M off)

theorem loop_builds (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :
    (loopBuild kind dim D R M cmap off site record).isSome = true := by
  have hy : loopLayoutOK "k" (.lit 0) site (.lit 103) = true := by
    simp [loopLayoutOK, FormalRV.Symbolic.NExpr.freeVars, hs]
  apply CertifiedPacket.deriveLoopH_isSome
    "k" (.lit 0) (.var "bits") (count kind dim D R M cmap off record)
    (child kind dim D R M off) (.lit 103)
    (by cases kind <;> qppm_kernel_rfl) hy
    (certificate kind dim D R M cmap off
      (addIndex site (mulIndex (loopOrdinal "k" (.lit 0)) (.lit 103)))
      (.add record (.mul (.sub (.var "k") (.lit 0))
        (recordPitch "k" (.var "bits") (count kind dim D R M cmap off record).records)))).forget
  · simp only [child]
    rfl
  · cases kind <;> qppm_kernel_rfl
  · cases kind <;> qppm_kernel_rfl

noncomputable def loopCertificate (kind : Kind) (dim D R M : Nat) (cmap : CMap)
    (off site record : GExpr) (hs : "k" ∉ site.freeVars []) :=
  (loopBuild kind dim D R M cmap off site record).get
    (loop_builds kind dim D R M cmap off site record hs)

#verify_clean loop_builds
#verify_clean loopCertificate
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPrintedShiftedForwardCarry
