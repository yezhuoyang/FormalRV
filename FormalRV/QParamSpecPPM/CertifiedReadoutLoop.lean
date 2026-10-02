import FormalRV.QParamSpecPPM.CertifiedPrintedMeasurement
import FormalRV.QParamSpecPPM.CertifiedLoopSuccess
import FormalRV.QParamSpecPPM.CertifiedLoopConditions
import FormalRV.QParamSpecPPM.CertifiedUnitBounds

/-! Printed corrected readout at an arbitrary caller allocation entry. The existing loop
constructor checks scope and record layout; each measurement retains its clean-ancilla
admission conditions. No fresh-root assumption is used. -/

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedReadoutLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc ScopedProductionCore
open ProductionDraft (Context)

def target (q r : GExpr) : QParamPPMAST :=
  ContractiveMeasurementPacket.readoutTarget q r

def count (ctx : Context) (tf : Nat) (q r : GExpr) :
    CitedScopeSummary.Summary ctx.pgs (tf + 3) ⟨.lit 0, []⟩ (target q r) where
  out := target q r
  after := ⟨.lit 0, []⟩
  records := .add (.lit 0) (.lit 0)
  scope := rfl
  width := rfl

noncomputable def child (ctx : Context) (sf tf : Nat) (off q r : GExpr)
    (s : Scope) (a : Cursor) :
    Option (CertifiedPacket.Certificate ctx (sf + 3) (tf + 3) s a off
      (Circ.mzInto q r) (target q r)) :=
  some (CertifiedPrintedMeasurement.readout ctx sf (tf + 3) s ⟨s.next, []⟩ a off q r rfl)

noncomputable def build (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q r : GExpr) :=
  CertifiedPacket.deriveLoop (s0 := s) (r0 := a) false v lo hi (count ctx tf q r)
    (child ctx sf tf off q r)

theorem builds (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q r : GExpr)
    (hygiene : loopLayoutOK v lo s.next (.lit 0) = true) :
    (build ctx sf tf s a off v lo hi q r).isSome = true := by
  unfold build
  exact CertifiedPacket.deriveLoop_isSome v lo hi (count ctx tf q r)
    (child ctx sf tf off q r) (.lit 0) rfl hygiene _ rfl rfl rfl

noncomputable def certificate (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q r : GExpr)
    (hygiene : loopLayoutOK v lo s.next (.lit 0) = true) :=
  (build ctx sf tf s a off v lo hi q r).get
    (builds ctx sf tf s a off v lo hi q r hygiene)

theorem unit_bounds (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q r : GExpr)
    (hygiene : loopLayoutOK v lo s.next (.lit 0) = true) (env : VarEnv) :
    (certificate ctx sf tf s a off v lo hi q r hygiene).packet.bounds env =
      Bounds.exact := by
  trans Bounds.loop (fun _ ↦ Bounds.exact) (hi.eval env ctx.ae - lo.eval env ctx.ae)
  · exact CertifiedPacket.deriveLoop_bounds (ctx := ctx) (sf := sf + 3) (tf := tf + 3)
      (s0 := s) (r0 := a) false v lo hi (count ctx tf q r) (child ctx sf tf off q r)
      (.lit 0) rfl hygiene _ rfl rfl rfl
      (certificate ctx sf tf s a off v lo hi q r hygiene) (Option.some_get _).symm env
  · exact Bounds.loop_exact _ _ (fun _ ↦ rfl)

#verify_clean count
#verify_clean child
#verify_clean builds
#verify_clean certificate
#verify_clean unit_bounds
end FormalRV.QParamSpecPPM.CertifiedReadoutLoop
