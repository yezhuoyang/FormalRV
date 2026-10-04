import FormalRV.QParamSpecPPM.CertifiedControlledDrop
import FormalRV.QParamSpecPPM.CertifiedLoopSuccess
import FormalRV.QParamSpecPPM.CertifiedLoopConditions
import FormalRV.QParamSpecPPM.CertifiedLoopMetadata
import FormalRV.QParamSpecPPM.CertifiedLoopBounds

/-! A dropped controlled-rotation loop retains its complete accumulated error. -/

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedControlledDropLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc ScopedProductionCore
open ProductionDraft (Context)

def count (ctx : Context) (tf : Nat) :
    CitedScopeSummary.Summary ctx.pgs (tf + 3) ⟨.lit 0, []⟩
      CertifiedControlledDrop.target where
  out := CertifiedControlledDrop.target
  after := ⟨.lit 0, []⟩
  records := .add (.lit 0) (.add (.lit 0) (.lit 0))
  scope := rfl
  width := rfl

noncomputable def child (ctx : Context) (sf tf : Nat) (off q t k : GExpr)
    (s : Scope) (a : Cursor) :=
  some (CertifiedControlledDrop.certificate ctx sf tf s a off q t k)

noncomputable def build (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q t k : GExpr) :=
  CertifiedPacket.deriveLoop (s0 := s) (r0 := a) false v lo hi (count ctx tf)
    (child ctx sf tf off q t k)

theorem builds (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q t k : GExpr)
    (hygiene : loopLayoutOK v lo s.next (.lit 0) = true) :
    (build ctx sf tf s a off v lo hi q t k).isSome = true := by
  unfold build
  exact CertifiedPacket.deriveLoop_isSome v lo hi (count ctx tf)
    (child ctx sf tf off q t k) (.lit 0) rfl hygiene _ rfl rfl rfl

noncomputable def certificate (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q t k : GExpr)
    (hygiene : loopLayoutOK v lo s.next (.lit 0) = true) :=
  (build ctx sf tf s a off v lo hi q t k).get
    (builds ctx sf tf s a off v lo hi q t k hygiene)

theorem bounds (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q t k : GExpr)
    (hygiene : loopLayoutOK v lo s.next (.lit 0) = true) (env : VarEnv) :
    (certificate ctx sf tf s a off v lo hi q t k hygiene).packet.bounds env =
      Bounds.loop (fun j ↦
        ⟨RzTruncationPacket.error (k.eval ((v, lo.eval env ctx.ae + j) :: env) ctx.ae),
          1, 1, 1⟩) (hi.eval env ctx.ae - lo.eval env ctx.ae) := by
  exact CertifiedPacket.deriveLoop_bounds (ctx := ctx) (sf := sf + 2) (tf := tf + 3)
    (s0 := s) (r0 := a) false v lo hi (count ctx tf) (child ctx sf tf off q t k)
    (.lit 0) rfl hygiene _ rfl rfl rfl
    (certificate ctx sf tf s a off v lo hi q t k hygiene) (Option.some_get _).symm env

#verify_clean count
#verify_clean builds
#verify_clean certificate
#verify_clean bounds
end FormalRV.QParamSpecPPM.CertifiedControlledDropLoop
