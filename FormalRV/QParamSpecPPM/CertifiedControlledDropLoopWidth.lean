import FormalRV.QParamSpecPPM.CertifiedControlledDropLoop
import FormalRV.QParamSpecPPM.CertifiedLoopSizeExact

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedControlledDropLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc
open ProductionDraft (Context)

theorem width (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q t k : GExpr)
    (hygiene : loopLayoutOK v lo s.next (.lit 0) = true) :
    (certificate ctx sf tf s a off v lo hi q t k hygiene).width =
      .mul (.sub hi lo) (.add (.lit 0) (.add (.lit 0) (.lit 0))) := by
  exact CertifiedPacket.deriveLoop_width
    (ctx := ctx) (sf := sf + 2) (tf := tf + 3) (s0 := s) (r0 := a)
    v lo hi (count ctx tf) (child ctx sf tf off q t k)
    (.lit 0) rfl hygiene _ rfl rfl rfl
    (certificate ctx sf tf s a off v lo hi q t k hygiene) (Option.some_get _).symm

#verify_clean width
end FormalRV.QParamSpecPPM.CertifiedControlledDropLoop
