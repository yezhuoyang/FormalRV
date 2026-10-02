import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlActualLoop

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlProgram
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.CorpusShorRow (shorEnv shProgC)
open FormalRV.QParamSpec.CorpusShorRow.WireA
open FormalRV.QParamSpec.CorpusShorRow.Modexp
open FormalRV.QParamSpec.CorpusShorRow.NparHPin
open FormalRV.QParamSpec.BasisAncillaFreshness (lower_seq_inv)
open FormalRV.QParamSpec.CorpusShor (shGadgets revN)
open FormalRV.QParam.Ex1 (bandAssign hBandCom)
open FormalRV.Audit.Vanilla.CtrlDescend
open Matrix

def head : Circ := .call "nparH" [.var "m", .lit 0] (.gen (.var "#i"))
def tail : Circ :=
  .seq (.call "qftInv" [.var "m", .lit 0] (.gen (.var "#i")))
    (.call "measurePhase" [.var "m", .lit 0, .var "rec", .add (.var "rec") (.var "m")]
      (.gen (.var "#i")))

theorem target_shape :
    shProgCtrlFree = .seq head (.seq ShorControlActualLoop.target tail) := by
  qppm_kernel_rfl

theorem head_environment (env : VarEnv) :
    elabAt shGadgetsCtl [] 70 env head = elabAt shGadgets [] 70 env head := by
  qppm_kernel_rfl

theorem tail_environment (env : VarEnv) :
    elabAt shGadgetsCtl [] 69 env tail = elabAt shGadgets [] 69 env tail := by
  qppm_kernel_rfl

theorem target_elaboration (env : VarEnv) :
    elabAt shGadgetsCtl [] 71 env shProgCtrlFree =
      .seq (elabAt shGadgets [] 70 env head)
        (.seq (elabAt shGadgetsCtl [] 69 env ShorControlActualLoop.target)
          (elabAt shGadgets [] 69 env tail)) := by
  rw [target_shape, elab_seq, elab_seq, head_environment, tail_environment]

theorem bridge (dim m bits N a ainv rec R : Nat) (T : BaseCom dim)
    (hR : R = revN bits 1) (hb : 1 ≤ bits) (hfit : m + (4 * bits + 6) < dim)
    (ht : PendingCompiler.SourceAt shGadgetsCtl 71 [] dim
      (shorEnv m bits N a ainv rec) 0 shProgCtrlFree T) :
    ∃ S : BaseCom dim,
      PendingCompiler.SourceAt shGadgets 71 [] dim (shorEnv m bits N a ainv rec) 0 shProgC S ∧
      c_eval T (f_to_vec dim (bandAssign m bits R) * (f_to_vec dim (bandAssign m bits R))ᴴ) =
        c_eval S (f_to_vec dim (bandAssign m bits R) * (f_to_vec dim (bandAssign m bits R))ᴴ) := by
  change (elabAt shGadgetsCtl [] 71 (shorEnv m bits N a ainv rec) shProgCtrlFree).toBaseCom
    [] dim (shorEnv m bits N a ainv rec) 0 = some T at ht
  rw [target_elaboration] at ht
  obtain ⟨H, Rest, hh, hr, rfl⟩ := lower_seq_inv [] ht
  obtain ⟨L, Tail, hl, htail, rfl⟩ := lower_seq_inv [] hr
  have heq : H = hBandCom dim 0 m := Option.some.inj (hh.symm.trans
    (nparH_call_lowers_at_shor dim 67 m (shorEnv m bits N a ainv rec)
      (shorEnv m bits N a ainv rec) rfl))
  have leq : L = loopCom (ShorControlActualLoop.cell dim m bits N a ainv) m :=
    Option.some.inj (hl.symm.trans
      (ShorControlActualLoop.execution dim m bits N a ainv rec _))
  subst H L
  refine ⟨Com.useq (hBandCom dim 0 m)
    (Com.useq (loopCom (shCell dim m bits N a ainv) m) Tail), ?_, ?_⟩
  · change (elabAt shGadgets [] (39 + 20 + 12) (shorEnv m bits N a ainv rec)
      shProgC).toBaseCom [] dim (shorEnv m bits N a ainv rec) 0 = _
    rw [shProgC_elab_split]
    exact FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq dim []
      (shorEnv m bits N a ainv rec) 0 _ _ _ _ hh
      (FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq dim []
        (shorEnv m bits N a ainv rec) 0 _ _ _ _
        (shModLoop_lowers dim m bits N a ainv rec 39 _) htail)
  · have eq := ShorControlActualLoop.after_hadamard dim m bits N a ainv R hR hb hfit
    simp only [c_eval_useq] at eq ⊢
    rw [eq]

#verify_clean target_shape
#verify_clean head_environment
#verify_clean tail_environment
#verify_clean target_elaboration
#verify_clean bridge
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlProgram
