import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlStep

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlCell
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam FormalRV.QParamSpecPPM.SourceExecution
open FormalRV.QParamSpec.CorpusShorRow.WireA
open FormalRV.QParamSpec.CorpusShorRow.Modexp
open FormalRV.Audit.Vanilla.CtrlDescend
open FormalRV.Descent.CtrlGadget
open ShorControlStep
open Matrix

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

def target : Circ := (elimCtrlG shSlots shAnc shModCell).getD .skip

theorem target_expansion_raw (m bits N a ainv rec k : Nat) :
    elabAt shGadgetsCtl [] 68
      (("j", k) :: FormalRV.QParamSpec.CorpusShorRow.shorEnv m bits N a ainv rec) target =
      .seq (.seq (.CX (.lit k) (.lit (m + (4 * bits + 5))))
        (.embed (.lit m) (elabAt shGadgetsCtl [] 64
          (ShorControlMCPQuantum.parameters bits N (mcpCst m N a k) (mcpCst m N ainv k))
          ShorControlMCPParsed.transformed.body)))
        (.CX (.lit k) (.lit (m + (4 * bits + 5)))) := by
  qppm_kernel_rfl

theorem target_execution (dim m bits N a ainv rec k : Nat) (T : BaseCom dim)
    (ht : At shGadgetsCtl 64 [] dim
      (ShorControlMCPQuantum.parameters bits N (mcpCst m N a k) (mcpCst m N ainv k)) m
      ShorControlMCPParsed.transformed.body T) :
    At shGadgetsCtl 68 [] dim (envJ m bits N a ainv rec k) 0 target
      (copied dim k m bits T) := by
  intro reader
  simp only [envJ, Nat.zero_add]
  rw [target_expansion_raw]
  simp only [Circ.toBaseCom, nexpr_eval, Nat.zero_add, ht reader]
  rfl

theorem quantum (dim m bits N a ainv rec k : Nat)
    (hb : 1 ≤ bits) (hk : k < m) (hfit : m + (4 * bits + 6) < dim) :
    ∃ T : BaseCom dim,
      At shGadgetsCtl 68 [] dim (envJ m bits N a ainv rec k) 0 target T ∧
      ∀ f f' : Nat → Bool, Clean m bits f → Clean m bits f' →
        c_eval T (f_to_vec dim f * (f_to_vec dim f')ᴴ) =
          c_eval (shCell dim m bits N a ainv k) (f_to_vec dim f * (f_to_vec dim f')ᴴ) := by
  obtain ⟨T, ht, hq⟩ := copied_quantum dim bits N (mcpCst m N a k)
    (mcpCst m N ainv k) m k hb hk hfit
  refine ⟨copied dim k m bits T, target_execution dim m bits N a ainv rec k T ht, ?_⟩
  intro f f' hf hf'
  simpa only [source_shift, shCell] using hq f f' hf hf'

#verify_clean target_expansion_raw
#verify_clean target_execution
#verify_clean quantum
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlCell
