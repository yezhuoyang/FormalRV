import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlLoop
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlCell

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlActualLoop
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam FormalRV.QParamSpecPPM.SourceExecution
open FormalRV.QParamSpec.CorpusShorRow.WireA
open FormalRV.QParamSpec.CorpusShorRow.Modexp
open FormalRV.QParamSpec.CorpusShorRow (shorEnv)
open FormalRV.QParamSpec.CorpusShorRow.WorkBand (bandOver_eq_bandOverW)
open FormalRV.QParam.Ex1 (bandAssign hBandCom hBandCom_makes_uniform_over)
open FormalRV.QParamSpec.CorpusShor (revN)
open FormalRV.Audit.Vanilla.CtrlDescend
open FormalRV.QParamSpec.BasisRail (gateCom)
open ShorControlStep
open Matrix

noncomputable def cell (dim m bits N a ainv k : Nat) : BaseCom dim :=
  copied dim k m bits (gateCom dim
    (ShorControlMCPQuantum.targetGate bits N (mcpCst m N a k) (mcpCst m N ainv k) m))

def target : Circ := .forRange "j" (.lit 0) (.var "m") ShorControlCell.target

theorem cell_execution (dim m bits N a ainv rec k : Nat) :
    At shGadgetsCtl 68 [] dim (envJ m bits N a ainv rec k) 0 ShorControlCell.target
      (cell dim m bits N a ainv k) :=
  ShorControlCell.target_execution dim m bits N a ainv rec k _
    (ShorControlMCPQuantum.target_execution dim bits N _ _ m)

theorem cell_quantum (dim m bits N a ainv k : Nat) (hb : 1 ≤ bits)
    (hk : k < m) (hfit : m + (4 * bits + 6) < dim)
    (f f' : Nat → Bool) (hf : Clean m bits f) (hf' : Clean m bits f') :
    c_eval (cell dim m bits N a ainv k) (f_to_vec dim f * (f_to_vec dim f')ᴴ) =
      c_eval (shCell dim m bits N a ainv k) (f_to_vec dim f * (f_to_vec dim f')ᴴ) := by
  obtain ⟨T, ht, hq⟩ := ShorControlCell.quantum dim m bits N a ainv 0 k hb hk hfit
  have eq := Option.some.inj ((ht []).symm.trans
    (cell_execution dim m bits N a ainv 0 k []))
  subst T
  exact hq f f' hf hf'

theorem execution (dim m bits N a ainv rec : Nat) :
    At shGadgetsCtl 69 [] dim (shorEnv m bits N a ainv rec) 0 target
      (loopCom (cell dim m bits N a ainv) m) := by
  intro reader
  rw [target, elab_forRange]
  exact toBaseCom_unrollAsc_bounded [] reader 0 _ _ m
    (fun k _ ↦ cell_execution dim m bits N a ainv rec k reader)

theorem clean_state (m bits x u : Nat) : Clean m bits (mcpState m bits x u) :=
  ⟨mcpState_work m bits x u _ (by omega), mcpState_work m bits x u _ (by omega),
    mcpState_work m bits x u _ (by omega), mcpState_work m bits x u _ (by omega)⟩

theorem after_hadamard (dim m bits N a ainv R : Nat)
    (hR : R = revN bits 1) (hb : 1 ≤ bits) (hfit : m + (4 * bits + 6) < dim) :
    c_eval (Com.useq (hBandCom dim 0 m) (loopCom (cell dim m bits N a ainv) m))
      (f_to_vec dim (bandAssign m bits R) * (f_to_vec dim (bandAssign m bits R))ᴴ) =
    c_eval (Com.useq (hBandCom dim 0 m) (loopCom (shCell dim m bits N a ainv) m))
      (f_to_vec dim (bandAssign m bits R) * (f_to_vec dim (bandAssign m bits R))ᴴ) := by
  have hbg : ∀ i, i < m → bandAssign m bits R (0 + i) = false := by
    intro i hi
    simp only [bandAssign]
    rw [if_neg]
    omega
  have hmcp : ∀ x, FormalRV.QParam.Ex1W.bandOverW (bandAssign m bits R) (fun i ↦ 0 + i) m x
      = mcpState m bits x 1 := by
    intro x
    rw [← bandOver_eq_bandOverW (bandAssign m bits R) 0 m x]
    exact bandOver_eq_mcpState m bits R 1 x hR
  simp only [c_eval_useq]
  rw [hBandCom_makes_uniform_over dim 0 (bandAssign m bits R) m (by omega) hbg]
  simp only [hmcp]
  rw [Finset.smul_sum]
  exact ShorControlLoop.superposition dim m bits N a ainv m hb hfit (Nat.le_refl m)
    (cell dim m bits N a ainv) (fun k hk ↦ cell_quantum dim m bits N a ainv k hb hk hfit)
    (Finset.range (2 ^ m)) (fun _ ↦ ((Real.sqrt 2 / 2 : ℂ)) ^ m)
    (fun x ↦ mcpState m bits x 1) (fun x _ ↦ clean_state m bits x 1)

#verify_clean cell_execution
#verify_clean cell_quantum
#verify_clean execution
#verify_clean clean_state
#verify_clean after_hadamard
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlActualLoop
