import FormalRV.Audit.Jacinto2026.Semantic.Compilation.Admission.Contracts

/-!
# Jacinto2026 admission: the coset preparation

The comparator's phase and the controlled constant adder's release are leaves; the controlled
constant adder calls its release; each step of the coset preparation calls the adder and, on a
measured `1`, the comparator, at the step's record base `cb + k·(2·nL)`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Audit.Jacinto2026.Compilation

variable (Q D : Nat) (ae : ArrEnv)

theorem ok_scComparePhase : GadgetOK Q D ae "jcScComparePhase" := by
  gadget_intro
  obtain ⟨rfl, h1, hx, hc, hxc, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl

theorem ok_scUncompute : GadgetOK Q D ae "jcScUncompute" := by
  gadget_intro
  obtain ⟨rfl, h2, hc, hz, hcQ, hcz, hcc, hzc, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl

theorem ok_scCtrlAddConst : GadgetOK Q D ae "jcScCtrlAddConst" := by
  gadget_intro
  obtain ⟨rfl, h2, hc, hz, hcQ, hcz, hcc, hzc, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl
  callk
  all_goals omega

theorem ok_cosetInit : GadgetOK Q D ae "jcCosetInit" := by
  gadget_intro
  obtain ⟨rfl, h2, hc, hz, hcQ, hcz, hcc, hzc, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  refine fun k hk ↦ ?_
  have hm : k * (2 * lk "nL") + 2 * lk "nL" ≤ lk "nc" * (2 * lk "nL") := by
    have := Nat.mul_le_mul_right (2 * lk "nL") (show k + 1 ≤ lk "nc" by omega)
    rwa [Nat.succ_mul] at this
  obl
  all_goals (callk; all_goals omega)

end FormalRV.Audit.Jacinto2026.Compilation.Admission
