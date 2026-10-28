import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Arith
import FormalRV.Compile.SysPasses.ProverFacts

/-!
# Gidney2025 admission: the loop steps

The QFT measurement, the first loop, the second loop and its reversal (steps and loops), the
third-loop step and its reverse step, the fourth-loop step and the fourth loop.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.Gidney2025.Compilation
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
theorem ok_qftMeasure : GadgetOK Q D ae "gQftMeasure" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  refine ⟨?_, fun u hu ↦ ?_⟩
  · callk <;> obl'
  · have := mul_step (lk "g" - 1) hu
    obl'
    all_goals (callk <;> obl')

include hQD in
theorem ok_loop1 : GadgetOK Q D ae "gLoop1" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  intro j hj
  have := mul_step (r1W (lk "w1") (lk "D")) hj
  simp only [r1W] at this
  obl'
  all_goals (callk <;> obl')

theorem ok_loop2Step : GadgetOK Q D ae "gLoop2Step" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  obl'
  all_goals (callk <;> obl')

theorem ok_unloop2Step : GadgetOK Q D ae "gUnloop2Step" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  obl'
  all_goals (callk <;> obl')

theorem ok_loop2 : GadgetOK Q D ae "gLoop2" := by
  gadget_intro
  obtain ⟨rfl, hcl, hclD, hdb, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  intro u hu
  have := loop2_rec hu hcl
  callk <;> obl'

theorem ok_unloop2 : GadgetOK Q D ae "gUnloop2" := by
  gadget_intro
  obtain ⟨rfl, hcl, hclD, hdb, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  intro u hu
  have := unloop2_rec hu hcl
  callk <;> obl'

include hQD in
theorem ok_loop3Step : GadgetOK Q D ae "gLoop3Step" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl'
  all_goals (callk <;> obl')

set_option maxHeartbeats 1000000 in
include hQD in
theorem ok_loop4Step : GadgetOK Q D ae "gLoop4Step" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  have h1 := pow_halves hpre.1.1
  have h2 := FormalRV.Compile.SysPasses.ProverFacts.pow_mono _ _ (show lk "w4" / 2 ≤ lk "w4" by omega)
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval, paritySel, parBodyOK,
    FormalRV.Descent.Passes.srcL, FormalRV.Descent.Passes.srcI, FormalRV.Descent.Passes.parLeaf,
    FormalRV.Descent.Passes.leafFree, FormalRV.Descent.Passes.leafWires,
    FormalRV.Symbolic.NExpr.freeVars]
  obl'
  all_goals (callk <;> obl')

set_option maxHeartbeats 1000000 in
include hQD in
theorem ok_unloop3Step : GadgetOK Q D ae "gUnloop3Step" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  have h1 := pow_double hpre.1.1
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval, paritySel, parBodyOK,
    FormalRV.Descent.Passes.srcL, FormalRV.Descent.Passes.srcI, FormalRV.Descent.Passes.parLeaf,
    FormalRV.Descent.Passes.leafFree, FormalRV.Descent.Passes.leafWires,
    FormalRV.Symbolic.NExpr.freeVars]
  obl'
  all_goals (callk <;> obl')

theorem ok_loop4 : GadgetOK Q D ae "gLoop4" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  intro j hj
  have h1 := mul_step (r4W (lk "w4") (lk "f")) hj
  have h2 := mul_step (lk "w4") hj
  simp only [r4W] at h1
  callk <;> obl'

#verify_clean ok_qftMeasure
#verify_clean ok_loop1
#verify_clean ok_loop2Step
#verify_clean ok_unloop2Step
#verify_clean ok_loop2
#verify_clean ok_unloop2
#verify_clean ok_loop3Step
#verify_clean ok_loop4Step
#verify_clean ok_unloop3Step
#verify_clean ok_loop4

end FormalRV.Audit.Gidney2025.Compilation.Admission
