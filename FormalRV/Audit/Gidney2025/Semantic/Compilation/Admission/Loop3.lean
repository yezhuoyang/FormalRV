import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Arith

/-!
# Gidney2025 admission: the third loop and its reversal

`gLoop3` (its `W3a − 2` rounds of `W3b` steps), and the reverse family: the half rounds, a round
with its vent correction, the rounds, and `gUnloop3`.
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

theorem ok_loop3 : GadgetOK Q D ae "gLoop3" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  have h0 := mul_le_of_le (lk "w3") hpre.2.1
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  refine ⟨by callk <;> obl', by callk <;> obl', by callk <;> obl',
    fun j hj ↦ ⟨fun k hk ↦ ?_, by callk <;> obl', ?_⟩, by callk <;> obl'⟩
  · have h1 := mul_step (lk "w3") (show 2 + j < lk "W3a" by omega)
    have h2 := mul_step (lk "w3") hk
    have h3 := mul_step (y3W (lk "w3") (lk "ell")) hk
    have h4 := mul_step (x3W (lk "w3") (lk "W3b") (lk "ell")) hj
    have h5 := mul_step (lk "W3b") hj
    simp only [y3W, x3W] at h3 h4
    callk <;> obl'
  · have h4 := mul_step (x3W (lk "w3") (lk "W3b") (lk "ell")) hj
    simp only [x3W] at h4
    callk <;> obl'

theorem ok_halfA : GadgetOK Q D ae "gUnloop3HalfA" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  intro k hk
  have h1 := mul_step (lk "w3") (show lk "W3a" - 1 - lk "u2" < lk "W3a" by omega)
  have h2 := mul_step (lk "w3") (show lk "W3b" - 1 - k < lk "W3b" by omega)
  have h3 := mul_step (ruW (lk "w3") (lk "ell")) hk
  simp only [ruW] at h3
  callk <;> obl'

theorem ok_halfB : GadgetOK Q D ae "gUnloop3HalfB" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  intro k hk
  have h1 := mul_step (lk "w3") (show lk "W3a" - 1 - lk "u2" < lk "W3a" by omega)
  have h2 := mul_step (lk "w3") (show lk "W3b" - 1 - k < lk "W3b" by omega)
  have h3 := mul_step (ruW (lk "w3") (lk "ell")) hk
  have h4 := mul_step (lk "W3b") (show lk "W3a" - 3 - lk "u2" < lk "W3a" - 2 by omega)
  simp only [ruW] at h3
  callk <;> obl'

theorem ok_round : GadgetOK Q D ae "gUnloop3Round" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  have h1 := mul_step (x3W (lk "w3") (lk "W3b") (lk "ell"))
    (show lk "W3a" - 3 - lk "u2" < lk "W3a" - 2 by omega)
  have h2 : 2 * lk "W3b" * ruW (lk "w3") (lk "ell") =
      lk "W3b" * ruW (lk "w3") (lk "ell") + lk "W3b" * ruW (lk "w3") (lk "ell") := by ring
  simp only [x3W, ruW] at h1 h2
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  obl'
  all_goals (callk <;> obl')

theorem ok_rounds : GadgetOK Q D ae "gUnloop3Rounds" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  intro u hu
  have h1 := mul_step (2 * lk "W3b" * ruW (lk "w3") (lk "ell")) hu
  simp only [ruW] at h1
  callk <;> obl'

include hQD in
theorem ok_unloop3 : GadgetOK Q D ae "gUnloop3" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  have h0 := mul_le_of_le (lk "w3") hpre.2.1
  have h1 := pow_double hpre.1.1
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval, paritySel, parBodyOK,
    FormalRV.Descent.Passes.srcL, FormalRV.Descent.Passes.srcI, FormalRV.Descent.Passes.parLeaf,
    FormalRV.Descent.Passes.leafFree, FormalRV.Descent.Passes.leafWires,
    FormalRV.Symbolic.NExpr.freeVars]
  obl'
  all_goals (callk <;> obl')

#verify_clean ok_loop3
#verify_clean ok_halfA
#verify_clean ok_halfB
#verify_clean ok_round
#verify_clean ok_rounds
#verify_clean ok_unloop3

end FormalRV.Audit.Gidney2025.Compilation.Admission
