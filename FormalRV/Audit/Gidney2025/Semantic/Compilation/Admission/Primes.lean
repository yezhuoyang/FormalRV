import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Arith
import FormalRV.Compile.SysPasses.ProverFacts

/-!
# Gidney2025 admission: one prime, all primes, the tail, the approximate modexp

These gadgets read the program's register layout from the environment (`Lay`): their formals
are only record bases (and the prime index), the registers are the program's.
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
theorem ok_tail : GadgetOK Q D ae "tailAfterPrimes" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  have h1 := pow_halves hpre.1.1
  have h2 := FormalRV.Compile.SysPasses.ProverFacts.pow_mono _ _ (show lk "w1" / 2 ≤ lk "w1" by omega)
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval, paritySel, parBodyOK,
    FormalRV.Descent.Passes.srcL, FormalRV.Descent.Passes.srcI, FormalRV.Descent.Passes.parLeaf,
    FormalRV.Descent.Passes.leafFree, FormalRV.Descent.Passes.leafWires,
    FormalRV.Symbolic.NExpr.freeVars]
  refine ⟨by callk <;> obl', by obl', fun j hj ↦ ?_⟩
  have h3 := mul_step (r2W (lk "w1")) hj
  simp only [r2W] at h3
  obl'
  all_goals (callk <;> obl')

theorem ok_onePrime : GadgetOK Q D ae "gOnePrime" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  have h0 := mul_le_of_le (lk "w3") hpre.1.2.2.2.2.2.2.1
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  obl'
  all_goals (callk <;> obl')

theorem ok_primes : GadgetOK Q D ae "gPrimes" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  intro k hk
  have h1 := mul_step (pWE env) hk
  have h2 := mul_step (rsE env) hk
  simp only [pWE, rsE, val, FormalRV.Symbolic.ScalarEnv.get_varEnv, r1W, l2W, l3W, r4W, u3W]
    at h1 h2
  callk <;> obl'

theorem ok_approx : GadgetOK Q D ae "gApproxModexp" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  obl'
  all_goals (callk <;> obl')

#verify_clean ok_tail
#verify_clean ok_onePrime
#verify_clean ok_primes
#verify_clean ok_approx

end FormalRV.Audit.Gidney2025.Compilation.Admission
