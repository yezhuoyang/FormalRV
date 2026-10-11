import FormalRV.Audit.CainXu2026.Semantic.Compilation.Admission.Contracts

/-!
# CainXu2026 admission: the modular exponentiation and the measurement

The window copies, the lookup-add at one window (`cxLaAt`), the two passes of a multiply-add, the
multiplication, the modular exponentiation, the inverse QFT and the exponent measurement.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXu2026.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.CainXu2026.Compilation
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

theorem mul_step {k n : Nat} (s : Nat) (h : k < n) : k * s + s ≤ n * s := by
  have := Nat.mul_le_mul_right s (show k + 1 ≤ n by omega)
  rw [Nat.succ_mul] at this
  exact this

theorem par_cases (a : Nat) : (a % 2 = 0 ∧ (a + 1) % 2 = 1) ∨ (a % 2 = 1 ∧ (a + 1) % 2 = 0) := by
  omega

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
theorem ok_copyWindow : GadgetOK Q D ae "copyWindowTo" := by
  gadget_intro
  obtain ⟨rfl, hy, ha, hd⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

theorem ok_expMeas : GadgetOK Q D ae "cxExpMeasure" := by
  gadget_intro
  obtain ⟨rfl, he, hr, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

include hQD in
theorem ok_iqftRead : GadgetOK Q D ae "cxIQFTRead" := by
  gadget_intro
  obtain ⟨rfl, hq⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro i hi
  refine ⟨fun u hu ↦ ?_, by leaf_ok⟩
  refine Or.inr (synthOK_of_b ?_)
  simp only [synthOKB, Bool.and_eq_true]
  refine ⟨?_, by decide⟩
  simp [check, nexpr_eval]
  obl

theorem ok_iqft : GadgetOK Q D ae "cxIQFT" := by
  gadget_intro
  obtain ⟨rfl, hq⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  intro p hp
  auto_adm

theorem ok_laAt : GadgetOK Q D ae "cxLaAt" := by
  gadget_intro
  obtain ⟨rfl, ⟨hg, hpl, hb, hW⟩, hw, hfit, hsrc, htgt, hanz, hzn, heb, hcQ, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_mulAdd : GadgetOK Q D ae "cxMultiplyAdd" := by
  gadget_intro
  obtain ⟨rfl, ⟨⟨hg, hpl, hb, hW⟩, hw, hfit, hpw, hwa, haz, hnw, hzn, heb, hcQ⟩, hcb, hcD⟩ :=
    hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  intro k hk
  have h1 := mul_step (lk "wMul") hk
  have h2 := mul_step (zone (lk "wExp" + lk "wMul")) hk
  have h3 := mul_step (span (lk "wExp" + lk "wMul") (lk "W")) hk
  simp only [zone, span] at h2 h3
  rcases par_cases (lk "m" + lk "pass") with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    (callk <;> simp only [e1, e2, zero_mul, one_mul, add_zero] <;> obl)

theorem ok_mult : GadgetOK Q D ae "cxMultiplication" := by
  gadget_intro
  obtain ⟨rfl, ⟨⟨hg, hpl, hb, hW⟩, hw, hfit, hpw, hwa, haz, hnw, hzn, heb, hcQ⟩, hcb, hcD⟩ :=
    hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  have h1 := Nat.mul_assoc 2 (lk "numWinMul") (span (lk "wExp" + lk "wMul") (lk "W"))
  simp only [span] at h1
  auto_adm

theorem ok_modExp : GadgetOK Q D ae "cxModExp" := by
  gadget_intro
  obtain ⟨rfl, ⟨hg, hpl, hb, hW⟩, hw, hfit, hpw, hwa, haz, hnw, hzn, heb, hcQ, hcb, hcD⟩ :=
    hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  intro m hm
  have h1 := mul_step (lk "wExp") hm
  have h3 := mul_step (2 * lk "numWinMul" * span (lk "wExp" + lk "wMul") (lk "W")) hm
  simp only [span] at h3
  callk <;> obl

end FormalRV.Audit.CainXu2026.Compilation.Admission
