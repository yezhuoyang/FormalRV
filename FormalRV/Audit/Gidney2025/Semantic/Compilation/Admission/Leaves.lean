import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Arith

/-!
# Gidney2025 admission: the absolute leaves

The CX cascades and the swap, the phase-product preparation and release, the masked phase flips,
the measured bands, the vent correction, the QFT stages, the gradient preparation, the scatter
band, and the table lookup into phase products.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.Gidney2025.Compilation
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

/-! ## Powers of two -/

theorem two_pow_lt {i k : Nat} (h : i < k) : 2 ^ i < 2 ^ k :=
  Nat.pow_lt_pow_right (by norm_num) h

/-- `(2^i − 1)·2^(k−i) = 2^k − 2^(k−i)` for `i ≤ k`. -/
theorem release_offset {i k : Nat} (h : i ≤ k) :
    (2 ^ i - 1) * 2 ^ (k - i) = 2 ^ k - 2 ^ (k - i) := by
  have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add]; congr 1; omega
  rw [hk, Nat.sub_mul, one_mul]

/-- `2^(k−i) = 2·2^(k−1−i)` for `i < k`. -/
theorem half_pow {i k : Nat} (h : i < k) : 2 ^ (k - i) = 2 * 2 ^ (k - 1 - i) := by
  rw [← pow_succ']
  congr 1
  omega

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
theorem ok_cxCascade : GadgetOK Q D ae "cxCascade" := by
  gadget_intro
  obtain ⟨rfl, hc⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro k hk
  obtain ⟨h1, h2, h3⟩ := hc k hk
  obl

theorem ok_accYSwapG : GadgetOK Q D ae "accYSwapG" := by
  gadget_intro
  obtain ⟨rfl, hc⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  refine ⟨?_, ?_, ?_⟩
  · callk
    exact hc
  · callk
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hc i hi
    exact ⟨h2, h1, fun h ↦ h3 h.symm⟩
  · callk
    exact hc

include hQD in
theorem ok_flips : GadgetOK Q D ae "maskedPhaseFlips" := by
  gadget_intro
  obtain ⟨rfl, hlo, hhi, hd⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  intro a ha b hb _
  obl

include hQD in
theorem ok_powerProduct : GadgetOK Q D ae "powerProduct" := by
  gadget_intro
  obtain ⟨rfl, hk, hpp, hab, hd⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  generalize lk "k" = k at *
  generalize lk "ppBase" = pp at *
  generalize lk "addrBase" = ab at *
  have h2k := two_pow_succ_le (i := 0) (k := k) (by omega)
  refine ⟨by obl, fun i hi ↦ ⟨?_, fun S hS ↦ ?_⟩⟩
  · have := two_pow_lt (show 1 + i < k by omega)
    obl
  · have := two_pow_succ_le (show 1 + i + 1 ≤ k by omega)
    obl

include hQD in
theorem ok_powerProductRelease : GadgetOK Q D ae "powerProductRelease" := by
  gadget_intro
  obtain ⟨rfl, hpp, hab, hd, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  generalize lk "k" = K at *
  generalize lk "ppBase" = pp at *
  generalize lk "addrBase" = ab at *
  generalize lk "cb" = cb at *
  refine ⟨fun i hi S hS ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · have e1 := release_offset (show i ≤ K by omega)
    have e2 := half_pow (show i < K by omega)
    have e3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show K - i ≤ K by omega)
    have e4 : i < 2 ^ i := Nat.lt_two_pow_self
    have e5 : K - 1 - i < 2 ^ (K - 1 - i) := Nat.lt_two_pow_self
    have e6 : 2 ^ i - 1 ≤ (2 ^ i - 1) * 2 ^ (K - i) :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    obl
  · have := two_pow_lt hi
    obl
  · obl

include hQD in
theorem ok_mx : GadgetOK Q D ae "mxDescending" := by
  gadget_intro
  obtain ⟨rfl, hb, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro k hk
  have := hb k hk
  obl

include hQD in
theorem ok_mz : GadgetOK Q D ae "mzDescending" := by
  gadget_intro
  obtain ⟨rfl, hb, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro k hk
  have := hb k hk
  obl

include hQD in
theorem ok_vent : GadgetOK Q D ae "ventCorrectAt" := by
  gadget_intro
  obtain ⟨rfl, hb⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro k hk
  have := hb k hk
  obl

include hQD in
theorem ok_qftStage : GadgetOK Q D ae "gQftStage" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

include hQD in
theorem ok_scatter : GadgetOK Q D ae "scatterBand" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

include hQD in
theorem ok_gradient : GadgetOK Q D ae "gGradientPrep" := by
  gadget_intro
  obtain ⟨rfl, hpre⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  refine ⟨fun i hi ↦ by obl, fun i hi ↦ Or.inr (synthOK_of_b ?_)⟩
  simp only [synthOKB, Bool.and_eq_true]
  refine ⟨?_, by decide⟩
  simp [check, nexpr_eval]
  omega

include hQD in
theorem ok_lookupPP : GadgetOK Q D ae "lookupPP" := by
  gadget_intro
  obtain ⟨rfl, ⟨ha, hpp, hab, hd⟩, hpos, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  refine ⟨?_, fun S hS j hj _ ↦ ?_, ?_⟩
  · callk <;> obl
  · have := hpos j hj
    obl
  · callk <;> obl

#verify_clean two_pow_lt
#verify_clean release_offset
#verify_clean half_pow
#verify_clean ok_cxCascade
#verify_clean ok_accYSwapG
#verify_clean ok_flips
#verify_clean ok_powerProduct
#verify_clean ok_powerProductRelease
#verify_clean ok_mx
#verify_clean ok_mz
#verify_clean ok_vent
#verify_clean ok_qftStage
#verify_clean ok_scatter
#verify_clean ok_gradient
#verify_clean ok_lookupPP

end FormalRV.Audit.Gidney2025.Compilation.Admission
