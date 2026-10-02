import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.Admission.Runways

/-!
# GE2021 admission: the modular exponentiation and the readout

The window copies, the lookup-add at one window (`gLaRwAtLoaded`), the two passes of a
multiply-add, the multiplication, the modular exponentiation, the inverse QFT, the exponent
measurement and the readout.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.GidneyEkera2021.Compilation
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

theorem ok_expMeas : GadgetOK Q D ae "gExpAllMeasure" := by
  gadget_intro
  obtain ⟨rfl, he, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

theorem ok_readout : GadgetOK Q D ae "readout" := by
  gadget_intro
  obtain ⟨rfl, hq, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  obl

include hQD in
theorem ok_iqftRead : GadgetOK Q D ae "gIdealIQFTRead" := by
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

theorem ok_iqft : GadgetOK Q D ae "gIdealIQFT" := by
  gadget_intro
  obtain ⟨rfl, hq⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  intro p hp
  auto_adm

theorem ok_laRwAt : GadgetOK Q D ae "gLaRwAtLoaded" := by
  gadget_intro
  obtain ⟨rfl, ⟨hg, hpl, hb, hW⟩, hw, hsrc, htgt, hob, hzn, heb, hcQ, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  have hL : (lk "bits" + lk "gSep" - 1) / lk "gSep" * lk "pieceLen" ≤
      (lk "bits" + lk "gSep" - 1) / lk "gSep" * (lk "pieceLen" + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  auto_adm

theorem ok_mulAdd : GadgetOK Q D ae "gMultiplyAddRwLoaded" := by
  gadget_intro
  obtain ⟨rfl, ⟨⟨hg, hgL, hb, hW⟩, hw, hpw, hwo, hoz, hzn, heb, hcQ⟩, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  have hL : lk "pieceLen" + 1 ≤ (lk "bits" + lk "gSep" - 1) / lk "gSep" * (lk "pieceLen" + 1) :=
    Nat.le_mul_of_pos_left _ (pieces_pos hb hg)
  refine ⟨?_, fun k hk ↦ ?_, ?_⟩
  · rcases par_cases (lk "m" + lk "pass") with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      (callk <;> simp only [e1, e2, zero_mul, one_mul, add_zero] <;> obl)
  · have h3 := mul_step (span (lk "wExp" + lk "wMul") (lk "W")) hk
    simp only [span] at h3
    rcases par_cases (lk "m" + lk "pass") with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      (callk <;> simp only [e1, e2, zero_mul, one_mul, add_zero] <;> obl)
  · rcases par_cases (lk "m" + lk "pass") with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      (callk <;> simp only [e1, e2, zero_mul, one_mul, add_zero] <;> obl)

theorem ok_mult : GadgetOK Q D ae "gMultiplicationRwLoaded" := by
  gadget_intro
  obtain ⟨rfl, ⟨⟨hg, hgL, hb, hW⟩, hw, hpw, hwo, hoz, hzn, heb, hcQ⟩, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_modExp : GadgetOK Q D ae "gModExpIdealLoaded" := by
  gadget_intro
  obtain ⟨rfl, ⟨hg, hgL, hb, hW⟩, hw, hpw, hwo, hoz, hzn, heb, hcQ, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  intro m hm
  have h1 := mul_step (lk "wExp") hm
  have h3 := mul_step (2 * (lk "numWinMul" * span (lk "wExp" + lk "wMul") (lk "W"))) hm
  simp only [span] at h3
  callk <;> simp only [Nat.mul_assoc] at * <;> obl

end FormalRV.Audit.GidneyEkera2021.Compilation.Admission
