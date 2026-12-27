import FormalRV.Audit.Jacinto2026.Semantic.Compilation.Admission.Contracts
import FormalRV.Descent.Passes.Ground.GroundAdmit

/-!
# Jacinto2026 admission: the multiplication and the recycled-window driver

The lookup-add calls the lookup, the adder and the unlookup at its record base and the strides
after the lookup's and the adder's records; each multiply-add pass calls the lookup-add on the
multiplicand window `k` of the source register (`aBase` or `bBase`, by the parity of
`m + pass`) into the other, the last pass on the partial window of `jL − numFullMul·wMul` wires;
the multiplication runs both passes after the exponent window's Hadamards.  The driver runs both
coset preparations, then each window's multiplication and the semiclassical readout of its
exponent wires, the readout's rotations by synthesis.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Audit.Jacinto2026.Compilation

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

theorem ok_lookupAdd : GadgetOK Q D ae "jcLookupAdd" := by
  gadget_intro
  obtain ⟨rfl, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩, hw, h1, hq, hes, hsc,
    hey, hyc, hsy, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  have e1 := Nat.one_le_two_pow (n := lk "wq")
  have e2 := Nat.one_le_two_pow (n := lk "hq")
  have e3 : 2 ≤ 2 ^ lk "wq" := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ lk "wq" by omega)
    simpa using! this
  have e4 : lk "wExp" < 2 ^ lk "wExp" := Nat.lt_two_pow_self
  refine ⟨?_, ?_, ?_⟩
  all_goals (callk; all_goals omega)

/-- The source and target registers of a pass, by the parity of `m + pass`. -/
local macro "pass_regs" : tactic => `(tactic| (
  rcases Nat.mod_two_eq_zero_or_one (lk "m" + lk "pass") with hp | hp
  · have hp' : (lk "m" + lk "pass" + 1) % 2 = 1 := by omega
    simp only [hp, hp', zero_mul, one_mul, add_zero]
    omega
  · have hp' : (lk "m" + lk "pass" + 1) % 2 = 0 := by omega
    simp only [hp, hp', zero_mul, one_mul, add_zero]
    omega))

theorem ok_multiplyAddFull : GadgetOK Q D ae "jcMultiplyAddFull" := by
  gadget_intro
  obtain ⟨rfl, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  intro k hk
  have hk1 : k * lk "stepRec" + lk "stepRec" ≤ lk "numFullMul" * lk "stepRec" := by
    have := Nat.mul_le_mul_right (lk "stepRec") (show k + 1 ≤ lk "numFullMul" by omega)
    rwa [Nat.succ_mul] at this
  have hk2 : k * lk "wMul" + lk "wMul" ≤ lk "numFullMul" * lk "wMul" := by
    have := Nat.mul_le_mul_right (lk "wMul") (show k + 1 ≤ lk "numFullMul" by omega)
    rwa [Nat.succ_mul] at this
  callk
  pass_regs

theorem ok_multiplyAdd : GadgetOK Q D ae "jcMultiplyAdd" := by
  gadget_intro
  obtain ⟨rfl, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  have hs : lk "numWinMul" * lk "stepRec" = lk "numFullMul" * lk "stepRec" + lk "stepRec" := by
    rw [l11, Nat.succ_mul]
  have hq : lk "jL" - lk "numFullMul" * lk "wMul" ≤ lk "wMul" := by omega
  have p1 : 2 ^ (lk "wExp" + lk "jL" - lk "numFullMul" * lk "wMul") ≤
      2 ^ (lk "wExp" + lk "wMul") := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 : 2 ^ (lk "jL" - lk "numFullMul" * lk "wMul") ≤ 2 ^ lk "wMul" :=
    Nat.pow_le_pow_right (by norm_num) hq
  have p3 := Nat.one_le_two_pow (n := lk "jL" - lk "numFullMul" * lk "wMul")
  have p4 : 2 ≤ 2 ^ (lk "wExp" + lk "jL" - lk "numFullMul" * lk "wMul") := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num)
      (show 1 ≤ lk "wExp" + lk "jL" - lk "numFullMul" * lk "wMul" by omega)
    simpa using! this
  refine ⟨?_, ?_⟩
  · callk
    omega
  · callk
    pass_regs

theorem ok_multiplication : GadgetOK Q D ae "jcMultiplication" := by
  gadget_intro
  obtain ⟨rfl, hc, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  have hs := Nat.mul_assoc 2 (lk "numWinMul") (lk "stepRec")
  refine ⟨?_, ?_, ?_⟩
  all_goals (callk; all_goals omega)

/-- A readout rotation `Rz(expWire + i, −π/2^d)`, by synthesis on a wire below `D`. -/
local macro "synth_leaf" : tactic => `(tactic| (
  refine Or.inr (synthOK_of_b ?_)
  simp only [synthOKB, Bool.and_eq_true]
  refine ⟨?_, by decide⟩
  simp [check, nexpr_eval]))

include hQD in
theorem ok_recycled : GadgetOK Q D ae "jcRecycled" := by
  gadget_intro
  obtain ⟨rfl, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩, hjL, hiR, hwR, hrB,
    hfe, hfe2, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  have hwr := Nat.mul_assoc 2 (lk "numWinMul") (lk "stepRec")
  have hfw : (lk "numFullExp" + 1) * lk "windowRecords" =
      lk "numFullExp" * lk "windowRecords" + lk "windowRecords" := Nat.succ_mul _ _
  refine ⟨Or.inl ⟨by omega, by decide⟩, by callk; all_goals omega, by callk; all_goals omega,
    fun m hm ↦ ⟨?_, fun i hi ↦ ?_⟩, by callk; all_goals omega, fun i hi ↦ ?_⟩
  · have h1 : m * lk "windowRecords" + lk "windowRecords" ≤
        lk "numFullExp" * lk "windowRecords" := by
      have := Nat.mul_le_mul_right (lk "windowRecords") (show m + 1 ≤ lk "numFullExp" by omega)
      rwa [Nat.succ_mul] at this
    callk
    all_goals omega
  · have h1 : m * lk "wExp" + lk "wExp" ≤ lk "numFullExp" * lk "wExp" := by
      have := Nat.mul_le_mul_right (lk "wExp") (show m + 1 ≤ lk "numFullExp" by omega)
      rwa [Nat.succ_mul] at this
    obl
    all_goals synth_leaf
    all_goals omega
  · obl
    all_goals synth_leaf
    all_goals omega

end FormalRV.Audit.Jacinto2026.Compilation.Admission
