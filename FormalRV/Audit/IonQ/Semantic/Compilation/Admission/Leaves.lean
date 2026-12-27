import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.Contracts

/-!
# IonQ admission: the gadgets that call no other

The constant writers, the controlled swap, the six-wire compression of the GCD's history and its
tape, the register cleared by `X` measurements, the comparison of a register's top wires with its
lowest, the AND ladder, the two lookups (ranked by their depth) and the phase lookup's steps.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Audit.IonQ.Compilation

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
theorem ok_xorConst : GadgetOK Q D ae "iqXorConst" := by
  gadget_intro
  obtain ⟨rfl, hb⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  intro k hk _
  have := hb k hk
  exact Or.inl ⟨by omega, by decide⟩

include hQD in
theorem ok_cxConst : GadgetOK Q D ae "iqCxConst" := by
  gadget_intro
  obtain ⟨rfl, hc, hb⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  intro k hk _
  have := hb k hk
  obl

include hQD in
theorem ok_cswap : GadgetOK Q D ae "iqCswap" := by
  gadget_intro
  obtain ⟨rfl, hc, ha, hb, hab, hca, hcb⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro k hk
  obl

include hQD in
theorem ok_compress6 : GadgetOK Q D ae "iqCompress6" := by
  gadget_intro
  obtain ⟨rfl, hb⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

include hQD in
theorem ok_decompress6 : GadgetOK Q D ae "iqDecompress6" := by
  gadget_intro
  obtain ⟨rfl, hb⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

theorem ok_xClear : GadgetOK Q D ae "iqXClear" := by
  gadget_intro
  obtain ⟨rfl, hb, hq, hd⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro k hk
  obl

include hQD in
theorem ok_topEqLowAt : GadgetOK Q D ae "iqTopEqLowAt" := by
  gadget_intro
  obtain ⟨rfl, ht, hb⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro k hk
  obl

include hQD in
theorem ok_andLadderAt : GadgetOK Q D ae "iqAndLadderAt" := by
  gadget_intro
  obtain ⟨rfl, hn, ht, hb, hc, hd⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

include hQD in
theorem ok_gcdStore : GadgetOK Q D ae "iqGcdStore" := by
  gadget_intro
  obtain ⟨rfl, hu, hw, hz, hj, hzu, hzw⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro k hk
  have hdiv : (5 * lk "j" + k) / 2 ≤ (5 * lk "j" + 4) / 2 := Nat.div_le_div_right (by omega)
  rcases Nat.mod_two_eq_zero_or_one (5 * lk "j" + k) with h | h <;>
    simp only [h, Nat.sub_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.sub_self,
      Nat.zero_add] <;> obl

include hQD in
theorem ok_gcdFetch : GadgetOK Q D ae "iqGcdFetch" := by
  gadget_intro
  obtain ⟨rfl, hu, hw, hz, hj, hzu, hzw⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro k hk
  have hdiv : (5 * lk "j" + k) / 2 ≤ (5 * lk "j" + 4) / 2 := Nat.div_le_div_right (by omega)
  rcases Nat.mod_two_eq_zero_or_one (5 * lk "j" + k) with h | h <;>
    simp only [h, Nat.sub_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.sub_self,
      Nat.zero_add] <;> obl

include hQD in
set_option maxHeartbeats 2000000 in
theorem ok_qrom2 : GadgetOK Q D ae "iqQrom2" := by
  gadget_intro
  obtain ⟨rfl, ha, hn, h1, h2, hc, han, hca, hcn, hc1, hc2, hn1, hn2, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  refine ⟨fun hd0 ↦ ?_, fun hd0 k hk ↦ ?_⟩
  · have e : 2 ^ lk "d" = 2 * 2 ^ (lk "d" - 1) := by rw [← pow_succ']; congr 1; omega
    have := Nat.one_le_two_pow (n := lk "d" - 1)
    obl
    all_goals (callk; all_goals omega)
  · obl

include hQD in
set_option maxHeartbeats 2000000 in
theorem ok_qrom1 : GadgetOK Q D ae "iqQrom1" := by
  gadget_intro
  obtain ⟨rfl, ha, hn, h1, h2, hc, han, hca, hcn, hc1, hc2, hn1, hn2, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  refine ⟨fun hd0 ↦ ?_, fun hd0 k hk ↦ ?_⟩
  · have e : 2 ^ lk "d" = 2 * 2 ^ (lk "d" - 1) := by rw [← pow_succ']; congr 1; omega
    have := Nat.one_le_two_pow (n := lk "d" - 1)
    obl
    all_goals (callk; all_goals omega)
  · obl

include hQD in
theorem ok_pfFinish : GadgetOK Q D ae "iqPfFinish" := by
  gadget_intro
  obtain ⟨rfl, hL, ha, hn, hc, han, hca, hcn, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  intro k hk
  by_cases h : k + 2 ≤ lk "L" <;> simp only [h, ite_true, ite_false] <;> obl

include hQD in
set_option maxHeartbeats 2000000 in
theorem ok_pfStep : GadgetOK Q D ae "iqPfStep" := by
  gadget_intro
  obtain ⟨rfl, hL, ha, hn, hc, han, hca, hcn, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl
  all_goals (split_ifs at * <;> omega)

#verify_clean ok_xorConst
#verify_clean ok_cxConst
#verify_clean ok_cswap
#verify_clean ok_compress6
#verify_clean ok_decompress6
#verify_clean ok_xClear
#verify_clean ok_topEqLowAt
#verify_clean ok_andLadderAt
#verify_clean ok_gcdStore
#verify_clean ok_gcdFetch
#verify_clean ok_qrom2
#verify_clean ok_qrom1
#verify_clean ok_pfFinish
#verify_clean ok_pfStep

end FormalRV.Audit.IonQ.Compilation.Admission
