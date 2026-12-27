import FormalRV.Audit.Jacinto2026.Semantic.Compilation.Admission.Contracts
import FormalRV.Audit.Jacinto2026.Semantic.Composition.UnlookupLower

/-!
# Jacinto2026 admission: the lookup and the unlookup

The recursive lookup `jcQROM` (ranked by its depth) reads address bit `d − 1` on `jcAw` — the
exponent window below `we`, the multiplicand window above (`Driver.jcAw_eval_pos`); the two-sided
lookup calls it on each half of the window's top bit.  The unlookup's ladder controls are `ctlQ`
(`Driver.jcCtl_pos`, `jcCtl0_pos`), and its level-`k` release record
`cb + bits + (2^hq − 2^(hq−k)) + (t+1)/2^(k+1) − 1` stays below its `2^hq − 2` level records because
`(t + 1)/2^(k+1) ≤ 2^(hq−k−1)`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Audit.Jacinto2026.Compilation
open FormalRV.Audit.Jacinto2026.Driver (jcAw jcAw_eval_pos jcCtl_pos jcCtl0_pos)
open FormalRV.Audit.Shared.UnaryQROM (ctlQ)

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
set_option maxHeartbeats 2000000 in
theorem ok_qrom : GadgetOK Q D ae "jcQROM" := by
  gadget_intro
  obtain ⟨rfl, ht, ha, hc, he, hs, hea, het, hsa, hst, hat, hce, hcs, hca, hct, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  refine ⟨fun hd0 ↦ ?_, fun hd0 j hj ↦ ?_⟩
  · have e : 2 ^ lk "d" = 2 * 2 ^ (lk "d" - 1) := by rw [← pow_succ']; congr 1; omega
    have := Nat.one_le_two_pow (n := lk "d" - 1)
    simp only [jcAw_eval_pos _ _ _ _ hd0]
    have haw : jcAw (lk "eB") (lk "we") (lk "sB") (lk "d" - 1) < Q ∧
        jcAw (lk "eB") (lk "we") (lk "sB") (lk "d" - 1) ≠ lk "ctl" ∧
        jcAw (lk "eB") (lk "we") (lk "sB") (lk "d" - 1) ≠ lk "ancB" + lk "d" - 1 := by
      clear * - he hce hea hs hcs hsa hd0
      unfold jcAw
      split_ifs <;> omega
    obl
    all_goals (callk; all_goals omega)
  · obl

include hQD in
theorem ok_lookup : GadgetOK Q D ae "jcLookup" := by
  gadget_intro
  obtain ⟨rfl, hw, h1, ht, ha, he, hs, hea, het, hsa, hst, hat, hes, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  have e : 2 ^ lk "wq" = 2 * 2 ^ (lk "wq" - 1) := by rw [← pow_succ']; congr 1; omega
  have := Nat.one_le_two_pow (n := lk "wq" - 1)
  obl
  all_goals (callk; all_goals omega)

include hQD in
theorem ok_unlookup : GadgetOK Q D ae "jcUnlookup" := by
  gadget_intro
  obtain ⟨rfl, ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩, h1, hq, hes, hsc,
    hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  simp (config := { contextual := true }) (disch := omega) only [jcCtl_pos, jcCtl0_pos]
  have hw2 : 2 ≤ 2 ^ lk "wExp" := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ lk "wExp" by omega)
    simpa using! this
  have hq1 := Nat.one_le_two_pow (n := lk "hq")
  simp only [ctlQ]
  refine ⟨by callk; all_goals omega, by callk; all_goals omega, fun k hk ↦ ?_,
    fun t ht ↦ ⟨fun j hj ↦ ?_, fun k hk hm ↦ ?_, fun hm ↦ ?_, fun k hk ↦ ?_, fun hm k hk ↦ ?_⟩,
    by callk; all_goals omega⟩
  · obl
    all_goals (split_ifs at * <;> omega)
  · simp [paritySel, parBodyOK, srcL, srcI, parLeaf, leafFree, leafWires,
      FormalRV.Symbolic.NExpr.freeVars, nexpr_eval, GPred.eval]
    simp (disch := omega) only [jcCtl0_pos]
    simp only [ctlQ]
    obl
    all_goals (split_ifs at * <;> omega)
  · -- the level-`k` release record: `(t + 1)/2^(k+1) ≤ 2^(hq−k−1)` (`omega` reads the quotient
    -- as an atom only once it is named)
    have f0 : (t + 1) / 2 ^ (k + 1) ≤ 2 ^ (lk "hq" - k - 1) := by
      apply Nat.div_le_of_le_mul
      rw [← pow_add, show k + 1 + (lk "hq" - k - 1) = lk "hq" by omega]
      omega
    have f2 : 2 ^ (lk "hq" - k) = 2 * 2 ^ (lk "hq" - k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have f3 : 2 ^ (lk "hq" - k) ≤ 2 ^ lk "hq" := Nat.pow_le_pow_right (by norm_num) (by omega)
    have f4 := Nat.one_le_two_pow (n := lk "hq" - k - 1)
    clear hm
    generalize (t + 1) / 2 ^ (k + 1) = x at *
    obl
    all_goals (split_ifs at * <;> omega)
  · obl
  · obl
    all_goals (split_ifs at * <;> omega)
  · obl
    all_goals (split_ifs at * <;> omega)

end FormalRV.Audit.Jacinto2026.Compilation.Admission
