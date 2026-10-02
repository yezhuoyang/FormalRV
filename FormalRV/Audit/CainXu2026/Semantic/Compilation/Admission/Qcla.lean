import FormalRV.Audit.CainXu2026.Semantic.Compilation.Admission.Contracts

/-!
# CainXu2026 admission: the carry-lookahead adder

The initial generate and propagate layers, the three trees of `P`, `G` and carry rounds (each
level a loop whose indices are floor quotients of `n` by powers of two), their inverses, the sum
and the in-place adder, and the runway adder of pieces.

The tree levels use one fact about floor quotients: with `a = n / 2^(s-2)`, the next two levels
are `a / 2` and `a / 4` (`div_pred`, `div_s`), so the level-`s` indices stay inside the block of
level `s - 2` and below `n`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXu2026.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.CainXu2026.Compilation
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

/-! ## Floor quotients by powers of two -/

theorem div_pred {n s : Nat} (h : 2 ≤ s) : n / 2 ^ (s - 1) = n / 2 ^ (s - 2) / 2 := by
  rw [Nat.div_div_eq_div_mul, ← pow_succ]
  congr 2
  omega

theorem div_s {n s : Nat} (h : 2 ≤ s) : n / 2 ^ s = n / 2 ^ (s - 2) / 4 := by
  rw [Nat.div_div_eq_div_mul, show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_add]
  congr 2
  omega

theorem div_succ' {n s : Nat} (h : 1 ≤ s) : n / 2 ^ s = n / 2 ^ (s - 1) / 2 := by
  rw [Nat.div_div_eq_div_mul, ← pow_succ]
  congr 2
  omega

theorem mul_le_div {n s j : Nat} (h : j ≤ n / 2 ^ s) : 2 ^ s * j ≤ n :=
  le_trans (Nat.mul_le_mul_left (2 ^ s) h) (Nat.mul_div_le n (2 ^ s))

theorem pow_pred_eq {s : Nat} (h : 1 ≤ s) : 2 ^ s = 2 * 2 ^ (s - 1) := by
  rw [← pow_succ']
  congr 1
  omega

theorem clevel_eq (s r : Nat) : 2 ^ s * (2 * r + 1) = 2 ^ (s + 1) * r + 2 ^ s := by ring

theorem pieces_one {b g : Nat} (hg : g = b) (hb : 0 < b) : (b + g - 1) / g = 1 := by
  subst hg
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

/-! ## The layers -/

include hQD in
theorem ok_initG : GadgetOK Q D ae "qclaInitG" := by
  gadget_intro
  obtain ⟨rfl, ⟨hst, ha, hb, hab⟩, hz, haz, hbz⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  simp only [hst, one_mul]
  obl

include hQD in
theorem ok_initP : GadgetOK Q D ae "qclaInitP" := by
  gadget_intro
  obtain ⟨rfl, hst, ha, hb, hab⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  simp only [hst, one_mul]
  obl

include hQD in
theorem ok_sumIn : GadgetOK Q D ae "qclaSumIn" := by
  gadget_intro
  obtain ⟨rfl, hst, hb, hz, hbz⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  simp only [hst, one_mul]
  obl

include hQD in
theorem ok_notB : GadgetOK Q D ae "qclaNotB" := by
  gadget_intro
  obtain ⟨rfl, hst, hb⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  simp only [hst, one_mul]
  obl

/-! ## The tree levels -/

include hQD in
theorem ok_pLevel : GadgetOK Q D ae "qclaPLevel" := by
  gadget_intro
  obtain ⟨rfl, hs, hst, hb, hx, hbx⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  simp only [hst, one_mul]
  intro k hk
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have e1 : lk "s" = 1 := by omega
    rw [e1] at hk ⊢
    simp only [Nat.sub_self, pow_zero, Nat.div_one, pow_one] at hk ⊢
    obl
  · have e2 := div_pred (n := lk "n") (s := lk "s") (by omega)
    have e3 := div_s (n := lk "n") (s := lk "s") (by omega)
    have e4 := Nat.div_le_self (lk "n") (2 ^ (lk "s" - 2))
    obl

include hQD in
theorem ok_gLevel : GadgetOK Q D ae "qclaGLevel" := by
  gadget_intro
  obtain ⟨rfl, hs, hst, hb, hz, hx, hbz, hbx, hzx⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  simp only [hst, one_mul]
  intro k hk
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have e1 : lk "s" = 1 := by omega
    rw [e1] at hk
    simp only [pow_one] at hk
    obl
  · have e2 := div_s (n := lk "n") (s := lk "s") (by omega)
    have e3 := Nat.div_le_self (lk "n") (2 ^ (lk "s" - 2))
    have e4 := mul_le_div (n := lk "n") (s := lk "s") (j := k + 1) (by omega)
    have e5 := mul_add_one (2 ^ lk "s") k
    have e6 := pow_pred_eq (s := lk "s") (by omega)
    obl

include hQD in
theorem ok_cLevel : GadgetOK Q D ae "qclaCLevel" := by
  gadget_intro
  obtain ⟨rfl, hst, hb, hz, hx, hbz, hbx, hzx⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  simp only [hst, one_mul]
  intro k hk
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [h0] at hk
    simp only [pow_zero, Nat.div_one] at hk
    obl
  · have e1 := div_succ' (n := lk "n") (s := lk "s") (by omega)
    have e2 := Nat.div_le_self (lk "n") (2 ^ (lk "s" - 1))
    have e3 := mul_le_div (n := lk "n") (s := lk "s") (j := 2 * (1 + k) + 1) (by omega)
    have e4 := clevel_eq (lk "s") (1 + k)
    obl

/-! ## The rounds and the carry -/

theorem ok_pRounds : GadgetOK Q D ae "qclaPRounds" := by
  gadget_intro
  obtain ⟨rfl, hst, hb, hx, hbx⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_pRoundsInv : GadgetOK Q D ae "qclaPRoundsInv" := by
  gadget_intro
  obtain ⟨rfl, hst, hb, hx, hbx⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  auto_adm

theorem ok_gRounds : GadgetOK Q D ae "qclaGRounds" := by
  gadget_intro
  obtain ⟨rfl, hst, hb, hz, hx, hbz, hbx, hzx⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_gRoundsInv : GadgetOK Q D ae "qclaGRoundsInv" := by
  gadget_intro
  obtain ⟨rfl, hst, hb, hz, hx, hbz, hbx, hzx⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  auto_adm

theorem ok_cRounds : GadgetOK Q D ae "qclaCRounds" := by
  gadget_intro
  obtain ⟨rfl, hst, hb, hz, hx, hbz, hbx, hzx⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_cRoundsInv : GadgetOK Q D ae "qclaCRoundsInv" := by
  gadget_intro
  obtain ⟨rfl, hst, hb, hz, hx, hbz, hbx, hzx⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_carry : GadgetOK Q D ae "qclaCarry" := by
  gadget_intro
  obtain ⟨rfl, hst, hb, hz, hx, hbz, hbx, hzx⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_carryInv : GadgetOK Q D ae "qclaCarryInv" := by
  gadget_intro
  obtain ⟨rfl, hst, hb, hz, hx, hbz, hbx, hzx⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

/-! ## The adder -/

theorem ok_computeInv : GadgetOK Q D ae "qclaComputeInv" := by
  gadget_intro
  obtain ⟨rfl, hn, ⟨hst, hb, hz, hx, hbz, hbx, hzx⟩, ha, hab, haz, hax⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_inPlace : GadgetOK Q D ae "qclaInPlace" := by
  gadget_intro
  obtain ⟨rfl, hn, ⟨hst, hb, hz, hx, hbz, hbx, hzx⟩, ha, hab, haz, hax⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_pieceAddC : GadgetOK Q D ae "qclaPieceAddC" := by
  gadget_intro
  obtain ⟨rfl, hn, hacc, hadd, had, hq, haq, hdq⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_runwayAddC : GadgetOK Q D ae "qclaRunwayAddC" := by
  gadget_intro
  obtain ⟨rfl, hg, hpl, hb, hrb, hanz⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  have hP := pieces_one hg (by omega)
  intro p hp
  rw [hP] at hp
  obtain rfl : p = 0 := by omega
  callk
  simp only [hP, zero_mul, add_zero, one_mul]
  obl

end FormalRV.Audit.CainXu2026.Compilation.Admission
