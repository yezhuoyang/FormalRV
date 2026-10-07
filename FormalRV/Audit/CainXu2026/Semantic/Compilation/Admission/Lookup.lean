import FormalRV.Audit.CainXu2026.Semantic.Compilation.Admission.Contracts

/-!
# CainXu2026 admission: the lookup gadgets

The phase-product preparation and release, the masked phase flips, the phase fixup and the
unlookup, and the recursive unary lookup `unaryQROMSegCoh` (ranked by its depth).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXu2026.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.CainXu2026.Compilation
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

/-! ## Powers of two -/

theorem two_pow_lt {i k : Nat} (h : i < k) : 2 ^ i < 2 ^ k :=
  Nat.pow_lt_pow_right (by norm_num) h

theorem two_pow_succ_le {i k : Nat} (h : i + 1 ≤ k) : 2 * 2 ^ i ≤ 2 ^ k := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  rw [pow_succ] at this
  linarith

theorem lt_two_pow' (n : Nat) : n < 2 ^ n := Nat.lt_two_pow_self

theorem one_le_two_pow' (n : Nat) : 1 ≤ 2 ^ n := Nat.one_le_two_pow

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

/-- The powers a recursion step on a nonzero depth needs. -/
theorem step_pow {x : Nat} (h : ¬x = 0) :
    2 ^ (x - 1) ≤ 2 ^ x ∧ 2 ^ x = 2 * 2 ^ (x - 1) ∧ 2 ≤ 2 ^ x := by
  have e : 2 ^ x = 2 * 2 ^ (x - 1) := by rw [← pow_succ']; congr 1; omega
  have := Nat.one_le_two_pow (n := x - 1)
  refine ⟨?_, e, ?_⟩ <;> omega

theorem rev_lt {j W : Nat} (h : j < W) : W - 1 - j < W := by omega

/-- A runway position below `W ≤ bits = gSep` is the piece's base plus its index. -/
theorem runway_pos {rb L g b W j : Nat} (hg : g = b) (hW : W ≤ b) (hj : j < W) :
    rb + L + (L + 1) * (j / g) + j % g = rb + L + j := by
  subst hg
  rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), mul_zero, add_zero]

/-- One runway piece when `gSep = bits`. -/
theorem pieces_one {b g : Nat} (hg : g = b) (hb : 0 < b) : (b + g - 1) / g = 1 := by
  subst hg
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
theorem ok_parity : GadgetOK Q D ae "maskedPhaseParity" := by
  gadget_intro
  obtain ⟨rfl, ⟨hlo, hhi, hd⟩, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval, paritySel, parBodyOK,
    FormalRV.Descent.Passes.srcL, FormalRV.Descent.Passes.srcI, FormalRV.Descent.Passes.parLeaf,
    FormalRV.Descent.Passes.leafFree, FormalRV.Descent.Passes.leafWires,
    FormalRV.Symbolic.NExpr.freeVars]
  intro a ha b hb
  obl

include hQD in
theorem ok_powerProduct : GadgetOK Q D ae "powerProduct" := by
  gadget_intro
  obtain ⟨rfl, hk, hpp, hab, hd⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  generalize (Option.map (fun x => x.2) (List.find? (fun p => p.1 == "k") env)).getD 0 = k at *
  generalize (Option.map (fun x => x.2) (List.find? (fun p => p.1 == "ppBase") env)).getD 0 = pp
    at *
  generalize (Option.map (fun x => x.2) (List.find? (fun p => p.1 == "addrBase") env)).getD 0 = ab
    at *
  have h2k := two_pow_succ_le (i := 0) (k := k) (by omega)
  refine ⟨by leaf_ok, fun i hi ↦ ⟨?_, fun S hS ↦ ?_⟩⟩
  · have := two_pow_lt (show 1 + i < k by omega)
    leaf_ok
  · have := two_pow_succ_le (show 1 + i + 1 ≤ k by omega)
    leaf_ok

include hQD in
theorem ok_powerProductRelease : GadgetOK Q D ae "powerProductRelease" := by
  gadget_intro
  obtain ⟨rfl, hpp, hab, hd, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  generalize (Option.map (fun x => x.2) (List.find? (fun p => p.1 == "k") env)).getD 0 = K at *
  generalize (Option.map (fun x => x.2) (List.find? (fun p => p.1 == "ppBase") env)).getD 0 = pp
    at *
  generalize (Option.map (fun x => x.2) (List.find? (fun p => p.1 == "addrBase") env)).getD 0 = ab
    at *
  generalize (Option.map (fun x => x.2) (List.find? (fun p => p.1 == "cb") env)).getD 0 = cb at *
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
theorem ok_qrom : GadgetOK Q D ae "unaryQROMSegCoh" := by
  gadget_intro
  obtain ⟨rfl, hc, hab, hanc, hda, hca, hcn, hpos, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  refine ⟨fun hd0 ↦ ?_, fun hd0 ↦ ?_⟩
  · obtain ⟨e1, e2, e3⟩ := step_pow hd0
    auto_adm
    all_goals (obtain ⟨h1, h2, h3⟩ := hpos _ ‹_›; omega)
  · intro j hj hb
    obtain ⟨h1, h2, h3⟩ := hpos _ (rev_lt hj)
    leaf_ok

include hQD in
theorem ok_phaseFix : GadgetOK Q D ae "cxPhaseFixup" := by
  gadget_intro
  obtain ⟨rfl, hw, hal, hlh, hhQ, hpos, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  auto_adm
  all_goals (have := hpos _ ‹_›; pow_pos; omega)

theorem ok_unlookup : GadgetOK Q D ae "cxUnlookup" := by
  gadget_intro
  obtain ⟨rfl, ⟨hw, hal, hlh, hhQ, hpos, hcb, hcD⟩, hrec⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  have h1 : lk "w" / 2 < 2 ^ (lk "w" / 2) := Nat.lt_two_pow_self
  have h2 : lk "w" - lk "w" / 2 < 2 ^ (lk "w" - lk "w" / 2) := Nat.lt_two_pow_self
  auto_adm
  all_goals exact hpos _ ‹_›

theorem ok_runwayAt : GadgetOK Q D ae "cxLaRunwayAt" := by
  gadget_intro
  obtain ⟨rfl, ⟨hg, hpl, hb, hW⟩, hw, hanc, hlo, hhi, hctrl, hrb, hanz, hcQ, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  have hP := pieces_one hg (by omega)
  have h1 : lk "w" / 2 < 2 ^ (lk "w" / 2) := Nat.lt_two_pow_self
  have h2 : lk "w" - lk "w" / 2 < 2 ^ (lk "w" - lk "w" / 2) := Nat.lt_two_pow_self
  have h3 : lk "w" < 2 ^ lk "w" := Nat.lt_two_pow_self
  refine ⟨?_, ?_, ?_⟩ <;> callk <;> (try simp only [hP, one_mul]) <;> obl
  all_goals (simp (disch := omega) only [Nat.div_eq_of_lt, Nat.mod_eq_of_lt, mul_zero,
    add_zero] at *; pow_pos; omega)

end FormalRV.Audit.CainXu2026.Compilation.Admission
