import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.Admission.Runways

/-!
# GE2021 admission: the lookup gadgets

The phase-product preparation and release, the masked phase flips, the unlookup, the recursive
unary lookup `unaryQROMSegCoh` (ranked by its depth), and the runway adder and lookup-add.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.GidneyEkera2021.Compilation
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
theorem ok_phaseup : GadgetOK Q D ae "ge2021UnlookPhaseup" := by
  gadget_intro
  obtain ⟨rfl, hpos, ⟨hlo, hhi, hd⟩, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have hp := hpos i hi
    obl
  · auto_adm

theorem ok_unlookup : GadgetOK Q D ae "ge2021Unlookup" := by
  gadget_intro
  obtain ⟨rfl, hw, hal, hlh, hhQ, hpos, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm
  all_goals exact hpos _ ‹_›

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

theorem ok_runwayAdd : GadgetOK Q D ae "gRunwayAdd" := by
  gadget_intro
  obtain ⟨rfl, hg, hrb, hob⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  intro p hp
  callk <;> (
    generalize (lk "bits" + lk "gSep" - 1) / lk "gSep" = P at *
    generalize lk "pieceLen" = L at *
    have h1 := piece_step L hp
    have h2 := reg_split P L
    have h3 : P * L = L * P := Nat.mul_comm P L
    have h4 : p * (L + 1) = p * L + p := by ring
    obl)

theorem ok_runwayAt : GadgetOK Q D ae "gLaRunwayAt" := by
  gadget_intro
  obtain ⟨rfl, ⟨hg, hgL, hb, hW⟩, hw, hanc, hlo, hhi, hctrl, hrb, hob, hcQ, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  refine ⟨?_, ?_, ?_⟩ <;> callk <;>
    (repeat' (first
      | (refine Or.inl ⟨?_, by decide⟩)
      | apply And.intro
      | (intro j hj
         have := runway_pos_lt (j := j) (P := (lk "bits" + lk "gSep" - 1) / lk "gSep") hg hgL
           (by omega))
      | intro)
     all_goals (try (pow_pos; omega)))

end FormalRV.Audit.GidneyEkera2021.Compilation.Admission
