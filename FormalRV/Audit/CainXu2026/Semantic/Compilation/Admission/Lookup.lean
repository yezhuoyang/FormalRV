import FormalRV.Audit.CainXu2026.Semantic.Compilation.Admission.Contracts
import FormalRV.Compile.SysPasses.ProverFacts

/-!
# CainXu2026 admission: the lookup gadgets

The phase-product preparation and release, the masked phase flips, the phase fixup and the
unlookup, and the decoded lookup `decodedQROMSegCoh` with its five parts (copy fan and its
inverse, level, measured unlevel, table write).
-/

set_option autoImplicit false

namespace FormalRV.Audit.CainXu2026.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.Admission FormalRV.Audit.SharedGadgets.Admission
open FormalRV.Audit.CainXu2026.Compilation
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

/-! ## Powers of two -/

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
  have h2k := FormalRV.Compile.SysPasses.ProverFacts.pow_double 0 k (by omega)
  refine ⟨by leaf_ok, fun i hi ↦ ⟨?_, fun S hS ↦ ?_⟩⟩
  · have := two_pow_lt (show 1 + i < k by omega)
    leaf_ok
  · have := FormalRV.Compile.SysPasses.ProverFacts.pow_double _ _ (show 1 + i + 1 ≤ k by omega)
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
theorem ok_copies : GadgetOK Q D ae "decQROMCopies" := by
  gadget_intro
  obtain ⟨rfl, hab, hcB, hd⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  refine ⟨fun k hk ↦ ?_, fun k hk j hj i hi ↦ ?_⟩
  · have h1 := FormalRV.Compile.SysPasses.ProverFacts.pow_double _ _ (show k + 1 ≤ lk "d" by omega)
    leaf_ok
  · have h1 := FormalRV.Compile.SysPasses.ProverFacts.pow_double _ _ (show k + 1 ≤ k + 1 + j by omega)
    have h2 := FormalRV.Compile.SysPasses.ProverFacts.pow_double _ _ (show k + 1 + j + 1 ≤ lk "d" by omega)
    leaf_ok

include hQD in
theorem ok_copiesInv : GadgetOK Q D ae "decQROMCopiesInv" := by
  gadget_intro
  obtain ⟨rfl, hab, hcB, hd⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  refine ⟨fun t ht j hj i hi ↦ ?_, fun k hk ↦ ?_⟩
  · have h1 := FormalRV.Compile.SysPasses.ProverFacts.pow_double _ _ (show lk "d" - 2 - t + 1 ≤ lk "d" - 1 - t + j by omega)
    have h2 := FormalRV.Compile.SysPasses.ProverFacts.pow_double _ _ (show lk "d" - 1 - t + j + 1 ≤ lk "d" by omega)
    leaf_ok
  · have h1 := FormalRV.Compile.SysPasses.ProverFacts.pow_double _ _ (show k + 1 ≤ lk "d" by omega)
    leaf_ok

include hQD in
theorem ok_level : GadgetOK Q D ae "decQROMLevel" := by
  gadget_intro
  obtain ⟨rfl, hf, hc, hd⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  have e := pow_succ 2 (lk "j")
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> leaf_ok

include hQD in
theorem ok_unlevel : GadgetOK Q D ae "decQROMUnlevel" := by
  gadget_intro
  obtain ⟨rfl, ⟨hf, hc, hd⟩, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  have e := pow_succ 2 (lk "j")
  obl

include hQD in
theorem ok_write : GadgetOK Q D ae "decQROMWrite" := by
  gadget_intro
  obtain ⟨rfl, hf, hpos⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  intro l hl j hj hb
  obtain ⟨h1, h2⟩ := hpos _ (rev_lt hj)
  leaf_ok

theorem ok_decQrom : GadgetOK Q D ae "decodedQROMSegCoh" := by
  gadget_intro
  obtain ⟨rfl, hc, hab, hfB, hda, hcf, hpos, hcb, hcD⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  have e := pow_succ 2 (lk "d")
  refine ⟨by leaf_ok, ?_, fun j hj ↦ ?_, ?_, fun t ht ↦ ?_, ?_, by leaf_ok⟩
  · callk
    obl
  · have h1 := FormalRV.Compile.SysPasses.ProverFacts.pow_double _ _ (show j + 1 ≤ lk "d" by omega)
    have e2 := pow_succ 2 j
    callk
    obl
  · callk
    obl
    all_goals (have := hpos _ ‹_›; pow_pos; omega)
  · have e1 := release_offset (show t ≤ lk "d" by omega)
    have e2 := half_pow (show t < lk "d" by omega)
    have e3 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show lk "d" - t ≤ lk "d" by omega)
    have e4 := pow_succ 2 (lk "d" - 1 - t)
    callk
    obl
  · callk
    obl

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
  exact hpos _ ‹_›

theorem ok_runwayAt : GadgetOK Q D ae "cxLaRunwayAt" := by
  gadget_intro
  obtain ⟨rfl, ⟨hg, hpl, hb, hW⟩, hw, hfit, hanc, hlo, hhi, hctrl, hrb, hanz, hcQ, hcb, hcD⟩ :=
    hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  have hP := pieces_one hg (by omega)
  have h1 : lk "w" / 2 < 2 ^ (lk "w" / 2) := Nat.lt_two_pow_self
  have h2 : lk "w" - lk "w" / 2 < 2 ^ (lk "w" - lk "w" / 2) := Nat.lt_two_pow_self
  have h3 : lk "w" < 2 ^ lk "w" := Nat.lt_two_pow_self
  have e := pow_succ 2 (lk "w")
  refine ⟨?_, ?_, ?_⟩ <;> callk <;> (try simp only [hP, one_mul]) <;> obl
  all_goals (simp (disch := omega) only [Nat.div_eq_of_lt, Nat.mod_eq_of_lt, mul_zero,
    add_zero] at *; pow_pos; omega)

end FormalRV.Audit.CainXu2026.Compilation.Admission
