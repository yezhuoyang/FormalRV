import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.Admission.Contracts

/-!
# GE2021 admission: the arithmetic gadgets

Each gadget of the adder and multiplier family meets its contract (`GadgetOK`): the Cuccaro
cells, the relocated adder chains, the constant preparations, the CX cascades, and the
multipliers built from them.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.GidneyEkera2021.Compilation
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
theorem ok_MAJ : GadgetOK Q D ae "cuccaroMAJ" := by
  gadget_intro
  obtain ⟨rfl, ha, hb, hc, hab, hac, hbc⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  left
  refine ⟨⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega, by omega,
    by omega, by omega, by omega, by omega⟩, by decide⟩

include hQD in
theorem ok_UMA : GadgetOK Q D ae "cuccaroUMA" := by
  gadget_intro
  obtain ⟨rfl, ha, hb, hc, hab, hac, hbc⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  left
  refine ⟨⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega,
    by omega⟩, by omega, by omega, by omega⟩, by decide⟩

include hQD in
theorem ok_hadamards : GadgetOK Q D ae "hadamards" := by
  gadget_intro
  obtain ⟨rfl, hb⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro k hk
  exact Or.inl ⟨by omega, by decide⟩

include hQD in
theorem ok_cPrepMasked : GadgetOK Q D ae "cPrepMasked" := by
  gadget_intro
  obtain ⟨rfl, hadd, hc, hdisj⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  intro k hk _
  leaf_ok

include hQD in
theorem ok_cPrepConst : GadgetOK Q D ae "cPrepConst" := by
  gadget_intro
  obtain ⟨rfl, hadd⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  intro k hk _
  leaf_ok

include hQD in
theorem ok_cxCascade : GadgetOK Q D ae "cxCascade" := by
  gadget_intro
  obtain ⟨rfl, hc⟩ := hpre
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  intro k hk
  obtain ⟨h1, h2, h3⟩ := hc k hk
  leaf_ok

theorem ok_majChain : GadgetOK Q D ae "relocMajChain" := by
  gadget_intro
  obtain ⟨rfl, hacc, hadd, hdisj⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  intro k hk
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · call_k ["a", "b", "cin"]
    omega
  · call_k ["a", "b", "cin"]
    omega

theorem ok_umaChain : GadgetOK Q D ae "relocUmaChainRev" := by
  gadget_intro
  obtain ⟨rfl, hacc, hadd, hdisj⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  intro k hk
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · call_k ["a", "b", "cin"]
    omega
  · call_k ["a", "b", "cin"]
    omega

theorem ok_relocAdder : GadgetOK Q D ae "relocAdder" := by
  gadget_intro
  obtain ⟨rfl, hacc, hadd, hdisj⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  refine ⟨?_, ?_⟩
  · call_k ["n", "accBase", "addBase"]
    omega
  · call_k ["n", "accBase", "addBase"]
    omega

theorem ok_accYSwapG : GadgetOK Q D ae "accYSwapG" := by
  gadget_intro
  obtain ⟨rfl, hc⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  refine ⟨?_, ?_, ?_⟩
  · call_k ["n", "cStride", "cBase", "tStride", "tBase"]
    exact hc
  · call_k ["n", "cStride", "cBase", "tStride", "tBase"]
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hc i hi
    exact ⟨h2, h1, fun h ↦ h3 h.symm⟩
  · call_k ["n", "cStride", "cBase", "tStride", "tBase"]
    exact hc

theorem ok_ctrlAddConst : GadgetOK Q D ae "ctrlAddConst" := by
  gadget_intro
  obtain ⟨rfl, ⟨hacc, hadd, hdisj⟩, hadd', hc, hcd⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  refine ⟨?_, ?_, ?_⟩
  · call_k ["ctrlIdx", "addBase", "cst", "n"]
    omega
  · call_k ["n", "accBase", "addBase"]
    omega
  · call_k ["ctrlIdx", "addBase", "cst", "n"]
    omega

theorem ok_addConstInto : GadgetOK Q D ae "addConstInto" := by
  gadget_intro
  obtain ⟨rfl, hacc, hadd, hdisj⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  refine ⟨?_, ?_, ?_⟩
  · call_k ["addBase", "cst", "n"]
    omega
  · call_k ["n", "accBase", "addBase"]
    omega
  · call_k ["addBase", "cst", "n"]
    omega

theorem ok_mulAccConst : GadgetOK Q D ae "mulAccConst" := by
  gadget_intro
  obtain ⟨rfl, ⟨hacc, hadd, hdisj⟩, hsrc, hsd⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  intro k hk
  call_k ["bits", "cst", "ctrlIdx", "accBase", "addBase"]
  omega

theorem ok_mulAccConstLow : GadgetOK Q D ae "mulAccConstLow" := by
  gadget_intro
  obtain ⟨rfl, ⟨hacc, hadd, hdisj⟩, hsrc, hsd⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  intro k hk
  call_k ["bits", "cst", "ctrlIdx", "accBase", "addBase"]
  omega

theorem ok_mulFromLowConst : GadgetOK Q D ae "mulFromLowConst" := by
  gadget_intro
  obtain ⟨rfl, hlow, ⟨hacc, hadd, hdisj⟩, hreg, hra, hrc⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  refine ⟨?_, ?_, ?_⟩
  · call_k ["bits", "low", "cst", "srcBase", "accBase", "addBase"]
    omega
  · call_k ["bits", "aBase", "aStride", "yBase", "yStride"]
    intro i hi
    omega
  · call_k ["bits", "cst", "srcBase", "accBase", "addBase"]
    omega

theorem ok_coset : GadgetOK Q D ae "cosetPrepFromZero" := by
  gadget_intro
  obtain ⟨rfl, hlow, ⟨hacc, hadd, hdisj⟩, hreg, hra, hrc⟩ := hpre
  simp [AdmitL, AdmitI, nexpr_eval]
  refine ⟨?_, ?_, ?_⟩
  · call_k ["base", "n"]
    omega
  · call_k ["bits", "low", "cst", "cstInv", "regBase", "accBase", "addBase"]
    omega
  · call_k ["bits", "cst", "accBase", "addBase"]
    omega

end FormalRV.Audit.GidneyEkera2021.Compilation.Admission
