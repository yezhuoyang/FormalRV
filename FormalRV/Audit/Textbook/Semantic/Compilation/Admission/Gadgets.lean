import FormalRV.Audit.Textbook.Semantic.Compilation.Admission.Contracts

/-!
# Textbook Shor admission: every reached gadget meets its contract

The Hadamard layer, the inverse Fourier transform with its swaps, the readout, and the 21
controlled twins of the modular multiplication: each body is admitted under its gadget's
precondition, every call in it discharged by the callee's contract at a smaller rank.  The
controlled rotations of the Fourier transform are admitted as synthesised runs; every other leaf
passes the run and backend checks.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Vanilla.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

/-! ## The uncontrolled gadgets -/

include hQD in
theorem ok_nparH : GadgetOK Q D ae "nparH" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

include hQD in
theorem ok_swapW : GadgetOK Q D ae "swapW" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

include hQD in
theorem ok_qftInv : GadgetOK Q D ae "qftInv" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  refine ⟨fun i hi ↦ ⟨fun s hs ↦ ?_, ?_⟩, fun i hi ↦ ?_⟩
  · refine Or.inr (synthOK_of_b ?_)
    simp only [synthOKB, Bool.and_eq_true]
    refine ⟨?_, by decide⟩
    simp [check, nexpr_eval]
    obl
  · obl
  · callk
    obl

theorem ok_measurePhase : GadgetOK Q D ae "measurePhase" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

/-! ## The controlled cells -/

include hQD in
theorem ok_MAJ : GadgetOK Q D ae "!ctl!MAJ" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

include hQD in
theorem ok_UMA : GadgetOK Q D ae "!ctl!UMA" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

include hQD in
theorem ok_MAJinv : GadgetOK Q D ae "!ctl!MAJinv" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

include hQD in
theorem ok_qubitSwap : GadgetOK Q D ae "!ctl!qubitSwap" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl

include hQD in
theorem ok_prepConst : GadgetOK Q D ae "!ctl!prepConst" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl

include hQD in
theorem ok_prepMasked : GadgetOK Q D ae "!ctl!prepMasked" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl

/-! ## The controlled chains and the adder -/

theorem ok_majChain : GadgetOK Q D ae "!ctl!majChain" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_umaChainRev : GadgetOK Q D ae "!ctl!umaChainRev" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_majChainInv : GadgetOK Q D ae "!ctl!majChainInv" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_adder : GadgetOK Q D ae "!ctl!adder" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_revRegSwap : GadgetOK Q D ae "!ctl!revRegSwap" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_swapAccMult : GadgetOK Q D ae "!ctl!swapAccMult" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_encodeAdapter : GadgetOK Q D ae "!ctl!encodeAdapter" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

/-! ## The controlled modular addition -/

theorem ok_condAdd : GadgetOK Q D ae "!ctl!condAdd" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_condSub : GadgetOK Q D ae "!ctl!condSub" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

include hQD in
theorem ok_compareConst : GadgetOK Q D ae "!ctl!compareConst" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  auto_adm

include hQD in
theorem ok_ctrlCompare : GadgetOK Q D ae "!ctl!ctrlCompare" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  auto_adm

include hQD in
theorem ok_cAddModN : GadgetOK Q D ae "!ctl!cAddModN" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  auto_adm

/-! ## The controlled modular multiplication -/

theorem ok_modMulConst : GadgetOK Q D ae "!ctl!modMulConst" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

theorem ok_modMulInPlace : GadgetOK Q D ae "!ctl!modMulInPlace" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval]
  auto_adm

include hQD in
theorem ok_modMulMCP : GadgetOK Q D ae "!ctl!modMulMCP" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval]
  obl
  all_goals (first | (callk; all_goals obl) | (callk_shift; all_goals obl))

end FormalRV.Audit.Vanilla.Compilation.Admission
