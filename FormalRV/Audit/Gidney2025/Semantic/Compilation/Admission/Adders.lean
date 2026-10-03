import FormalRV.Audit.Gidney2025.Semantic.Compilation.Admission.Contracts

/-!
# Gidney2025 admission: the adder family

The Gidney adder cells and chains, the constant and masked preparations, the controlled and
constant adders, the comparison, and the modular-add pieces.  Every one is written at base `0` and
placed by a shift, so each precondition is stated at the placement offset `off`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Audit.Gidney2025.Compilation
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
theorem ok_first : GadgetOK Q D ae "gidneyFirst" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl

include hQD in
theorem ok_interior : GadgetOK Q D ae "gidneyInterior" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl

include hQD in
theorem ok_last : GadgetOK Q D ae "gidneyLast" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl

include hQD in
theorem ok_finalCx : GadgetOK Q D ae "finalCxCascade" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl

include hQD in
theorem ok_measInteriorRev : GadgetOK Q D ae "gidneyMeasInteriorRev" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl

include hQD in
theorem ok_measFirstRev : GadgetOK Q D ae "gidneyMeasFirstRev" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl

include hQD in
theorem ok_prepMaskedP : GadgetOK Q D ae "prepMaskedP" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl

include hQD in
theorem ok_prepConst : GadgetOK Q D ae "prepConst" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  obl

theorem ok_forwardProp : GadgetOK Q D ae "gidneyForwardProp" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  auto_adm

theorem ok_forward : GadgetOK Q D ae "gidneyForward" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  auto_adm

theorem ok_addNoCarry : GadgetOK Q D ae "gidneyAddNoCarry" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  auto_adm

include hQD in
theorem ok_compare : GadgetOK Q D ae "gidneyCompare" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  auto_adm

theorem ok_condAdd : GadgetOK Q D ae "conditionalAddPNC" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  auto_adm

theorem ok_addConstNoCarry : GadgetOK Q D ae "addConstNoCarry" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  auto_adm

theorem ok_modAddSub : GadgetOK Q D ae "gidneyModAddSub" := by
  gadget_intro
  simp [AdmitL, AdmitI, nexpr_eval, GPred.eval]
  auto_adm

include hQD in
theorem ok_modAddBackRec : GadgetOK Q D ae "gidneyModAddBackRec" := by
  gadget_intro
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  auto_adm

#verify_clean ok_first
#verify_clean ok_interior
#verify_clean ok_last
#verify_clean ok_finalCx
#verify_clean ok_measInteriorRev
#verify_clean ok_measFirstRev
#verify_clean ok_prepMaskedP
#verify_clean ok_prepConst
#verify_clean ok_forwardProp
#verify_clean ok_forward
#verify_clean ok_addNoCarry
#verify_clean ok_compare
#verify_clean ok_condAdd
#verify_clean ok_addConstNoCarry
#verify_clean ok_modAddSub
#verify_clean ok_modAddBackRec

end FormalRV.Audit.Gidney2025.Compilation.Admission
