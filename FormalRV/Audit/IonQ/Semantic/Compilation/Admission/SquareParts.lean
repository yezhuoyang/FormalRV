import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.Adders

/-!
# IonQ admission: the square-subtract's parts

The steps of the square, and the additions of the square's multiples into the accumulator: the
digits of the high half (`iqAddB…`), of the whole register (`iqAddC…`), and the multiples `h` and
`g` of the reduction.  Their registers lie in the order the program gives them (`Contracts`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace FormalRV.Audit.IonQ.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.Audit.IonQ.Compilation

variable (Q D : Nat) (ae : ArrEnv) (hQD : Q ≤ D)

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_squareStep : GadgetOK Q D ae "iqSquareStep" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_squareUnstep : GadgetOK Q D ae "iqSquareUnstep" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_addBDigit : GadgetOK Q D ae "iqAddBDigit" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_addBPlus : GadgetOK Q D ae "iqAddBPlus" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_addBMinus : GadgetOK Q D ae "iqAddBMinus" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_addCDigit : GadgetOK Q D ae "iqAddCDigit" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_hsDigit : GadgetOK Q D ae "iqHsDigit" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_hsCompute : GadgetOK Q D ae "iqHsCompute" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_hsUncompute : GadgetOK Q D ae "iqHsUncompute" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gDigit : GadgetOK Q D ae "iqGDigit" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gCompute : GadgetOK Q D ae "iqGCompute" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_gUncompute : GadgetOK Q D ae "iqGUncompute" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_addCMinus : GadgetOK Q D ae "iqAddCMinus" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

#verify_clean ok_squareStep
#verify_clean ok_squareUnstep
#verify_clean ok_addBDigit
#verify_clean ok_addBPlus
#verify_clean ok_addBMinus
#verify_clean ok_addCDigit
#verify_clean ok_hsDigit
#verify_clean ok_hsCompute
#verify_clean ok_hsUncompute
#verify_clean ok_gDigit
#verify_clean ok_gCompute
#verify_clean ok_gUncompute
#verify_clean ok_addCMinus

end FormalRV.Audit.IonQ.Compilation.Admission
