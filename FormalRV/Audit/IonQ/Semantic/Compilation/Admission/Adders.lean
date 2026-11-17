import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.Leaves

/-!
# IonQ admission: the additions at registers

The measured adder placed on three registers: the local addition and subtraction, the addition
and subtraction with wraparound, the complements, and the modular addition, subtraction and
negation at registers.  The adder's cells are inlined under the register maps, so each body is a
run of gates on computed wires; the call sites are the constant writers and the gadgets above.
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
set_option maxHeartbeats 2000000 in
theorem ok_localAdd : GadgetOK Q D ae "iqLocalAdd" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 4000000 in
theorem ok_wrapAdd : GadgetOK Q D ae "iqWrapAdd" := by
  gadget_start
  have e1 : (3 * u "del" - 1) % 3 = 2 := three_pred_mod (by omega)
  have e2 : (3 * u "del" - 1) / 3 = u "del" - 1 := three_pred_div (by omega)
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval, hu, e1, e2]
  admit_all

include hQD in
set_option maxHeartbeats 2000000 in
theorem ok_modAddAt : GadgetOK Q D ae "iqModAddAt" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 2000000 in
theorem ok_modComplAt : GadgetOK Q D ae "iqModComplAt" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 2000000 in
theorem ok_modSubAt : GadgetOK Q D ae "iqModSubAt" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 2000000 in
theorem ok_andLadderReleaseAt : GadgetOK Q D ae "iqAndLadderReleaseAt" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 2000000 in
theorem ok_modNegAt : GadgetOK Q D ae "iqModNegAt" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 2000000 in
theorem ok_complC : GadgetOK Q D ae "iqComplC" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 2000000 in
theorem ok_localSub : GadgetOK Q D ae "iqLocalSub" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

include hQD in
set_option maxHeartbeats 2000000 in
theorem ok_wrapSub : GadgetOK Q D ae "iqWrapSub" := by
  gadget_start
  simp [AdmitL, AdmitI, RunOK, check, nexpr_eval, GPred.eval]
  admit_all

#verify_clean ok_localAdd
#verify_clean ok_wrapAdd
#verify_clean ok_modAddAt
#verify_clean ok_modComplAt
#verify_clean ok_modSubAt
#verify_clean ok_andLadderReleaseAt
#verify_clean ok_modNegAt
#verify_clean ok_complC
#verify_clean ok_localSub
#verify_clean ok_wrapSub

end FormalRV.Audit.IonQ.Compilation.Admission
