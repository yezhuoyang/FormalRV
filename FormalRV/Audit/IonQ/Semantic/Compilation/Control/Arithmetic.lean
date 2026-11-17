import FormalRV.Audit.IonQ.Semantic.Compilation.Control.Contracts

/-!
# IonQ control reading: the square-subtract, the binary GCD and the masked addition

Each never targets a wire `q` above its own wires and below its records.  The bodies are those of
`Admission/{SquareParts,Square,Gcd,Affine}`; a call site adds to the callee's admission
precondition, which the admission states, that the callee's record base is above `q`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace FormalRV.Audit.IonQ.Compilation.Control

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Audit.IonQ.Compilation
open FormalRV.Audit.IonQ.Compilation.Admission

variable (q Q D : Nat) (ae : ArrEnv) (hqQ : q < Q)

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_squareStep : GadgetFrz q Q D ae q "iqSquareStep" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_squareUnstep : GadgetFrz q Q D ae q "iqSquareUnstep" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_addBDigit : GadgetFrz q Q D ae q "iqAddBDigit" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_addBPlus : GadgetFrz q Q D ae q "iqAddBPlus" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_addBMinus : GadgetFrz q Q D ae q "iqAddBMinus" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_addCDigit : GadgetFrz q Q D ae q "iqAddCDigit" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_hsDigit : GadgetFrz q Q D ae q "iqHsDigit" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_hsCompute : GadgetFrz q Q D ae q "iqHsCompute" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_hsUncompute : GadgetFrz q Q D ae q "iqHsUncompute" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gDigit : GadgetFrz q Q D ae q "iqGDigit" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gCompute : GadgetFrz q Q D ae q "iqGCompute" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gUncompute : GadgetFrz q Q D ae q "iqGUncompute" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_addCMinus : GadgetFrz q Q D ae q "iqAddCMinus" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_square : GadgetFrz q Q D ae q "iqSquare" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_squareInv : GadgetFrz q Q D ae q "iqSquareInv" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_sqLow : GadgetFrz q Q D ae q "iqSqLow" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_sqHigh : GadgetFrz q Q D ae q "iqSqHigh" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_sqCross : GadgetFrz q Q D ae q "iqSqCross" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_squareSub : GadgetFrz q Q D ae q "iqSquareSub" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_halveMod : GadgetFrz q Q D ae q "iqHalveMod" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_doubleMod : GadgetFrz q Q D ae q "iqDoubleMod" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_zeroPSwap : GadgetFrz q Q D ae q "iqZeroPSwap" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gcdDivAdd : GadgetFrz q Q D ae q "iqGcdDivAdd" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gcdDivStep : GadgetFrz q Q D ae q "iqGcdDivStep" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gcdMulStep : GadgetFrz q Q D ae q "iqGcdMulStep" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gcdRecord : GadgetFrz q Q D ae q "iqGcdRecord" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gcdUnrecord : GadgetFrz q Q D ae q "iqGcdUnrecord" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gcdDiv : GadgetFrz q Q D ae q "iqGcdDiv" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gcdMul : GadgetFrz q Q D ae q "iqGcdMul" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_addMask : GadgetFrz q Q D ae q "iqAddMask" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gcdStep : GadgetFrz q Q D ae q "iqGcdStep" := by
  ctl_start
  have e1 : (3 * u "tr" - 1) % 3 = 2 := three_pred_mod (by omega)
  have e2 : (3 * u "tr" - 1) / 3 = u "tr" - 1 := three_pred_div (by omega)
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval, hu, e1, e2]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gcdUnstep : GadgetFrz q Q D ae q "iqGcdUnstep" := by
  ctl_start
  have e1 : (3 * u "tr" - 1) % 3 = 2 := three_pred_mod (by omega)
  have e2 : (3 * u "tr" - 1) / 3 = u "tr" - 1 := three_pred_div (by omega)
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval, hu, e1, e2]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gcdGroup : GadgetFrz q Q D ae q "iqGcdGroup" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_gcdUngroup : GadgetFrz q Q D ae q "iqGcdUngroup" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
theorem frz_gcdStore : GadgetFrz q Q D ae q "iqGcdStore" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  simp only [hu]
  intro k hk
  have hdiv : (5 * u "j" + k) / 2 ≤ (5 * u "j" + 4) / 2 := Nat.div_le_div_right (by omega)
  rcases Nat.mod_two_eq_zero_or_one (5 * u "j" + k) with h | h <;>
    simp only [h, Nat.sub_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.sub_self,
      Nat.zero_add] <;> frz_all

include hqQ in
theorem frz_gcdFetch : GadgetFrz q Q D ae q "iqGcdFetch" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  simp only [hu]
  intro k hk
  have hdiv : (5 * u "j" + k) / 2 ≤ (5 * u "j" + 4) / 2 := Nat.div_le_div_right (by omega)
  rcases Nat.mod_two_eq_zero_or_one (5 * u "j" + k) with h | h <;>
    simp only [h, Nat.sub_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.sub_self,
      Nat.zero_add] <;> frz_all

#verify_clean frz_squareStep
#verify_clean frz_squareUnstep
#verify_clean frz_addBDigit
#verify_clean frz_addBPlus
#verify_clean frz_addBMinus
#verify_clean frz_addCDigit
#verify_clean frz_hsDigit
#verify_clean frz_hsCompute
#verify_clean frz_hsUncompute
#verify_clean frz_gDigit
#verify_clean frz_gCompute
#verify_clean frz_gUncompute
#verify_clean frz_addCMinus
#verify_clean frz_square
#verify_clean frz_squareInv
#verify_clean frz_sqLow
#verify_clean frz_sqHigh
#verify_clean frz_sqCross
#verify_clean frz_squareSub
#verify_clean frz_halveMod
#verify_clean frz_doubleMod
#verify_clean frz_zeroPSwap
#verify_clean frz_gcdDivAdd
#verify_clean frz_gcdDivStep
#verify_clean frz_gcdMulStep
#verify_clean frz_gcdRecord
#verify_clean frz_gcdUnrecord
#verify_clean frz_gcdDiv
#verify_clean frz_gcdMul
#verify_clean frz_addMask
#verify_clean frz_gcdStep
#verify_clean frz_gcdUnstep
#verify_clean frz_gcdGroup
#verify_clean frz_gcdUngroup
#verify_clean frz_gcdStore
#verify_clean frz_gcdFetch

end FormalRV.Audit.IonQ.Compilation.Control
