import FormalRV.Audit.IonQ.Semantic.Compilation.Control.Contracts

/-!
# IonQ control reading: the gadgets that call no other, and the adders

Each never targets a wire `q` above its own wires and below its records: the constant writers,
the controlled swap, the six-wire compression of the GCD's history and its tape, the register
cleared by `X` measurements, the comparison of a register's top wires with its lowest, the AND
ladder; then the measured adder placed on registers: local and wraparound additions and
subtractions, complements, the modular addition, subtraction and negation.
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
theorem frz_xorConst : GadgetFrz q Q D ae q "iqXorConst" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  simp only [hu]
  intro k hk _
  have := hpre k hk
  omega

include hqQ in
theorem frz_cxConst : GadgetFrz q Q D ae q "iqCxConst" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  simp only [hu]
  intro k hk _
  have := (by assumption : ∀ k, k < u "n" → _) k hk
  omega

include hqQ in
theorem frz_cswap : GadgetFrz q Q D ae q "iqCswap" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
theorem frz_compress6 : GadgetFrz q Q D ae q "iqCompress6" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
theorem frz_decompress6 : GadgetFrz q Q D ae q "iqDecompress6" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
theorem frz_xClear : GadgetFrz q Q D ae q "iqXClear" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
theorem frz_topEqLowAt : GadgetFrz q Q D ae q "iqTopEqLowAt" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
theorem frz_andLadderAt : GadgetFrz q Q D ae q "iqAndLadderAt" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 2000000 in
theorem frz_localAdd : GadgetFrz q Q D ae q "iqLocalAdd" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 4000000 in
theorem frz_wrapAdd : GadgetFrz q Q D ae q "iqWrapAdd" := by
  ctl_start
  have e1 : (3 * u "del" - 1) % 3 = 2 := three_pred_mod (by omega)
  have e2 : (3 * u "del" - 1) / 3 = u "del" - 1 := three_pred_div (by omega)
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval, hu, e1, e2]
  frz_all

include hqQ in
set_option maxHeartbeats 2000000 in
theorem frz_modAddAt : GadgetFrz q Q D ae q "iqModAddAt" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 2000000 in
theorem frz_modComplAt : GadgetFrz q Q D ae q "iqModComplAt" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 2000000 in
theorem frz_modSubAt : GadgetFrz q Q D ae q "iqModSubAt" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 2000000 in
theorem frz_andLadderReleaseAt : GadgetFrz q Q D ae q "iqAndLadderReleaseAt" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 2000000 in
theorem frz_modNegAt : GadgetFrz q Q D ae q "iqModNegAt" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 2000000 in
theorem frz_complC : GadgetFrz q Q D ae q "iqComplC" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 2000000 in
theorem frz_localSub : GadgetFrz q Q D ae q "iqLocalSub" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

include hqQ in
set_option maxHeartbeats 2000000 in
theorem frz_wrapSub : GadgetFrz q Q D ae q "iqWrapSub" := by
  ctl_start
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  frz_all

#verify_clean frz_xorConst
#verify_clean frz_cxConst
#verify_clean frz_cswap
#verify_clean frz_compress6
#verify_clean frz_decompress6
#verify_clean frz_xClear
#verify_clean frz_topEqLowAt
#verify_clean frz_andLadderAt
#verify_clean frz_localAdd
#verify_clean frz_wrapAdd
#verify_clean frz_modAddAt
#verify_clean frz_modComplAt
#verify_clean frz_modSubAt
#verify_clean frz_andLadderReleaseAt
#verify_clean frz_modNegAt
#verify_clean frz_complC
#verify_clean frz_localSub
#verify_clean frz_wrapSub

end FormalRV.Audit.IonQ.Compilation.Control
