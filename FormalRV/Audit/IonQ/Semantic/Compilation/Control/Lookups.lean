import FormalRV.Audit.IonQ.Semantic.Compilation.Control.Contracts

/-!
# IonQ control reading: the lookups and the phase lookup

A lookup never targets a wire `q` off its ancillas and its outputs: an address wire is the
control of a Toffoli or under a `CZ`.  The steps of the phase lookup likewise, off their
ancillas.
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
set_option maxHeartbeats 2000000 in
theorem frz_qrom2 : GadgetFrz q Q D ae Q "iqQrom2" := by
  ctl_special
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  simp only [hu]
  refine ⟨fun hd0 ↦ ?_, fun hd0 k hk ↦ ?_⟩
  · have e : 2 ^ u "d" = 2 * 2 ^ (u "d" - 1) := by rw [← pow_succ']; congr 1; omega
    have := Nat.one_le_two_pow (n := u "d" - 1)
    repeat' (first | apply And.intro | intro)
    all_goals (first | (upgX; omega) | omega)
  · repeat' (first | apply And.intro | intro)
    all_goals omega

include hqQ in
set_option maxHeartbeats 2000000 in
theorem frz_qrom1 : GadgetFrz q Q D ae Q "iqQrom1" := by
  ctl_special
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  simp only [hu]
  refine ⟨fun hd0 ↦ ?_, fun hd0 k hk ↦ ?_⟩
  · have e : 2 ^ u "d" = 2 * 2 ^ (u "d" - 1) := by rw [← pow_succ']; congr 1; omega
    have := Nat.one_le_two_pow (n := u "d" - 1)
    repeat' (first | apply And.intro | intro)
    all_goals (first | (upgX; omega) | omega)
  · repeat' (first | apply And.intro | intro)
    all_goals omega

include hqQ in
theorem frz_pfFinish : GadgetFrz q Q D ae Q "iqPfFinish" := by
  ctl_special
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  simp only [hu]
  repeat' (first | apply And.intro | intro)
  all_goals (first | omega | (split_ifs at * <;> omega))

include hqQ in
set_option maxHeartbeats 2000000 in
theorem frz_pfStep : GadgetFrz q Q D ae Q "iqPfStep" := by
  ctl_special
  simp [FrzL, FrzI, runFrz, leafCtl, nexpr_eval, GPred.eval]
  simp only [hu]
  repeat' (first | apply And.intro | intro)
  all_goals (first | omega | (split_ifs at * <;> omega))

#verify_clean frz_qrom2
#verify_clean frz_qrom1
#verify_clean frz_pfFinish
#verify_clean frz_pfStep

end FormalRV.Audit.IonQ.Compilation.Control
