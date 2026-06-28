/-
  FormalRV.Audit.GidneyEkera2021.EHFullFootprintOracle — Task 4D (option 1): a thin, HONEST Audit wrapper.

  This is the corrected EH-oracle target.  The OLD `ehFaithfulModexpPreparesGroupState`
  (EkeraHastadFaithfulOracleWeld.lean) states its action from the COMPACT `twoRegOracleState …
  (fun _ _ => 0)` — a target register initialised to `|0⟩`.  The REAL syntactic circuit
  `twoRegWindowedModexpLadder` does NOT start from compact `|0⟩`; it starts from the full multiplier
  footprint `mulInputOf … 1` (scratch / control / address / adder / y-register).  So we do NOT reuse the
  old compact target.  Instead this wrapper restates the proven full-footprint linearity lift
  (`twoRegWindowedModexpLadder_on_fullMulInputState`, Shor/) with the EH group-target naming.

  The result value uses the SAME honest target `ehModexpGroupTarget g y_inv N = (g^x · y_inv^y) % N` as the
  Weld file (the genuine group element of the EH function `f(x,y) = g^x · y^{-y} mod N`, with
  `y_inv = y^{-1}`; no unknown `d` appears).  The ONLY difference from the old target is the state space:
  the actual full `mulInputOf` footprint instead of a compact target register.

  This wrapper claims nothing beyond the Shor theorem — it is a definitional re-export.  What remains before
  the compact `twoRegOracleState` is the explicit footprint→target-register bridge (Task 4C), deliberately
  NOT assumed here.
-/
import FormalRV.Shor.TwoRegFullMulInputState
import FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHFullFootprintOracle

open FormalRV.Framework (uc_eval)
open FormalRV.Shor.TwoRegFullMulInputState
  (twoRegFullMulInputState twoRegWindowedModexpLadder_on_fullMulInputState)
open FormalRV.Shor.TwoRegWindowedModexpLadder (twoRegWindowedModexpLadder)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)

/-- **HONEST full-footprint EH oracle action (corrected target).**  The actual syntactic circuit
    `twoRegWindowedModexpLadder` carries the all-ones footprint superposition
    `∑ c x y · |x⟩|y⟩ ⊗ |mulInputOf 1⟩` to the EH group-element superposition
    `∑ c x y · |x⟩|y⟩ ⊗ |mulInputOf (ehModexpGroupTarget g y_inv N x y)⟩`, with
    `ehModexpGroupTarget g y_inv N x y = (g^x · y_inv^y) % N`.  Pure re-export of the Shor linearity lift
    (the result init is `ehModexpGroupTarget` definitionally) — NO compact-target assumption. -/
theorem ehFaithfulModexpPreparesFullFootprintGroupState
    (w bits N numWin g ginv y_inv y_inv_inv a b : Nat) (c : ℕ → ℕ → ℂ)
    (hw : 0 < w) (hbits : numWin * w = bits) (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ bits)
    (hg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1) :
    uc_eval (twoRegWindowedModexpLadder w bits N numWin g ginv y_inv y_inv_inv a b)
      * twoRegFullMulInputState w bits N numWin a b c (fun _ _ => 1)
      = twoRegFullMulInputState w bits N numWin a b c (ehModexpGroupTarget g y_inv N) :=
  twoRegWindowedModexpLadder_on_fullMulInputState w bits N numWin g ginv y_inv y_inv_inv a b c
    hw hbits hN1 hN2 hg hyi

#verify_clean
  FormalRV.Audit.GidneyEkera2021.EHFullFootprintOracle.ehFaithfulModexpPreparesFullFootprintGroupState

end FormalRV.Audit.GidneyEkera2021.EHFullFootprintOracle
