/-
  FormalRV.Shor.LadderThenQFTWellTyped — well-typedness of the composed syntactic circuit `ladderThenQFT`.

  Strengthens the "single syntactic circuit object" story (Task 1): the actual composed circuit
  `ladderThenQFT = (twoRegWindowedModexpLadder) ; (liftedTwoRegQFT)` is `UCom.WellTyped` on its register.

  Assembled entirely from reusable components (no GidneyInPlace import):
    • `npar_well_typed` + `control_well_typed` (relocated to `QPE.ControlWellTyped`) ⇒ controlled_powers ladder
      is well-typed, each shifted multiplier being fresh below `a+b` (`is_fresh_map_qubits_shift`) and
      well-typed (`wellTyped_map_qubits_shift` of `Gate.toUCom` of `windowedModNMulGate_wellTyped`);
    • `wellTyped_map_qubits_id_embed` of `twoRegQFT_wellTyped` ⇒ `liftedTwoRegQFT` is well-typed;
    • `UCom.WellTyped.seq` combines.

  No `sorry`/axioms/native_decide.
-/
import FormalRV.Shor.TwoRegFullMulInputMarginal
import FormalRV.QPE.ControlWellTyped
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.LadderThenQFTWellTyped

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Framework.BaseUCom (control controlled_powers npar_well_typed)
open FormalRV.SQIRPort
  (control_well_typed is_fresh_map_qubits_shift wellTyped_map_qubits_shift map_qubits)
open FormalRV.BQAlgo.WindowedModNShor (windowedModNMulGate_wellTyped)
open FormalRV.Shor.WindowedCircuit (windowedModNMulGate)
open FormalRV.Shor.WindowedModNMulFootprint (modNMulFoot)
open FormalRV.QFT.TwoRegisterQFT
  (liftedTwoRegQFT twoRegQFT twoRegQFT_wellTyped wellTyped_map_qubits_id_embed)
open FormalRV.Shor.TwoRegWindowedModexpLadder (twoRegWindowedModexpLadder ladderFamily ladderConst)
open FormalRV.Shor.TwoRegFullMulInputMarginal (ladderThenQFT)

/-- **The composed syntactic circuit `ladderThenQFT` is well-typed.** -/
theorem ladderThenQFT_wellTyped (w bits N numWin g ginv y_inv y_inv_inv a b : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (ha : 0 < a) (hb : 0 < b) :
    UCom.WellTyped ((a + b) + modNMulFoot w bits numWin)
      (ladderThenQFT w bits N numWin g ginv y_inv y_inv_inv a b) := by
  have hfoot : 0 < modNMulFoot w bits numWin := by unfold modNMulFoot; omega
  have hdim : 0 < (a + b) + modNMulFoot w bits numWin := by omega
  -- The controlled-powers multiplier ladder is well-typed.
  have hladder : UCom.WellTyped ((a + b) + modNMulFoot w bits numWin)
      (twoRegWindowedModexpLadder w bits N numWin g ginv y_inv y_inv_inv a b) := by
    unfold twoRegWindowedModexpLadder controlled_powers
    refine npar_well_typed (a + b) _ hdim (fun k hk => ?_)
    show UCom.WellTyped _ (control k (ladderFamily w bits N numWin g ginv y_inv y_inv_inv a b k))
    unfold ladderFamily
    have hgwt : Gate.WellTyped (modNMulFoot w bits numWin)
        (windowedModNMulGate w bits N numWin
          (ladderConst g ginv y_inv y_inv_inv N a b k).1
          (ladderConst g ginv y_inv y_inv_inv N a b k).2) :=
      windowedModNMulGate_wellTyped w bits N numWin _ _ (modNMulFoot w bits numWin) hw hbits
        (by unfold modNMulFoot; omega)
    exact control_well_typed k _ (by omega)
      (is_fresh_map_qubits_shift _ hk)
      (wellTyped_map_qubits_shift _ (wellTyped_toUCom_of_Gate_WellTyped _ _ hgwt))
  -- The lifted two-register QFT is well-typed.
  have hqft : UCom.WellTyped ((a + b) + modNMulFoot w bits numWin)
      (liftedTwoRegQFT a b (modNMulFoot w bits numWin)) := by
    unfold liftedTwoRegQFT
    exact wellTyped_map_qubits_id_embed (by omega) (twoRegQFT a b) (twoRegQFT_wellTyped a b ha hb)
  unfold ladderThenQFT
  exact UCom.WellTyped.seq hladder hqft

#verify_clean FormalRV.Shor.LadderThenQFTWellTyped.ladderThenQFT_wellTyped

end FormalRV.Shor.LadderThenQFTWellTyped
