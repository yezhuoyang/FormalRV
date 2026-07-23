/-
  FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterAt — Round 69: the VARIABLE-WIDTH (partial-window)
  adapter / two-register-QFT pmDist transport.  The direct `At`-layer analogue of the pmDist half of
  `EHTwoBaseFoldAdapter` (`adapter_post_qft_pmDist_le`) + `EHTwoBaseFoldPmDist`
  (`ehTwoBaseWindowedInPlaceReducedFold_post_qft_pmDist_le`), rebuilt on the Round-68 two-base pmDist bound
  `ehTwoBaseWindowedInPlaceReducedFoldAt_pmDist_le`.

  The physical/ideal Round-68 states are transported through the SAME sequence of unitary / reindex layers on
  BOTH sides — `permState (cosetBandSwapV …)` (exponent block LOW → HIGH), `colReindex (adapterDim_eqV …).symm`
  (re-view the flat string as control-HIGH `(LX+LY)+eBaseDefaultV`), the REAL front bit-reversal circuit
  `uc_eval (flatControlBitReverse LX LY dataDim)`, and the coherent two-register QFT
  `uc_eval (liftedTwoRegQFT LX LY dataDim)` — none of which change the `pmDist` (all unitary / column reindex).
  So the Round-68 bound `(nY+nX)·sqrt(4·((∑ₓ∑ᵧ‖c x y‖²)·(2·numWin/2^cm)))` carries over verbatim.

  No arithmetic / one-pass re-proof; no group-fibre / Born re-proof; no resource counting.  Still coherent-QFT
  semantic correctness, NOT the paper's resource-scheduled semi-classical/recycled QFT.  `numWin * wM = bits`
  remains the multiplication-window exactness assumption.

  Landed (all `#verify_clean`, axioms ⊆ {propext, Classical.choice, Quot.sound}):
   • [A] `adapterDim_eqV` — the register-order dimension bridge `(LX+LY)+eBaseDefaultV = expTopIdxV … (LY+LX)`.
   • [E, QFT] `ehTwoBaseWindowedInPlaceReducedFoldAt_post_qft_pmDist_le` — pmDist transport through
     `liftedTwoRegQFT · colReindex · permState` on the literal folded gate.
   • [E, adapter] `adapter_post_qft_pmDist_leAt` — pmDist transport ALSO through the front bit-reversal
     `flatControlBitReverse`, on the literal folded gate.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.WindowInPlace.EHWindowInPlaceFoldAt
import FormalRV.Audit.GidneyEkera2021.Modexp.TwoBaseFoldSuccess.EHTwoBaseFoldAdapter
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterAt

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Framework (uc_eval_unitary_of_wellTyped)
open FormalRV.Shor.Approx (pmDist pmDist_matrix_unitary_invariant)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.QFT.TwoRegisterQFT (liftedTwoRegQFT)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldPmDist
  (liftedTwoRegQFT_wellTyped pmDist_colReindex_invariant pmDist_permState_invariant)
open FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapter
  (flatControlBitReverse flatControlBitReverse_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow
  (prefixW concatWidths mixedScheduleV mixedInvScheduleV)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCosetAt (expTopIdxV eBaseDefaultV cosetBandSwapV)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt
  (ehTwoBaseWindowedInPlaceReducedFoldAt twoBaseFoldIdealTargetStateAt cFlatV foldIdealStateAt
   ehTwoBaseWindowedInPlaceReducedFoldAt_pmDist_le)

/-! ### Deliverable A — the register-order dimension bridge. -/

/-- **★ The variable-width register-order dimension bridge** (control HIGH).  `liftedTwoRegQFT LX LY dataDim`
    lives at `(LX+LY)+eBaseDefaultV`; the Round-68 states live at `expTopIdxV … (LY+LX) = eBaseDefaultV+(LY+LX)`.
    They agree by commutativity — the partial-window analogue of `adapterDim_eq`/`postqft_dim_eq`. -/
theorem adapterDim_eqV (wEmax wM bits numWin : Nat) (wY wX : ℕ → ℕ) (nX nY : Nat) :
    (prefixW wX nX + prefixW wY nY) + eBaseDefaultV wEmax wM bits numWin
      = expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) := by
  unfold expTopIdxV eBaseDefaultV
  omega

/-! ### Deliverable E — post-QFT pmDist transport (QFT only). -/

/-- **★★★ Round 69 HEADLINE (QFT) — the Round-68 two-base `pmDist` bound SURVIVES `permState (cosetBandSwapV)`,
    `colReindex (adapterDim_eqV)` and the coherent two-register QFT `liftedTwoRegQFT LX LY dataDim`.**  All three
    layers act identically on physical and ideal, and are unitary / column-reindexing, so the pmDist is
    unchanged; `exact` the Round-68 bound.  The physical side is the LITERAL
    `uc_eval (Gate.toUCom … ehTwoBaseWindowedInPlaceReducedFoldAt …)` state; the ideal side is the EH target. -/
theorem ehTwoBaseWindowedInPlaceReducedFoldAt_post_qft_pmDist_le
    (wEmax wM bits N numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwM : 0 < wM) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY) :
    pmDist
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
          * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
              (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                    (ehTwoBaseWindowedInPlaceReducedFoldAt wEmax wM bits N numWin wY wX nX nY g ginv y_inv y_inv_inv))
                  * foldIdealStateAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm
                      (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
                      (cFlatV wY nY c) 0)))
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
          * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
              (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                (twoBaseFoldIdealTargetStateAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c)))
      ≤ (↑(nY + nX)) * Real.sqrt (4 * ((∑ x ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ y ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c x y)) * (2 * (numWin : ℝ) / 2 ^ cm))) := by
  have hUq : (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultV wEmax wM bits numWin))).conjTranspose
      * uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (liftedTwoRegQFT_wellTyped (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin) hLX hLY)
  rw [pmDist_matrix_unitary_invariant _ hUq, pmDist_colReindex_invariant, pmDist_permState_invariant]
  exact ehTwoBaseWindowedInPlaceReducedFoldAt_pmDist_le wEmax wM bits N numWin wY wX nX nY g ginv
    y_inv y_inv_inv cm c hwM hwEM hb1 hbits hN hnw hN1 hnX hgg hyi hwC hbudget hle

/-! ### Deliverable E — post-QFT pmDist transport (front bit-reversal adapter + QFT). -/

/-- **★★★ Round 69 HEADLINE (adapter) — the deviation SURVIVES the front bit-reversal adapter too.**  Inserting
    the REAL unitary `flatControlBitReverse LX LY dataDim` between the reindexed states and `liftedTwoRegQFT`
    leaves the pmDist unchanged (`pmDist_matrix_unitary_invariant` on the adapter AND the QFT), so the QFT-only
    bound above carries over verbatim to the adapter-inclusive states, still on the literal folded gate. -/
theorem adapter_post_qft_pmDist_leAt
    (wEmax wM bits N numWin : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv cm : Nat) (c : ℕ → ℕ → ℂ)
    (hwM : 0 < wM) (hwEM : 0 < wEmax + wM) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hN : 0 < N) (hnw : 0 < numWin) (hN1 : 1 < N) (hnX : 0 < nX)
    (hgg : g * ginv % N = 1) (hyi : y_inv * y_inv_inv % N = 1)
    (hwC : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hbudget : N + (2 ^ cm - 1) * N + numWin * N ≤ 2 ^ bits)
    (hle : prefixW wY nY + prefixW wX nX
      ≤ expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
    (hLX : 0 < prefixW wX nX) (hLY : 0 < prefixW wY nY) :
    pmDist
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
          * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
              * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
                  (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                    (uc_eval (Gate.toUCom (expTopIdxV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                        (ehTwoBaseWindowedInPlaceReducedFoldAt wEmax wM bits N numWin wY wX nX nY g ginv
                          y_inv y_inv_inv))
                      * foldIdealStateAt wEmax wM bits numWin (prefixW wY nY + prefixW wX nX) N cm
                          (concatWidths wY wX nY) (mixedScheduleV g y_inv (concatWidths wY wX nY) nY)
                          (cFlatV wY nY c) 0))))
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
          * (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))
              * colReindex (adapterDim_eqV wEmax wM bits numWin wY wX nX nY).symm
                  (permState (cosetBandSwapV wEmax wM bits numWin (prefixW wY nY + prefixW wX nX))
                    (twoBaseFoldIdealTargetStateAt wEmax wM bits numWin wY wX nX nY N cm g y_inv c))))
      ≤ (↑(nY + nX)) * Real.sqrt (4 * ((∑ x ∈ Finset.range (2 ^ prefixW wX nX),
          ∑ y ∈ Finset.range (2 ^ prefixW wY nY), Complex.normSq (c x y)) * (2 * (numWin : ℝ) / 2 ^ cm))) := by
  have hUq : (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultV wEmax wM bits numWin))).conjTranspose
      * uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (liftedTwoRegQFT_wellTyped (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin) hLX hLY)
  have hUa : (uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY)
        (eBaseDefaultV wEmax wM bits numWin))).conjTranspose
      * uc_eval (flatControlBitReverse (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin)) = 1 :=
    uc_eval_unitary_of_wellTyped _
      (flatControlBitReverse_wellTyped (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin)
        (Nat.lt_of_lt_of_le hLX (Nat.le_add_right _ _)))
  rw [pmDist_matrix_unitary_invariant _ hUq, pmDist_matrix_unitary_invariant _ hUa,
      ← pmDist_matrix_unitary_invariant
        (uc_eval (liftedTwoRegQFT (prefixW wX nX) (prefixW wY nY) (eBaseDefaultV wEmax wM bits numWin))) hUq]
  exact ehTwoBaseWindowedInPlaceReducedFoldAt_post_qft_pmDist_le wEmax wM bits N numWin wY wX nX nY g ginv
    y_inv y_inv_inv cm c hwM hwEM hb1 hbits hN hnw hN1 hnX hgg hyi hwC hbudget hle hLX hLY

#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterAt.adapterDim_eqV
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterAt.ehTwoBaseWindowedInPlaceReducedFoldAt_post_qft_pmDist_le
#verify_clean FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterAt.adapter_post_qft_pmDist_leAt

end FormalRV.Audit.GidneyEkera2021.EHTwoBaseFoldAdapterAt
