/-
  FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHstep — the per-pass AGREE-OFF step (`hstep`).
  ════════════════════════════════════════════════════════════════════════════════════════════════

  The abstract fold-tight engine `EHFoldHybridAgreeOff.foldTight_pmDist_le_of_framePreserved`
  requires the per-pass AGREE-OFF obligation
    `hstep : ∀ k, k < t → ∀ i, i ∉ bad k → permState (perms k) (ideal k) i 0 = ideal (k+1) i 0`.

  At the CONCRETE instances of `EHFoldTightConcrete` (`concretePerms`, `concreteIdeal`, `concreteBad`)
  this is `concrete_hstep`.  Note the engine's `bad k` slot is instantiated at the K-INDEPENDENT full
  wrap union `concreteBad` (via `fun _ => concreteBad` in the capstone), so the per-pass agreement must
  hold off the WHOLE union — which is strictly stronger than the raw per-`e` per-pass lemma requires,
  and holds because `concreteBad` CONTAINS every per-`e` footprint bad set.

  Route (three moving parts, all in-repo):
  * `permState_concretePerms_eq_uc_eval` (from `EHFoldTightConcrete`) — under the window-`k` fit guard,
    `permState (concretePerms k) s = uc_eval(concretePass k)·s`.  Needs `hwk k`, `hkfit k`.
  * `ehWindowInPlaceReducedAtMul_on_cosetBandStateTwoExpSuperR` (from `EHMulTwoCoset`) — the gate acts on
    the exponent superposition BY LINEARITY: `uc_eval(pass k)·super = ∑ₑ c e • (uc_eval(pass k)·band_e)`.
  * `ehWindowInPlaceReducedAtMul_onePass_twoCoset_offBad_univ` (from `EHMulTwoCoset`) — the per-`e`
    per-pass agreement off `(jointWrapBad2 …).image (bandEmbed2AtMul … e)`; since `i ∉ concreteBad ⊇`
    each per-`e` footprint bad set, it holds for every `e`.  The next residue is
    `targetResidueAtMul (gSchedule k) N w e k (mulResidueV … k) = mulResidueV … (k+1)`
    (`targetResidueAtMul_mulResidueV_step`), so the per-`e` RHS is exactly `concreteIdeal (k+1)`'s
    `e`-band.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Deviation.FoldTight.EHFoldTightConcrete
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHstep

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (ehWindowInPlaceReducedAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset (jointWrapBad2)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW mulResidueV)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (mulResidueV_lt)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
open FormalRV.Audit.GidneyEkera2021.EHFoldTightConcrete

section Hstep

variable (wEmax wMmax bits N Le cm : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) (c : ℕ → ℂ)

/-- **★★★ `concrete_hstep` — the per-pass AGREE-OFF obligation of the fold-tight engine.**  For every
    pass `k < t`, applying the pass-`k` permutation to the ideal `k`-th state agrees ENTRYWISE with the
    ideal `(k+1)`-th state OFF the k-independent full wrap union `concreteBad`.

    Route: (1) `permState (concretePerms k) (concreteIdeal k) = uc_eval(pass k)·concreteIdeal k` under
    the fit guard.  (2) `concreteIdeal k` is `cosetBandStateTwoExpSuperRAtMul … (mulResidueV … k) c`, and
    the gate acts on it by linearity: `∑ₑ c e • (uc_eval(pass k)·band_e)`.  (3) at index `i ∉ concreteBad`,
    each per-`e` band agrees off its OWN footprint bad set (⊆ `concreteBad`) with the `targetResidueAtMul`
    band, which is exactly `concreteIdeal (k+1)`'s `e`-band since
    `targetResidueAtMul (gSchedule k) N w e k (mulResidueV … k) = mulResidueV … (k+1)`. -/
theorem concrete_hstep (t : Nat) (hwMmax : 0 < wMmax) (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits)
    (hN : 0 < N) (hN1 : 1 < N) (hnw : 0 < mulNumWin bits wMmax)
    (hwk : ∀ k, k < t → w k ≤ wEmax) (hkfit : ∀ k, k < t → prefixW w k + w k ≤ Le)
    (hpair : ∀ k, gSchedule k * ginvSchedule k % N = 1)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits) :
    ∀ k, k < t → ∀ i, i ∉ concreteBad wEmax wMmax bits N Le cm →
      permState (concretePerms wEmax wMmax bits N Le w gSchedule ginvSchedule hwEM hb1 hwMmax k)
          (concreteIdeal wEmax wMmax bits N Le cm w gSchedule c k) i 0
        = concreteIdeal wEmax wMmax bits N Le cm w gSchedule c (k + 1) i 0 := by
  classical
  intro k hk i hi
  -- fit bound needed by the per-`e` agreement lemma
  have hfit : mulNumWin bits wMmax * N ≤ 2 ^ bits := by
    have hpos : (2 ^ cm - 1) * N + N > 0 := by positivity
    omega
  -- (1) permState of the concrete perm = the pass gate action (window-`k` fit guard holds for `k < t`)
  rw [permState_concretePerms_eq_uc_eval wEmax wMmax bits N Le w gSchedule ginvSchedule hwEM hb1 hwMmax
        (concreteIdeal wEmax wMmax bits N Le cm w gSchedule c k) k (hwk k hk) (hkfit k hk)]
  -- (2) unfold concreteIdeal k to the super, act by linearity
  show (uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
        (concretePass wEmax wMmax bits N w gSchedule ginvSchedule k))
      * cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm
          (fun e => mulResidueV w gSchedule N e k) c) i 0
    = cosetBandStateTwoExpSuperRAtMul wEmax wMmax bits Le N cm
        (fun e => mulResidueV w gSchedule N e (k + 1)) c i 0
  unfold concretePass
  rw [ehWindowInPlaceReducedAtMul_on_cosetBandStateTwoExpSuperR wEmax wMmax bits (gSchedule k)
      (ginvSchedule k) N Le cm w k (fun e => mulResidueV w gSchedule N e k) c]
  -- read both sides at index `i` as sums over `e`
  unfold cosetBandStateTwoExpSuperRAtMul
  rw [Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  -- per-`e` agreement off the `e`-footprint bad set (⊆ concreteBad)
  have hie : i ∉ (jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image
      (bandEmbed2AtMul wEmax wMmax bits Le e) := by
    intro hmem
    exact hi (Finset.mem_biUnion.mpr ⟨e, he, hmem⟩)
  have hstep_e := ehWindowInPlaceReducedAtMul_onePass_twoCoset_offBad_univ wEmax wMmax bits (gSchedule k)
    (ginvSchedule k) N Le cm (mulResidueV w gSchedule N e k) e w k hwMmax (hwk k hk) (hkfit k hk) hwEM
    hb1 hN hnw (mulResidueV_lt w gSchedule N e k hN1) hfit (hpair k) i hie
  rw [hstep_e, targetResidueAtMul_mulResidueV_step N w gSchedule e k]

end Hstep

/-! ## Verification. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHstep.concrete_hstep

end FormalRV.Audit.GidneyEkera2021.EHFoldTightConcreteHstep
