/-
  FormalRV.Audit.CainXu2026.PhysPreparedCapstone — REVIEWER'S FIX 8: the ONE combined statement
  pairing (a) the SEMANTIC correctness of the EXACT prepared physical Shor circuit run from the
  ALL-ZERO input `|0…0⟩` with (b) its resource-vector reduction, on the SAME named object.
  ════════════════════════════════════════════════════════════════════════════════════════════

  The semantic capstone `cainxu_gidney_routed_phys_named_measuredQPE` (QPEPrefixSupportPhys.lean)
  proves the physical measured-QPE Cain/Xu circuit factors `N` with success density `≥ κ/(log₂N)⁴`
  when RUN ON `Shor_initial_state m (n+1) (cGcPhysAnc w (n+1))`.  This module prepends the REAL
  preparation column `shorInitPrep m (n+1) (cGcPhysAnc w (n+1))` (exactly 1 X, 0 T, 0 CNOT — a
  Clifford init-to-|1⟩) and RUNS THE WHOLE THING FROM THE ALL-ZERO BASIS STATE `kron_zeros (…)`.

  Because the prep is Clifford (0 T / 1 X) and `uc_eval (shorInitPrep …) (kron_zeros …) =
  Shor_initial_state …`, the success probability from `|0…0⟩` EQUALS that from `Shor_initial_state`;
  the semantic half (A) reduces DIRECTLY to the capstone.  The resource half (B) is the reviewer's
  prepared resource reduction `comRVec_cainxu_final_physical_shor_prepared_reduction`.

  Named `_and_resource_reduction` in spirit because the per-stage resource summand
  `comRVec (cainxuGidneyRoutedStageAtPhys … j)` stays SYMBOLIC (the documented open continuation);
  everything else (prep column, H-prefix, inverse-QFT) is a closed structural vector.

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Audit.CainXu2026.QPEPrefixSupportPhys
import FormalRV.Shor.Resource.ShorInitPrepTCount
import FormalRV.Audit.CainXu2026.PhysResourceVectorHeadline
import FormalRV.Shor.Resource.PhysBaseMulDecomp
import FormalRV.Shor.Resource.PhysMulNDecomp
import FormalRV.Shor.Resource.PhysLookupDecomp
import FormalRV.Shor.Resource.PhysAdderDecomp
import FormalRV.Verifier

namespace FormalRV.Audit.CainXu2026

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.SQIRPort
open FormalRV.BQAlgo
open FormalRV.Resource
open FormalRV.Shor.Resource
open FormalRV.Shor.MeasuredQPECircuit
open FormalRV.Shor.MeasuredQPE
open VerifiedShor
open FormalRV.Shor.GidneyRoutedStagePhys
open Matrix

/-- **★★★ REVIEWER'S FIX 8 — THE PREPARED-FROM-|0…0⟩ CAPSTONE + RESOURCE REDUCTION (ONE STATEMENT).**

    On the SAME named physical Cain/Xu measured-QPE object, PREFIXED by its real preparation column
    `shorInitPrep m (n+1) (cGcPhysAnc w (n+1))` and run from the ALL-ZERO basis state `|0…0⟩`:

    (A) SEMANTIC — the prepared circuit factors `N` from `|0…0⟩` with success density `≥ κ/(log₂N)⁴`
        and a nontrivial factor exists.  Reduces to `cainxu_gidney_routed_phys_named_measuredQPE`
        because the prep is a Clifford init-to-|1⟩ (0 T / 1 X) with
        `uc_eval (shorInitPrep …) (kron_zeros …) = Shor_initial_state …`, so the success probability
        from `|0…0⟩` equals that from `Shor_initial_state`.

    (B) RESOURCE — the full multi-metric `comRVec` of the prepared circuit decomposes as
        `uRVec (shorInitPrep …) + (uRVec (npar_H m) + (∑_{j<m} comRVec (stage j)) + uRVec (QFTinv m))`.
        The prep / H-prefix / inverse-QFT vectors are closed structural counts; the per-stage summand
        is symbolic (the documented open continuation) — hence `_reduction`.

    The hypotheses are EXACTLY the capstone's: only genuine Shor sizing/setting preconditions
    (`ShorSetting`, `r` even, good base, `0<w`, `numWin·w=n+1`, `0<m`, `1<N`, `2N≤2^(n+1)`, base
    modular inverse).  NO assumed `h_stage`/`h_output`/`h_support`. -/
theorem cainxu_prepared_from_zero_capstone_and_resource_reduction
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hm : 0 < m)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)]) :
    -- (A) SEMANTIC correctness of the EXACT prepared circuit, run from the all-zero input |0…0⟩:
    factoringSuccessProbDensity a N m
        (c_eval (Com.useq
            (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
            (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
              (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))
          (pureDensity (kron_zeros (m + ((n + 1) + cGcPhysAnc w (n + 1))))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ (∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N)
    -- (B) RESOURCE-vector reduction of the SAME prepared circuit:
    ∧ comRVec (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))
        = uRVec (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1)))
          + (uRVec (Framework.BaseUCom.npar_H m
                : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1))))
            + (∑ j ∈ Finset.range m,
                comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
            + uRVec (Framework.BaseUCom.QFTinv m
                : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1))))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (A) SEMANTIC: rewrite the |0…0⟩ density through the prep column into the Shor initial state,
    --     then close by the semantic capstone.  `c_eval_useq` is `rfl`; `c_eval_embedU_pureDensity`
    --     turns the prep channel on the pure |0…0⟩ into `pureDensity (uc_eval (shorInitPrep …) |0…0⟩)`;
    --     `uc_eval_shorInitPrep` (with `hn : 0 < n+1` via `Nat.succ_pos`) turns that into
    --     `pureDensity (Shor_initial_state …)` — EXACTLY the capstone's input.
    rw [c_eval_useq,
        FormalRV.Shor.MeasuredQPEOutputDecomp.c_eval_embedU_pureDensity,
        uc_eval_shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1)) (Nat.succ_pos n)]
    exact
      (cainxu_gidney_routed_phys_named_measuredQPE
        w n numWin N a ainv0 r m
        hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood).1
  · -- the nontrivial factor is likewise carried by the capstone.
    exact
      (cainxu_gidney_routed_phys_named_measuredQPE
        w n numWin N a ainv0 r m
        hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood).2
  · -- (B) RESOURCE: the reviewer's prepared resource-vector reduction, verbatim.
    exact comRVec_cainxu_final_physical_shor_prepared_reduction w n numWin N a m

/-- **★★★ REVIEWER'S ROUND-4 TASK 2 — THE REAL COMPILED-FROM-|0…0⟩ CAPSTONE.**

    The SAME semantic + resource statement as `cainxu_prepared_from_zero_capstone_and_resource_reduction`,
    but stated DIRECTLY over the IDENTITY-ERASED COMPILED circuit `comEraseId PREPARED` (the actual
    physically-emitted object, with every structural identity node dropped by `comEraseId`) — NOT merely
    a channel-equality lemma between the compiled and welded circuits.  On the compiled circuit run from
    the ALL-ZERO basis state `|0…0⟩`:

    (A) SEMANTIC — `comEraseId PREPARED` factors `N` from `|0…0⟩` with success density `≥ κ/(log₂N)⁴`.
        The identity-erasing pass is SEMANTICS-PRESERVING for well-typed circuits
        (`comEraseId_c_eval_of_wellTyped`), so its `c_eval` on `|0…0⟩` equals the welded circuit's, and
        the success density transports through the `factoringSuccessProbDensity` congruence to the base
        capstone's `hprob`.
    (B) a nontrivial factor exists (carried straight from the base capstone).
    (C) RESOURCE — `comRVec (comEraseId PREPARED) = RED.physical` (`comRVec_cainxu_prepared_physical_compiled`):
        the physically-emitted inventory (identities zeroed, subtracted off `oneQ`/`gates`).
    (D) `BaseComWellTyped (comEraseId PREPARED)` — the compiled circuit is itself well-typed
        (`baseComWellTyped_comEraseId`), i.e. it is a genuine runnable-shaped object.

    Hypotheses = EXACTLY the base capstone's genuine Shor preconditions PLUS the per-stage
    `hstages : ∀ j < m, BaseComWellTyped (STAGE j)` — the SAME honest remaining obligation as the
    per-stage resource sum (the physical measured gadget stack has no precedent `BaseCom`
    well-typedness proof), NOT an opaque whole-circuit assumption. -/
theorem cainxu_compiled_from_zero_capstone
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hm : 0 < m)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (hstages : ∀ j ∈ Finset.range m,
      BaseComWellTyped (cainxuGidneyRoutedStageAtPhys w n numWin N a m j)) :
    -- (A) SEMANTIC correctness of the IDENTITY-ERASED COMPILED circuit, run from the all-zero input:
    factoringSuccessProbDensity a N m
        (c_eval (comEraseId (Com.useq
            (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
            (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
              (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
          (pureDensity (kron_zeros (m + ((n + 1) + cGcPhysAnc w (n + 1))))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ (∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N)
    -- (C) RESOURCE-vector of the SAME compiled circuit = the physical projection of the exact reduction:
    ∧ comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        = (uRVec (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1)))
            + (uRVec (Framework.BaseUCom.npar_H m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1))))
              + (∑ j ∈ Finset.range m,
                  comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
              + uRVec (Framework.BaseUCom.QFTinv m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))))).physical
    -- (D) the compiled circuit is itself well-typed:
    ∧ BaseComWellTyped (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
        (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))) := by
  -- the whole-circuit well-typedness, from the per-stage hypothesis (framework skeleton discharged):
  have hwt := cainxu_prepared_BaseComWellTyped_of_stages w n numWin N a m hstages
  -- the base capstone (semantic + factor + resource of the WELDED circuit):
  obtain ⟨hprob, hfac, _hres⟩ :=
    cainxu_prepared_from_zero_capstone_and_resource_reduction
      w n numWin N a ainv0 r m hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood
  refine ⟨?_, hfac, ?_, ?_⟩
  · -- (A): rewrite the compiled `c_eval` to the welded one (semantics-preserving), then use `hprob`.
    rw [comEraseId_c_eval_of_wellTyped _ hwt (pureDensity (kron_zeros _))]
    exact hprob
  · -- (C): the compiled resource vector is the physical projection of the exact reduction.
    exact comRVec_cainxu_prepared_physical_compiled w n numWin N a m
  · -- (D): the compiled circuit is well-typed.
    exact baseComWellTyped_comEraseId _ hwt

/-- **★★★ REVIEWER'S ROUND-5 TASK 2 — THE COMPILED-FROM-|0…0⟩ CAPSTONE, ONE LEVEL LOWER.**

    IDENTICAL conclusion to `cainxu_compiled_from_zero_capstone` — the SAME 4-way conjunction (A)
    semantic factoring density `≥ κ/(log₂N)⁴` from `|0…0⟩`, (B) a nontrivial factor exists, (C) the
    compiled resource vector `= RED.physical`, (D) the compiled circuit is `BaseComWellTyped` — but
    the per-stage hypothesis is pushed ONE LEVEL LOWER: from the whole-stage well-typedness
    `∀ j < m, BaseComWellTyped (STAGE j)` down to the DEEP BASE-MULTIPLIER family
    `∀ j < m, BaseComWellTyped (BASEMUL j)`, where
    `BASEMUL j = cGcMulEncodeGateControlledLocalPhys ((n+1)+cGcPhysAnc w (n+1)) w n
        (cainxuRoutedPower N a m j) (modInv N (a^(2^revIndex m j))) N numWin ((n+1)+cGcAnc w (n+1))`.

    The whole-stage well-typedness is derived INTERNALLY per stage via
    `baseComWellTyped_cainxuStage_of_base` (the outer routing/shift layer discharged, `hbw := hbits`,
    `j < m` from `Finset.mem_range`).  So the compiled capstone now depends only on the per-stage
    BASE-MULTIPLIER well-typedness — the single genuinely-deep remaining obligation (the measured
    Babbush/Cuccaro/comparator gadget stack), one level below the whole physical stage. -/
theorem cainxu_compiled_from_zero_capstone_of_base_mul_wt
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hm : 0 < m)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (hbasewt : ∀ j ∈ Finset.range m,
      BaseComWellTyped
        (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j)
          (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)))) :
    -- (A) SEMANTIC correctness of the IDENTITY-ERASED COMPILED circuit, run from the all-zero input:
    factoringSuccessProbDensity a N m
        (c_eval (comEraseId (Com.useq
            (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
            (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
              (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
          (pureDensity (kron_zeros (m + ((n + 1) + cGcPhysAnc w (n + 1))))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ (∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N)
    -- (C) RESOURCE-vector of the SAME compiled circuit = the physical projection of the exact reduction:
    ∧ comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        = (uRVec (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1)))
            + (uRVec (Framework.BaseUCom.npar_H m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1))))
              + (∑ j ∈ Finset.range m,
                  comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
              + uRVec (Framework.BaseUCom.QFTinv m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))))).physical
    -- (D) the compiled circuit is itself well-typed:
    ∧ BaseComWellTyped (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
        (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))) := by
  -- derive the whole-stage well-typedness per stage from the base-multiplier family, one level up:
  have hstages : ∀ j ∈ Finset.range m,
      BaseComWellTyped (cainxuGidneyRoutedStageAtPhys w n numWin N a m j) :=
    fun j hj =>
      baseComWellTyped_cainxuStage_of_base w n numWin N a m j
        (Finset.mem_range.mp hj) hbits (hbasewt j hj)
  exact cainxu_compiled_from_zero_capstone
    w n numWin N a ainv0 r m hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood hstages

/-- **DIM BOUND for the physical controlled-multiplier `dim`.**  At the physical stage width
    `dim := (n+1) + cGcPhysAnc w (n+1)`, the encode/swap gate-leaf bound `5·(n+1)+w+9 ≤ dim`
    required by `baseComWellTyped_cGcMulEncodeGateControlledLocalPhys_of_passes` HOLDS.

    Unfolding: `cGcPhysAnc w (n+1) = cGcAnc w (n+1) + cGcPhysScratch (n+1)`,
    `cGcAnc w (n+1) = 4·(n+1)+w+9`, `cGcPhysScratch (n+1) = 2·((n+1)+2)+2 = 2·(n+1)+6`, so
    `dim = (n+1) + (4·(n+1)+w+9) + (2·(n+1)+6) = 7·(n+1)+w+15 ≥ 5·(n+1)+w+9`. -/
theorem cGcPhysDim_bound (w n : Nat) :
    5 * (n + 1) + w + 9
      ≤ (n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1) := by
  simp only [FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc,
    FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysScratch,
    FormalRV.Shor.GidneyControlledInPlace.cGcAnc]
  omega

/-- **★★★ REVIEWER'S ROUND-6 — THE COMPILED-FROM-|0…0⟩ CAPSTONE, ONE MORE LEVEL LOWER: conditional
    ONLY on the two per-stage `cGcMulNPhys` PASS well-typedness families.**

    IDENTICAL conclusion to `cainxu_compiled_from_zero_capstone_of_base_mul_wt` — the SAME 4-way
    conjunction (A) semantic factoring density `≥ κ/(log₂N)⁴` from `|0…0⟩`, (B) a nontrivial factor
    exists, (C) the compiled resource vector `= RED.physical`, (D) the compiled circuit is
    `BaseComWellTyped` — but the per-stage obligation is pushed ONE MORE LEVEL DOWN: from the whole
    base multiplier `BaseComWellTyped (BASEMUL j)` to the TWO `cGcMulNPhys` window-fold passes
    (the `a`-pass and the `N − modInv …`-pass), at the physical stage width
    `dim := (n+1) + cGcPhysAnc w (n+1)` and controlled base `(n+1) + cGcAnc w (n+1)`.

    The base-multiplier well-typedness is derived INTERNALLY per stage via
    `baseComWellTyped_cGcMulEncodeGateControlledLocalPhys_of_passes` (encode-in / swap / encode-out
    leaves DISCHARGED via the PROVED dim bound `cGcPhysDim_bound`, `hbw := hbits`), so the compiled
    capstone is now conditional ONLY on the two per-stage `cGcMulNPhys` pass WT families + the
    genuine Shor preconditions + `hbits` — the dim bound is PROVED, not assumed.  This is the honest
    landing point: the two window-fold passes over the measured Babbush / comparator / adder-carry
    gadget stack are the single genuinely-deep remaining obligation. -/
theorem cainxu_compiled_from_zero_capstone_of_cGcMulNPhys_wt
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hm : 0 < m)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (hpass1 : ∀ j ∈ Finset.range m,
      BaseComWellTyped
        (FormalRV.Shor.GidneyControlledMulPhys.cGcMulNPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j) N numWin
          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) numWin))
    (hpass2 : ∀ j ∈ Finset.range m,
      BaseComWellTyped
        (FormalRV.Shor.GidneyControlledMulPhys.cGcMulNPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n
          (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin
          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) numWin)) :
    -- (A) SEMANTIC correctness of the IDENTITY-ERASED COMPILED circuit, run from the all-zero input:
    factoringSuccessProbDensity a N m
        (c_eval (comEraseId (Com.useq
            (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
            (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
              (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
          (pureDensity (kron_zeros (m + ((n + 1) + cGcPhysAnc w (n + 1))))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ (∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N)
    -- (C) RESOURCE-vector of the SAME compiled circuit = the physical projection of the exact reduction:
    ∧ comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        = (uRVec (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1)))
            + (uRVec (Framework.BaseUCom.npar_H m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1))))
              + (∑ j ∈ Finset.range m,
                  comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
              + uRVec (Framework.BaseUCom.QFTinv m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))))).physical
    -- (D) the compiled circuit is itself well-typed:
    ∧ BaseComWellTyped (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
        (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))) := by
  -- derive the per-stage BASE-MULTIPLIER well-typedness from the two `cGcMulNPhys` pass families,
  -- discharging the encode/swap gate leaves via the PROVED dim bound `cGcPhysDim_bound`:
  have hbasewt : ∀ j ∈ Finset.range m,
      BaseComWellTyped
        (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j)
          (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) :=
    fun j hj =>
      FormalRV.Shor.Resource.baseComWellTyped_cGcMulEncodeGateControlledLocalPhys_of_passes
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
        w n (cainxuRoutedPower N a m j)
        (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
        N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))
        hbits (cGcPhysDim_bound w n) (hpass1 j hj) (hpass2 j hj)
  exact cainxu_compiled_from_zero_capstone_of_base_mul_wt
    w n numWin N a ainv0 r m hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood hbasewt

/-- **★★★ REVIEWER'S ROUND-7 — THE COMPILED-FROM-|0…0⟩ CAPSTONE, PUSHED ALL THE WAY DOWN TO
    PER-WINDOW `mulNWindow` WELL-TYPEDNESS.**

    IDENTICAL conclusion to `cainxu_compiled_from_zero_capstone_of_cGcMulNPhys_wt` — the SAME 4-way
    conjunction (A) semantic factoring density `≥ κ/(log₂N)⁴` from `|0…0⟩`, (B) a nontrivial factor
    exists, (C) the compiled resource vector `= RED.physical`, (D) the compiled circuit is
    `BaseComWellTyped` — but the per-stage obligation is pushed ONE FINAL LEVEL DOWN: from the two
    whole `cGcMulNPhys` window-fold PASSES to the TWO PER-WINDOW measured-core families
    `mulNWindow` (the `a`-pass and the `N − modInv …`-pass), each window index running `i < numWin`
    (the stage uses `cGcMulNPhys … numWin`, i.e. the fold at `k = numWin`).

    The two whole-pass well-typednesses are derived INTERNALLY per stage via
    `FormalRV.Shor.Resource.baseComWellTyped_cGcMulNPhys` (the base identity leaf discharged from
    `0 < dim` — the physical stage width `dim = (n+1) + cGcPhysAnc w (n+1) ≥ n+1 ≥ 1`, by `omega`),
    each fed the corresponding per-window family; then this delegates to
    `cainxu_compiled_from_zero_capstone_of_cGcMulNPhys_wt`.  This is the HONEST landing: the compiled
    capstone is now conditional ONLY on per-window `mulNWindow` well-typedness — the single
    genuinely-deep remaining obligation (the measured Babbush / comparator / adder-carry core of ONE
    window), the finest granularity of the physical multiplier stack. -/
theorem cainxu_compiled_from_zero_capstone_of_mulNWindow_wt
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hm : 0 < m)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (hwin1 : ∀ j ∈ Finset.range m, ∀ i, i < numWin →
      BaseComWellTyped
        (FormalRV.Shor.Resource.mulNWindow
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j) N numWin
          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i))
    (hwin2 : ∀ j ∈ Finset.range m, ∀ i, i < numWin →
      BaseComWellTyped
        (FormalRV.Shor.Resource.mulNWindow
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n
          (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin
          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)) :
    -- (A) SEMANTIC correctness of the IDENTITY-ERASED COMPILED circuit, run from the all-zero input:
    factoringSuccessProbDensity a N m
        (c_eval (comEraseId (Com.useq
            (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
            (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
              (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
          (pureDensity (kron_zeros (m + ((n + 1) + cGcPhysAnc w (n + 1))))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ (∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N)
    -- (C) RESOURCE-vector of the SAME compiled circuit = the physical projection of the exact reduction:
    ∧ comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        = (uRVec (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1)))
            + (uRVec (Framework.BaseUCom.npar_H m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1))))
              + (∑ j ∈ Finset.range m,
                  comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
              + uRVec (Framework.BaseUCom.QFTinv m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))))).physical
    -- (D) the compiled circuit is itself well-typed:
    ∧ BaseComWellTyped (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
        (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))) := by
  -- the physical stage width `dim = (n+1) + cGcPhysAnc w (n+1)` is positive (≥ n+1 ≥ 1):
  have hd : 0 < (n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1) := by omega
  -- derive the two whole-pass `cGcMulNPhys` well-typednesses per stage from the per-window families,
  -- discharging the base identity leaf via `0 < dim`:
  have hpass1 : ∀ j ∈ Finset.range m,
      BaseComWellTyped
        (FormalRV.Shor.GidneyControlledMulPhys.cGcMulNPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j) N numWin
          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) numWin) :=
    fun j hj =>
      FormalRV.Shor.Resource.baseComWellTyped_cGcMulNPhys
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
        w n (cainxuRoutedPower N a m j) N numWin
        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))
        hd numWin (fun i hi => hwin1 j hj i hi)
  have hpass2 : ∀ j ∈ Finset.range m,
      BaseComWellTyped
        (FormalRV.Shor.GidneyControlledMulPhys.cGcMulNPhys
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n
          (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin
          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) numWin) :=
    fun j hj =>
      FormalRV.Shor.Resource.baseComWellTyped_cGcMulNPhys
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
        w n
        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
        N numWin
        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))
        hd numWin (fun i hi => hwin2 j hj i hi)
  exact cainxu_compiled_from_zero_capstone_of_cGcMulNPhys_wt
    w n numWin N a ainv0 r m hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood hpass1 hpass2

/-- **★★★ REVIEWER'S ROUND-8 — THE COMPILED-FROM-|0…0⟩ CAPSTONE, PUSHED DOWN TO THE TWO PER-WINDOW
    MEASURED GADGETS `mulNLookup` + `mulNAdder`.**

    IDENTICAL conclusion to `cainxu_compiled_from_zero_capstone_of_mulNWindow_wt` — the SAME 4-way
    conjunction (A) semantic factoring density `≥ κ/(log₂N)⁴` from `|0…0⟩`, (B) a nontrivial factor
    exists, (C) the compiled resource vector `= RED.physical`, (D) the compiled circuit is
    `BaseComWellTyped` — but the per-window `mulNWindow` obligation is OPENED ONE STRUCTURAL LAYER
    FURTHER (`lookup ; adder ; lookup`, `mulNWindow_eq`): from the per-window measured core down to
    the TWO deepest measured gadgets

      • `mulNLookup` = `cGcStepLookupPhys` — the Babbush unary-iteration QROM lookup (appears twice);
      • `mulNAdder`  = `cGidneyModAddRegMeasuredPhysWithResiduals` — the measured Gidney modular
        adder (NO pass-power `a` dependence — the SAME `hadd` serves BOTH passes).

    The two per-window `mulNWindow` well-typednesses are derived INTERNALLY per stage/window via
    `FormalRV.Shor.Resource.baseComWellTyped_mulNWindow` (the lookup contributing twice, framed
    around the adder), each pass fed its own lookup family (`hlk1`/`hlk2`) plus the SHARED adder
    family `hadd`; then this delegates to `cainxu_compiled_from_zero_capstone_of_mulNWindow_wt`.
    This is the HONEST landing: the compiled capstone is now conditional ONLY on the per-window
    well-typedness of the TWO measured gadgets `mulNLookup` + `mulNAdder` — the irreducible measured
    Babbush lookup / measured Gidney-adder bottleneck, the finest granularity of the physical
    multiplier stack.  Their per-gadget `BaseComWellTyped` (here) and `comRVec` (in the resource
    fields) are the SOLE remaining obligations. -/
theorem cainxu_compiled_from_zero_capstone_of_mulNGadgets_wt
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hm : 0 < m)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (hlk1 : ∀ j ∈ Finset.range m, ∀ i, i < numWin →
      BaseComWellTyped
        (FormalRV.Shor.Resource.mulNLookup
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j) N numWin i))
    (hlk2 : ∀ j ∈ Finset.range m, ∀ i, i < numWin →
      BaseComWellTyped
        (FormalRV.Shor.Resource.mulNLookup
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n
          (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin i))
    (hadd : ∀ j ∈ Finset.range m, ∀ i, i < numWin →
      BaseComWellTyped
        (FormalRV.Shor.Resource.mulNAdder
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n N numWin
          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)) :
    -- (A) SEMANTIC correctness of the IDENTITY-ERASED COMPILED circuit, run from the all-zero input:
    factoringSuccessProbDensity a N m
        (c_eval (comEraseId (Com.useq
            (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
            (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
              (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
          (pureDensity (kron_zeros (m + ((n + 1) + cGcPhysAnc w (n + 1))))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    ∧ (∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N)
    -- (C) RESOURCE-vector of the SAME compiled circuit = the physical projection of the exact reduction:
    ∧ comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        = (uRVec (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1)))
            + (uRVec (Framework.BaseUCom.npar_H m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1))))
              + (∑ j ∈ Finset.range m,
                  comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
              + uRVec (Framework.BaseUCom.QFTinv m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))))).physical
    -- (D) the compiled circuit is itself well-typed:
    ∧ BaseComWellTyped (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
        (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m)))) := by
  -- derive the two per-window `mulNWindow` well-typednesses from the gadget families, the lookup
  -- framing the adder (`baseComWellTyped_mulNWindow`); the adder is pass-power-independent (`hadd`):
  have hwin1 : ∀ j ∈ Finset.range m, ∀ i, i < numWin →
      BaseComWellTyped
        (FormalRV.Shor.Resource.mulNWindow
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j) N numWin
          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i) :=
    fun j hj i hi =>
      FormalRV.Shor.Resource.baseComWellTyped_mulNWindow
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
        w n (cainxuRoutedPower N a m j) N numWin
        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i
        (hlk1 j hj i hi) (hadd j hj i hi)
  have hwin2 : ∀ j ∈ Finset.range m, ∀ i, i < numWin →
      BaseComWellTyped
        (FormalRV.Shor.Resource.mulNWindow
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n
          (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin
          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i) :=
    fun j hj i hi =>
      FormalRV.Shor.Resource.baseComWellTyped_mulNWindow
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
        w n
        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
        N numWin
        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i
        (hlk2 j hj i hi) (hadd j hj i hi)
  exact cainxu_compiled_from_zero_capstone_of_mulNWindow_wt
    w n numWin N a ainv0 r m hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood hwin1 hwin2

/-- **★★★ THE COMBINED AUDIT LEDGER for the compiled (identity-erased) Cain/Xu physical Shor circuit,
    run from the all-zero input `|0…0⟩`.**

    This is the ONE combined audit ledger for the compiled (identity-erased) Cain/Xu physical Shor
    circuit `comEraseId PREPARED` from the all-zero basis state `|0…0⟩` — pairing, on the SAME named
    object, ALL of the following honest deliverables:

      • (A) SEMANTIC — factoring correctness: `factoringSuccessProbDensity a N m (c_eval … ) ≥
            κ/(log₂N)⁴`, the physically-emitted circuit factors `N` from `|0…0⟩`;
      • (B) a nontrivial factor exists: `∃ d, d ∣ N ∧ 1 < d ∧ d < N`;
      • (C) PHYSICAL RESOURCE VECTOR — `comRVec (comEraseId PREPARED) = RED.physical` (the exact
            prep + H-prefix + ∑-stages + QFTinv reduction, physically projected);
      • (D) WELL-TYPEDNESS — `BaseComWellTyped (comEraseId PREPARED)` (a genuine runnable-shaped
            object);
      • (E) PER-FIELD RESOURCE EQUATIONS — the compiled circuit's `.t`, `.cnot`, `.gates` field
            counts in the NESTED-GADGET form: closed structural overhead PLUS nested sums over the
            two per-window measured gadgets `mulNLookup` (twice per window) and `mulNAdder`, across
            all `m` stages and both multiplier passes (the `a`-pass and the `N − modInv …`-pass);
      • (F) SUPPORT-WIDTH BOUND — `comSupportWidth (comEraseId PREPARED) ≤ dim` where
            `dim = m + ((n+1) + cGcPhysAnc w (n+1))`, i.e. the compiled circuit touches no wire
            outside its declared width (its hypothesis, per-stage well-typedness, is DISCHARGED
            internally here from the gadget families through the WT reduction chain).

    CONDITIONALITY (stated PLAINLY).  The ledger is CONDITIONAL on EXACTLY the two per-window
    measured gadgets' well-typedness: `hlk1`/`hlk2` (the `mulNLookup` families for both passes) and
    `hadd` (the SHARED, pass-power-independent `mulNAdder` family).  Of these:
      • `mulNLookup` is FULLY CLOSED elsewhere — its structural `BaseComWellTyped` and its T-count
        `7·(2^w − 1)` are already established; the honest closeable remainder here is only its
        table-dependent CNOT count.
      • `mulNAdder` reduces to the measured Gidney adder core `gidneyAdderMeasuredPhys`: its
        `BaseComWellTyped` is the measured-adder coherence wall (the SOLE genuinely-deep remaining
        obligation), and its `comRVec` is the last symbolic resource term appearing in the (E)
        field equations.  The marshal count `countToffoli (flagCompareMarshal)` is the remaining
        honest closeable count on that path.

    NO unconditional compiled correctness is claimed, and NO single closed-integer resource count is
    claimed, until the measured-adder core `gidneyAdderMeasuredPhys` is closed.  Everything ABOVE the
    two measured gadgets — the semantic factoring bound, the whole-circuit resource-vector reduction,
    the whole-circuit well-typedness, the per-field nested-gadget equations, and the support-width
    bound — is discharged unconditionally on top of `hlk1`/`hlk2`/`hadd`. -/
theorem cainxu_compiled_audit_ledger
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hm : 0 < m)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (hlk1 : ∀ j ∈ Finset.range m, ∀ i, i < numWin →
      BaseComWellTyped
        (FormalRV.Shor.Resource.mulNLookup
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j) N numWin i))
    (hlk2 : ∀ j ∈ Finset.range m, ∀ i, i < numWin →
      BaseComWellTyped
        (FormalRV.Shor.Resource.mulNLookup
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n
          (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin i))
    (hadd : ∀ j ∈ Finset.range m, ∀ i, i < numWin →
      BaseComWellTyped
        (FormalRV.Shor.Resource.mulNAdder
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n N numWin
          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)) :
    -- (A) SEMANTIC — factoring correctness of the identity-erased COMPILED circuit from |0…0⟩:
    factoringSuccessProbDensity a N m
        (c_eval (comEraseId (Com.useq
            (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
            (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
              (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
          (pureDensity (kron_zeros (m + ((n + 1) + cGcPhysAnc w (n + 1))))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    -- (B) a nontrivial factor exists:
    ∧ (∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N)
    -- (C) PHYSICAL RESOURCE VECTOR = the physical projection of the exact reduction:
    ∧ comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        = (uRVec (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1)))
            + (uRVec (Framework.BaseUCom.npar_H m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1))))
              + (∑ j ∈ Finset.range m,
                  comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
              + uRVec (Framework.BaseUCom.QFTinv m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))))).physical
    -- (D) WELL-TYPEDNESS of the compiled circuit:
    ∧ BaseComWellTyped (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
        (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
    -- (E) PER-FIELD RESOURCE EQUATIONS — the compiled `.t` field in nested-gadget form:
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).t
        = 3 * (m - 1) + m * (7 * (n + 1))
          + ∑ j ∈ Finset.range m,
              ((∑ i ∈ Finset.range numWin,
                  (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n (cainxuRoutedPower N a m j) N numWin i)).t
                    + (comRVec (FormalRV.Shor.Resource.mulNAdder
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n N numWin
                        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).t))
                + (∑ i ∈ Finset.range numWin,
                    (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n
                        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                        N numWin i)).t
                      + (comRVec (FormalRV.Shor.Resource.mulNAdder
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n N numWin
                          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).t)))
    -- (E) the compiled `.cnot` field in nested-gadget form:
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).cnot
        = (3 * (m / 2) + m * (m - 1)) + m * 2 + m * (14 * (n + 1))
          + ∑ j ∈ Finset.range m,
              ((∑ i ∈ Finset.range numWin,
                  (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n (cainxuRoutedPower N a m j) N numWin i)).cnot
                    + (comRVec (FormalRV.Shor.Resource.mulNAdder
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n N numWin
                        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).cnot))
                + (∑ i ∈ Finset.range numWin,
                    (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n
                        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                        N numWin i)).cnot
                      + (comRVec (FormalRV.Shor.Resource.mulNAdder
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n N numWin
                          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).cnot)))
    -- (E) the compiled `.gates` field in nested-gadget form:
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).gates
        = (1 + (m + 1) + (m * (23 * (n + 1) + 13)
              + ∑ j ∈ Finset.range m,
                  ((∑ i ∈ Finset.range numWin,
                      (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n (cainxuRoutedPower N a m j) N numWin i)).gates
                        + (comRVec (FormalRV.Shor.Resource.mulNAdder
                            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                            w n N numWin
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).gates))
                    + (∑ i ∈ Finset.range numWin,
                        (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                            w n
                            (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                            N numWin i)).gates
                          + (comRVec (FormalRV.Shor.Resource.mulNAdder
                              ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                              w n N numWin
                              ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).gates))))
            + ((3 * (m * (m - 1) / 2) + m + 2) + (3 * (m / 2) + m * (m - 1))))
          - (3 + (m * 9
              + ∑ j ∈ Finset.range m,
                  ((∑ i ∈ Finset.range numWin,
                      (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n (cainxuRoutedPower N a m j) N numWin i)).idc
                        + (comRVec (FormalRV.Shor.Resource.mulNAdder
                            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                            w n N numWin
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc))
                    + (∑ i ∈ Finset.range numWin,
                        (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                            w n
                            (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                            N numWin i)).idc
                          + (comRVec (FormalRV.Shor.Resource.mulNAdder
                              ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                              w n N numWin
                              ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc)))))
    -- (F) SUPPORT-WIDTH BOUND — the compiled circuit touches no wire outside its declared width:
    ∧ comSupportWidth (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        ≤ m + ((n + 1) + cGcPhysAnc w (n + 1)) := by
  -- A/B/C/D from the round-8 measured-gadget capstone, on EXACTLY hlk1/hlk2/hadd:
  obtain ⟨hprob, hfac, hres, hwt⟩ :=
    cainxu_compiled_from_zero_capstone_of_mulNGadgets_wt
      w n numWin N a ainv0 r m hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood hlk1 hlk2 hadd
  -- rebuild the per-stage well-typedness from the gadget families (for the support-width bound F),
  -- through the SAME WT reduction chain the capstone uses internally:
  have hstages : ∀ j ∈ Finset.range m,
      BaseComWellTyped (cainxuGidneyRoutedStageAtPhys w n numWin N a m j) := by
    intro j hj
    -- per-window mulNWindow WT (lookup framing the shared adder), both passes:
    have hwin1 : ∀ i, i < numWin →
        BaseComWellTyped
          (FormalRV.Shor.Resource.mulNWindow
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            w n (cainxuRoutedPower N a m j) N numWin
            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i) :=
      fun i hi =>
        FormalRV.Shor.Resource.baseComWellTyped_mulNWindow
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n (cainxuRoutedPower N a m j) N numWin
          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i
          (hlk1 j hj i hi) (hadd j hj i hi)
    have hwin2 : ∀ i, i < numWin →
        BaseComWellTyped
          (FormalRV.Shor.Resource.mulNWindow
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            w n
            (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
            N numWin
            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i) :=
      fun i hi =>
        FormalRV.Shor.Resource.baseComWellTyped_mulNWindow
          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
          w n
          (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin
          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i
          (hlk2 j hj i hi) (hadd j hj i hi)
    -- whole-pass cGcMulNPhys WT (base identity leaf discharged from 0 < dim), both passes:
    have hd : 0 < (n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1) := by omega
    have hpass1 :
        BaseComWellTyped
          (FormalRV.Shor.GidneyControlledMulPhys.cGcMulNPhys
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            w n (cainxuRoutedPower N a m j) N numWin
            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) numWin) :=
      FormalRV.Shor.Resource.baseComWellTyped_cGcMulNPhys
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
        w n (cainxuRoutedPower N a m j) N numWin
        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))
        hd numWin hwin1
    have hpass2 :
        BaseComWellTyped
          (FormalRV.Shor.GidneyControlledMulPhys.cGcMulNPhys
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            w n
            (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
            N numWin
            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) numWin) :=
      FormalRV.Shor.Resource.baseComWellTyped_cGcMulNPhys
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
        w n
        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
        N numWin
        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))
        hd numWin hwin2
    -- base-multiplier WT (encode/swap leaves via the PROVED dim bound):
    have hbasewt :
        BaseComWellTyped
          (FormalRV.Shor.GidneyControlledEncodePhys.cGcMulEncodeGateControlledLocalPhys
            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
            w n (cainxuRoutedPower N a m j)
            (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
            N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))) :=
      FormalRV.Shor.Resource.baseComWellTyped_cGcMulEncodeGateControlledLocalPhys_of_passes
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
        w n (cainxuRoutedPower N a m j)
        (FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
        N numWin ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1))
        hbits (cGcPhysDim_bound w n) hpass1 hpass2
    -- whole-stage WT (outer routing/shift layer discharged):
    exact baseComWellTyped_cainxuStage_of_base w n numWin N a m j
      (Finset.mem_range.mp hj) hbits hbasewt
  refine ⟨hprob, hfac, hres, hwt, ?_, ?_, ?_, ?_⟩
  · exact comRVec_cainxu_compiled_t_gadgets w n numWin N a m
  · exact comRVec_cainxu_compiled_cnot_gadgets w n numWin N a m
  · exact comRVec_cainxu_compiled_gates_gadgets w n numWin N a m
  · exact comSupportWidth_cainxu_compiled_le w n numWin N a m hstages

/-- **★★★ THE COMBINED AUDIT LEDGER, PUSHED DOWN TO THE SINGLE MEASURED CORE `gidneyAdderMeasuredPhys`.**

    IDENTICAL conclusion to `cainxu_compiled_audit_ledger` — the SAME (A)–(F) ledger on the SAME named
    compiled (identity-erased) Cain/Xu physical Shor object `comEraseId PREPARED` from `|0…0⟩`
    (factoring density `≥ κ/(log₂N)⁴`; a nontrivial divisor exists; `comRVec = RED.physical`;
    `BaseComWellTyped (comEraseId PREPARED)`; the `.t`/`.cnot`/`.gates` nested-gadget field equations;
    the support-width bound) — but with the THREE per-window measured-GADGET well-typedness hypotheses
    `hlk1`/`hlk2`/`hadd` REMOVED and REPLACED by the SINGLE measured-adder-core hypothesis

      `hcore : BaseComWellTyped (gidneyAdderMeasuredPhys ((n+1) + cGcPhysAnc w (n+1)) (n+2))`

    (the measured Gidney adder coherence wall — the SOLE genuinely-deep remaining obligation), plus
    the pure Shor preconditions.

    The two `mulNLookup` families (`hlk1`/`hlk2`) are FULLY DISCHARGED internally via
    `baseComWellTyped_mulNLookup` (structural — its `k<numWin`, `0<dim`, `gcCtrl…+n+4 ≤ dim` obligations
    follow from `hbits` at the physical width).  The SHARED measured adder family `hadd` is discharged
    internally via `baseComWellTyped_mulNAdder_of_gidneyCore` (§7½ of `PhysAdderDecomp`), whose FIVE
    Clifford/const-gadget WT pieces are all closed from the same physical-width layout, leaving ONLY
    `hcore`.  Then we `exact` the existing `cainxu_compiled_audit_ledger` with the three now-derived
    facts.  The irreducible measured-adder-core landing. -/
theorem cainxu_compiled_audit_ledger_of_gidneyAdderCore_wt
    (w n numWin N a ainv0 r m : Nat)
    (hw : 0 < w) (hbits : numWin * w = n + 1) (hm : 0 < m)
    (hN1 : 1 < N) (hN2 : 2 * N ≤ 2 ^ (n + 1)) (h_inv0 : a * ainv0 % N = 1)
    (h_setting : ShorSetting a r N m (n + 1))
    (hr_even : Even r) (hgood : ¬ (a : ℤ) ^ (r / 2) ≡ -1 [ZMOD (N : ℤ)])
    (hcore : BaseComWellTyped
      (FormalRV.Shor.MeasuredAdderCarryPhys.gidneyAdderMeasuredPhys
        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1)) (n + 2))) :
    -- (A) SEMANTIC — factoring correctness of the identity-erased COMPILED circuit from |0…0⟩:
    factoringSuccessProbDensity a N m
        (c_eval (comEraseId (Com.useq
            (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
            (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
              (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
          (pureDensity (kron_zeros (m + ((n + 1) + cGcPhysAnc w (n + 1))))))
        ≥ κ / (Nat.log2 N : ℝ) ^ 4
    -- (B) a nontrivial factor exists:
    ∧ (∃ d : ℕ, d ∣ N ∧ 1 < d ∧ d < N)
    -- (C) PHYSICAL RESOURCE VECTOR = the physical projection of the exact reduction:
    ∧ comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        = (uRVec (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1)))
            + (uRVec (Framework.BaseUCom.npar_H m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1))))
              + (∑ j ∈ Finset.range m,
                  comRVec (cainxuGidneyRoutedStageAtPhys w n numWin N a m j))
              + uRVec (Framework.BaseUCom.QFTinv m
                  : Framework.BaseUCom (m + ((n + 1) + cGcPhysAnc w (n + 1)))))).physical
    -- (D) WELL-TYPEDNESS of the compiled circuit:
    ∧ BaseComWellTyped (comEraseId (Com.useq
        (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
        (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
          (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
    -- (E) PER-FIELD RESOURCE EQUATIONS — the compiled `.t` field in nested-gadget form:
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).t
        = 3 * (m - 1) + m * (7 * (n + 1))
          + ∑ j ∈ Finset.range m,
              ((∑ i ∈ Finset.range numWin,
                  (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n (cainxuRoutedPower N a m j) N numWin i)).t
                    + (comRVec (FormalRV.Shor.Resource.mulNAdder
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n N numWin
                        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).t))
                + (∑ i ∈ Finset.range numWin,
                    (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n
                        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                        N numWin i)).t
                      + (comRVec (FormalRV.Shor.Resource.mulNAdder
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n N numWin
                          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).t)))
    -- (E) the compiled `.cnot` field in nested-gadget form:
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).cnot
        = (3 * (m / 2) + m * (m - 1)) + m * 2 + m * (14 * (n + 1))
          + ∑ j ∈ Finset.range m,
              ((∑ i ∈ Finset.range numWin,
                  (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                      ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                      w n (cainxuRoutedPower N a m j) N numWin i)).cnot
                    + (comRVec (FormalRV.Shor.Resource.mulNAdder
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n N numWin
                        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).cnot))
                + (∑ i ∈ Finset.range numWin,
                    (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                        ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                        w n
                        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                        N numWin i)).cnot
                      + (comRVec (FormalRV.Shor.Resource.mulNAdder
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n N numWin
                          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).cnot)))
    -- (E) the compiled `.gates` field in nested-gadget form:
    ∧ (comRVec (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))).gates
        = (1 + (m + 1) + (m * (23 * (n + 1) + 13)
              + ∑ j ∈ Finset.range m,
                  ((∑ i ∈ Finset.range numWin,
                      (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n (cainxuRoutedPower N a m j) N numWin i)).gates
                        + (comRVec (FormalRV.Shor.Resource.mulNAdder
                            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                            w n N numWin
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).gates))
                    + (∑ i ∈ Finset.range numWin,
                        (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                            w n
                            (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                            N numWin i)).gates
                          + (comRVec (FormalRV.Shor.Resource.mulNAdder
                              ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                              w n N numWin
                              ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).gates))))
            + ((3 * (m * (m - 1) / 2) + m + 2) + (3 * (m / 2) + m * (m - 1))))
          - (3 + (m * 9
              + ∑ j ∈ Finset.range m,
                  ((∑ i ∈ Finset.range numWin,
                      (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                          ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                          w n (cainxuRoutedPower N a m j) N numWin i)).idc
                        + (comRVec (FormalRV.Shor.Resource.mulNAdder
                            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                            w n N numWin
                            ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc))
                    + (∑ i ∈ Finset.range numWin,
                        (2 * (comRVec (FormalRV.Shor.Resource.mulNLookup
                            ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                            w n
                            (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
                            N numWin i)).idc
                          + (comRVec (FormalRV.Shor.Resource.mulNAdder
                              ((n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1))
                              w n N numWin
                              ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i)).idc)))))
    -- (F) SUPPORT-WIDTH BOUND — the compiled circuit touches no wire outside its declared width:
    ∧ comSupportWidth (comEraseId (Com.useq
          (Com.embedU (shorInitPrep m (n + 1) (cGcPhysAnc w (n + 1))))
          (measuredQPE_var_lsb_from_stageAt m ((n + 1) + cGcPhysAnc w (n + 1))
            (cainxuGidneyRoutedStageAtPhys w n numWin N a m))))
        ≤ m + ((n + 1) + cGcPhysAnc w (n + 1)) := by
  -- The physical-width ambient bounds (all `omega`-consequences of `hbits`), shared by every gadget:
  set dim := (n + 1) + FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc w (n + 1) with hdimdef
  have hdim0 : 0 < dim := by rw [hdimdef]; omega
  have hgcbnd : FormalRV.Shor.GidneyCheapModMul.gcCtrl w (n + 1) numWin + n + 4 ≤ dim := by
    rw [hdimdef]
    simp only [FormalRV.Shor.GidneyCheapModMul.gcCtrl, FormalRV.Shor.GidneyCheapModMul.gcYBase,
      adder_n_qubits, FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc,
      FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysScratch,
      FormalRV.Shor.GidneyControlledInPlace.cGcAnc, hbits]
    omega
  -- discharge the two `mulNLookup` families structurally (both passes), and the SHARED `mulNAdder`
  -- family down to the single measured core `hcore`:
  have hlk1 : ∀ j ∈ Finset.range m, ∀ i, i < numWin →
      BaseComWellTyped
        (FormalRV.Shor.Resource.mulNLookup dim w n (cainxuRoutedPower N a m j) N numWin i) :=
    fun j _ i hi =>
      FormalRV.Shor.Resource.baseComWellTyped_mulNLookup dim w n (cainxuRoutedPower N a m j) N numWin i
        hi hdim0 hgcbnd
  have hlk2 : ∀ j ∈ Finset.range m, ∀ i, i < numWin →
      BaseComWellTyped
        (FormalRV.Shor.Resource.mulNLookup dim w n
          (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
          N numWin i) :=
    fun j _ i hi =>
      FormalRV.Shor.Resource.baseComWellTyped_mulNLookup dim w n
        (N - FormalRV.BQAlgo.MultiplierInstances.modInv N (a ^ (2 ^ FormalRV.SQIRPort.revIndex m j)))
        N numWin i hi hdim0 hgcbnd
  have hadd : ∀ j ∈ Finset.range m, ∀ i, i < numWin →
      BaseComWellTyped
        (FormalRV.Shor.Resource.mulNAdder dim w n N numWin
          ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i) :=
    fun _ _ i _ =>
      FormalRV.Shor.Resource.baseComWellTyped_mulNAdder_of_gidneyCore dim w n N numWin
        ((n + 1) + FormalRV.Shor.GidneyControlledInPlace.cGcAnc w (n + 1)) i
        hcore hdim0 hgcbnd
        (by rw [hdimdef]
            simp only [FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysAnc,
              FormalRV.Shor.GidneyRoutedStagePhys.cGcPhysScratch,
              FormalRV.Shor.GidneyControlledInPlace.cGcAnc]
            omega)
        (by simp only [FormalRV.Shor.GidneyControlledStep.cGcLocalCtrl,
              FormalRV.Shor.GidneyCheapModMul.gcCtrl, FormalRV.Shor.GidneyCheapModMul.gcYBase,
              adder_n_qubits, FormalRV.Shor.GidneyControlledInPlace.cGcAnc, hbits]
            omega)
        (by simp only [adder_n_qubits, FormalRV.Shor.GidneyControlledInPlace.cGcAnc]
            omega)
  -- delegate to the existing combined audit ledger with the three now-derived gadget families:
  exact cainxu_compiled_audit_ledger w n numWin N a ainv0 r m
    hw hbits hm hN1 hN2 h_inv0 h_setting hr_even hgood hlk1 hlk2 hadd

end FormalRV.Audit.CainXu2026

-- ✅ ★★★ REVIEWER'S FIX 8 — the ONE combined statement: (A) the EXACT prepared physical Shor circuit,
--    run from the all-zero input |0…0⟩ (prep = Clifford init-to-|1⟩, 0 T / 1 X, so success density
--    equals that from `Shor_initial_state`), factors N with success ≥ κ/(log₂N)⁴ ∧ a nontrivial
--    factor exists; AND (B) its resource-vector reduction (prep + H-prefix + ∑ stages + QFTinv) —
--    on the SAME named object, under EXACTLY the capstone's genuine Shor preconditions:
#verify_clean FormalRV.Audit.CainXu2026.cainxu_prepared_from_zero_capstone_and_resource_reduction

-- ✅ ★★★ REVIEWER'S ROUND-4 TASK 2 — the REAL compiled-from-|0…0⟩ capstone, stated DIRECTLY over the
--    identity-erased COMPILED circuit `comEraseId PREPARED` (not just a channel-equality lemma):
--    (A) it factors N from |0…0⟩ with success ≥ κ/(log₂N)⁴ (semantics-preserving compile pass);
--    (B) a nontrivial factor exists; (C) its resource vector = RED.physical (physically-emitted
--    inventory); (D) it is itself BaseComWellTyped — under EXACTLY the base capstone's Shor
--    preconditions PLUS the per-stage `hstages` (the honest remaining obligation):
#verify_clean FormalRV.Audit.CainXu2026.cainxu_compiled_from_zero_capstone

-- ✅ ★★★ REVIEWER'S ROUND-5 TASK 2 — the compiled-from-|0…0⟩ capstone ONE LEVEL LOWER: the SAME 4-way
--    conjunction (semantic factoring ∧ nontrivial factor ∧ resource = RED.physical ∧ well-typed), now
--    depending only on the per-stage DEEP BASE-MULTIPLIER well-typedness `∀ j < m, BaseComWellTyped
--    (BASEMUL j)` (the whole-stage WT derived internally via `baseComWellTyped_cainxuStage_of_base`):
#verify_clean FormalRV.Audit.CainXu2026.cainxu_compiled_from_zero_capstone_of_base_mul_wt

-- ✅ the PROVED dim bound `5·(n+1)+w+9 ≤ (n+1)+cGcPhysAnc w (n+1)` (= 7·(n+1)+w+15) discharging the
--    encode/swap gate leaves at the physical stage width (NOT assumed — proved by `omega`):
#verify_clean FormalRV.Audit.CainXu2026.cGcPhysDim_bound

-- ✅ ★★★ REVIEWER'S ROUND-6 — the compiled-from-|0…0⟩ capstone ONE MORE LEVEL LOWER: the SAME 4-way
--    conjunction (semantic factoring ∧ nontrivial factor ∧ resource = RED.physical ∧ well-typed), now
--    conditional ONLY on the two per-stage `cGcMulNPhys` PASS well-typedness families
--    (`a`-pass + `N − modInv …`-pass), the whole base-multiplier WT derived internally via
--    `baseComWellTyped_cGcMulEncodeGateControlledLocalPhys_of_passes` + the PROVED `cGcPhysDim_bound`:
#verify_clean FormalRV.Audit.CainXu2026.cainxu_compiled_from_zero_capstone_of_cGcMulNPhys_wt

-- ✅ ★★★ REVIEWER'S ROUND-7 — the compiled-from-|0…0⟩ capstone pushed ALL THE WAY DOWN to PER-WINDOW
--    `mulNWindow` well-typedness: the SAME 4-way conjunction (semantic factoring ∧ nontrivial factor ∧
--    resource = RED.physical ∧ well-typed), now conditional ONLY on the two per-stage PER-WINDOW
--    `mulNWindow` well-typedness families (`a`-pass + `N − modInv …`-pass, each window `i < numWin`),
--    the two whole-pass WTs derived internally via `baseComWellTyped_cGcMulNPhys` (base identity leaf
--    discharged from the PROVED `0 < dim`).  The honest finest-granularity landing:
#verify_clean FormalRV.Audit.CainXu2026.cainxu_compiled_from_zero_capstone_of_mulNWindow_wt

-- ✅ ★★★ REVIEWER'S ROUND-8 — the compiled-from-|0…0⟩ capstone pushed to the TWO per-window MEASURED
--    GADGETS: the SAME 4-way conjunction (semantic factoring ∧ nontrivial factor ∧ resource =
--    RED.physical ∧ well-typed), now conditional ONLY on the per-window well-typedness of `mulNLookup`
--    (`a`-pass `hlk1` + `N − modInv …`-pass `hlk2`) + the SHARED pass-power-independent measured adder
--    `mulNAdder` (`hadd`), each window `i < numWin`; the two per-window `mulNWindow` WTs derived
--    internally via `baseComWellTyped_mulNWindow` (the lookup framing the adder).  The irreducible
--    measured-gadget landing — `mulNLookup` + `mulNAdder` per-gadget WT the SOLE remaining obligation:
#verify_clean FormalRV.Audit.CainXu2026.cainxu_compiled_from_zero_capstone_of_mulNGadgets_wt

-- ✅ ★★★ THE COMBINED AUDIT LEDGER — one theorem, on the SAME compiled (identity-erased) Cain/Xu
--    physical Shor object from |0…0⟩, bundling: (A) semantic factoring density ≥ κ/(log₂N)⁴,
--    (B) a nontrivial factor exists, (C) physical resource vector = RED.physical, (D) whole-circuit
--    well-typedness, (E) the .t / .cnot / .gates per-field resource equations in nested-gadget form
--    (nested sums over the two per-window measured gadgets `mulNLookup` / `mulNAdder`), and (F) the
--    support-width bound `≤ dim` (its per-stage WT discharged internally from the gadget families).
--    CONDITIONAL only on `hlk1`/`hlk2`/`hadd` — the SOLE remaining obligation reducing `hadd` is the
--    measured Gidney adder core `gidneyAdderMeasuredPhys` (coherence wall + last symbolic resource term):
#verify_clean FormalRV.Audit.CainXu2026.cainxu_compiled_audit_ledger

-- ✅ ★★★ THE COMBINED AUDIT LEDGER, PUSHED DOWN TO THE SINGLE MEASURED CORE gidneyAdderMeasuredPhys.
--    IDENTICAL (A)–(F) ledger on the SAME compiled object from |0…0⟩, but the THREE per-window
--    measured-gadget WT hypotheses `hlk1`/`hlk2`/`hadd` are REMOVED and replaced by the SINGLE
--    measured-adder-core hypothesis `hcore : BaseComWellTyped (gidneyAdderMeasuredPhys dim (n+2))`
--    (the measured Gidney adder coherence wall — the SOLE genuinely-deep remaining obligation).  The
--    two `mulNLookup` families are discharged structurally via `baseComWellTyped_mulNLookup`; the
--    shared `mulNAdder` family via `baseComWellTyped_mulNAdder_of_gidneyCore` down to `hcore`:
#verify_clean FormalRV.Audit.CainXu2026.cainxu_compiled_audit_ledger_of_gidneyAdderCore_wt
