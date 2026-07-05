/-
  FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone — welding the Round-86 from-|0…0⟩ two-coset prep
  onto the R77/from-wireLayoutInput AtMul success capstone (Round 87).
  ════════════════════════════════════════════════════════════════════════════

  Round 86 (`EHMulTwoCosetPlacement`) built the real from-|0…0⟩ two-coset contiguous-source prep
  `contigTwoCosetPrepWithScratch`, carrying `|0…0⟩` to `(|1⟩ ⊗ cw0 ⊗ cw1 ⊗ |0…0⟩_rest) ⊗ (clean 2·bits
  scratch)`, on the register `totalTC bits restDim` with coset-block width `bits = cm+rest`.

  The R77 AtMul success capstone (`EHMulInitPrep.…_from_wireLayoutInput`) takes as its physical input
  `ehTwoBaseAtMulInitState`, which places `contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm` — the SAME
  ordinary two-coset source, but written at the footprint width `eBaseDefaultVMul wEmax wMmax bits`.

  These two source objects were, until now, only KNOWN to be equal in the reader's head: one file emits the
  source on register `1+(bits+(bits+restDim))`, the other consumes it on register `eBaseDefaultVMul`.  This file
  discharges that gap with a genuine STATE + DIMENSION weld:

   • `contigSum_width_recast` — the single load-bearing bridge: the split-factor coset sum at width
     `1+(bits+(bits+restDim))`, transported by the one register cast `colReindex hdim`, IS
     `contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm` at width `eBaseDefaultVMul`.  The funbool
     `contigFunAtMul` is width-agnostic, so the cast passes through `∑/•/f_to_vec` cleanly (R86
     `colReindex_{sum,smul,f_to_vec}`).

   • `contigTwoCosetPrepWithScratch_source_recast` — CONSUMES the bridge: the R86 prep's output source band,
     transported by the same cast, IS `contigTwoCosetUniformStateAtMul` (⊗ the clean 2·bits scratch).  This is
     the exact object `dataWireRouteGateAtMul`/`ehTwoBaseAtMulInitState` consume — so the two files now provably
     compose at the SOURCE level.

  HONEST SCOPE (what is NOT yet closed): the full from-|0…0⟩ init GATE and the `_from_zero_with_prepScratch`
  capstone additionally require (a) inserting the exponent Hadamard band and re-associating the 2·bits scratch
  to the right of it, and (b) lifting the whole physical pipeline (oracle ; cosetBandSwap ; adapterDim cast ;
  bit-reversal ; two-register QFT) over the clean scratch factor (a map_qubits / permState / colReindex
  "commutes-past-right-scratch" stack), before `prob_partial_meas_kron_basis0` strips the scratch.  Those
  embedding lemmas are real, non-trivial, and remain OPEN (documented in `SemanticLedger`).  This file closes the
  SOURCE-state-equality half only.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement
import FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone

open FormalRV.Framework (uc_eval kron_vec f_to_vec uc_eval_seq_mul)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (eBaseDefaultVMul expTopIdxVMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep (totalTC)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
  (contigFunAtMul contigTwoCosetUniformStateAtMul contigTwoCosetUniformStateAtMul_split_factor
   cosetWindowLSBState)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement
  (contigTwoCosetPrepWithScratch uc_eval_contigTwoCosetPrepWithScratch
   colReindex_sum colReindex_smul colReindex_f_to_vec basis0_eq_ftv)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared (colReindex)

/-! ### §1. The load-bearing width-reconciliation bridge. -/

/-- **★★★ The source-state width reconciliation.**  The contiguous two-coset coset sum written at the split
    register width `1+(bits+(bits+restDim))`, transported by the single register cast `colReindex hdim`, IS the
    footprint-width object `contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm` (at `eBaseDefaultVMul`).  The
    funbool `contigFunAtMul bits va vy` does not depend on the register width, so the cast distributes through the
    coset double sum and the two scalars (`colReindex_sum`/`colReindex_smul`) and turns each width-`(1+(bits+
    (bits+restDim)))` `f_to_vec` into the width-`eBaseDefaultVMul` `f_to_vec` of the SAME funbool
    (`colReindex_f_to_vec`) — which is exactly the definition of `contigTwoCosetUniformStateAtMul`. -/
theorem contigSum_width_recast (wEmax wMmax bits N cm restDim : Nat)
    (hdim : 1 + (bits + (bits + restDim)) = eBaseDefaultVMul wEmax wMmax bits) :
    colReindex hdim
        (∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1,
          ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
            f_to_vec (1 + (bits + (bits + restDim))) (contigFunAtMul bits (va : Nat) (vy : Nat)))
      = contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm := by
  simp_rw [colReindex_sum, colReindex_smul, colReindex_f_to_vec hdim]
  rfl

/-- **★★ The R86 prep's SOURCE BAND is the capstone's source object (up to the register cast).**  The source
    band the R86 prep emits — `|1⟩ ⊗ cw0 ⊗ cw1 ⊗ |0…0⟩_rest` — transported by the single register cast
    `colReindex hdim`, IS `contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm`.  Via the split-factor identity
    (backwards) + `contigSum_width_recast`.  This is the exact object `dataWireRouteGateAtMul` /
    `ehTwoBaseAtMulInitState` consume. -/
theorem sourceBand_recast (wEmax wMmax bits N cm restDim : Nat)
    (hdim : 1 + (bits + (bits + restDim)) = eBaseDefaultVMul wEmax wMmax bits) :
    colReindex hdim
        (kron_vec (f_to_vec 1 (fun _ => true))
          (kron_vec (cosetWindowLSBState bits N cm 0)
            (kron_vec (cosetWindowLSBState bits N cm 1) (f_to_vec restDim (fun _ => false)))))
      = contigTwoCosetUniformStateAtMul wEmax wMmax bits N cm := by
  rw [← contigTwoCosetUniformStateAtMul_split_factor bits N cm restDim]
  exact contigSum_width_recast wEmax wMmax bits N cm restDim hdim

/-! ### §2. Consuming the bridge — the R86 prep produces the capstone's source object (⊗ scratch). -/

/-- `colReindex` recasting only the left (core) qubit-count of a `kron` passes through to the left factor
    (entrywise reindex; the right/scratch factor is untouched). -/
theorem colReindex_kron_left {A B s : Nat} (h : A = B) (hs : A + s = B + s)
    (χ : Matrix (Fin (2 ^ A)) (Fin 1) ℂ) (ψ : Matrix (Fin (2 ^ s)) (Fin 1) ℂ) :
    colReindex hs (kron_vec χ ψ) = kron_vec (colReindex h χ) ψ := by
  subst h; rfl

/-- **★★★ The R86 from-|0…0⟩ prep produces the capstone's SOURCE object ⊗ clean scratch.**  Combines the R86
    prep weld (`uc_eval_contigTwoCosetPrepWithScratch`) with `sourceBand_recast` (pushed through the `kron` by
    `colReindex_kron_left`): the R86 prep carries `|0…0⟩` to `(contigTwoCosetUniformStateAtMul wEmax wMmax
    (cm+rest) N cm) ⊗ (clean 2·(cm+rest) scratch)`, once the source band is transported by the register cast.
    This is the SOURCE-level composition of the two files — the R86 prep circuit provably prepares exactly the
    object `ehTwoBaseAtMulInitState` places. -/
theorem contigTwoCosetPrepWithScratch_source_recast (wEmax wMmax cm rest N restDim : Nat)
    (hcm : 0 < cm) (hbits : 0 < cm + rest) (hN : 0 < N) (h1N : 1 < N)
    (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest))
    (hdim : 1 + ((cm + rest) + ((cm + rest) + restDim)) = eBaseDefaultVMul wEmax wMmax (cm + rest))
    (hs : (1 + ((cm + rest) + ((cm + rest) + restDim))) + 2 * (cm + rest)
        = eBaseDefaultVMul wEmax wMmax (cm + rest) + 2 * (cm + rest)) :
    colReindex hs
        (uc_eval (contigTwoCosetPrepWithScratch cm rest N restDim hbits hN h1N hbudget)
          * basis0 (totalTC (cm + rest) restDim))
      = kron_vec (contigTwoCosetUniformStateAtMul wEmax wMmax (cm + rest) N cm)
          (f_to_vec (2 * (cm + rest)) (fun _ => false)) := by
  rw [uc_eval_contigTwoCosetPrepWithScratch cm rest N restDim hcm hbits hN h1N hbudget,
      colReindex_kron_left hdim hs, sourceBand_recast wEmax wMmax (cm + rest) N cm restDim hdim]


/-! ### §3. Verification. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.contigSum_width_recast
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.sourceBand_recast
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.colReindex_kron_left
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone.contigTwoCosetPrepWithScratch_source_recast

end FormalRV.Audit.GidneyEkera2021.EHMulFromZeroCapstone
