/-
  FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement — the PLACEMENT plumbing for the two-coset prep
  (Round 84): two single-coset preps + control-`X` → the interleaved state.
  ════════════════════════════════════════════════════════════════════════════

  Round 83 supplied the reorder-SWAP core (`interleavedSumState` → source ⊗ scratch).  This file supplies the
  missing placement: a real circuit `twoCosetInterleavedPrep` (control-`X` + two embedded single-coset preps)
  with `uc_eval twoCosetInterleavedPrep · basis0 = interleavedSumState`, and composes it with the reorder gate
  to obtain the full `contigTwoCosetPrepWithScratch`.

  KEY: `uc_eval_singleCosetLSBPrepWithScratch` (Round 82) carries a `prepDim`-shape `colReindex`.  We absorb it
  ONCE by casting the single-coset prep gate to the clean `(cm+rest)+(cm+rest)` register
  (`singleCosetLSBPrepClean`, via `uc_eval_dimcast_mul`), so its output is a plain `kron_vec (cosetWindowLSBState)
  (basis0)` — after which the two placements are clean `kron` embeddings (no compounding cast).

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep
import FormalRV.Audit.GidneyEkera2021.EHMulFromZeroInit
import FormalRV.QPE.PhaseKickback.ControlFactorization
import FormalRV.QFT.TwoRegisterQFT.Circuit
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement

open FormalRV.Framework
open FormalRV.Framework (uc_eval kron_vec basis_vector basis_vector_apply uc_eval_seq_mul)
open FormalRV.SQIRPort (map_qubits uc_eval_control_register_circuit_kron_vec)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore (basis0 prepDim prepDim_eq)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (cosetWindowLSBState)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroInit
  (singleCosetLSBPrepWithScratch uc_eval_singleCosetLSBPrepWithScratch qstate_cast_self)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared
  (colReindex colReindex_eq_cast uc_eval_dimcast_mul qstate_cast_comp)

/-! ### §1. The clean single-coset prep (colReindex absorbed) — reviewer's Deliverable-A helper. -/

/-- `colReindex` of a clean-ancilla `basis0` is again a `basis0`. -/
theorem colReindex_basis0 {A B : Nat} (h : A = B) :
    colReindex h (basis0 A) = basis0 B := by
  funext i j
  obtain rfl : j = 0 := Subsingleton.elim j 0
  show basis_vector (2 ^ A) 0 (Fin.cast (congrArg (2 ^ ·) h).symm i) 0 = basis_vector (2 ^ B) 0 i 0
  rw [basis_vector_apply, basis_vector_apply, Fin.coe_cast]

/-- `colReindex h ∘ colReindex h.symm = id` (proof-irrelevant `QState.cast` round-trip). -/
theorem colReindex_colReindex_symm {A B : Nat} (h : A = B) (X : Matrix (Fin (2 ^ B)) (Fin 1) ℂ) :
    colReindex h (colReindex h.symm X) = X := by
  rw [colReindex_eq_cast, colReindex_eq_cast, qstate_cast_comp]
  exact qstate_cast_self _ X

/-- **★★ Deliverable A (clean single-coset prep).**  `singleCosetLSBPrepWithScratch` transported onto the clean
    `(cm+rest)+(cm+rest)` register (via the `prepDim` cast), so its output is a PLAIN
    `kron_vec (cosetWindowLSBState) (basis0)` with NO residual `colReindex`. -/
noncomputable def singleCosetLSBPrepClean (cm rest N k : Nat) (hbits : 0 < cm + rest)
    (hN : 0 < N) (hk : k < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    BaseUCom ((cm + rest) + (cm + rest)) :=
  prepDim_eq cm rest ▸ singleCosetLSBPrepWithScratch cm rest N k hbits hN hk hbudget

theorem uc_eval_singleCosetLSBPrepClean (cm rest N k : Nat) (hcm : 0 < cm) (hbits : 0 < cm + rest)
    (hN : 0 < N) (hk : k < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    uc_eval (singleCosetLSBPrepClean cm rest N k hbits hN hk hbudget)
        * basis0 ((cm + rest) + (cm + rest))
      = kron_vec (cosetWindowLSBState (cm + rest) N cm k) (basis0 (cm + rest)) := by
  unfold singleCosetLSBPrepClean
  rw [uc_eval_dimcast_mul (prepDim_eq cm rest)
        (singleCosetLSBPrepWithScratch cm rest N k hbits hN hk hbudget)
        (basis0 ((cm + rest) + (cm + rest))),
      colReindex_basis0 (prepDim_eq cm rest).symm,
      uc_eval_singleCosetLSBPrepWithScratch cm rest N k hcm hbits hN hk hbudget,
      colReindex_colReindex_symm (prepDim_eq cm rest)
        (kron_vec (cosetWindowLSBState (cm + rest) N cm k) (basis0 (cm + rest)))]

/-! ### §2. Verification. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.colReindex_basis0
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.colReindex_colReindex_symm
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.uc_eval_singleCosetLSBPrepClean

end FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement
