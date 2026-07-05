/-
  FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement — the PLACEMENT plumbing for the two-coset prep
  (Round 84): two single-coset preps + control-`X` → the interleaved state.
  ════════════════════════════════════════════════════════════════════════════

  Round 83 supplied the reorder-SWAP core (`interleavedSumState` → source ⊗ scratch).  This file works toward
  the missing placement.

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
open FormalRV.Framework (uc_eval kron_vec basis_vector basis_vector_apply uc_eval_seq_mul
  f_to_vec f_to_vec_kron_split)
open FormalRV.SQIRPort (map_qubits uc_eval_control_register_circuit_kron_vec wellTyped_map_qubits_shift)
open FormalRV.QFT.TwoRegisterQFT (uc_eval_map_qubits_shift_kron_vec wellTyped_map_qubits_id_embed)
open FormalRV.BQAlgo (wellTyped_toUCom_of_Gate_WellTyped)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore
  (basis0 prepDim prepDim_eq cosetStatePrep cosetStatePrep_permGate_wellTyped)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (cosetWindowLSBState)
open FormalRV.Audit.GidneyEkera2021.EHMulFromZeroInit
  (singleCosetLSBPrepWithScratch uc_eval_singleCosetLSBPrepWithScratch qstate_cast_self
   bitRevBaseUCom bitRevBaseUCom_wellTyped)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared
  (colReindex colReindex_eq_cast uc_eval_dimcast_mul qstate_cast_comp)

/-! ### §0. Well-typedness of the (cast) single-coset prep + a `basis0` tensor split. -/

/-- Well-typedness transports along a register-dimension cast (`subst`). -/
theorem wellTyped_dimcast {A B : Nat} (h : A = B) (c : BaseUCom A) (hwt : UCom.WellTyped A c) :
    UCom.WellTyped B (h ▸ c) := by subst h; exact hwt

theorem cosetStatePrep_wellTyped (cm rest N k : Nat) (hcm : 0 < cm) (hbits : 0 < cm + rest)
    (hN : 0 < N) (hk : k < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    UCom.WellTyped (prepDim cm rest) (cosetStatePrep cm rest N k hN hk hbudget) := by
  unfold cosetStatePrep
  exact UCom.WellTyped.seq
    (FormalRV.Framework.BaseUCom.npar_H_well_typed cm (by unfold prepDim; omega)
      (by unfold prepDim; omega))
    (wellTyped_toUCom_of_Gate_WellTyped (prepDim cm rest) _
      (cosetStatePrep_permGate_wellTyped cm rest N k hbits hN hk hbudget))

theorem singleCosetLSBPrepWithScratch_wellTyped (cm rest N k : Nat) (hcm : 0 < cm) (hbits : 0 < cm + rest)
    (hN : 0 < N) (hk : k < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    UCom.WellTyped (prepDim cm rest) (singleCosetLSBPrepWithScratch cm rest N k hbits hN hk hbudget) := by
  unfold singleCosetLSBPrepWithScratch
  refine UCom.WellTyped.seq (cosetStatePrep_wellTyped cm rest N k hcm hbits hN hk hbudget) ?_
  refine wellTyped_dimcast (prepDim_eq cm rest).symm
    (map_qubits (fun q => q) (bitRevBaseUCom (cm + rest) hbits)) ?_
  exact wellTyped_map_qubits_id_embed (dim := cm + rest) (dim' := (cm + rest) + (cm + rest))
    (by omega) (bitRevBaseUCom (cm + rest) hbits) (bitRevBaseUCom_wellTyped (cm + rest) hbits)

/-- Clean-zeros basis state splits as a tensor of clean-zeros. -/
theorem basis0_split (a b : Nat) : basis0 (a + b) = kron_vec (basis0 a) (basis0 b) := by
  have h := FormalRV.Framework.kron_vec_of_basis_combine a b
    (⟨0, Nat.two_pow_pos a⟩ : Fin (2 ^ a)) (⟨0, Nat.two_pow_pos b⟩ : Fin (2 ^ b))
  simp only [FormalRV.Framework.kron_vec_combine] at h
  show basis_vector (2 ^ (a + b)) 0 = kron_vec (basis_vector (2 ^ a) 0) (basis_vector (2 ^ b) 0)
  rw [h]; congr 1; simp

/-- `X` on the sole control wire carries `|0⟩` to `|1⟩`. -/
theorem uc_eval_ctrlX_basis0 :
    uc_eval (FormalRV.BQAlgo.Gate.toUCom 1 (FormalRV.Framework.Gate.X 0)) * basis0 1
      = f_to_vec 1 (fun _ => true) := by
  have hb : (basis0 1 : Matrix (Fin (2 ^ 1)) (Fin 1) ℂ) = f_to_vec 1 (fun _ => false) := rfl
  rw [hb, FormalRV.BQAlgo.uc_eval_toUCom_acts_on_basis 1 (FormalRV.Framework.Gate.X 0) Nat.one_pos]
  refine FormalRV.SQIRPort.f_to_vec_congr _ _ _ (fun i hi => ?_)
  interval_cases i
  rfl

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

theorem singleCosetLSBPrepClean_wellTyped (cm rest N k : Nat) (hcm : 0 < cm) (hbits : 0 < cm + rest)
    (hN : 0 < N) (hk : k < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    UCom.WellTyped ((cm + rest) + (cm + rest))
      (singleCosetLSBPrepClean cm rest N k hbits hN hk hbudget) :=
  wellTyped_dimcast (prepDim_eq cm rest) (singleCosetLSBPrepWithScratch cm rest N k hbits hN hk hbudget)
    (singleCosetLSBPrepWithScratch_wellTyped cm rest N k hcm hbits hN hk hbudget)

/-! ### §2. Verification. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.colReindex_basis0
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.colReindex_colReindex_symm
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.uc_eval_singleCosetLSBPrepClean

end FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement
