/-
  FormalRV.Audit.GidneyEkera2021.EHMulFromZeroInit — the SCRATCH-EXTENDED from-|0…0⟩ initialization,
  composed as a real circuit (Round 82).
  ════════════════════════════════════════════════════════════════════════════

  Round 80 gave the single-coset scaling/ancilla factorization (`uc_eval_cosetStatePrep_factor`) and the
  bit-reversal adapter (`uc_eval_bitRevGate_cosetState`) as separate pieces; Round 81 gave the clean-scratch
  measured-probability lift (`prob_partial_meas_kron_basis0`).  This file COMPOSES the two prep pieces into a
  single real circuit, using the pre-existing dimension-cast plumbing
  (`CosetFactoringCircuitPrepared.uc_eval_dimcast_mul` / `colReindex`) and the left-factor gate embedding
  (`QPE.PhaseKickback.uc_eval_control_register_circuit_kron_vec`).

  Deliverable A (single-coset LSB prep as a REAL circuit, with EXPLICIT scratch):
   • `singleCosetLSBPrepWithScratch` := `cosetStatePrep ; (bit-reversal on the value half)`, a genuine
     `BaseUCom (prepDim cm rest)`.
   • `uc_eval_singleCosetLSBPrepWithScratch`: `uc_eval singleCosetLSBPrepWithScratch · basis0 (prepDim)
       = colReindex (kron_vec (cosetWindowLSBState (cm+rest) N cm k) (basis0 (cm+rest)))` — the value half is
     the LSB coset state, the ancilla half is the EXPLICIT clean prep scratch (NOT dropped).  The `prepDim =
     2·(cm+rest)` register-shape appears as an honest `colReindex` (= `QState.cast`).

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulPass.EHMulScratchPrep
import FormalRV.Audit.GidneyEkera2021.Modexp.Coset.CosetFactoringCircuitPrepared
import FormalRV.QPE.PhaseKickback.ControlFactorization
import FormalRV.Arithmetic.GateToUCom
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulFromZeroInit

open FormalRV.Framework
open FormalRV.Framework (uc_eval kron_vec basis_vector uc_eval_seq_mul)
open FormalRV.SQIRPort (map_qubits QState uc_eval_control_register_circuit_kron_vec)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore
  (basis0 cosetStatePrep prepDim prepDim_eq)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (cosetWindowLSBState)
open FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep
  (cosetValState bitRevPerm uc_eval_cosetStatePrep_factor uc_eval_bitRevGate_cosetState)
open FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork (wirePermSwapGate wirePermSwapGate_wellTyped)
open FormalRV.Audit.GidneyEkera2021.CosetFactoringCircuitPrepared
  (colReindex colReindex_eq_cast uc_eval_dimcast_mul colReindex_cast qstate_cast_comp)
open FormalRV.BQAlgo (wellTyped_toUCom_of_Gate_WellTyped)

/-! ### Deliverable A — single-coset LSB prep as a real circuit with explicit scratch. -/

/-- `QState.cast` along a trivial (`a = a`) equality is the identity (`Fin.cast` preserves `.val`). -/
theorem qstate_cast_self {a : Nat} (h : a = a) (v : QState a) :
    FormalRV.SQIRPort.QState.cast h v = v := by
  funext i j
  obtain rfl : j = 0 := Subsingleton.elim j 0
  show v (Fin.cast h.symm i) 0 = v i 0
  congr 1

/-- The bit-reversal `BaseUCom` on `bits` value wires (the R80 SWAP-network adapter as a circuit). -/
noncomputable def bitRevBaseUCom (bits : Nat) (hbits : 0 < bits) : BaseUCom bits :=
  FormalRV.BQAlgo.Gate.toUCom bits (wirePermSwapGate bits hbits (bitRevPerm bits))

theorem bitRevBaseUCom_wellTyped (bits : Nat) (hbits : 0 < bits) :
    UCom.WellTyped bits (bitRevBaseUCom bits hbits) :=
  wellTyped_toUCom_of_Gate_WellTyped bits (wirePermSwapGate bits hbits (bitRevPerm bits))
    (wirePermSwapGate_wellTyped bits hbits (bitRevPerm bits))

/-- **★★ Deliverable A — the single-coset LSB prep circuit (with explicit scratch).**  `cosetStatePrep`
    followed by the bit-reversal on the value half (the top `cm+rest` wires), transported from `(cm+rest)+
    (cm+rest)` onto the native `prepDim = 2·(cm+rest)` register.  A genuine `BaseUCom (prepDim cm rest)`. -/
noncomputable def singleCosetLSBPrepWithScratch (cm rest N k : Nat) (hbits : 0 < cm + rest)
    (hN : 0 < N) (hk : k < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) : BaseUCom (prepDim cm rest) :=
  UCom.seq (cosetStatePrep cm rest N k hN hk hbudget)
    ((prepDim_eq cm rest).symm ▸
      (map_qubits (fun q => q) (bitRevBaseUCom (cm + rest) hbits)
        : BaseUCom ((cm + rest) + (cm + rest))))

/-- **★★★ Deliverable A — the single-coset LSB prep from `|0…0⟩`, with EXPLICIT scratch.**  Carries `|0…0⟩` on
    the `prepDim = 2·(cm+rest)` register to `(LSB coset state on the value half) ⊗ (clean prep scratch on the
    ancilla half)`, up to the `prepDim` register-shape `colReindex` (= `QState.cast`).  The scratch is NOT
    dropped — it is the explicit `basis0 (cm+rest)` right factor.  Composes `uc_eval_cosetStatePrep_factor`
    (scaling+ancilla), `uc_eval_dimcast_mul` (register-shape cast), `uc_eval_control_register_circuit_kron_vec`
    (bit-reversal acts on the LEFT/value factor), and `uc_eval_bitRevGate_cosetState` (value → LSB). -/
theorem uc_eval_singleCosetLSBPrepWithScratch (cm rest N k : Nat) (hcm : 0 < cm) (hbits : 0 < cm + rest)
    (hN : 0 < N) (hk : k < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    uc_eval (singleCosetLSBPrepWithScratch cm rest N k hbits hN hk hbudget) * basis0 (prepDim cm rest)
      = colReindex (prepDim_eq cm rest).symm
          (kron_vec (cosetWindowLSBState (cm + rest) N cm k) (basis0 (cm + rest))) := by
  unfold singleCosetLSBPrepWithScratch
  rw [uc_eval_seq_mul, uc_eval_cosetStatePrep_factor cm rest N k hcm hbits hN hk hbudget]
  rw [uc_eval_dimcast_mul (prepDim_eq cm rest).symm
        (map_qubits (fun q => q) (bitRevBaseUCom (cm + rest) hbits))
        (FormalRV.SQIRPort.QState.cast _ (kron_vec (cosetState (2 ^ (cm + rest)) N cm k) (basis0 (cm + rest))))]
  -- collapse the inner colReindex ∘ QState.cast to the identity (proof-irrelevant refl)
  rw [colReindex_cast, qstate_cast_self]
  -- present the value factor as `cosetValState` (defeq) so the bit-reversal weld matches
  rw [show (cosetState (2 ^ (cm + rest)) N cm k : Matrix (Fin (2 ^ (cm + rest))) (Fin 1) ℂ)
        = cosetValState (cm + rest) N cm k from rfl]
  -- the bit-reversal acts on the LEFT (value) factor; then value → LSB
  rw [uc_eval_control_register_circuit_kron_vec (bitRevBaseUCom (cm + rest) hbits)
        (bitRevBaseUCom_wellTyped (cm + rest) hbits) (cosetValState (cm + rest) N cm k)
        (basis0 (cm + rest))]
  unfold bitRevBaseUCom
  rw [uc_eval_bitRevGate_cosetState (cm + rest) N cm k hbits]

/-! ### Verification. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulFromZeroInit.uc_eval_singleCosetLSBPrepWithScratch

end FormalRV.Audit.GidneyEkera2021.EHMulFromZeroInit
