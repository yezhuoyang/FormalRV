/-
  FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement — the PLACEMENT for the two-coset prep, and the FULL
  from-|0…0⟩ two-coset contiguous-source prep with explicit scratch (Rounds 84–86).
  ════════════════════════════════════════════════════════════════════════════

  Round 83 supplied the reorder-SWAP core (`interleavedSumState` → source ⊗ scratch).  This file supplies the
  placement that FEEDS it — the real interleaved-prep circuit — and closes the composition.

  KEY: `uc_eval_singleCosetLSBPrepWithScratch` (Round 82) carries a `prepDim`-shape `colReindex`.  We absorb it
  ONCE by casting the single-coset prep gate to the clean `(cm+rest)+(cm+rest)` register
  (`singleCosetLSBPrepClean`, via `uc_eval_dimcast_mul`), so its output is a plain `kron_vec (cosetWindowLSBState)
  (basis0)` — after which the two placements are clean `kron` embeddings (no compounding cast).

  What this file proves (all `#verify_clean`):
   • `twoCosetInterleavedPrep` / `uc_eval_twoCosetInterleavedPrep` (Deliverable B) — the real circuit
     control-`X` ; `singleCosetLSBPrepClean(0)` ; `singleCosetLSBPrepClean(1)` carries `|0…0⟩` to the natural
     nested-kron interleaved two-coset state `|1⟩ ⊗ (cw0 ⊗ s0) ⊗ (cw1 ⊗ s1) ⊗ |0…0⟩_rest`.
   • `twoCosetInterleavedPrepTC` / `uc_eval_twoCosetInterleavedPrepTC` (Deliverable C) — the SAME circuit cast
     once onto the `totalTC` interleaved-layout register, with output identified VERBATIM as
     `interleavedSumState` (the edge `colReindex` distributes through the coset-window double sum onto each
     `interleavedFun` branch).
   • `contigTwoCosetPrepWithScratch` / `uc_eval_contigTwoCosetPrepWithScratch` (Deliverable D) — the full prep
     (interleaved prep ; reorder SWAP network) carries `|0…0⟩` to `(contiguous two-coset source) ⊗ (clean
     2·(cm+rest) scratch)`, composing Deliverable C with the Round-83 reorder core.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulTwoCosetPrep
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulFromZeroInit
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
open FormalRV.Framework (kron_vec_smul_left kron_vec_smul_right)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPrep
  (totalTC interleavedFun interleavedSumState reorderGateTwoCoset uc_eval_reorderGate_interleaved)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (kron_finset_sum_left kron_finset_sum_right)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow)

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

/-! ### §2. The interleaved two-coset prep circuit and its nested-kron action. -/

/-- The interleaved two-coset prep: control-`X` (wire 0) ; `singleCosetLSBPrepClean` (residue 0) on block
    `[1, 1+(bits+bits))` ; `singleCosetLSBPrepClean` (residue 1) on block `[1+(bits+bits), 1+2(bits+bits))`
    (`bits = cm+rest`), leaving `rest` clean.  Right-associated register. -/
noncomputable def twoCosetInterleavedPrep (cm rest N restDim : Nat) (hbits : 0 < cm + rest)
    (hN : 0 < N) (h1N : 1 < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    BaseUCom (1 + (((cm + rest) + (cm + rest)) + (((cm + rest) + (cm + rest)) + restDim))) :=
  UCom.seq
    (map_qubits (fun q => q) (FormalRV.BQAlgo.Gate.toUCom 1 (FormalRV.Framework.Gate.X 0)))
    (UCom.seq
      (map_qubits (fun q => 1 + q)
        (map_qubits (fun q => q) (singleCosetLSBPrepClean cm rest N 0 hbits hN hN hbudget)
          : BaseUCom (((cm + rest) + (cm + rest)) + (((cm + rest) + (cm + rest)) + restDim))))
      (map_qubits (fun q => 1 + q)
        (map_qubits (fun q => ((cm + rest) + (cm + rest)) + q)
          (map_qubits (fun q => q) (singleCosetLSBPrepClean cm rest N 1 hbits hN h1N hbudget)
            : BaseUCom (((cm + rest) + (cm + rest)) + restDim))
          : BaseUCom (((cm + rest) + (cm + rest)) + (((cm + rest) + (cm + rest)) + restDim)))))

/-- **★★★ Deliverable B (natural nested-kron form) — the interleaved two-coset prep from `|0…0⟩`.**  Carries
    `|0…0⟩` to `|1⟩ ⊗ (cw0 ⊗ s0) ⊗ (cw1 ⊗ s1) ⊗ |0…0⟩_rest`, the interleaved two-coset state (each block is
    the single-coset LSB state ⊗ its clean prep scratch).  Proof: `uc_eval_seq_mul` unrolls the three gates;
    control-`X` (`uc_eval_control_register_circuit_kron_vec` + `uc_eval_ctrlX_basis0`), then the two clean
    single-coset preps placed via `uc_eval_map_qubits_shift_kron_vec` (peel ctrl/block0) +
    `uc_eval_control_register_circuit_kron_vec` (act on the block's value+scratch), each discharged by
    `uc_eval_singleCosetLSBPrepClean`; the clean-`|0⟩` factors split via `basis0_split`. -/
theorem uc_eval_twoCosetInterleavedPrep (cm rest N restDim : Nat) (hcm : 0 < cm) (hbits : 0 < cm + rest)
    (hN : 0 < N) (h1N : 1 < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    uc_eval (twoCosetInterleavedPrep cm rest N restDim hbits hN h1N hbudget)
        * basis0 (1 + (((cm + rest) + (cm + rest)) + (((cm + rest) + (cm + rest)) + restDim)))
      = kron_vec (f_to_vec 1 (fun _ => true))
          (kron_vec (kron_vec (cosetWindowLSBState (cm + rest) N cm 0) (basis0 (cm + rest)))
            (kron_vec (kron_vec (cosetWindowLSBState (cm + rest) N cm 1) (basis0 (cm + rest)))
              (basis0 restDim))) := by
  unfold twoCosetInterleavedPrep
  rw [uc_eval_seq_mul, uc_eval_seq_mul,
      basis0_split 1 (((cm + rest) + (cm + rest)) + (((cm + rest) + (cm + rest)) + restDim)),
      uc_eval_control_register_circuit_kron_vec _
        (wellTyped_toUCom_of_Gate_WellTyped 1 (FormalRV.Framework.Gate.X 0) Nat.one_pos)
        (basis0 1) (basis0 (((cm + rest) + (cm + rest)) + (((cm + rest) + (cm + rest)) + restDim))),
      uc_eval_ctrlX_basis0,
      basis0_split ((cm + rest) + (cm + rest)) (((cm + rest) + (cm + rest)) + restDim),
      uc_eval_map_qubits_shift_kron_vec _
        (wellTyped_map_qubits_id_embed (by omega) _
          (singleCosetLSBPrepClean_wellTyped cm rest N 0 hcm hbits hN hN hbudget))
        (f_to_vec 1 (fun _ => true)) _,
      uc_eval_control_register_circuit_kron_vec _
        (singleCosetLSBPrepClean_wellTyped cm rest N 0 hcm hbits hN hN hbudget)
        (basis0 ((cm + rest) + (cm + rest))) (basis0 (((cm + rest) + (cm + rest)) + restDim)),
      uc_eval_singleCosetLSBPrepClean cm rest N 0 hcm hbits hN hN hbudget,
      uc_eval_map_qubits_shift_kron_vec _
        (wellTyped_map_qubits_shift _
          (wellTyped_map_qubits_id_embed (by omega) _
            (singleCosetLSBPrepClean_wellTyped cm rest N 1 hcm hbits hN h1N hbudget)))
        (f_to_vec 1 (fun _ => true)) _,
      uc_eval_map_qubits_shift_kron_vec _
        (wellTyped_map_qubits_id_embed (by omega) _
          (singleCosetLSBPrepClean_wellTyped cm rest N 1 hcm hbits hN h1N hbudget))
        (kron_vec (cosetWindowLSBState (cm + rest) N cm 0) (basis0 (cm + rest))) _,
      basis0_split ((cm + rest) + (cm + rest)) restDim,
      uc_eval_control_register_circuit_kron_vec _
        (singleCosetLSBPrepClean_wellTyped cm rest N 1 hcm hbits hN h1N hbudget)
        (basis0 ((cm + rest) + (cm + rest))) (basis0 restDim),
      uc_eval_singleCosetLSBPrepClean cm rest N 1 hcm hbits hN h1N hbudget]

/-! ### §3. Deliverable C — cast once at the edge onto `interleavedSumState` (totalTC layout). -/

/-- `basis0` is the all-`false` `f_to_vec`. -/
theorem basis0_eq_ftv (w : Nat) : basis0 w = f_to_vec w (fun _ => false) := by
  show FormalRV.Framework.basis_vector (2 ^ w) 0 = f_to_vec w (fun _ => false)
  unfold f_to_vec
  rw [FormalRV.Framework.funbool_to_nat_const_false]

/-- `colReindex` is linear in the scalar (it is an entrywise reindex). -/
theorem colReindex_smul {A B : Nat} (h : A = B) (c : ℂ) (v : Matrix (Fin (2 ^ A)) (Fin 1) ℂ) :
    colReindex h (c • v) = c • colReindex h v := by subst h; rfl

/-- `colReindex` commutes with finite sums (entrywise reindex). -/
theorem colReindex_sum {A B : Nat} {ι : Type*} (h : A = B) (s : Finset ι)
    (f : ι → Matrix (Fin (2 ^ A)) (Fin 1) ℂ) :
    colReindex h (∑ i ∈ s, f i) = ∑ i ∈ s, colReindex h (f i) := by subst h; rfl

/-- `colReindex` carries an `f_to_vec` (at the source dim) to the same funbool's `f_to_vec` at the target
    dim (both are `basis_vector` at the same encoded index; the reindex preserves `.val`). -/
theorem colReindex_f_to_vec {A B : Nat} (h : A = B) (g : Nat → Bool) :
    colReindex h (f_to_vec A g) = f_to_vec B g := by subst h; rfl

/-- **★★ Per-branch natural-layout kron nest = `f_to_vec` of the interleaved funbool.**  The right-associated
    tensor `|1⟩ ⊗ (va ⊗ 0) ⊗ (vy ⊗ 0) ⊗ 0` (each block value-then-clean-scratch) is exactly the single
    `f_to_vec` of `interleavedFun` on the natural `1+((bits+bits)+((bits+bits)+restDim))` register.  Proof:
    split the `f_to_vec` along the register tree (`f_to_vec_kron_split`) and match each of the six leaves to the
    corresponding `interleavedFun` branch (`f_to_vec_congr` + the piecewise `interleavedFun` definition). -/
theorem interleaved_branch_natural (bits restDim va vy : Nat) :
    kron_vec (f_to_vec 1 (fun _ => true))
        (kron_vec (kron_vec (f_to_vec bits (fun j => va.testBit j)) (basis0 bits))
          (kron_vec (kron_vec (f_to_vec bits (fun j => vy.testBit j)) (basis0 bits)) (basis0 restDim)))
      = f_to_vec (1 + ((bits + bits) + ((bits + bits) + restDim))) (interleavedFun bits va vy) := by
  rw [basis0_eq_ftv bits, basis0_eq_ftv restDim,
      f_to_vec_kron_split 1 ((bits + bits) + ((bits + bits) + restDim))]
  refine congr_arg₂ kron_vec ?_ ?_
  · -- control leaf (position 0)
    exact FormalRV.SQIRPort.f_to_vec_congr 1 _ _ (fun j hj => by
      interval_cases j; rfl)
  rw [f_to_vec_kron_split (bits + bits) ((bits + bits) + restDim)]
  refine congr_arg₂ kron_vec ?_ ?_
  · -- (va ⊗ s0) block
    rw [f_to_vec_kron_split bits bits]
    refine congr_arg₂ kron_vec ?_ ?_
    · exact FormalRV.SQIRPort.f_to_vec_congr bits _ _ (fun j hj => by
        show va.testBit j = interleavedFun bits va vy (1 + j)
        unfold interleavedFun
        rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega)
    · exact FormalRV.SQIRPort.f_to_vec_congr bits _ _ (fun j hj => by
        show false = interleavedFun bits va vy (1 + (bits + j))
        unfold interleavedFun
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])
  · -- (vy ⊗ s1) ⊗ rest block
    rw [f_to_vec_kron_split (bits + bits) restDim]
    refine congr_arg₂ kron_vec ?_ ?_
    · rw [f_to_vec_kron_split bits bits]
      refine congr_arg₂ kron_vec ?_ ?_
      · exact FormalRV.SQIRPort.f_to_vec_congr bits _ _ (fun j hj => by
          show vy.testBit j = interleavedFun bits va vy (1 + ((bits + bits) + j))
          unfold interleavedFun
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          congr 1; omega)
      · exact FormalRV.SQIRPort.f_to_vec_congr bits _ _ (fun j hj => by
          show false = interleavedFun bits va vy (1 + ((bits + bits) + (bits + j)))
          unfold interleavedFun
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)])
    · exact FormalRV.SQIRPort.f_to_vec_congr restDim _ _ (fun j hj => by
        show false = interleavedFun bits va vy (1 + ((bits + bits) + ((bits + bits) + j)))
        unfold interleavedFun
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)])

/-- The natural nested-kron placement state, expanded as the double coset-window sum of per-branch
    natural-layout tensors (push `kron` through the coset-window sums + scalars). -/
theorem natural_form_eq_sum (bits N cm restDim : Nat) :
    kron_vec (f_to_vec 1 (fun _ => true))
        (kron_vec (kron_vec (cosetWindowLSBState bits N cm 0) (basis0 bits))
          (kron_vec (kron_vec (cosetWindowLSBState bits N cm 1) (basis0 bits)) (basis0 restDim)))
      = ∑ va ∈ cosetWindow (2 ^ bits) N cm 0, ∑ vy ∈ cosetWindow (2 ^ bits) N cm 1,
          ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) •
            kron_vec (f_to_vec 1 (fun _ => true))
              (kron_vec (kron_vec (f_to_vec bits (fun j => (va : Nat).testBit j)) (basis0 bits))
                (kron_vec (kron_vec (f_to_vec bits (fun j => (vy : Nat).testBit j)) (basis0 bits))
                  (basis0 restDim))) := by
  unfold cosetWindowLSBState
  simp only [kron_finset_sum_left, kron_finset_sum_right, kron_vec_smul_left, kron_vec_smul_right,
    Finset.smul_sum]
  exact Finset.sum_comm

/-- Register-dimension equality: the natural placement dim equals the `totalTC` interleaved layout dim. -/
theorem naturalDim_eq_totalTC (cm rest restDim : Nat) :
    1 + (((cm + rest) + (cm + rest)) + (((cm + rest) + (cm + rest)) + restDim))
      = totalTC (cm + rest) restDim := by unfold totalTC; omega

/-- The interleaved two-coset prep transported onto the `totalTC` interleaved-layout register (cast once). -/
noncomputable def twoCosetInterleavedPrepTC (cm rest N restDim : Nat) (hbits : 0 < cm + rest)
    (hN : 0 < N) (h1N : 1 < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    BaseUCom (totalTC (cm + rest) restDim) :=
  naturalDim_eq_totalTC cm rest restDim ▸ twoCosetInterleavedPrep cm rest N restDim hbits hN h1N hbudget

/-- **★★★ Deliverable C (THE REVIEWER'S MINIMUM BAR) — the two-coset prep from `|0…0⟩` IS `interleavedSumState`.**
    `uc_eval twoCosetInterleavedPrepTC · basis0 (totalTC) = interleavedSumState`.  The natural nested-kron
    placement (`uc_eval_twoCosetInterleavedPrep`) transported once onto the `totalTC` register: the `|0…0⟩`
    input casts back (`colReindex_basis0`), the nested-kron output expands as the coset-window double sum
    (`natural_form_eq_sum`) of per-branch `interleavedFun` `f_to_vec`s (`interleaved_branch_natural`), and the
    single edge `colReindex` distributes through the sum/scalars (`colReindex_sum`/`colReindex_smul`) onto each
    branch (`colReindex_f_to_vec`), yielding `interleavedSumState` verbatim. -/
theorem uc_eval_twoCosetInterleavedPrepTC (cm rest N restDim : Nat) (hcm : 0 < cm) (hbits : 0 < cm + rest)
    (hN : 0 < N) (h1N : 1 < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    uc_eval (twoCosetInterleavedPrepTC cm rest N restDim hbits hN h1N hbudget)
        * basis0 (totalTC (cm + rest) restDim)
      = interleavedSumState (cm + rest) N cm restDim := by
  unfold twoCosetInterleavedPrepTC
  rw [uc_eval_dimcast_mul (naturalDim_eq_totalTC cm rest restDim)
        (twoCosetInterleavedPrep cm rest N restDim hbits hN h1N hbudget)
        (basis0 (totalTC (cm + rest) restDim)),
      colReindex_basis0 (naturalDim_eq_totalTC cm rest restDim).symm,
      uc_eval_twoCosetInterleavedPrep cm rest N restDim hcm hbits hN h1N hbudget,
      natural_form_eq_sum (cm + rest) N cm restDim]
  simp_rw [interleaved_branch_natural (cm + rest) restDim, colReindex_sum, colReindex_smul,
    colReindex_f_to_vec (naturalDim_eq_totalTC cm rest restDim)]
  rw [interleavedSumState]

/-! ### §4. Deliverable D — the full two-coset prep with scratch (prep ; reorder). -/

/-- **The full two-coset contiguous-source prep with explicit scratch** (Deliverable D): the interleaved prep
    from `|0…0⟩` followed by the reorder SWAP network — a genuine `BaseUCom (totalTC (cm+rest) restDim)`
    (no dimension cast; both stages live on the interleaved-layout register). -/
noncomputable def contigTwoCosetPrepWithScratch (cm rest N restDim : Nat) (hbits : 0 < cm + rest)
    (hN : 0 < N) (h1N : 1 < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    BaseUCom (totalTC (cm + rest) restDim) :=
  UCom.seq (twoCosetInterleavedPrepTC cm rest N restDim hbits hN h1N hbudget)
    (FormalRV.BQAlgo.Gate.toUCom (totalTC (cm + rest) restDim) (reorderGateTwoCoset (cm + rest) restDim))

/-- **★★★ Deliverable D — the two-coset prep from `|0…0⟩` yields `(contiguous two-coset source) ⊗ (clean
    2·(cm+rest) scratch)`.**  Composes Deliverable C (`uc_eval_twoCosetInterleavedPrepTC`: prep · `|0…0⟩` =
    `interleavedSumState`) with the Round-83 reorder core (`uc_eval_reorderGate_interleaved`: the SWAP network
    pulls the two prep-scratch blocks to the rightmost factor).  The source band is `|1⟩ ⊗ cw0 ⊗ cw1 ⊗
    |0…0⟩_rest`; the scratch is the explicit all-zeros `2·(cm+rest)` right factor (NOT dropped). -/
theorem uc_eval_contigTwoCosetPrepWithScratch (cm rest N restDim : Nat) (hcm : 0 < cm) (hbits : 0 < cm + rest)
    (hN : 0 < N) (h1N : 1 < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    uc_eval (contigTwoCosetPrepWithScratch cm rest N restDim hbits hN h1N hbudget)
        * basis0 (totalTC (cm + rest) restDim)
      = kron_vec
          (kron_vec (f_to_vec 1 (fun _ => true))
            (kron_vec (cosetWindowLSBState (cm + rest) N cm 0)
              (kron_vec (cosetWindowLSBState (cm + rest) N cm 1) (f_to_vec restDim (fun _ => false)))))
          (f_to_vec (2 * (cm + rest)) (fun _ => false)) := by
  unfold contigTwoCosetPrepWithScratch
  rw [uc_eval_seq_mul, uc_eval_twoCosetInterleavedPrepTC cm rest N restDim hcm hbits hN h1N hbudget,
      uc_eval_reorderGate_interleaved (cm + rest) N cm restDim]

/-! ### §5. Verification. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.colReindex_basis0
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.colReindex_colReindex_symm
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.uc_eval_singleCosetLSBPrepClean
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.uc_eval_ctrlX_basis0
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.uc_eval_twoCosetInterleavedPrep
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.interleaved_branch_natural
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.natural_form_eq_sum
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.uc_eval_twoCosetInterleavedPrepTC
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement.uc_eval_contigTwoCosetPrepWithScratch

end FormalRV.Audit.GidneyEkera2021.EHMulTwoCosetPlacement
