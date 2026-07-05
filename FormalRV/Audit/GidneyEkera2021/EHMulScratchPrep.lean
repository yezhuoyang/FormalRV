/-
  FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep — SCRATCH-EXTENDED from-|0…0⟩ coset preparation
  for the hbits-free AtMul success capstone (Round 80).
  ════════════════════════════════════════════════════════════════════════════

  Round 79 factored the contiguous two-coset SOURCE into `|1⟩ ⊗ cosetWindowLSBState(0) ⊗
  cosetWindowLSBState(1) ⊗ |0…0⟩` (`contigTwoCosetUniformStateAtMul_split_factor`).  This file closes the
  SINGLE-COSET prep honestly, WITHOUT dropping ancillas: `RunwayPrepCore.cosetStatePrep` prepares a SCALED
  coset state on `2·(cm+rest)` qubits — value register on the TOP `cm+rest` wires, its OWN clean prep
  ancilla on the LOW `cm+rest` wires — so we keep the ancilla as EXPLICIT scratch, never claim a
  same-dimension prep, and bridge the encoding order with a bit-reversal wire permutation.

  Deliverable A (single-coset scaling / ancilla / bit-order bridge):
   • [A1 — VALUE scaling+ancilla factorization] `cosetState_scale_factor` /
     `uc_eval_cosetStatePrep_factor`: `uc_eval (cosetStatePrep cm rest N k …) · basis0 (prepDim)
        = kron_vec (cosetState (2^(cm+rest)) N cm k) (basis0 (cm+rest))` — the scaled full-register coset
     state factors as (value coset state on the top `cm+rest` wires) ⊗ (clean prep ancilla).  NO ancilla
     dropped; the ancilla is an explicit `basis0 (cm+rest)` tensor factor.

  The `cosetState` here is the raw VALUE-indexed Zalka/Gidney state (`ApproxOp.cosetState`, amplitude
  `1/√2^cm` on the window `{k+j·N}`); the R79 `cosetWindowLSBState` uses `f_to_vec` (big-endian funbool),
  so the two differ by the minimal `bitReverseVal` wire permutation — folded in below via the R79
  `WirePermSwapNetwork.wirePermSwapGate` SWAP network.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.EHMulInitPrep
import FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep

open FormalRV.Framework
open FormalRV.Framework (uc_eval kron_vec kron_vec_apply kron_vec_high kron_vec_low basis_vector
  basis_vector_apply f_to_vec f_to_vec_lsb_testBit_eq_basis_bitReverse bitReverseVal)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState permState)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow mem_cosetWindow cosetWindow_card)
open FormalRV.Shor.GidneyInPlace.Capstone.RunwayPrepCore
  (basis0 cosetStatePrep uc_eval_cosetStatePrep prepDim prepScale prepDim_eq)
open FormalRV.Shor.SelectedCosetFootprintSuperposition
  (wireBasisPerm permState_wireBasisPerm_f_to_vec permState_basis_vector)
open FormalRV.Audit.GidneyEkera2021.WirePermSwapNetwork (wirePermSwapGate wirePermSwapGate_uc_eval)
open FormalRV.Audit.GidneyEkera2021.EHMulInitPrep (cosetWindowLSBState)
open FormalRV.Shor.GidneyInPlace.GatePerm (extendBool)

/-! ### Deliverable A1 — the VALUE scaling + ancilla factorization. -/

/-- **★★★ Deliverable A1 (value scaling + ancilla factorization).**  The SCALED full-register coset state
    `cosetState (2^(bits+bits)) (N·2^bits) cm (k·2^bits)` — the state `cosetStatePrep` actually produces —
    factors EXACTLY as (the value coset state on the top `bits` wires) ⊗ (clean ancilla `|0…0⟩` on the low
    `bits` wires).  The window value `k+j·N` sits in the top `bits`, the low `bits` are `0` (the prep
    ancilla).  NO ancilla is dropped — it is an explicit `basis0 bits` tensor factor.  Proved entrywise:
    an index `V` is in the scaled window iff its high part `V/2^bits` is in the small window AND its low part
    `V%2^bits` is `0` (`kron_vec_apply` + `mem_cosetWindow` on both scales). -/
theorem cosetState_scale_factor (bits N cm k : Nat) (hN : 0 < N) :
    cosetState (2 ^ (bits + bits)) (N * 2 ^ bits) cm (k * 2 ^ bits)
      = kron_vec (cosetState (2 ^ bits) N cm k) (basis0 bits) := by
  funext V z
  obtain rfl : z = 0 := Subsingleton.elim z 0
  rw [kron_vec_apply]
  have hlow : (kron_vec_low V : Fin (2 ^ bits)).val = V.val % 2 ^ bits := rfl
  have hhigh : (kron_vec_high V : Fin (2 ^ bits)).val = V.val / 2 ^ bits := rfl
  have hiff : (V ∈ cosetWindow (2 ^ (bits + bits)) (N * 2 ^ bits) cm (k * 2 ^ bits))
      ↔ ((kron_vec_high V ∈ cosetWindow (2 ^ bits) N cm k) ∧ V.val % 2 ^ bits = 0) := by
    constructor
    · intro hV
      obtain ⟨j, hj, hvj⟩ :=
        (mem_cosetWindow _ _ _ _ (Nat.mul_pos hN (Nat.two_pow_pos bits)) V).mp hV
      have hV' : V.val = (k + j * N) * 2 ^ bits := by rw [hvj]; ring
      refine ⟨(mem_cosetWindow _ _ _ _ hN (kron_vec_high V)).mpr ⟨j, hj, ?_⟩, ?_⟩
      · rw [hhigh, hV']; exact Nat.mul_div_cancel _ (Nat.two_pow_pos bits)
      · rw [hV']; exact Nat.mul_mod_left _ _
    · rintro ⟨hin, hmod⟩
      obtain ⟨j, hj, hhv⟩ := (mem_cosetWindow _ _ _ _ hN (kron_vec_high V)).mp hin
      rw [hhigh] at hhv
      have hV' : V.val = (k + j * N) * 2 ^ bits := by
        have hdm := Nat.div_add_mod V.val (2 ^ bits)
        rw [hmod, Nat.add_zero, hhv] at hdm
        rw [← hdm]; ring
      exact (mem_cosetWindow _ _ _ _ (Nat.mul_pos hN (Nat.two_pow_pos bits)) V).mpr
        ⟨j, hj, by rw [hV']; ring⟩
  have hb : basis0 bits (kron_vec_low V) 0 = if V.val % 2 ^ bits = 0 then (1 : ℂ) else 0 := by
    show basis_vector (2 ^ bits) 0 (kron_vec_low V) 0 = _
    rw [basis_vector_apply, hlow]
  simp only [cosetState]
  rw [hb]
  by_cases hV : V ∈ cosetWindow (2 ^ (bits + bits)) (N * 2 ^ bits) cm (k * 2 ^ bits)
  · obtain ⟨hin, hmod⟩ := hiff.mp hV
    rw [if_pos hV, if_pos hin, if_pos hmod, mul_one]
  · rw [if_neg hV]
    rcases not_and_or.mp (fun h => hV (hiff.mpr h)) with hin | hmod
    · rw [if_neg hin, zero_mul]
    · rw [if_neg hmod, mul_zero]

/-- `cosetState` is natural under a `QState.cast` between equal-cardinality registers (the window
    membership depends only on the index value, which `Fin.cast` preserves). -/
theorem cosetState_cast_dim (d1 d2 N m k : Nat) (h : (2 : Nat) ^ d1 = 2 ^ d2) :
    FormalRV.SQIRPort.QState.cast h (cosetState (2 ^ d1) N m k) = cosetState (2 ^ d2) N m k := by
  funext i z
  obtain rfl : z = 0 := Subsingleton.elim z 0
  show cosetState (2 ^ d1) N m k (Fin.cast h.symm i) 0 = cosetState (2 ^ d2) N m k i 0
  have hmem : (Fin.cast h.symm i ∈ cosetWindow (2 ^ d1) N m k)
      ↔ (i ∈ cosetWindow (2 ^ d2) N m k) := by
    rw [cosetWindow, cosetWindow, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Fin.coe_cast]
  simp only [cosetState]
  by_cases hi : i ∈ cosetWindow (2 ^ d2) N m k
  · rw [if_pos (hmem.mpr hi), if_pos hi]
  · rw [if_neg (fun h' => hi (hmem.mp h')), if_neg hi]

/-- **★★★ Deliverable A1 (from-|0…0⟩, with explicit prep scratch).**  `cosetStatePrep` carries `|0…0⟩` on the
    `prepDim = 2·(cm+rest)`-qubit register to `(value coset state on the top `cm+rest` wires) ⊗ (clean prep
    ancilla `|0…0⟩` on the low `cm+rest` wires)`, up to the `prepDim = (cm+rest)+(cm+rest)` register-shape
    `QState.cast`.  The prep ancilla is NOT dropped — it is the explicit `basis0 (cm+rest)` right factor.
    Combines `RunwayPrepCore.uc_eval_cosetStatePrep` with the value scaling+ancilla factorization
    `cosetState_scale_factor` (and the register-shape cast, `prepDim cm rest ≠ (cm+rest)+(cm+rest)`
    definitionally — pure Nat associativity, discharged by `cosetState_cast_dim`). -/
theorem uc_eval_cosetStatePrep_factor (cm rest N k : Nat) (hcm : 0 < cm) (hbits : 0 < cm + rest)
    (hN : 0 < N) (hk : k < N) (hbudget : 2 ^ cm * N ≤ 2 ^ (cm + rest)) :
    uc_eval (cosetStatePrep cm rest N k hN hk hbudget) * basis0 (prepDim cm rest)
      = FormalRV.SQIRPort.QState.cast
          (show (2 : Nat) ^ ((cm + rest) + (cm + rest)) = 2 ^ prepDim cm rest by rw [prepDim_eq])
          (kron_vec (cosetState (2 ^ (cm + rest)) N cm k) (basis0 (cm + rest))) := by
  rw [uc_eval_cosetStatePrep cm rest N k hcm hbits hN hk hbudget,
      ← cosetState_scale_factor (cm + rest) N cm k hN,
      cosetState_cast_dim ((cm + rest) + (cm + rest)) (prepDim cm rest)
        (N * 2 ^ (cm + rest)) cm (k * 2 ^ (cm + rest))
        (show (2 : Nat) ^ ((cm + rest) + (cm + rest)) = 2 ^ prepDim cm rest by rw [prepDim_eq])]

/-! ### Deliverable A2 — the BIT-ORDER adapter (`cosetState` value form → `cosetWindowLSBState` LSB form).

  `cosetStatePrep`'s output is the raw VALUE-indexed coset state (`|k+j·N⟩`, MSB-first), while the R79
  `cosetWindowLSBState` is the SAME window in `f_to_vec`/LSB layout — differing by the minimal `bitReverseVal`
  wire permutation `bitRevPerm : j ↦ bits-1-j`.  This adapter is a REAL SWAP network
  (`WirePermSwapNetwork.wirePermSwapGate bits _ (bitRevPerm bits)`, no `permGate`), and its `uc_eval` action
  turns the value-form coset state into the LSB-form one, exactly bridging A1 to R79. -/

/-- The bit-reversal wire permutation `j ↦ bits-1-j` on `Fin bits` (a genuine involution). -/
def bitRevPerm (bits : Nat) : Equiv.Perm (Fin bits) where
  toFun j := ⟨bits - 1 - j.val, by omega⟩
  invFun j := ⟨bits - 1 - j.val, by omega⟩
  left_inv j := by apply Fin.ext; simp only; omega
  right_inv j := by apply Fin.ext; simp only; omega

theorem bitRevPerm_apply (bits : Nat) (j : Fin bits) :
    (bitRevPerm bits j).val = bits - 1 - j.val := rfl

/-- The big-endian (MSB-first) `f_to_vec` decode of a value `v` IS `|v⟩` (for `v < 2^bits`). -/
theorem f_to_vec_bigDecode_eq_basis (bits v : Nat) (hv : v < 2 ^ bits) :
    f_to_vec bits (fun j => v.testBit (bits - 1 - j)) = basis_vector (2 ^ bits) v := by
  rw [FormalRV.SQIRPort.f_to_vec_congr bits (fun j => v.testBit (bits - 1 - j))
        (fun j => (bitReverseVal bits v).testBit j)
        (fun i hi => (bitReverseVal_testBit bits v i hi).symm),
      f_to_vec_lsb_testBit_eq_basis_bitReverse, bitReverseVal_involutive bits v hv]

/-- **Per-branch bit-order weld.**  The bit-reversal SWAP network carries the value basis state `|w⟩`
    (`w < 2^bits`) to the LSB-encoded `f_to_vec bits (w.testBit)` — the `cosetWindowLSBState` summand. -/
theorem bitRev_branch (bits w : Nat) (hw : w < 2 ^ bits) :
    permState (wireBasisPerm bits (bitRevPerm bits)).symm (basis_vector (2 ^ bits) w)
      = f_to_vec bits (fun j => w.testBit j) := by
  rw [← f_to_vec_bigDecode_eq_basis bits w hw, permState_wireBasisPerm_f_to_vec]
  refine FormalRV.SQIRPort.f_to_vec_congr _ _ _ (fun i hi => ?_)
  simp only [extendBool, dif_pos hi, Function.comp_apply, bitRevPerm_apply]
  congr 1
  omega

/-- `cosetState` written as an explicit uniform sum of value basis vectors over its window. -/
theorem cosetState_eq_sum (bits N cm k : Nat) :
    cosetState (2 ^ bits) N cm k
      = ∑ w ∈ cosetWindow (2 ^ bits) N cm k,
          ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • basis_vector (2 ^ bits) (w : Nat) := by
  funext i z
  obtain rfl : z = 0 := Subsingleton.elim z 0
  simp only [cosetState, Matrix.sum_apply, Matrix.smul_apply, basis_vector_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases hi : i ∈ cosetWindow (2 ^ bits) N cm k
  · rw [if_pos hi,
        Finset.sum_eq_single i
          (fun w _ hwi => if_neg (fun h => hwi (Fin.ext h.symm)))
          (fun h => absurd hi h),
        if_pos rfl]
  · rw [if_neg hi, Finset.sum_eq_zero
        (fun w hw => if_neg (fun h => hi (by rw [Fin.ext h]; exact hw)))]

/-- **★★★ Deliverable A2 — the bit-order adapter as a `permState` weld.**  Applying the induced basis
    permutation of the bit-reversal wire routing to the VALUE-form coset state yields the LSB-form
    `cosetWindowLSBState`. -/
theorem permState_bitRev_cosetState (bits N cm k : Nat) :
    permState (wireBasisPerm bits (bitRevPerm bits)).symm (cosetState (2 ^ bits) N cm k)
      = cosetWindowLSBState bits N cm k := by
  rw [cosetState_eq_sum]
  funext i z
  obtain rfl : z = 0 := Subsingleton.elim z 0
  show (∑ w ∈ cosetWindow (2 ^ bits) N cm k, ((1 / Real.sqrt (2 ^ cm) : ℝ) : ℂ) • basis_vector (2 ^ bits) (w : Nat))
        ((wireBasisPerm bits (bitRevPerm bits)).symm i) 0
    = cosetWindowLSBState bits N cm k i 0
  simp only [cosetWindowLSBState, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hbr := bitRev_branch bits (w : Nat) w.isLt
  have hpt := congrFun (congrFun hbr i) 0
  simp only [permState] at hpt
  rw [hpt]

/-- The value-form coset state as an explicit `Matrix` (so `uc_eval · (·)` type-checks; `QState` is a
    `def` the `HMul` instance search won't unfold). -/
noncomputable def cosetValState (bits N cm k : Nat) : Matrix (Fin (2 ^ bits)) (Fin 1) ℂ :=
  cosetState (2 ^ bits) N cm k

/-- **★★★ Deliverable A2 (from-|0…0⟩ single-coset, LSB form) — the bit-order adapter as a REAL SWAP-network
    gate.**  `uc_eval (bit-reversal SWAP network) · (value-form coset state) = cosetWindowLSBState`.  Composed
    with A1, a single `cosetStatePrep` followed by this SWAP network prepares the R79 `cosetWindowLSBState`
    (⊗ clean prep ancilla) from `|0…0⟩` — the object the contiguous two-coset source is built from. -/
theorem uc_eval_bitRevGate_cosetState (bits N cm k : Nat) (hbits : 0 < bits) :
    uc_eval (FormalRV.BQAlgo.Gate.toUCom bits (wirePermSwapGate bits hbits (bitRevPerm bits)))
        * cosetValState bits N cm k
      = cosetWindowLSBState bits N cm k := by
  rw [wirePermSwapGate_uc_eval bits hbits (bitRevPerm bits) (cosetValState bits N cm k)]
  exact permState_bitRev_cosetState bits N cm k

/-! ### Verification. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep.cosetState_scale_factor
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep.uc_eval_cosetStatePrep_factor
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep.bitRev_branch
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep.permState_bitRev_cosetState
#verify_clean FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep.uc_eval_bitRevGate_cosetState

end FormalRV.Audit.GidneyEkera2021.EHMulScratchPrep
