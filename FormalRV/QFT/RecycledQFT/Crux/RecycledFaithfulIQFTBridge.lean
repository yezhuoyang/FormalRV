/-
  FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge
  ════════════════════════════════════════════════════════════════════════════
  STEP 8b — THE SINGLE-REGISTER IQFT BRIDGE for the recycled faithful QFT.

  Connects the closed record-marginal corollary `recycled_record_marginal_eq` (STEP 8a,
  `RecycledFaithfulCrux` §14.5) to `prob_partial_meas` of the REAL IQFT circuit: the fibre-summed
  diagonal record marginal of the RECYCLED faithful countdown on the fresh `|0⟩⊗|0…0⟩⊗ψ_w` input
  equals the Born probability of outcome `s` on the record register of the REAL
  `IQFT w ∘ bit_reversal_swaps w` circuit run on the base-0 phase-kicked prep `prepVec0`.
  NUMERICALLY LOCKED: `.recycle_design/validate_8b.py` (worst err 1.9e-15).

  Proof skeleton (each piece a small `#verify_clean`-gated lemma):
    L1  `lift_partial_meas_index` — index lift `combine 0 (pmi h_dvd s y) = pmi h_dvd' s (cast y)`.
    L2  `freshRecords_pure` + `coherentPrepInput_pure` — purity of the coherent phase-kicked input
        (`kron_vec_outer_mul_conjTranspose` + cast-outer transport + basis-zero merge).
    L3  `uc_eval_prepFoldU_shift` + `map_qubits_comp_funext` — base-1 prep/countdown = `map (1+·)`
        of the base-0 objects; `uc_eval_map_qubits_shift_kron_vec` (m := 1) strips wire 0.
    L4  `br_mapped_involution` — the mapped bit-reversal is a matrix involution.
    L5  `prob_partial_meas_strip_wire0` — the wire-0 spectator drop at the `prob` level.
    L6  `recycled_marginal_eq_iqft_prob` — the headline assembly.

  Kernel-clean: no `sorry` / `native_decide` / `admit` / new axiom; `#verify_clean` each theorem.
-/
import FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulCrux
import FormalRV.QFT.TwoRegisterQFT.Circuit
import FormalRV.QFT.IQFTRecursiveArbitrary
import FormalRV.QFT.IQFTCircuitCorrectness.CountdownDecomposition
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge

open FormalRV.Framework
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulCrux
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
open FormalRV.SQIRPort (map_qubits partial_meas_index prob_partial_meas
  prob_partial_meas_basis_vector IQFT bit_reversal_swaps real_QFTinv_layer
  bit_reversal_swaps_acts_on_f_to_vec applySwapsFrom applySwapsFrom_apply
  bit_reversal_swaps_well_typed iqft_wellTyped real_QFTinv_layer_decomp
  uc_eval_control_register_circuit_kron_vec)
open FormalRV.Shor.ShiftBaseCom (kronSq kron_vec_outer_mul_conjTranspose)
open FormalRV.Core.DensityPtrace (ptraceFirst)
open FormalRV.QFT.TwoRegisterQFT (uc_eval_map_qubits_shift_kron_vec)
open FormalRV.QFT.SemiClassical.DenIIIBornBridge (prob_partial_meas_eq_embed_density_diagonal)

/-! ### §1 — the base-0 prep objects. -/

/-- The generic descending `seq`-fold of a stage family (`k = n−1 … 0`, stage `n−1` FIRST as a circuit). -/
noncomputable def prepFoldU {dim : Nat} (st : Nat → BaseUCom dim) : Nat → BaseUCom dim
  | 0 => BaseUCom.SKIP
  | k + 1 => UCom.seq (st k) (prepFoldU st k)

/-- The base-0 coherent wire embedding of the `1 + T` core into `w + T` (stage `k`): core control
    `0 → k` (record wire `k`), core work `j → (w−1) + j`.  For `w ≥ 1` this satisfies
    `embCoh w T k = (1+·) ∘ embCoh0 w k` pointwise. -/
def embCoh0 (w k : Nat) : Nat → Nat := fun j => if j = 0 then k else (w - 1) + j

/-- The base-0 relocated phase-kick: `pkCore k` reindexed by `embCoh0 w k` into the `w + T` frame. -/
noncomputable def pkCoh0 (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) :
    BaseUCom (w + T) :=
  map_qubits (embCoh0 w k) (pkCore k)

/-- The base-0 H-prep: `H` on wires `[0, k)` — the base-0 analog of `coherentPrepH` (wires down 1). -/
noncomputable def coherentPrepH0 {dim : Nat} : Nat → BaseUCom dim :=
  prepFoldU (fun j => BaseUCom.H j)

/-- The base-0 descending pk-prep fold — the base-0 analog of `coherentPrepPk` (at `UCom` level). -/
noncomputable def coherentPrepPk0 (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) :
    Nat → BaseUCom (w + T) :=
  prepFoldU (pkCoh0 w T pkCore)

/-- **The base-0 phase-kicked prep state** `PKprep · Hprep · (|0…0⟩_records ⊗ ψ_w)` on `w + T` wires
    (matching `psi_prep0` of `validate_8b.py`: pk fold DESCENDING, H on every record wire). -/
noncomputable def prepVec0 (w T : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (ψw : Matrix (Fin (2 ^ T)) (Fin 1) ℂ) : Matrix (Fin (2 ^ (w + T))) (Fin 1) ℂ :=
  uc_eval (coherentPrepPk0 w T pkCore w)
    * (uc_eval (coherentPrepH0 w : BaseUCom (w + T))
      * kron_vec (basis_vector (2 ^ w) 0) ψw)

/-- The base-1 phase-kicked prep state (the coherent side of 8a, as a vector): the pk fold and the
    H-prep applied to `|0⟩₀ ⊗ |0…0⟩_records ⊗ ψ_w` on the full `1 + (w + T)` frame. -/
noncomputable def prepVec1 (w T : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (ψw : Matrix (Fin (2 ^ T)) (Fin 1) ℂ) : Matrix (Fin (2 ^ (1 + (w + T)))) (Fin 1) ℂ :=
  uc_eval (prepFoldU (pkCoh w T pkCore) w)
    * (uc_eval (coherentPrepH w : BaseUCom (1 + (w + T)))
      * kron_vec (basis_vector (2 ^ 1) 0) (kron_vec (basis_vector (2 ^ w) 0) ψw))

/-! ### §2 — L1: the index lift. -/

/-- **L1 — the wire-0 index lift.**  `kron_vec_combine 0 (partial_meas_index h_dvd ⟨s,hs⟩ y)` IS the
    `1 + w`-register partial-measurement slot at the same `s` and the `Fin`-cast `y`: both values are
    `s·2^T + y`. -/
theorem lift_partial_meas_index (w T s : Nat) (hs : s < 2 ^ w)
    (h_dvd : (2 : Nat) ^ w ∣ 2 ^ (w + T)) (hdvd' : (2 : Nat) ^ (1 + w) ∣ 2 ^ (1 + (w + T)))
    (hs' : s < 2 ^ (1 + w)) (hq : 2 ^ (w + T) / 2 ^ w = 2 ^ (1 + (w + T)) / 2 ^ (1 + w))
    (y : Fin (2 ^ (w + T) / 2 ^ w)) :
    FormalRV.Framework.kron_vec_combine (0 : Fin (2 ^ 1)) (partial_meas_index h_dvd ⟨s, hs⟩ y)
      = partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y) := by
  apply Fin.ext
  have h0 : ((0 : Fin (2 ^ 1)) : Nat) = 0 := rfl
  have hL : ((FormalRV.Framework.kron_vec_combine (0 : Fin (2 ^ 1))
        (partial_meas_index h_dvd ⟨s, hs⟩ y)) : Nat)
      = ((0 : Fin (2 ^ 1)) : Nat) * 2 ^ (w + T) + (s * (2 ^ (w + T) / 2 ^ w) + (y : Nat)) := rfl
  have hR : ((partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y)) : Nat)
      = s * (2 ^ (1 + (w + T)) / 2 ^ (1 + w)) + (y : Nat) := rfl
  rw [hL, hR, h0, Nat.zero_mul, Nat.zero_add]
  exact congrArg (fun m => s * m + (y : Nat)) hq

/-! ### §3 — L2: purity of the coherent phase-kicked input. -/

/-- `proj0 = |0⟩⟨0|` as an outer product of the `2^1`-dim basis vector. -/
theorem proj0_outer :
    (proj0 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)
      = basis_vector (2 ^ 1) 0 * (basis_vector (2 ^ 1) 0).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [proj0, FormalRV.Framework.basis_vector, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Cast transport for column vectors: entry of the cast = entry at the `Fin.cast`-ed index. -/
theorem cast_col_apply {a b : Nat} (h : a = b) (u : Matrix (Fin (2 ^ a)) (Fin 1) ℂ)
    (i : Fin (2 ^ b)) (c : Fin 1) :
    (cast (by rw [h] : Matrix (Fin (2 ^ a)) (Fin 1) ℂ = Matrix (Fin (2 ^ b)) (Fin 1) ℂ) u) i c
      = u (Fin.cast (by rw [h] : (2 : Nat) ^ b = 2 ^ a) i) c := by
  subst h
  rfl

/-- Cast transport for outer products: `cast (u uᴴ) = (cast u)(cast u)ᴴ`. -/
theorem cast_outer_col {a b : Nat} (h : a = b) (u : Matrix (Fin (2 ^ a)) (Fin 1) ℂ) :
    cast (by rw [h] : Square a = Square b) (u * u.conjTranspose)
      = (cast (by rw [h] : Matrix (Fin (2 ^ a)) (Fin 1) ℂ = Matrix (Fin (2 ^ b)) (Fin 1) ℂ) u)
        * (cast (by rw [h] : Matrix (Fin (2 ^ a)) (Fin 1) ℂ
            = Matrix (Fin (2 ^ b)) (Fin 1) ℂ) u).conjTranspose := by
  subst h
  rfl

/-- The `w = 0` base: the cast of `ψ` to the `0 + T` frame is `|0…0⟩_{2^0} ⊗ ψ`. -/
theorem cast_col_zero (T : Nat) (ψ : Matrix (Fin (2 ^ T)) (Fin 1) ℂ) :
    cast (by rw [show (0 : Nat) + T = T by omega] :
        Matrix (Fin (2 ^ T)) (Fin 1) ℂ = Matrix (Fin (2 ^ (0 + T))) (Fin 1) ℂ) ψ
      = kron_vec (basis_vector (2 ^ 0) 0) ψ := by
  funext i c
  obtain rfl : c = 0 := Subsingleton.elim c 0
  refine Eq.trans (cast_col_apply (show T = 0 + T by omega) ψ i 0) ?_
  rw [FormalRV.Framework.kron_vec_apply]
  have hh1 : (FormalRV.Framework.kron_vec_high (a := 0) (b := T) i).val = 0 :=
    Nat.lt_one_iff.mp (FormalRV.Framework.kron_vec_high (a := 0) (b := T) i).isLt
  rw [FormalRV.Framework.basis_vector_apply_eq _ _ _ _ hh1, one_mul]
  congr 1
  apply Fin.ext
  show (i : Nat) = (i : Nat) % 2 ^ T
  have h2T : (2 : Nat) ^ (0 + T) = 2 ^ T := by rw [Nat.zero_add]
  exact (Nat.mod_eq_of_lt (h2T ▸ i.isLt)).symm

/-- Entrywise basis-zero MERGE: `|0⟩_{2^1} ⊗ (|0…0⟩_{2^w} ⊗ ψ)` and `|0…0⟩_{2^{w+1}} ⊗ ψ` agree at
    every pair of value-equal indices (`1 + (w + T)` vs `(w + 1) + T` frames). -/
theorem kron_vec_zero_merge_entry (w T : Nat) (ψ : Matrix (Fin (2 ^ T)) (Fin 1) ℂ)
    (i : Fin (2 ^ (1 + (w + T)))) (i' : Fin (2 ^ ((w + 1) + T))) (hval : (i : Nat) = (i' : Nat)) :
    kron_vec (basis_vector (2 ^ 1) 0) (kron_vec (basis_vector (2 ^ w) 0) ψ) i 0
      = kron_vec (basis_vector (2 ^ (w + 1)) 0) ψ i' 0 := by
  simp only [FormalRV.Framework.kron_vec_apply]
  have hTle : (2 : Nat) ^ T ≤ 2 ^ (w + T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases hlt : (i : Nat) < 2 ^ T
  · -- all indicators fire; the ψ entries agree
    have hiwT : (i : Nat) < 2 ^ (w + T) := lt_of_lt_of_le hlt hTle
    have hh1 : (FormalRV.Framework.kron_vec_high (a := 1) (b := w + T) i).val = 0 := by
      show (i : Nat) / 2 ^ (w + T) = 0
      exact Nat.div_eq_of_lt hiwT
    have hh2 : (FormalRV.Framework.kron_vec_high (a := w) (b := T)
        (FormalRV.Framework.kron_vec_low (a := 1) (b := w + T) i)).val = 0 := by
      show ((i : Nat) % 2 ^ (w + T)) / 2 ^ T = 0
      rw [Nat.mod_eq_of_lt hiwT]
      exact Nat.div_eq_of_lt hlt
    have hh3 : (FormalRV.Framework.kron_vec_high (a := w + 1) (b := T) i').val = 0 := by
      show (i' : Nat) / 2 ^ T = 0
      rw [← hval]
      exact Nat.div_eq_of_lt hlt
    rw [FormalRV.Framework.basis_vector_apply_eq _ _ _ _ hh1,
        FormalRV.Framework.basis_vector_apply_eq _ _ _ _ hh2,
        FormalRV.Framework.basis_vector_apply_eq _ _ _ _ hh3, one_mul, one_mul, one_mul]
    congr 1
    apply Fin.ext
    show ((i : Nat) % 2 ^ (w + T)) % 2 ^ T = (i' : Nat) % 2 ^ T
    rw [Nat.mod_eq_of_lt hiwT, hval]
  · -- the record value is nonzero on BOTH sides ⇒ both entries are 0
    have hh3 : (FormalRV.Framework.kron_vec_high (a := w + 1) (b := T) i').val ≠ 0 := by
      show (i' : Nat) / 2 ^ T ≠ 0
      have h1 : 1 ≤ (i' : Nat) / 2 ^ T :=
        (Nat.one_le_div_iff (Nat.two_pow_pos T)).mpr (by omega)
      omega
    rw [FormalRV.Framework.basis_vector_apply_ne _ _ _ _ hh3, zero_mul]
    by_cases hm : (i : Nat) < 2 ^ (w + T)
    · have hh2 : (FormalRV.Framework.kron_vec_high (a := w) (b := T)
          (FormalRV.Framework.kron_vec_low (a := 1) (b := w + T) i)).val ≠ 0 := by
        show ((i : Nat) % 2 ^ (w + T)) / 2 ^ T ≠ 0
        rw [Nat.mod_eq_of_lt hm]
        have h1 : 1 ≤ (i : Nat) / 2 ^ T :=
          (Nat.one_le_div_iff (Nat.two_pow_pos T)).mpr (by omega)
        omega
      rw [FormalRV.Framework.basis_vector_apply_ne _ _ _ _ hh2, zero_mul, mul_zero]
    · have hh1 : (FormalRV.Framework.kron_vec_high (a := 1) (b := w + T) i).val ≠ 0 := by
        show (i : Nat) / 2 ^ (w + T) ≠ 0
        have h1 : 1 ≤ (i : Nat) / 2 ^ (w + T) :=
          (Nat.one_le_div_iff (Nat.two_pow_pos (w + T))).mpr (by omega)
        omega
      rw [FormalRV.Framework.basis_vector_apply_ne _ _ _ _ hh1, zero_mul]

/-- The cast basis-zero MERGE: the cast of `|0⟩ ⊗ (|0…0⟩_w ⊗ ψ)` to the `(w+1)+T` frame is
    `|0…0⟩_{w+1} ⊗ ψ`. -/
theorem cast_col_merge (w T : Nat) (ψ : Matrix (Fin (2 ^ T)) (Fin 1) ℂ) :
    cast (by rw [show (1 : Nat) + (w + T) = (w + 1) + T by omega] :
           Matrix (Fin (2 ^ (1 + (w + T)))) (Fin 1) ℂ
             = Matrix (Fin (2 ^ ((w + 1) + T))) (Fin 1) ℂ)
        (kron_vec (basis_vector (2 ^ 1) 0) (kron_vec (basis_vector (2 ^ w) 0) ψ))
      = kron_vec (basis_vector (2 ^ (w + 1)) 0) ψ := by
  funext i c
  obtain rfl : c = 0 := Subsingleton.elim c 0
  refine Eq.trans (cast_col_apply (show (1 : Nat) + (w + T) = (w + 1) + T by omega)
    (kron_vec (basis_vector (2 ^ 1) 0) (kron_vec (basis_vector (2 ^ w) 0) ψ)) i 0) ?_
  exact kron_vec_zero_merge_entry w T ψ _ i rfl

/-- **L2a — `freshRecords` on a pure work density is the pure `|0…0⟩ ⊗ ψ` density.** -/
theorem freshRecords_pure (w T : Nat) (ψw : Matrix (Fin (2 ^ T)) (Fin 1) ℂ) :
    freshRecords w T (ψw * ψw.conjTranspose)
      = kron_vec (basis_vector (2 ^ w) 0) ψw
        * (kron_vec (basis_vector (2 ^ w) 0) ψw).conjTranspose := by
  induction w with
  | zero =>
    rw [show freshRecords 0 T (ψw * ψw.conjTranspose)
          = cast (by rw [show (0 : Nat) + T = T by omega] : Square T = Square (0 + T))
              (ψw * ψw.conjTranspose) from rfl,
        cast_outer_col (show T = 0 + T by omega) ψw, cast_col_zero T ψw]
  | succ w ih =>
    rw [show freshRecords (w + 1) T (ψw * ψw.conjTranspose)
          = cast (by rw [show (1 : Nat) + (w + T) = (w + 1) + T by omega] :
                Square (1 + (w + T)) = Square ((w + 1) + T))
              (kronSq proj0 (freshRecords w T (ψw * ψw.conjTranspose)) : Square (1 + (w + T)))
          from rfl,
        ih, proj0_outer, ← kron_vec_outer_mul_conjTranspose,
        cast_outer_col (show (1 : Nat) + (w + T) = (w + 1) + T by omega)
          (kron_vec (basis_vector (2 ^ 1) 0) (kron_vec (basis_vector (2 ^ w) 0) ψw)),
        cast_col_merge w T ψw]

/-- **L2b — the `coherentPrepPk` channel is conjugation by the `prepFoldU` matrix.** -/
theorem c_eval_coherentPrepPk_conj {dim : Nat} (hdim : 0 < dim) (pkc : Nat → BaseUCom dim) :
    ∀ (k : Nat) (ρ : DensityMat dim),
      BaseCom.c_eval (coherentPrepPk pkc k) ρ
        = uc_eval (prepFoldU pkc k) * ρ * (uc_eval (prepFoldU pkc k)).conjTranspose := by
  intro k
  induction k with
  | zero =>
    intro ρ
    have h1 : (uc_eval (prepFoldU pkc 0) : Square dim) = 1 := by
      show pad_u dim 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id hdim]
    rw [show coherentPrepPk pkc 0 = Com.cskip from rfl, BaseCom.c_eval_skip, h1,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | succ k ih =>
    intro ρ
    rw [show coherentPrepPk pkc (k + 1)
          = Com.useq (Com.embedU (pkc k)) (coherentPrepPk pkc k) from rfl,
        BaseCom.c_eval_useq, BaseCom.c_eval_embedU, ih,
        show (uc_eval (prepFoldU pkc (k + 1)) : Square dim)
          = uc_eval (prepFoldU pkc k) * uc_eval (pkc k) from rfl,
        Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- **L2 — PURITY of the coherent phase-kicked input.**  On the pure work density `ψ_w ψ_wᴴ`, the
    coherent phase-kicked input `coherentPrepInput (pkCoh …) (freshRecords …)` is the pure density of
    the base-1 prep vector `prepVec1`. -/
theorem coherentPrepInput_pure (w T : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (ψw : Matrix (Fin (2 ^ T)) (Fin 1) ℂ) :
    coherentPrepInput (pkCoh w T pkCore) (freshRecords w T (ψw * ψw.conjTranspose))
      = prepVec1 w T pkCore ψw * (prepVec1 w T pkCore ψw).conjTranspose := by
  unfold coherentPrepInput prepVec1
  rw [freshRecords_pure w T ψw, proj0_outer, ← kron_vec_outer_mul_conjTranspose,
      BaseCom.c_eval_embedU,
      c_eval_coherentPrepPk_conj (show 0 < 1 + (w + T) by omega) (pkCoh w T pkCore) w,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-! ### §4 — L3: the base-0 reconciliation + well-typedness. -/

/-- `map_qubits` composition with a pointwise-identified composite map. -/
theorem map_qubits_comp_funext {U : Nat → Type} {d0 d1 d2 : Nat} (g h e : Nat → Nat)
    (hge : ∀ q, g (h q) = e q) (c : FormalRV.Framework.UCom U d0) :
    (map_qubits g (map_qubits h c : FormalRV.Framework.UCom U d1) : FormalRV.Framework.UCom U d2)
      = map_qubits e c := by
  rw [map_qubits_comp_local]
  exact congrArg (fun (φ : Nat → Nat) => (map_qubits φ c : FormalRV.Framework.UCom U d2))
    (funext hge)

/-- `coherentPrepH` is the `prepFoldU` of the base-1 H stages. -/
theorem coherentPrepH_eq_fold {dim : Nat} :
    ∀ k, (coherentPrepH k : BaseUCom dim) = prepFoldU (fun j => BaseUCom.H (1 + j)) k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show UCom.seq (BaseUCom.H (1 + k)) (coherentPrepH k)
        = UCom.seq (BaseUCom.H (1 + k)) (prepFoldU (fun j => BaseUCom.H (1 + j)) k)
    rw [ih]

/-- **The generic fold shift**: if each base-1 stage is (as a matrix) the `map (1+·)` of the base-0
    stage, so is the whole descending fold. -/
theorem uc_eval_prepFoldU_shift {dim dim' : Nat} (h1 : 1 < dim')
    (st0 : Nat → BaseUCom dim) (st1 : Nat → BaseUCom dim')
    (hstage : ∀ k, (uc_eval (map_qubits (fun q => 1 + q) (st0 k) : BaseUCom dim') : Square dim')
        = uc_eval (st1 k)) :
    ∀ k, (uc_eval (prepFoldU st1 k) : Square dim')
        = uc_eval (map_qubits (fun q => 1 + q) (prepFoldU st0 k) : BaseUCom dim') := by
  intro k
  induction k with
  | zero =>
    show (pad_u dim' 0 (rotation 0 0 0) : Square dim') = pad_u dim' (1 + 0) (rotation 0 0 0)
    rw [rotation_I, pad_u_id (by omega), pad_u_id (by omega)]
  | succ k ih =>
    show (uc_eval (prepFoldU st1 k) * uc_eval (st1 k) : Square dim')
        = uc_eval (map_qubits (fun q => 1 + q) (prepFoldU st0 k) : BaseUCom dim')
          * uc_eval (map_qubits (fun q => 1 + q) (st0 k) : BaseUCom dim')
    rw [ih, hstage k]

/-- Well-typedness of a `prepFoldU` from stage-wise well-typedness. -/
theorem wellTyped_prepFoldU {dim : Nat} (st : Nat → BaseUCom dim) (hdim : 0 < dim) :
    ∀ k, (∀ j, j < k → UCom.WellTyped dim (st j)) → UCom.WellTyped dim (prepFoldU st k) := by
  intro k
  induction k with
  | zero => intro _; exact UCom.WellTyped.app1 hdim
  | succ k ih =>
    intro hst
    exact UCom.WellTyped.seq (hst k (by omega)) (ih (fun j hj => hst j (by omega)))

/-- `map_qubits` well-typedness transport along a bounded injective wire embedding. -/
theorem wellTyped_map_qubits_of_bound {d d' : Nat} (emb : Nat → Nat) (c : BaseUCom d)
    (h_wt : UCom.WellTyped d c) (hb : ∀ n, n < d → emb n < d')
    (hinj : ∀ m n, m < d → n < d → emb m = emb n → m = n) :
    UCom.WellTyped d' (map_qubits emb c : BaseUCom d') := by
  induction c with
  | seq c₁ c₂ ih₁ ih₂ =>
    cases h_wt with
    | seq h₁ h₂ => exact UCom.WellTyped.seq (ih₁ h₁) (ih₂ h₂)
  | app1 _ n =>
    cases h_wt with
    | app1 hn => exact UCom.WellTyped.app1 (hb n hn)
  | app2 _ a b =>
    cases h_wt with
    | app2 ha hbb hab =>
      exact UCom.WellTyped.app2 (hb a ha) (hb b hbb) (fun he => hab (hinj a b ha hbb he))
  | app3 _ a b c3 =>
    cases h_wt with
    | app3 ha hbb hc hab hbc hac =>
      exact UCom.WellTyped.app3 (hb a ha) (hb b hbb) (hb c3 hc)
        (fun he => hab (hinj a b ha hbb he)) (fun he => hbc (hinj b c3 hbb hc he))
        (fun he => hac (hinj a c3 ha hc he))

/-- The real countdown is well-typed at `w` (peeled off `iqft_wellTyped`). -/
theorem countdown_wellTyped (w : Nat) (hw : 0 < w) :
    UCom.WellTyped w (real_QFTinv_layer.countdown w w) := by
  have hIQ2 : UCom.WellTyped w
      (UCom.seq (bit_reversal_swaps w) (real_QFTinv_layer.countdown w w)) := by
    rw [← real_QFTinv_layer_decomp w]
    exact iqft_wellTyped w hw
  cases hIQ2 with
  | seq h1 h2 => exact h2

/-! ### §5 — L4: the mapped bit-reversal involution. -/

/-- The double bit-reversal fixes every basis function on the first `w` bits. -/
theorem f_to_vec_applySwapsFrom_involutive (w : Nat) (f : Nat → Bool) :
    f_to_vec w (applySwapsFrom w 0 (applySwapsFrom w 0 f)) = f_to_vec w f := by
  unfold f_to_vec
  rw [funbool_to_nat_congr w (applySwapsFrom w 0 (applySwapsFrom w 0 f)) f
    (fun i hi => by
      rw [applySwapsFrom_apply w (applySwapsFrom w 0 f) i hi,
          applySwapsFrom_apply w f (w - 1 - i) (by omega),
          show w - 1 - (w - 1 - i) = i by omega])]

/-- The bit-reversal circuit is a matrix involution (dim `w`). -/
theorem br_br_eq_one (w : Nat) (hw : 0 < w) :
    uc_eval (bit_reversal_swaps w : BaseUCom w) * uc_eval (bit_reversal_swaps w : BaseUCom w)
      = 1 := by
  apply FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action
  intro f
  rw [Matrix.one_mul, Matrix.mul_assoc, bit_reversal_swaps_acts_on_f_to_vec w hw f,
      bit_reversal_swaps_acts_on_f_to_vec w hw (applySwapsFrom w 0 f)]
  exact f_to_vec_applySwapsFrom_involutive w f

/-- **L4 — the MAPPED bit-reversal involution** on the `w + T` frame: the identity-embedded
    bit-reversal on the top `w` wires squares to the identity. -/
theorem br_mapped_involution (w T : Nat) (hw : 0 < w) :
    uc_eval (map_qubits (fun q => q) (bit_reversal_swaps w) : BaseUCom (w + T))
        * uc_eval (map_qubits (fun q => q) (bit_reversal_swaps w) : BaseUCom (w + T)) = 1 := by
  apply FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action
  intro f
  rw [Matrix.one_mul, Matrix.mul_assoc, f_to_vec_kron_split w T f,
      uc_eval_control_register_circuit_kron_vec (bit_reversal_swaps w)
        (bit_reversal_swaps_well_typed w hw) (f_to_vec w f) (f_to_vec T (fun j => f (w + j))),
      uc_eval_control_register_circuit_kron_vec (bit_reversal_swaps w)
        (bit_reversal_swaps_well_typed w hw)
        (uc_eval (bit_reversal_swaps w : BaseUCom w) * f_to_vec w f)
        (f_to_vec T (fun j => f (w + j))),
      ← Matrix.mul_assoc, br_br_eq_one w hw, Matrix.one_mul, ← f_to_vec_kron_split w T f]

/-! ### §6 — L5: the wire-0 spectator drop at the `prob` level. -/

/-- **L5 — the wire-0 strip.**  For `s < 2^w`, measuring `s` on the `1 + w` record register of
    `|0⟩ ⊗ χ` is measuring `s` on the `w` record register of `χ` (the spectator top bit is `0`). -/
theorem prob_partial_meas_strip_wire0 (w T s : Nat) (hs : s < 2 ^ w)
    (χ : Matrix (Fin (2 ^ (w + T))) (Fin 1) ℂ) :
    prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (1 + w)) s)
        (kron_vec (basis_vector (2 ^ 1) 0) χ)
      = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ w) s) χ := by
  have hs' : s < 2 ^ (1 + w) :=
    lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdvd : (2 : Nat) ^ w ∣ 2 ^ (w + T) := pow_dvd_pow 2 (by omega)
  have hdvd' : (2 : Nat) ^ (1 + w) ∣ 2 ^ (1 + (w + T)) := pow_dvd_pow 2 (by omega)
  have hq2 : (2 : Nat) ^ (w + T) / 2 ^ w = 2 ^ T := by
    rw [Nat.pow_div (by omega) (by norm_num)]
    congr 1
    omega
  have hq3 : (2 : Nat) ^ (1 + (w + T)) / 2 ^ (1 + w) = 2 ^ T := by
    rw [Nat.pow_div (by omega) (by norm_num)]
    congr 1
    omega
  have hq : (2 : Nat) ^ (w + T) / 2 ^ w = 2 ^ (1 + (w + T)) / 2 ^ (1 + w) := hq2.trans hq3.symm
  rw [prob_partial_meas_basis_vector s hs' hdvd'
        (kron_vec (basis_vector (2 ^ 1) 0) χ),
      prob_partial_meas_basis_vector s hs hdvd χ]
  have hpt : ∀ y : Fin (2 ^ (w + T) / 2 ^ w),
      Complex.normSq ((kron_vec (basis_vector (2 ^ 1) 0) χ)
          (partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y)) 0)
        = Complex.normSq (χ (partial_meas_index hdvd ⟨s, hs⟩ y) 0) := by
    intro y
    have hyT : (y : Nat) < 2 ^ T := lt_of_lt_of_eq y.isLt hq2
    have hlt : s * 2 ^ T + (y : Nat) < 2 ^ (w + T) := by
      calc s * 2 ^ T + (y : Nat) < s * 2 ^ T + 2 ^ T := Nat.add_lt_add_left hyT _
        _ = (s + 1) * 2 ^ T := by ring
        _ ≤ 2 ^ w * 2 ^ T := Nat.mul_le_mul_right _ hs
        _ = 2 ^ (w + T) := (pow_add 2 w T).symm
    have hval : ((partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y)) : Nat)
        = s * 2 ^ T + (y : Nat) := by
      show s * (2 ^ (1 + (w + T)) / 2 ^ (1 + w)) + (y : Nat) = s * 2 ^ T + (y : Nat)
      rw [hq3]
    have hhigh : FormalRV.Framework.kron_vec_high (a := 1) (b := w + T)
        (partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y)) = ⟨0, by norm_num⟩ := by
      apply Fin.ext
      show ((partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y)) : Nat) / 2 ^ (w + T) = 0
      rw [hval]
      exact Nat.div_eq_of_lt hlt
    have hlow : FormalRV.Framework.kron_vec_low (a := 1) (b := w + T)
        (partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y))
          = partial_meas_index hdvd ⟨s, hs⟩ y := by
      apply Fin.ext
      show ((partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y)) : Nat) % 2 ^ (w + T)
          = s * (2 ^ (w + T) / 2 ^ w) + (y : Nat)
      rw [hval, Nat.mod_eq_of_lt hlt]
      exact congrArg (fun m => s * m + (y : Nat)) hq2.symm
    have hentry : (kron_vec (basis_vector (2 ^ 1) 0) χ)
        (partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y)) 0
          = χ (partial_meas_index hdvd ⟨s, hs⟩ y) 0 := by
      rw [FormalRV.Framework.kron_vec_apply, hhigh, hlow,
          FormalRV.Framework.basis_vector_apply_eq (2 ^ 1) 0 ⟨0, by norm_num⟩ 0 rfl, one_mul]
    rw [hentry]
  calc (∑ y' : Fin (2 ^ (1 + (w + T)) / 2 ^ (1 + w)),
        Complex.normSq ((kron_vec (basis_vector (2 ^ 1) 0) χ)
          (partial_meas_index hdvd' ⟨s, hs'⟩ y') 0))
      = ∑ y : Fin (2 ^ (w + T) / 2 ^ w),
          Complex.normSq ((kron_vec (basis_vector (2 ^ 1) 0) χ)
            (partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y)) 0) :=
        (Equiv.sum_comp (Fin.castOrderIso hq).toEquiv
          (fun y' => Complex.normSq ((kron_vec (basis_vector (2 ^ 1) 0) χ)
            (partial_meas_index hdvd' ⟨s, hs'⟩ y') 0))).symm
    _ = ∑ y : Fin (2 ^ (w + T) / 2 ^ w),
          Complex.normSq (χ (partial_meas_index hdvd ⟨s, hs⟩ y) 0) :=
        Finset.sum_congr rfl (fun y _ => hpt y)

/-! ### §7 — the base-1 countdown+prep STRIP to the base-0 frame. -/

/-- **L3 — the full wire-0 STRIP.**  The base-1 coherent countdown applied to the base-1 prep vector
    factors as `|0⟩ ⊗ (base-0 countdown · prepVec0)`: every stage (H-prep, pk-prep, countdown) is the
    `map (1+·)` of its base-0 analog, and `uc_eval_map_qubits_shift_kron_vec` (m := 1) strips the
    spectator wire `0` through all three. -/
theorem countdown_prepVec1_strip (w T : Nat) (hw : 0 < w) (pkCore : Nat → BaseUCom (1 + T))
    (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i)) (ψw : Matrix (Fin (2 ^ T)) (Fin 1) ℂ) :
    uc_eval (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w w)
        * prepVec1 w T pkCore ψw
      = kron_vec (basis_vector (2 ^ 1) 0)
          (uc_eval (map_qubits (fun q => 0 + q)
              (real_QFTinv_layer.countdown w w : BaseUCom w) : BaseUCom (w + T))
            * prepVec0 w T pkCore ψw) := by
  have h1d : 1 < 1 + (w + T) := by omega
  -- (a) H-prep bridge + well-typedness
  have hH : (uc_eval (coherentPrepH w : BaseUCom (1 + (w + T))) : Square (1 + (w + T)))
      = uc_eval (map_qubits (fun q => 1 + q)
          (coherentPrepH0 w : BaseUCom (w + T)) : BaseUCom (1 + (w + T))) := by
    rw [coherentPrepH_eq_fold]
    exact uc_eval_prepFoldU_shift h1d (fun j => BaseUCom.H j) (fun j => BaseUCom.H (1 + j))
      (fun k => by
        show (uc_eval (map_qubits (fun q => 1 + q)
            (BaseUCom.H k : BaseUCom (w + T)) : BaseUCom (1 + (w + T))) : Square (1 + (w + T)))
          = uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T)))
        rw [FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.map_qubits_H]) w
  have hwtH0 : UCom.WellTyped (w + T) (coherentPrepH0 w : BaseUCom (w + T)) :=
    wellTyped_prepFoldU _ (by omega) w
      (fun j hj => UCom.WellTyped.app1 (show j < w + T by omega))
  -- (b) pk-prep bridge + well-typedness
  have hstagePk : ∀ k, (uc_eval (map_qubits (fun q => 1 + q)
      (pkCoh0 w T pkCore k) : BaseUCom (1 + (w + T))) : Square (1 + (w + T)))
        = uc_eval (pkCoh w T pkCore k) := by
    intro k
    have hterm : (map_qubits (fun q => 1 + q)
        (pkCoh0 w T pkCore k) : BaseUCom (1 + (w + T))) = pkCoh w T pkCore k := by
      unfold pkCoh0 pkCoh
      exact map_qubits_comp_funext (fun q => 1 + q) (embCoh0 w k) (embCoh w T k)
        (fun j => by
          show 1 + embCoh0 w k j = embCoh w T k j
          unfold embCoh0 embCoh
          split_ifs <;> omega) (pkCore k)
    rw [hterm]
  have hPk : (uc_eval (prepFoldU (pkCoh w T pkCore) w) : Square (1 + (w + T)))
      = uc_eval (map_qubits (fun q => 1 + q)
          (coherentPrepPk0 w T pkCore w) : BaseUCom (1 + (w + T))) :=
    uc_eval_prepFoldU_shift h1d (pkCoh0 w T pkCore) (pkCoh w T pkCore) hstagePk w
  have hwtPk0 : UCom.WellTyped (w + T) (coherentPrepPk0 w T pkCore w) :=
    wellTyped_prepFoldU (pkCoh0 w T pkCore) (by omega) w
      (fun j hj =>
        wellTyped_map_qubits_of_bound (embCoh0 w j) (pkCore j) (hwt j)
          (fun n hn => by unfold embCoh0; split_ifs <;> omega)
          (fun m n hm hn he => by unfold embCoh0 at he; split_ifs at he <;> omega))
  -- (c) countdown bridge + well-typedness
  have hC1 : (uc_eval (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w w)
      : Square (1 + (w + T)))
        = uc_eval (map_qubits (fun q => 1 + q)
            (map_qubits (fun q => 0 + q)
              (real_QFTinv_layer.countdown w w : BaseUCom w) : BaseUCom (w + T))
          : BaseUCom (1 + (w + T))) := by
    rw [map_qubits_comp_funext (fun q => 1 + q) (fun q => 0 + q) (fun r => 1 + r)
      (fun q => by show 1 + (0 + q) = 1 + q; omega) (real_QFTinv_layer.countdown w w)]
    exact (uc_eval_map_qubits_countdown 1 w hw (by omega) w (le_refl w)).symm
  have hwtCd0 : UCom.WellTyped (w + T)
      (map_qubits (fun q => 0 + q)
        (real_QFTinv_layer.countdown w w : BaseUCom w) : BaseUCom (w + T)) :=
    wellTyped_map_qubits_of_bound (fun q => 0 + q) (real_QFTinv_layer.countdown w w)
      (countdown_wellTyped w hw) (fun n hn => by show 0 + n < w + T; omega)
      (fun m n hm hn he => by
        have h2 : 0 + m = 0 + n := he
        omega)
  -- assemble: strip the three stages through the wire-0 spectator
  unfold prepVec1 prepVec0
  rw [hH, uc_eval_map_qubits_shift_kron_vec (coherentPrepH0 w : BaseUCom (w + T)) hwtH0
        (basis_vector (2 ^ 1) 0) (kron_vec (basis_vector (2 ^ w) 0) ψw),
      hPk, uc_eval_map_qubits_shift_kron_vec (coherentPrepPk0 w T pkCore w) hwtPk0
        (basis_vector (2 ^ 1) 0) _,
      hC1, uc_eval_map_qubits_shift_kron_vec
        (map_qubits (fun q => 0 + q)
          (real_QFTinv_layer.countdown w w : BaseUCom w) : BaseUCom (w + T)) hwtCd0
        (basis_vector (2 ^ 1) 0) _]

/-! ### §8 — ★★★ THE HEADLINE: the recycled marginal = `prob_partial_meas` of the REAL IQFT. -/

/-- **★★★ STEP 8b — THE SINGLE-REGISTER IQFT BRIDGE.**  The fibre-summed diagonal record marginal of
    the RECYCLED faithful countdown on the fresh `|0⟩ ⊗ |0…0⟩ ⊗ ψ_w` input (the LHS of the closed
    STEP-8a corollary) equals `prob_partial_meas` of outcome `s` on the `w` record wires of the REAL
    circuit `IQFT w ∘ bit_reversal_swaps w` (identity-embedded on `w + T` wires) run on the base-0
    phase-kicked prep `prepVec0`.  NUMERICALLY LOCKED (`validate_8b.py`, worst 1.9e-15).

    PROOF: 8a moves to the coherent side; `bitFixed_zero_rhs` + `ptrace_diag_of_bitFixed0` +
    `lift_partial_meas_index` (L1) turn the marginal diagonals into full diagonals at the lifted
    slots; `coherentPrepInput_pure` (L2) + the DEN-iii Born bridge (REVERSED, at `m_dim = 2^(1+w)`)
    convert the fibre sum into `prob_partial_meas` of the base-1 coherent countdown run;
    `countdown_prepVec1_strip` (L3) strips the wire-0 spectator; `prob_partial_meas_strip_wire0`
    (L5) drops to the `w + T` frame; `uc_eval_map_qubits_IQFT_decomp` (base 0) +
    `br_mapped_involution` (L4) reconstruct the REAL `IQFT ∘ BR` circuit. -/
theorem recycled_marginal_eq_iqft_prob (w T : Nat) (hw : 0 < w)
    (pkCore : Nat → BaseUCom (1 + T)) (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i))
    (ψw : Matrix (Fin (2 ^ T)) (Fin 1) ℂ)
    (s : Nat) (hs : s < 2 ^ w) (h_dvd : 2 ^ w ∣ 2 ^ (w + T)) :
    (∑ y : Fin (2 ^ (w + T) / 2 ^ w),
        ((ptraceFirst 1 (w + T)
            (BaseCom.c_eval
              (recCountdownFaithful (dim := 1 + (w + T)) w angCanon recCanon (pkRec w T pkCore) w)
              (freshInput w T (ψw * ψw.conjTranspose))))
          (partial_meas_index h_dvd ⟨s, hs⟩ y) (partial_meas_index h_dvd ⟨s, hs⟩ y)).re)
      = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ w) s)
          (uc_eval (map_qubits (fun q => q) (FormalRV.SQIRPort.IQFT w) : BaseUCom (w + T))
            * (uc_eval (map_qubits (fun q => q)
                  (FormalRV.SQIRPort.bit_reversal_swaps w) : BaseUCom (w + T))
              * prepVec0 w T pkCore ψw)) := by
  have hs' : s < 2 ^ (1 + w) :=
    lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdvd' : (2 : Nat) ^ (1 + w) ∣ 2 ^ (1 + (w + T)) := pow_dvd_pow 2 (by omega)
  have hq2 : (2 : Nat) ^ (w + T) / 2 ^ w = 2 ^ T := by
    rw [Nat.pow_div (by omega) (by norm_num)]
    congr 1
    omega
  have hq3 : (2 : Nat) ^ (1 + (w + T)) / 2 ^ (1 + w) = 2 ^ T := by
    rw [Nat.pow_div (by omega) (by norm_num)]
    congr 1
    omega
  have hq : (2 : Nat) ^ (w + T) / 2 ^ w = 2 ^ (1 + (w + T)) / 2 ^ (1 + w) := hq2.trans hq3.symm
  have hR := bitFixed_zero_rhs w T pkCore (ψw * ψw.conjTranspose)
  -- STEP 1: the closed 8a record-marginal corollary (recycled side ⇒ coherent side)
  rw [recycled_record_marginal_eq w T pkCore hwt (ψw * ψw.conjTranspose) s hs h_dvd]
  -- STEP 2: coherent marginal fibre-sum = prob of the base-1 coherent countdown run
  have hstep2 : (∑ y : Fin (2 ^ (w + T) / 2 ^ w),
        ((ptraceFirst 1 (w + T)
            (BaseCom.c_eval
              (Com.embedU (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w w))
              (coherentPrepInput (pkCoh w T pkCore)
                (freshRecords w T (ψw * ψw.conjTranspose)))))
          (partial_meas_index h_dvd ⟨s, hs⟩ y) (partial_meas_index h_dvd ⟨s, hs⟩ y)).re)
      = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (1 + w)) s)
          (uc_eval (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w w)
            * prepVec1 w T pkCore ψw) := by
    calc (∑ y : Fin (2 ^ (w + T) / 2 ^ w),
          ((ptraceFirst 1 (w + T)
              (BaseCom.c_eval
                (Com.embedU (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w w))
                (coherentPrepInput (pkCoh w T pkCore)
                  (freshRecords w T (ψw * ψw.conjTranspose)))))
            (partial_meas_index h_dvd ⟨s, hs⟩ y) (partial_meas_index h_dvd ⟨s, hs⟩ y)).re)
        = ∑ y : Fin (2 ^ (w + T) / 2 ^ w),
            ((BaseCom.c_eval
                (Com.embedU (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w w))
                (prepVec1 w T pkCore ψw * (prepVec1 w T pkCore ψw).conjTranspose))
              (partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y))
              (partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y))).re :=
          Finset.sum_congr rfl (fun y _ => by
            rw [ptrace_diag_of_bitFixed0 _ hR (partial_meas_index h_dvd ⟨s, hs⟩ y),
                lift_partial_meas_index w T s hs h_dvd hdvd' hs' hq y,
                coherentPrepInput_pure w T pkCore ψw])
      _ = ∑ y' : Fin (2 ^ (1 + (w + T)) / 2 ^ (1 + w)),
            ((BaseCom.c_eval
                (Com.embedU (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w w))
                (prepVec1 w T pkCore ψw * (prepVec1 w T pkCore ψw).conjTranspose))
              (partial_meas_index hdvd' ⟨s, hs'⟩ y')
              (partial_meas_index hdvd' ⟨s, hs'⟩ y')).re :=
          Equiv.sum_comp (Fin.castOrderIso hq).toEquiv
            (fun y' => ((BaseCom.c_eval
                (Com.embedU (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w w))
                (prepVec1 w T pkCore ψw * (prepVec1 w T pkCore ψw).conjTranspose))
              (partial_meas_index hdvd' ⟨s, hs'⟩ y')
              (partial_meas_index hdvd' ⟨s, hs'⟩ y')).re)
      _ = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (1 + w)) s)
            (uc_eval (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w w)
              * prepVec1 w T pkCore ψw) :=
          (prob_partial_meas_eq_embed_density_diagonal
            (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w w)
            (prepVec1 w T pkCore ψw) s hs' hdvd').symm
  rw [hstep2]
  -- STEP 3+4: strip the wire-0 spectator (state level, then prob level)
  rw [countdown_prepVec1_strip w T hw pkCore hwt ψw,
      prob_partial_meas_strip_wire0 w T s hs _]
  -- STEP 5: identify the base-0 countdown and reconstruct the real IQFT ∘ BR circuit
  rw [uc_eval_map_qubits_countdown 0 w hw (by omega) w (le_refl w)]
  have hIQFTdecomp : (uc_eval (map_qubits (fun q => q)
      (FormalRV.SQIRPort.IQFT w) : BaseUCom (w + T)) : Square (w + T))
        = uc_eval (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (w + T) 0 w w)
          * uc_eval (map_qubits (fun q => q)
              (FormalRV.SQIRPort.bit_reversal_swaps w) : BaseUCom (w + T)) := by
    have hfun : (fun q : Nat => q) = fun r : Nat => 0 + r :=
      funext fun q => (Nat.zero_add q).symm
    rw [hfun]
    exact uc_eval_map_qubits_IQFT_decomp 0 w hw (by omega)
  rw [hIQFTdecomp, Matrix.mul_assoc,
      ← Matrix.mul_assoc
        (uc_eval (map_qubits (fun q => q)
          (FormalRV.SQIRPort.bit_reversal_swaps w) : BaseUCom (w + T)))
        (uc_eval (map_qubits (fun q => q)
          (FormalRV.SQIRPort.bit_reversal_swaps w) : BaseUCom (w + T)))
        (prepVec0 w T pkCore ψw),
      br_mapped_involution w T hw, Matrix.one_mul]

/-! ### §9 — Kernel-cleanliness gates. -/

#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.lift_partial_meas_index
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.proj0_outer
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.cast_col_apply
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.cast_outer_col
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.cast_col_zero
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.kron_vec_zero_merge_entry
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.cast_col_merge
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.freshRecords_pure
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.c_eval_coherentPrepPk_conj
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.coherentPrepInput_pure
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.map_qubits_comp_funext
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.coherentPrepH_eq_fold
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.uc_eval_prepFoldU_shift
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.wellTyped_prepFoldU
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.wellTyped_map_qubits_of_bound
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.countdown_wellTyped
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.f_to_vec_applySwapsFrom_involutive
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.br_br_eq_one
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.br_mapped_involution
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.prob_partial_meas_strip_wire0
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.countdown_prepVec1_strip
#verify_clean FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge.recycled_marginal_eq_iqft_prob

end FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge
