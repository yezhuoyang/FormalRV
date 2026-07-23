/-
  FormalRV.Core.DensityPtrace
  ════════════════════════════════════════════════════════════════════════════
  O1 — DENSITY PARTIAL-TRACE over the FIRST `a` (MSB) qubits of a `Square (a+b)`.

  The `DensitySem` layer represents density matrices as flat `Square dim =
  Matrix (Fin (2^dim)) (Fin (2^dim)) ℂ`.  The tensor-factor split matching the
  repo's `kronSq` / `kron_vec` convention puts the FIRST `a` wires in the HIGH
  (MSB) block (`kron_vec_combine j k = j·2^b + k`).

  This file introduces:
    • `ptraceFirst a b ρ : Square b` — trace out the leading `a` qubits:
        `(ptraceFirst ρ) k l = ∑ h : Fin (2^a), ρ (combine h k) (combine h l)`.
    • Linearity (`_add`, `_smul`, `_zero`, `_sub`).
    • `ptraceFirst_kronSq : ptraceFirst (kronSq A B) = (Matrix.trace A) • B`
      — the tensor-factor law (the subsystem version of `ptrace_kron`).
    • `Matrix.trace (kronSq A B) = trace A * trace B`  (`trace_kronSq`).
    • RESET-FACTORIZATION: on a σ that is `|0⟩/|1⟩`-diagonal at the leading
      qubit, `measure 0 ; X-reset 0` yields `kronSq |0⟩⟨0| (ptraceFirst₁ σ)` —
      the leading qubit factors out as a clean `|0⟩⟨0|` product (the recycled-QFT
      reset-recycle composition the Griffiths–Niu semi-classical circuit needs).

  Standard construction — no research wall — kernel-clean.
-/
import FormalRV.Core.DensitySem
import FormalRV.Shor.ShiftBaseCom
import FormalRV.Verifier.ProofGate

namespace FormalRV.Core.DensityPtrace

open FormalRV.Framework
open FormalRV.Shor.ShiftBaseCom
open scoped Kronecker

/-! ## §1. The partial-trace over the leading `a` qubits. -/

/-- **Partial trace over the FIRST `a` (MSB) qubits.**  `ptraceFirst a b ρ : Square b` sums the
    diagonal blocks of `ρ : Square (a+b)` over the leading subsystem, following the repo's
    `kron_vec_combine h k = h·2^b + k` split (first `a` wires = HIGH bits). -/
noncomputable def ptraceFirst (a b : Nat) (ρ : Square (a + b)) : Square b :=
  fun k l => ∑ h : Fin (2 ^ a), ρ (kron_vec_combine h k) (kron_vec_combine h l)

@[simp] theorem ptraceFirst_apply (a b : Nat) (ρ : Square (a + b)) (k l : Fin (2 ^ b)) :
    ptraceFirst a b ρ k l = ∑ h : Fin (2 ^ a), ρ (kron_vec_combine h k) (kron_vec_combine h l) :=
  rfl

/-! ## §2. Linearity of the partial trace. -/

theorem ptraceFirst_add (a b : Nat) (ρ σ : Square (a + b)) :
    ptraceFirst a b (ρ + σ) = ptraceFirst a b ρ + ptraceFirst a b σ := by
  ext k l
  simp only [ptraceFirst_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]

theorem ptraceFirst_smul (a b : Nat) (c : ℂ) (ρ : Square (a + b)) :
    ptraceFirst a b (c • ρ) = c • ptraceFirst a b ρ := by
  ext k l
  simp only [ptraceFirst_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]

theorem ptraceFirst_zero (a b : Nat) :
    ptraceFirst a b (0 : Square (a + b)) = 0 := by
  ext k l
  simp only [ptraceFirst_apply, Matrix.zero_apply, Finset.sum_const_zero]

theorem ptraceFirst_sub (a b : Nat) (ρ σ : Square (a + b)) :
    ptraceFirst a b (ρ - σ) = ptraceFirst a b ρ - ptraceFirst a b σ := by
  ext k l
  simp only [ptraceFirst_apply, Matrix.sub_apply]
  rw [← Finset.sum_sub_distrib]

/-! ## §3. The tensor-factor law: `Matrix.trace` of a `kronSq`, and `ptraceFirst_kronSq`. -/

/-- **Trace of a Kronecker product factorizes.**  `trace (A ⊗ B) = trace A · trace B` on the repo's
    `kronSq` (reindexed kronecker), by summing over the `(high, low)` bijection of the diagonal. -/
theorem trace_kronSq {a b : Nat} (A : Square a) (B : Square b) :
    Matrix.trace (kronSq A B) = Matrix.trace A * Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag_apply, kronSq_apply]
  -- ∑ i, A (high i) (high i) * B (low i) (low i), reindex i ↔ (high, low) via kronEquiv
  have reindex : ∑ i : Fin (2 ^ (a + b)),
        A (kron_vec_high i) (kron_vec_high i) * B (kron_vec_low i) (kron_vec_low i)
      = ∑ p : Fin (2 ^ a) × Fin (2 ^ b),
          A (kron_vec_high (kron_vec_combine p.1 p.2)) (kron_vec_high (kron_vec_combine p.1 p.2))
            * B (kron_vec_low (kron_vec_combine p.1 p.2)) (kron_vec_low (kron_vec_combine p.1 p.2)) :=
    (Fintype.sum_equiv (kronEquiv a b) _ _ (fun _ => rfl)).symm
  rw [reindex]
  simp_rw [kron_vec_high_combine, kron_vec_low_combine]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

/-- **★ THE TENSOR-FACTOR LAW (`ptrace_kron` subsystem version).**  Tracing out the leading `a`
    qubits of a product state `kronSq A B` returns `(trace A) • B` — the trailing subsystem `B`
    scaled by the trace of the discarded factor.  For a density matrix `A` with `trace A = 1` this is
    just `B`.  Proof: `kronSq A B (combine h k) (combine h l) = A h h · B k l` (the `high` of a
    combine is `h`, the `low` is `k`/`l`), then `∑ h, A h h · B k l = trace A · B k l`. -/
theorem ptraceFirst_kronSq {a b : Nat} (A : Square a) (B : Square b) :
    ptraceFirst a b (kronSq A B) = Matrix.trace A • B := by
  ext k l
  simp only [ptraceFirst_apply, kronSq_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply]
  simp_rw [kron_vec_high_combine, kron_vec_low_combine]
  rw [← Finset.sum_mul]

/-! ## §4. Leading-qubit single-qubit gate/projector factorizes: `pad_u (1+t) 0 M = M ⊗ I`. -/

/-- **Leading-qubit single-qubit operator = `M ⊗ identity`.**  `pad_u (1+t) 0 M` acts as the `2×2`
    matrix `M` on the MSB (qubit 0) and identity on the remaining `t` wires.  Proved entrywise via
    the `pad_u_apply` formula at `n = 0, dim = 1+t` (`W = 2^t`, high-of-high block trivial since every
    index `< 2·2^t` has `i/2^t/2 = 0`).  Both `X 0` and `proj 0 (1+t) b` are instances. -/
theorem pad_u_zero_factor (t : Nat) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u (1 + t) 0 M = kronSq M (1 : Square t) := by
  ext i j
  rw [pad_u_apply (by omega) _ i j, kronSq_apply]
  have hbt : (1 : Square t) (kron_vec_low i) (kron_vec_low j)
      = (if (kron_vec_low i) = (kron_vec_low j) then (1:ℂ) else 0) := by
    simp [Matrix.one_apply]
  rw [hbt]
  have hW : 1 + t - 0 - 1 = t := by omega
  rw [hW]
  have hpow : (2 : Nat) ^ (1 + t) = 2 ^ t * 2 := by rw [pow_add, pow_one]; ring
  have hi2 : (i : Nat) / 2 ^ t < 2 := by
    apply Nat.div_lt_of_lt_mul; have hi := i.isLt; omega
  have hj2 : (j : Nat) / 2 ^ t < 2 := by
    apply Nat.div_lt_of_lt_mul; have hj := j.isLt; omega
  have hii : (i : Nat) / 2 ^ t / 2 = 0 := Nat.div_eq_of_lt hi2
  have hjj : (j : Nat) / 2 ^ t / 2 = 0 := Nat.div_eq_of_lt hj2
  rw [hii, hjj, if_pos rfl, one_mul]
  have hlow_eq : ((kron_vec_low i : Fin (2 ^ t)) = kron_vec_low j)
      ↔ (i : Nat) % 2 ^ t = (j : Nat) % 2 ^ t := by
    constructor
    · intro h; exact congrArg Fin.val h
    · intro h; exact Fin.ext h
  have hbiti : (bitAt ((i : Nat) / 2 ^ t)).val = (kron_vec_high i : Fin (2 ^ 1)).val := by
    simp only [bitAt, kron_vec_high]; rw [Nat.mod_eq_of_lt hi2]
  have hbitj : (bitAt ((j : Nat) / 2 ^ t)).val = (kron_vec_high j : Fin (2 ^ 1)).val := by
    simp only [bitAt, kron_vec_high]; rw [Nat.mod_eq_of_lt hj2]
  have hbmeq : M (bitAt ((i : Nat) / 2 ^ t)) (bitAt ((j : Nat) / 2 ^ t))
      = M (kron_vec_high i) (kron_vec_high j) := by
    congr 1
    · exact Fin.ext hbiti
    · exact Fin.ext hbitj
  rw [hbmeq]
  by_cases hlow : (i : Nat) % 2 ^ t = (j : Nat) % 2 ^ t
  · rw [if_pos hlow, if_pos ((hlow_eq).mpr hlow), mul_one]
  · rw [if_neg hlow, if_neg (fun h => hlow ((hlow_eq).mp h)), mul_zero]

/-- **Leading-qubit projector = single-qubit projector ⊗ identity.**  Instance of `pad_u_zero_factor`
    with `M = bool_to_matrix b`. -/
theorem proj_zero_factor (t : Nat) (b : Bool) :
    BaseUCom.proj 0 (1 + t) b = kronSq (BaseUCom.bool_to_matrix b) (1 : Square t) := by
  rw [BaseUCom.proj]; exact pad_u_zero_factor t (BaseUCom.bool_to_matrix b)

/-! ## §5. Entry lemma for `(A ⊗ I) · σ · (B ⊗ I)`, and the reset-factorization. -/

/-- **Entry of a leading-qubit conjugation.**  `(kronSq A 1 · σ · kronSq B 1) i j` collapses the
    two matrix-multiplication sums to a single `2 × 2` double sum over the leading qubit values:
    `∑_{p q : Fin 2} A (high i) p · σ (combine p (low i)) (combine q (low j)) · B q (high j)`.
    (The trailing identity forces the low index to be preserved.) -/
theorem kronSq_conj_apply (t : Nat) (A B : Square 1) (σ : Square (1 + t))
    (i j : Fin (2 ^ (1 + t))) :
    (kronSq A (1 : Square t) * σ * kronSq B (1 : Square t)) i j
      = ∑ p : Fin (2 ^ 1), ∑ q : Fin (2 ^ 1),
          A (kron_vec_high i) p * σ (kron_vec_combine p (kron_vec_low i))
              (kron_vec_combine q (kron_vec_low j)) * B q (kron_vec_high j) := by
  -- (M * σ * N) i j = ∑ a, (∑ c, M i c * σ c a) * N a j
  simp only [Matrix.mul_apply]
  -- reindex a ↔ (high a, low a); N a j = B (high a)(high j)·[low a = low j] kills low a = low j
  rw [← Equiv.sum_comp (kronEquiv 1 t)
      (fun a => (∑ c, (kronSq A (1 : Square t)) i c * σ c a) * (kronSq B (1 : Square t)) a j)]
  simp only [kronEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  -- outer sum over (q : Fin 2^1, low : Fin 2^t) of combine q low
  have key : ∀ q : Fin (2 ^ 1),
      (∑ lo : Fin (2 ^ t),
        (∑ c, (kronSq A (1 : Square t)) i c * σ c (kron_vec_combine q lo))
          * (kronSq B (1 : Square t)) (kron_vec_combine q lo) j)
      = (∑ c, (kronSq A (1 : Square t)) i c * σ c (kron_vec_combine q (kron_vec_low j)))
          * B q (kron_vec_high j) := by
    intro q
    rw [Finset.sum_eq_single (kron_vec_low j)]
    · rw [kronSq_apply, kron_vec_high_combine, kron_vec_low_combine]
      simp only [Matrix.one_apply_eq, mul_one]
    · intro lo _ hne
      rw [kronSq_apply, kron_vec_low_combine, Matrix.one_apply_ne hne, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun q _ => key q)]
  -- each inner ∑ c collapses: (A⊗1) i c = A (high i)(high c)·[low i = low c]
  have keyc : ∀ q : Fin (2 ^ 1),
      (∑ c, (kronSq A (1 : Square t)) i c * σ c (kron_vec_combine q (kron_vec_low j)))
      = ∑ p : Fin (2 ^ 1), A (kron_vec_high i) p
          * σ (kron_vec_combine p (kron_vec_low i)) (kron_vec_combine q (kron_vec_low j)) := by
    intro q
    rw [← Equiv.sum_comp (kronEquiv 1 t)
        (fun c => (kronSq A (1 : Square t)) i c * σ c (kron_vec_combine q (kron_vec_low j)))]
    simp only [kronEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_eq_single (kron_vec_low i)]
    · rw [kronSq_apply, kron_vec_high_combine, kron_vec_low_combine]
      simp only [Matrix.one_apply_eq, mul_one]
    · intro lo _ hne
      rw [kronSq_apply, kron_vec_low_combine]
      rw [Matrix.one_apply_ne (fun h => hne h.symm), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [keyc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_mul]

/-- **Two-level leading-qubit conjugation entry.**  `(kronSq A 1 · (kronSq C 1 · σ · kronSq D 1) ·
    kronSq B 1) i j` — the measurement-branch sandwich shape — collapses to a `2×2` quadruple sum by
    applying `kronSq_conj_apply` twice (outer with `A, B`; inner with `C, D`). -/
theorem kronSq_conj5_apply (t : Nat) (A B C D : Square 1) (σ : Square (1 + t))
    (i j : Fin (2 ^ (1 + t))) :
    (kronSq A (1 : Square t) * (kronSq C (1 : Square t) * σ * kronSq D (1 : Square t))
        * kronSq B (1 : Square t)) i j
      = ∑ p : Fin (2 ^ 1), ∑ q : Fin (2 ^ 1), ∑ r : Fin (2 ^ 1), ∑ s : Fin (2 ^ 1),
          A (kron_vec_high i) p * (C p r
            * σ (kron_vec_combine r (kron_vec_low i)) (kron_vec_combine s (kron_vec_low j))
            * D s q) * B q (kron_vec_high j) := by
  rw [kronSq_conj_apply]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _
  -- inner: (kronSq C 1 · σ · kronSq D 1) (combine p (low i)) (combine q (low j)) via kronSq_conj_apply
  rw [show (kronSq C (1 : Square t) * σ * kronSq D (1 : Square t))
        (kron_vec_combine p (kron_vec_low i)) (kron_vec_combine q (kron_vec_low j))
      = ∑ r : Fin (2 ^ 1), ∑ s : Fin (2 ^ 1),
          C (kron_vec_high (kron_vec_combine p (kron_vec_low i))) r
            * σ (kron_vec_combine r (kron_vec_low (kron_vec_combine p (kron_vec_low i))))
                (kron_vec_combine s (kron_vec_low (kron_vec_combine q (kron_vec_low j))))
            * D s (kron_vec_high (kron_vec_combine q (kron_vec_low j)))
      from kronSq_conj_apply t C D σ _ _]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  rw [kron_vec_high_combine, kron_vec_low_combine, kron_vec_high_combine, kron_vec_low_combine]

/-- Expand a sum over `Fin (2^1)` (= `Fin 2`) into its two summands. -/
theorem sum_two_pow_one {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ 1) → M) :
    ∑ p : Fin (2 ^ 1), f p = f 0 + f 1 := by
  show ∑ p : Fin 2, f p = _
  rw [Fin.sum_univ_two]

/-! ## §6. THE RESET-FACTORIZATION.

    The recycled-QFT reset gate `Com.meas 0 (X 0) cskip` — measure the leading qubit, flip it to
    `|0⟩` on outcome `1` (`X`-reset), do nothing on outcome `0` — returns the leading qubit to a
    clean `|0⟩⟨0|` PRODUCT factor tensored with the reduced state on the remaining `t` wires. -/

set_option maxHeartbeats 2000000 in
/-- **★★ RESET-FACTORIZATION (the recycled reset-recycle composition, DensitySem-level).**
    `c_eval (Com.meas 0 (Com.embedU (X 0)) Com.cskip) σ = kronSq |0⟩⟨0| (ptraceFirst 1 t σ)` for
    ANY `σ : Square (1+t)`.  Measuring the leading qubit and `X`-resetting it to `|0⟩` erases its
    coherences (measurement) and re-prepares `|0⟩`, so the leading qubit factors out as `proj0` and
    the trailing `t` wires carry the reduced density `ptraceFirst 1 t σ` (the sum over both measured
    outcomes = the partial trace).  UNCONDITIONAL — no diagonality hypothesis needed, because the
    measurement itself removes the leading-qubit off-diagonal blocks.  This is exactly the
    "measure control + X-reset returns qubit 0 to a clean |0⟩ product factor" step DEN-iii's
    RESET-RECYCLE COMPOSITION obligation named as needing a density partial-trace operator. -/
theorem reset_factorization (t : Nat) (σ : Square (1 + t)) :
    BaseCom.c_eval (Com.meas 0 (Com.embedU (Framework.BaseUCom.X 0)) Com.cskip) σ
      = kronSq proj0 (ptraceFirst 1 t σ) := by
  -- unfold the density action of the reset gate
  show BaseCom.c_eval (Com.embedU (Framework.BaseUCom.X 0))
        (BaseUCom.proj 0 (1 + t) true * σ * (BaseUCom.proj 0 (1 + t) true).conjTranspose)
      + BaseCom.c_eval Com.cskip
          (BaseUCom.proj 0 (1 + t) false * σ * (BaseUCom.proj 0 (1 + t) false).conjTranspose)
      = _
  rw [BaseCom.c_eval_embedU, BaseCom.c_eval_skip]
  -- 2×2 hermiticity facts
  have hσxH : (σx : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = σx := by
    ext a c; fin_cases a <;> fin_cases c <;> simp [σx, Matrix.conjTranspose_apply]
  have hp0H : (proj0 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = proj0 := by
    ext a c; fin_cases a <;> fin_cases c <;> simp [proj0, Matrix.conjTranspose_apply]
  have hp1H : (proj1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = proj1 := by
    ext a c; fin_cases a <;> fin_cases c <;> simp [proj1, Matrix.conjTranspose_apply]
  -- X 0 = pad_u (1+t) 0 σx, and factor the projectors
  have hX : uc_eval (Framework.BaseUCom.X 0 : Framework.BaseUCom (1 + t)) = kronSq σx (1 : Square t) := by
    show ueval_r (1 + t) 0 Framework.BaseUCom.U_X = _
    simp only [Framework.BaseUCom.U_X, ueval_r]
    rw [rotation_X, pad_u_zero_factor]
  have hXH : (uc_eval (Framework.BaseUCom.X 0 : Framework.BaseUCom (1 + t))).conjTranspose
      = kronSq σx (1 : Square t) := by
    rw [hX, kronSq_conjTranspose, hσxH, Matrix.conjTranspose_one]
  have hp1 : BaseUCom.proj 0 (1 + t) true = kronSq proj1 (1 : Square t) := by
    rw [proj_zero_factor]; rfl
  have hp0 : BaseUCom.proj 0 (1 + t) false = kronSq proj0 (1 : Square t) := by
    rw [proj_zero_factor]; rfl
  -- rewrite projectors/gate; collapse the inner conjTranspose of the substituted kronSq factors
  simp only [hp1, hp0, hX, hXH, kronSq_conjTranspose, hσxH, hp1H, hp0H,
    Matrix.conjTranspose_one]
  -- entrywise: term1 (X-branch, 5-fold conjugation), term0 (proj0 conjugation)
  ext i j
  rw [Matrix.add_apply, kronSq_conj5_apply, kronSq_conj_apply, kronSq_apply, ptraceFirst_apply]
  -- expand the Fin (2^1) sums (both leading indices range over {0, 1})
  simp only [sum_two_pow_one]
  -- case on the two leading bits (high i, high j) ∈ {0, 1}, then evaluate σx/proj0/proj1 literals
  generalize hHi : kron_vec_high i = hi
  generalize hHj : kron_vec_high j = hj
  fin_cases hi <;> fin_cases hj <;>
    simp only [σx, proj0, proj1, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.of_apply, Matrix.head_fin_const, Fin.isValue] <;>
    ring

/-! ## §7. Kernel-cleanliness gates. -/

#verify_clean FormalRV.Core.DensityPtrace.ptraceFirst_add
#verify_clean FormalRV.Core.DensityPtrace.ptraceFirst_smul
#verify_clean FormalRV.Core.DensityPtrace.ptraceFirst_zero
#verify_clean FormalRV.Core.DensityPtrace.ptraceFirst_sub
#verify_clean FormalRV.Core.DensityPtrace.trace_kronSq
#verify_clean FormalRV.Core.DensityPtrace.ptraceFirst_kronSq
#verify_clean FormalRV.Core.DensityPtrace.pad_u_zero_factor
#verify_clean FormalRV.Core.DensityPtrace.proj_zero_factor
#verify_clean FormalRV.Core.DensityPtrace.kronSq_conj_apply
#verify_clean FormalRV.Core.DensityPtrace.kronSq_conj5_apply
#verify_clean FormalRV.Core.DensityPtrace.sum_two_pow_one
#verify_clean FormalRV.Core.DensityPtrace.reset_factorization
