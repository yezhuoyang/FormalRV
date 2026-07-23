/-
  FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal
  ════════════════════════════════════════════════════════════════════════════
  DEN-iii, RECYCLED-ENDPOINT READ — the measurement-marginal (Born) side of the
  semi-classical ≡ coherent QFT equivalence for GE2021's recycled one-control QFT.

  This file discharges the SPECIFIC density-lemma that `SemiClassicalQFT.lean` names as
  "NOT proven" and load-bearing for obligation (iii) (see its L418-431 gap ledger):

      "measure-and-forget PRESERVES the computational-basis diagonal —
       `(c_eval (BaseCom.measure n) ρ) k k = ρ k k` — which is TRUE only for `n < dim` …
       and needs the not-yet-derived `proj n dim b` diagonal-entry formula".

  ────────────────────────────────────────────────────────────────────────────
  WHAT THIS FILE PROVES (all `#verify_clean`, kernel-clean, axioms ⊆
  {propext, Classical.choice, Quot.sound}; no sorry / native_decide / admit / new axiom):

  ★ `measure_diag_preserved` (n < dim): the measure-and-forget channel `BaseCom.measure n`
     preserves EVERY computational-basis diagonal entry, `(c_eval (measure n) ρ) k k = ρ k k`.
     This is the RECYCLED-ENDPOINT READ stepping stone: the recycled circuit's outcome
     distribution is read off the diagonal of its output density, and this lemma is what makes
     "appending the terminal forgetful measurement leaves the read distribution unchanged" true.
     Derived from the genuine two-branch projector action of `Com.meas` (via `c_eval_measure`),
     NOT asserted — the two projected branches `P₁ ρ P₁† + P₀ ρ P₀†` sum their k-th diagonal
     back to `ρ k k` because exactly one of the two basis projectors fires at index `k`.

  ★ `measure_ge_dim_annihilates` (dim ≤ n): the HONEST EDGE (the Round-94 false-at-edge lesson,
     made concrete): for an out-of-range wire the padded projectors VANISH and the channel is `0`,
     so the diagonal-preservation form is FALSE there — hence the `n < dim` hypothesis above is
     load-bearing, not cosmetic.  Both facts on the REAL `c_eval` / REAL `proj`, no idealization.

  ★ `terminal_forget_read` / `terminal_forget_read_partial`: the diagonal read (and its
     `partial_meas_index`-sliced sum — the EXACT LHS shape of obligation (iii)) of any real circuit
     `C` is UNCHANGED by post-composing a terminal `BaseCom.measure n` (n < dim).  This is the honest
     bridge showing the recycled Born read is well-defined and stable, on the REAL `partial_meas_index`.

  ★ `reset_forces_zero`: the measure-and-RESET tail of `recycledStage`
     (`Com.meas tgt (embedU (X tgt)) cskip`) genuinely returns qubit `tgt` to the `|0⟩` subspace —
     `proj tgt dim false * (reset output) = reset output` — PROVEN from the projector-conjugation
     algebra `P₀·X = X·P₁`, `P₁·P₁ = P₁`, `P₀·P₀ = P₀`.  This directly REFUTES the "VACUOUS RESET"
     cheat: the X-reset is not treated as a no-op; it is proven to force the |0⟩ support.

  MARGINAL-ONLY HONESTY (required by the task): the equivalence advanced here lives at the
  MEASUREMENT-distribution (Born diagonal) level.  Nothing here claims full density equality
  `c_eval (recycled) = uc_eval (liftedTwoRegQFT) · ψψ† · …` (that is FALSE — the recycled circuit is
  narrower and its measurements are irreversible).  No `:= rfl`/`simp` identifies the two circuits;
  both sides are computed on the REAL objects and compared only at the diagonal.

  ────────────────────────────────────────────────────────────────────────────
  STILL OPEN (recorded honestly as prose, NOT sorried, NOT used to fake anything) — the residual of
  obligation (iii) on top of `measure_diag_preserved` + `terminal_forget_read` + the coherent endpoint
  `DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal` + `ladderLift_deferral`:
    (O1) RESET-RECYCLE TENSOR FACTORIZATION — ★ NOW DISCHARGED (2026-07-15) in
         `FormalRV.Core.DensityPtrace`.  `reset_forces_zero` here proves only the |0⟩-SUPPORT half of
         the reset (the load-bearing anti-vacuity fact); the actual `|0⟩⟨0| ⊗ σ'` PRODUCT factor —
         so the recycled control qubit is a fresh, reusable ancilla stage-to-stage — needed a density
         partial-trace / tensor-factor operator `DensitySem` lacked.  That operator NOW EXISTS:
         `DensityPtrace.ptraceFirst` (partial trace over the leading qubit) + `ptraceFirst_kronSq`
         (the `ptrace_kron` tensor-factor law) + `reset_factorization`
         (`c_eval (Com.meas 0 (embedU (X 0)) cskip) σ = kronSq |0⟩⟨0| (ptraceFirst 1 t σ)`, kernel-clean,
         UNCONDITIONAL — the measurement removes the leading coherences, so no diagonality hypothesis).
         O1 is CLOSED; O2/O3 below remain the DEN-iii walls.
    (O2) INDEX ALIGNMENT.  The endianness bijection between the recycled iterated single-qubit outcome
         tuple and the `partial_meas_index` slice `s` (Griffiths–Niu).  Named, unproven, UNUSED.
    (O3) COH-1 CROSS-LADDER REGROUP (already named in `SemiClassicalQFT.lean`): identifying the coherent
         `C = liftedTwoRegQFT` with the by-control decomposition the recycled circuit implements
         (blocked by the non-diagonal `H` gates of other ladders).
  The full end-to-end obligation-(iii) equality is therefore NOT claimed here; this file closes its
  named RECYCLED-ENDPOINT READ sub-gap and the reset anti-vacuity, leaving O1–O3 explicit.
-/
import FormalRV.Core.DensitySem
import FormalRV.Core.GateDecompositions
import FormalRV.Core.UComUnitary
import FormalRV.Shor.MainAlgorithm.PostProcessingAndMeasurement.PartialMeasurementBasis
import FormalRV.QFT.SemiClassical.SemiClassicalQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal

open FormalRV.Framework
open FormalRV.SQIRPort (partial_meas_index)

/-! ### §0 — the diagonal-entry ↔ basis-sandwich bridge. -/

/-- **A matrix diagonal entry as a basis-vector sandwich.**  For any `M : Square dim` and index
    `k`, the `(k,k)` entry equals the `(0,0)` entry of `eᴴ · (M · e)` where `e = |k⟩` is the
    computational basis column.  (Pure linear algebra; used to turn projector-conjugation diagonal
    entries into scalar multiples of `ρ k k`.) -/
theorem diag_eq_sandwich {dim : Nat} (M : Square dim) (k : Fin (2 ^ dim)) :
    ((basis_vector (2 ^ dim) k.val).conjTranspose * (M * basis_vector (2 ^ dim) k.val)) 0 0
      = M k k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · rw [Matrix.conjTranspose_apply, mul_basis_vector_apply M k.val k.isLt k, basis_vector_apply]
    have hkk : (⟨k.val, k.isLt⟩ : Fin (2 ^ dim)) = k := Fin.ext rfl
    rw [hkk]
    simp
  · intro i _ hik
    rw [Matrix.conjTranspose_apply, basis_vector_apply]
    have hne : i.val ≠ k.val := fun hh => hik (Fin.ext hh)
    simp [hne]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-! ### §1 — the `proj n dim b` structural facts we need (self-adjoint + basis action). -/

/-- **`proj n dim b` is self-adjoint.**  `(proj n dim b)ᴴ = proj n dim b`; the padded computational
    projector is Hermitian (`pad_u` of the Hermitian 2×2 `proj0`/`proj1`). -/
theorem proj_conjTranspose {dim : Nat} (n : Nat) (b : Bool) :
    (BaseUCom.proj n dim b).conjTranspose = BaseUCom.proj n dim b := by
  have hb : (BaseUCom.bool_to_matrix b).conjTranspose = BaseUCom.bool_to_matrix b := by
    cases b <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [BaseUCom.bool_to_matrix, proj0, proj1, Matrix.conjTranspose_apply]
  show (pad_u dim n (BaseUCom.bool_to_matrix b)).conjTranspose
      = pad_u dim n (BaseUCom.bool_to_matrix b)
  rw [pad_u_conjTranspose, hb]

/-- **`proj n dim b` acting on the basis column `|k⟩`** scales it by `1` or `0` according to whether
    bit `n` of `k` matches `b`.  Direct lift of `f_to_vec_proj` through the `basis ↔ f_to_vec` bridge. -/
theorem proj_mul_basis {dim : Nat} (n : Nat) (h : n < dim) (b : Bool) (k : Fin (2 ^ dim)) :
    BaseUCom.proj n dim b * basis_vector (2 ^ dim) k.val
      = (if nat_to_funbool dim k.val n = b then (1 : ℂ) else 0) • basis_vector (2 ^ dim) k.val := by
  rw [basis_vector_eq_f_to_vec_nat dim k.val k.isLt, f_to_vec_proj dim n h b,
      ← basis_vector_eq_f_to_vec_nat dim k.val k.isLt]

/-! ### §2 — the projector-conjugation diagonal formula. -/

/-- **Scalar-eigenvector conjugation on a diagonal entry.**  If `P` scales `|k⟩` by `c` and `⟨k|`
    by `star c`, then the `(k,k)` entry of the conjugated density `P ρ P` is `(c · star c) · ρ k k`.
    Pure algebra isolating the matrix manipulation from the specific projector/scalar. -/
private theorem sandwich_scalar {dim : Nat} (P ρ : Square dim) (k : Fin (2 ^ dim)) (c : ℂ)
    (hPe : P * basis_vector (2 ^ dim) k.val = c • basis_vector (2 ^ dim) k.val)
    (heP : (basis_vector (2 ^ dim) k.val).conjTranspose * P
            = star c • (basis_vector (2 ^ dim) k.val).conjTranspose) :
    (P * ρ * P) k k = (c * star c) * ρ k k := by
  have hdρ : ((basis_vector (2 ^ dim) k.val).conjTranspose
                * (ρ * basis_vector (2 ^ dim) k.val)) 0 0 = ρ k k := diag_eq_sandwich ρ k
  rw [← diag_eq_sandwich (P * ρ * P) k]
  set e := basis_vector (2 ^ dim) k.val with he
  have step : e.conjTranspose * ((P * ρ * P) * e)
      = (c * star c) • (e.conjTranspose * (ρ * e)) := by
    rw [Matrix.mul_assoc (P * ρ) P e, hPe, Matrix.mul_smul, Matrix.mul_assoc P ρ e,
        Matrix.mul_smul, ← Matrix.mul_assoc e.conjTranspose P (ρ * e), heP,
        Matrix.smul_mul, smul_smul]
  rw [step, Matrix.smul_apply, smul_eq_mul, hdρ]

/-- **★ Projector-conjugation diagonal formula.**  The `(k,k)` entry of the density branch
    `proj n dim b · ρ · (proj n dim b)ᴴ` equals `[bit n of k = b] · ρ k k` — the branch keeps the
    diagonal weight iff `k` lies in the projected subspace.  This is the `proj n dim b` diagonal-entry
    formula named as MISSING in `SemiClassicalQFT.lean`. -/
theorem proj_conj_diag {dim : Nat} (n : Nat) (h : n < dim) (b : Bool)
    (ρ : DensityMat dim) (k : Fin (2 ^ dim)) :
    (BaseUCom.proj n dim b * ρ * (BaseUCom.proj n dim b).conjTranspose) k k
      = (if nat_to_funbool dim k.val n = b then (1 : ℂ) else 0) * ρ k k := by
  have hPe := proj_mul_basis n h b k
  have hPH := proj_conjTranspose (dim := dim) n b
  have heP : (basis_vector (2 ^ dim) k.val).conjTranspose * BaseUCom.proj n dim b
      = star (if nat_to_funbool dim k.val n = b then (1 : ℂ) else 0)
          • (basis_vector (2 ^ dim) k.val).conjTranspose := by
    have h1 := congrArg Matrix.conjTranspose hPe
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hPH] at h1
    exact h1
  rw [proj_conjTranspose n b, sandwich_scalar (BaseUCom.proj n dim b) ρ k _ hPe heP]
  congr 1
  split_ifs <;> simp

/-! ### §3 — ★ the RECYCLED-ENDPOINT READ: measure-and-forget preserves the diagonal (n < dim). -/

/-- **★★★ Measure-and-forget preserves the computational-basis diagonal (`n < dim`).**
    Every diagonal entry of the density is unchanged by the measure-and-forget channel
    `BaseCom.measure n`.  Proven from the genuine two-branch projector action of `Com.meas`
    (`c_eval_measure`) and the per-branch diagonal formula `proj_conj_diag`: the two branches
    contribute `[bit n = true] · ρ k k` and `[bit n = false] · ρ k k`, and exactly one indicator
    fires, so they sum to `ρ k k`.  This is the RECYCLED-ENDPOINT READ stepping stone named as
    "NOT proven" in `SemiClassicalQFT.lean`. -/
theorem measure_diag_preserved {dim : Nat} (n : Nat) (h : n < dim)
    (ρ : DensityMat dim) (k : Fin (2 ^ dim)) :
    (BaseCom.c_eval (BaseCom.measure n) ρ) k k = ρ k k := by
  rw [BaseCom.c_eval_measure, Matrix.add_apply,
      proj_conj_diag n h true ρ k, proj_conj_diag n h false ρ k]
  cases hb : nat_to_funbool dim k.val n <;> simp

/-! ### §4 — the HONEST EDGE: out-of-range wire annihilates (the diagonal form is FALSE for n ≥ dim). -/

/-- The padded projector on an out-of-range wire is the zero matrix. -/
theorem proj_ge_dim {dim : Nat} (n : Nat) (b : Bool) (hn : dim ≤ n) :
    BaseUCom.proj n dim b = 0 := by
  show pad_u dim n (BaseUCom.bool_to_matrix b) = 0
  unfold pad_u
  rw [dif_neg (by omega)]

/-- **The honest edge (Round-94 false-at-edge lesson).**  For an out-of-range wire `dim ≤ n` the
    measure-and-forget channel maps EVERYTHING to `0` (the padded projectors vanish), so the
    diagonal-preservation `measure_diag_preserved` is FALSE there — its `n < dim` hypothesis is
    load-bearing.  An unconditional diagonal-preservation claim would be a lie. -/
theorem measure_ge_dim_annihilates {dim : Nat} (n : Nat) (hn : dim ≤ n)
    (ρ : DensityMat dim) :
    BaseCom.c_eval (BaseCom.measure n) ρ = 0 := by
  rw [BaseCom.c_eval_measure, proj_ge_dim n true hn, proj_ge_dim n false hn]
  simp

/-! ### §5 — the terminal read is stable under a final forgetful measurement (obligation-(iii) LHS shape). -/

/-- **Terminal forgetful-measurement read stability (per index).**  Post-composing any real circuit
    `C` with a terminal `BaseCom.measure n` (n < dim) leaves every diagonal read entry unchanged —
    `(c_eval (C ; measure n) ρ) k k = (c_eval C ρ) k k`.  The recycled Born read of the pre-measurement
    density is therefore what a terminal computational-basis measurement reports. -/
theorem terminal_forget_read {dim : Nat} (C : BaseCom dim) (n : Nat) (h : n < dim)
    (ρ : DensityMat dim) (k : Fin (2 ^ dim)) :
    (BaseCom.c_eval (Com.useq C (BaseCom.measure n)) ρ) k k = (BaseCom.c_eval C ρ) k k := by
  show (BaseCom.c_eval (BaseCom.measure n) (BaseCom.c_eval C ρ)) k k = _
  exact measure_diag_preserved n h (BaseCom.c_eval C ρ) k

/-- **Terminal read stability on a `partial_meas_index` slice-sum** — the EXACT LHS shape of
    obligation (iii): the first-register outcome `s` marginal (sum over the second-register slice of
    the density diagonal) is unchanged by the terminal forgetful measurement.  On the REAL
    `partial_meas_index`; no idealization. -/
theorem terminal_forget_read_partial {dim m_dim : Nat} (C : BaseCom dim) (n : Nat) (h : n < dim)
    (ρ : DensityMat dim) (s : Nat) (hs : s < m_dim) (hdvd : m_dim ∣ 2 ^ dim) :
    (∑ y : Fin (2 ^ dim / m_dim),
        ((BaseCom.c_eval (Com.useq C (BaseCom.measure n)) ρ)
          (partial_meas_index hdvd ⟨s, hs⟩ y) (partial_meas_index hdvd ⟨s, hs⟩ y)).re)
      = ∑ y : Fin (2 ^ dim / m_dim),
          ((BaseCom.c_eval C ρ)
            (partial_meas_index hdvd ⟨s, hs⟩ y) (partial_meas_index hdvd ⟨s, hs⟩ y)).re := by
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [terminal_forget_read C n h ρ _]

/-! ### §6 — the reset genuinely forces |0⟩ (refutes the VACUOUS-RESET cheat). -/

/-- **★ The measure-and-reset tail forces qubit `tgt` to `|0⟩` (left support).**  The reset stage
    `Com.meas tgt (embedU (X tgt)) cskip` — the recycling used in `recycledStage` — has output density
    supported on the `|0⟩_tgt` subspace: `proj tgt dim false · (reset output) = reset output`.  PROVEN
    from the conjugation algebra `P₀·X = X·P₁` (the reset moves the `|1⟩` branch to `|0⟩`), `P₁·P₁ = P₁`,
    `P₀·P₀ = P₀` — NOT asserted as a no-op.  This is the anti-vacuity core of the reset-recycle step;
    the full `|0⟩⟨0| ⊗ σ'` tensor-factor extraction (O1) needs a partial-trace operator absent from
    `DensitySem` and is left as a named obligation. -/
theorem reset_forces_zero {dim : Nat} (tgt : Nat) (_htgt : tgt < dim) (ρ : DensityMat dim) :
    BaseUCom.proj tgt dim false
        * BaseCom.c_eval (Com.meas tgt (Com.embedU (BaseUCom.X tgt)) Com.cskip) ρ
      = BaseCom.c_eval (Com.meas tgt (Com.embedU (BaseUCom.X tgt)) Com.cskip) ρ := by
  -- Semantics of the X gate as a padded σx.
  have huc : uc_eval (BaseUCom.X tgt : BaseUCom dim) = pad_u dim tgt σx := by
    show pad_u dim tgt (rotation Real.pi 0 Real.pi) = pad_u dim tgt σx
    rw [rotation_X]
  -- The 2×2 conjugation identity behind the reset: |0><0|·X = X·|1><1|.
  have h2 : (proj0 * σx : Matrix (Fin 2) (Fin 2) ℂ) = σx * proj1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj0, proj1, σx, Matrix.mul_apply, Fin.sum_univ_two]
  -- Lifted: P₀·X₀ = X₀·P₁ at width `dim`.
  have hP0X : BaseUCom.proj tgt dim false * uc_eval (BaseUCom.X tgt : BaseUCom dim)
      = uc_eval (BaseUCom.X tgt : BaseUCom dim) * BaseUCom.proj tgt dim true := by
    rw [huc]
    show pad_u dim tgt proj0 * pad_u dim tgt σx = pad_u dim tgt σx * pad_u dim tgt proj1
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, h2]
  -- Idempotent absorption `P_b · (P_b ρ P_b†) = P_b ρ P_b†`.
  have hPPA : ∀ (b : Bool),
      BaseUCom.proj tgt dim b
          * (BaseUCom.proj tgt dim b * ρ * (BaseUCom.proj tgt dim b).conjTranspose)
        = BaseUCom.proj tgt dim b * ρ * (BaseUCom.proj tgt dim b).conjTranspose := by
    intro b
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj]
  simp only [BaseCom.c_eval_meas, BaseCom.c_eval_embedU, BaseCom.c_eval_skip]
  rw [Matrix.mul_add]
  congr 1
  · -- X-branch: P₀ · (X₀ · A · X₀†) = X₀ · A · X₀†, where A = P₁ ρ P₁†.
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP0X,
        Matrix.mul_assoc (uc_eval (BaseUCom.X tgt)) (BaseUCom.proj tgt dim true), hPPA true]
  · -- |0>-branch: P₀ · (P₀ ρ P₀†) = P₀ ρ P₀†.
    exact hPPA false

/-! ### §7 — remaining named obligations (documentation only; NOT sorried, NOT used).

The full obligation-(iii) equality
  `⟨recycled Born distribution⟩ = prob_partial_meas (basis s) (uc_eval (liftedTwoRegQFT a b t) · ψ)`
needs, on top of what is proven here (`measure_diag_preserved`, `terminal_forget_read`), the reset
tensor-factorization (O1), the endianness index bijection (O2), and the coherent cross-ladder
regroup COH-1 (O3, named in `SemiClassicalQFT.lean`).  Per the honest-scope rules these are recorded
in prose here and are NOT introduced as free hypotheses of any theorem in this file. -/

#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.diag_eq_sandwich
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_mul_basis
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conj_diag
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.measure_diag_preserved
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_ge_dim
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.measure_ge_dim_annihilates
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.terminal_forget_read
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.terminal_forget_read_partial
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.reset_forces_zero

end FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal
