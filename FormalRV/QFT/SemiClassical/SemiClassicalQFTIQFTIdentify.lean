/-
  FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify
  ════════════════════════════════════════════════════════════════════════════
  O3 (the SUBSTANTIVE QFT content — CLOSED for a single register): the faithful semi-classical
  inverse-QFT is identified with the REAL single-register IQFT at the Born marginal.

  ★★★ HEADLINE (PROVEN): `semiClassicalSingleRegIQFT_bornMarginal_holds (n) (hn : 0 < n)` closes
  `SemiClassicalSingleRegIQFTBornMarginal n` — the faithful semi-classical measure-and-feed-forward circuit
  `scIQFT n` has first-register Born marginal on `ψψ†` EQUAL to `prob_partial_meas (basis o)
  (IQFT_matrix n · ψ)`.  Unlike Track A (all-diagonal phase folds, where input = output), this is the
  NON-DIAGONAL `H`-gate content: the marginal genuinely TRANSFORMS (`IQFT_matrix` is the real
  inverse-DFT), and the equality is derived — no fiat, both sides on REAL objects.

  HOW (the proof arc, all `#verify_clean`):
  • DEFERRAL ENGINE — `proj_comm_ladder`/`proj_comm_countdown`: a computational projector `proj t n b`
    commutes past a whole later inverse-QFT ladder (`t ≠ target`), where `t` appears only as a DIAGONAL
    `controlled_Rz` control or — for that ladder's NON-DIAGONAL `H target` (`target ≠ t`) — on a DISJOINT
    wire (`proj_comm_H_disjoint`, via `pad_u_disjoint_comm`).  This is the genuine technical difference from
    Track A: here the projector must commute past the transforming `H`, not just diagonal gates.
  • DENSITY DEFERRAL TOOL — `measure_embedU_comm`: a measurement commutes past a later unitary it commutes
    with, at the density level.
  • THE `MeasFixed` INVARIANT + single-gate/stage deferral — `scCPhase_coherent_on_measfixed` /
    `scLadder_coherent` / `scStage_coherent`: each stage's `scCPhase j k` RE-MEASURES an already-measured
    higher control `j`; that re-measurement is idempotent EXACTLY because `j` is already measured
    (`MeasFixed j`), so the stage acts as the coherent `inverse_qft_phase_ladder`.  (The invariant is
    load-bearing — there is NO false "∀ρ per-stage diagonal equality"; it is conditional on `MeasFixed`.)
  • H2-FOLD — `h2fold`: the invariant-carrying induction assembles the stages; the freed `measure k` defers
    past the rest to leave the coherent diagonal (`measure_defers_countdown` + `measure_diag_preserved`).
  • BORN LANDING — the KEY DECOMPOSITION (bit-reversal COHERENTLY at the front, `real_QFTinv_layer_decomp`
    + `countdownUCom_eq_real`, dissolving STEP 4) + `prob_partial_meas_eq_embed_density_diagonal` +
    `iqft_correct` (`uc_eval (IQFT n) = IQFT_matrix n`).

  STRUCTURE OF THE REAL IQFT (`real_QFTinv_layer n = bit_reversal_swaps n ; countdown n`, where
  `countdown n = ⨟_{k=n-1..0} inverse_qft_phase_ladder n k`, and each
  `inverse_qft_phase_ladder n target = (⨟_{j=target+1..n-1} controlled_Rz j target …) ; H target`).
  After qubit `target` is Hadamard'd at the end of `ladder(target)`, every LATER ladder `ladder(target')`
  with `target' < target` uses `target` ONLY as a `controlled_Rz` CONTROL (its `H` is on `target' ≠ target`).

  HONEST SCOPE: single-register, fresh-ancilla, marginal-only, `0 < n`.  NOT the two-register
  `liftedTwoRegQFT` (STEP 3-5 — named open in §11), NOT recycling to one control (Track B).  No
  assumed-equivalence hypothesis; both sides computed on REAL objects (real `BaseCom` with real `Com.meas`
  measurements vs the real `IQFT_matrix`); no `:= rfl`/`simp` identifies the two circuits.
-/
import FormalRV.QFT.ControlledRzCommute
import FormalRV.QFT.IQFTCorrectness
import FormalRV.Core.GateDecompositions
import FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal
import FormalRV.QFT.SemiClassical.DenIIIBornBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify

open FormalRV.Framework
open FormalRV.SQIRPort (controlled_Rz controlled_Rz_acts_on_basis_correct matrix_eq_of_f_to_vec_action
  inverse_qft_phase_ladder IQFT_matrix bit_reversal_swaps real_QFTinv_layer
  countdown_zero countdown_succ real_QFTinv_layer_decomp IQFT iqft_correct)
open FormalRV.QFT.ControlledRzCommute (inverse_qft_phase_ladder_uc_eval_fold)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase semiClassical_measurement_deferral)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal (measure_diag_preserved)
open FormalRV.QFT.SemiClassical.DenIIIBornBridge (prob_partial_meas_eq_embed_density_diagonal)

/-! ### §1 — gate-level commutation: `proj t` defers past a later QFT gate. -/

/-- **`proj t` commutes with ANY `controlled_Rz` — no wire-disjointness needed.**  Both the computational
    projector `proj t dim b` and `controlled_Rz j t' θ` are DIAGONAL in the computational basis (each
    scales every `f_to_vec f` by a scalar), and scalars in `ℂ` commute.  This covers `t` appearing as the
    `controlled_Rz` control (`t = j`), target (`t = t'`), or neither. -/
theorem proj_comm_controlled_Rz {dim : Nat} (t j t' : Nat) (ht : t < dim) (hj : j < dim)
    (ht' : t' < dim) (hjt' : j ≠ t') (b : Bool) (θ : ℝ) :
    BaseUCom.proj t dim b * uc_eval (controlled_Rz j t' θ : BaseUCom dim)
      = uc_eval (controlled_Rz j t' θ : BaseUCom dim) * BaseUCom.proj t dim b := by
  apply matrix_eq_of_f_to_vec_action
  intro f
  rw [Matrix.mul_assoc, controlled_Rz_acts_on_basis_correct dim j t' hj ht' hjt' θ f,
      Matrix.mul_smul, f_to_vec_proj dim t ht b f,
      Matrix.mul_assoc, f_to_vec_proj dim t ht b f,
      Matrix.mul_smul, controlled_Rz_acts_on_basis_correct dim j t' hj ht' hjt' θ f,
      smul_smul, smul_smul, mul_comm]

/-- **`proj t` commutes with `H t'` on a DIFFERENT wire** (`t ≠ t'`).  `H` is non-diagonal, so this is a
    genuine disjoint-wire commutation (`pad_u_disjoint_comm`), NOT diagonality — the only place the
    `t ≠ target` hypothesis of `proj_comm_ladder` is load-bearing. -/
theorem proj_comm_H_disjoint {dim : Nat} (t t' : Nat) (ht : t < dim) (ht' : t' < dim) (htt' : t ≠ t')
    (b : Bool) :
    BaseUCom.proj t dim b * uc_eval (BaseUCom.H t' : BaseUCom dim)
      = uc_eval (BaseUCom.H t' : BaseUCom dim) * BaseUCom.proj t dim b := by
  show pad_u dim t (BaseUCom.bool_to_matrix b) * pad_u dim t' (rotation (Real.pi / 2) 0 Real.pi)
      = pad_u dim t' (rotation (Real.pi / 2) 0 Real.pi) * pad_u dim t (BaseUCom.bool_to_matrix b)
  exact pad_u_disjoint_comm dim t t' (BaseUCom.bool_to_matrix b) (rotation (Real.pi / 2) 0 Real.pi)
    ht ht' htt'

/-! ### §2 — `proj t` defers past the `controlled_Rz` ladder body (fold), and a whole ladder. -/

/-- **`proj t` commutes past a left-multiplying `controlled_Rz` fold** (the ladder body of controls
    `k ∈ js` onto `target`).  Induction reusing `proj_comm_controlled_Rz` per factor. -/
theorem proj_comm_crz_leftfold {dim : Nat} (t target : Nat) (ht : t < dim) (htarget : target < dim)
    (b : Bool) (ang : Nat → ℝ) (js : List Nat) (hjs : ∀ k ∈ js, k < dim ∧ k ≠ target) :
    BaseUCom.proj t dim b
        * (js.foldl (fun (M : Square dim) k => uc_eval (controlled_Rz k target (ang k)) * M) 1)
      = (js.foldl (fun (M : Square dim) k => uc_eval (controlled_Rz k target (ang k)) * M) 1)
        * BaseUCom.proj t dim b := by
  induction js using List.reverseRecOn with
  | nil => simp only [List.foldl_nil, Matrix.mul_one, Matrix.one_mul]
  | append_singleton l x ih =>
    have hx := hjs x (by simp)
    have hl := ih (fun k hk => hjs k (by simp [hk]))
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← Matrix.mul_assoc,
        proj_comm_controlled_Rz t x target ht hx.1 htarget hx.2 b (ang x),
        Matrix.mul_assoc, hl, ← Matrix.mul_assoc]

/-- **★★★ THE LOAD-BEARING LEMMA — `proj t` defers past a whole later ladder.**  For `t ≠ target`, the
    computational projector `proj t n b` commutes with `uc_eval (inverse_qft_phase_ladder n target)`.
    This is what lets the measurement of qubit `t` (taken after its own Hadamard) defer past every later
    inverse-QFT ladder `ladder(target)` with `target ≠ t` — where `t` appears only as a diagonal
    `controlled_Rz` control (commutes always) or not at all, and the ladder's `H target` is on the
    different wire `target ≠ t` (disjoint commute).  Glued via `inverse_qft_phase_ladder_uc_eval_fold`
    (`ladder = H target · controlled_Rz`-fold). -/
theorem proj_comm_ladder {n : Nat} (t target : Nat) (ht : t < n) (htarget : target < n)
    (htt : t ≠ target) (b : Bool) :
    BaseUCom.proj t n b * uc_eval (inverse_qft_phase_ladder n target : BaseUCom n)
      = uc_eval (inverse_qft_phase_ladder n target : BaseUCom n) * BaseUCom.proj t n b := by
  have hjs : ∀ k ∈ List.range' (target + 1) (n - (target + 1)),
      k < n ∧ k ≠ target := by
    intro k hk
    rw [List.mem_range'] at hk
    obtain ⟨i, hi, hk_eq⟩ := hk
    refine ⟨by omega, by omega⟩
  rw [inverse_qft_phase_ladder_uc_eval_fold n target, ← Matrix.mul_assoc,
      proj_comm_H_disjoint t target ht htarget htt b, Matrix.mul_assoc,
      proj_comm_crz_leftfold t target ht htarget b
        (fun k => -(Real.pi / (2 ^ (k - target) : ℝ))) (List.range' (target + 1) (n - (target + 1))) hjs,
      ← Matrix.mul_assoc]

/-! ### §3 — H1 ASSEMBLY: `proj t` defers past the WHOLE phase-ladder countdown. -/

/-- **The phase-ladder countdown** `⨟_{k'=k-1..0} inverse_qft_phase_ladder n k'`, definitionally the same
    recursion as `real_QFTinv_layer.countdown` (the coherent inverse-QFT's phase-ladder body, after the
    bit-reversal prefix). -/
noncomputable def countdownUCom (n : Nat) : Nat → BaseUCom n
  | 0 => BaseUCom.SKIP
  | k + 1 => UCom.seq (inverse_qft_phase_ladder n k) (countdownUCom n k)

/-- **★ H1 — `proj t` defers past the whole countdown of later ladders.**  For `k ≤ t`, every ladder in
    `countdownUCom n k` targets some `k' < k ≤ t` (hence `k' ≠ t`), so `proj t n b` commutes with the
    entire countdown.  In the inverse-QFT layer, the measurement of qubit `t` (after its Hadamard in
    `ladder(t)`) therefore defers past ALL later phase ladders — to the end of the layer, modulo the
    non-diagonal bit-reversal-SWAP prefix (STEP 4).  Induction folding `proj_comm_ladder`. -/
theorem proj_comm_countdown {n : Nat} (t : Nat) (ht : t < n) (b : Bool) :
    ∀ k, k ≤ t →
      BaseUCom.proj t n b * uc_eval (countdownUCom n k)
        = uc_eval (countdownUCom n k) * BaseUCom.proj t n b := by
  intro k
  induction k with
  | zero =>
    intro _
    have hskip : uc_eval (BaseUCom.SKIP : BaseUCom n) = 1 := by
      show pad_u n 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id (by omega)]
    show BaseUCom.proj t n b * uc_eval (BaseUCom.SKIP : BaseUCom n)
        = uc_eval (BaseUCom.SKIP : BaseUCom n) * BaseUCom.proj t n b
    rw [hskip, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    intro hk
    show BaseUCom.proj t n b
        * (uc_eval (countdownUCom n k) * uc_eval (inverse_qft_phase_ladder n k))
      = (uc_eval (countdownUCom n k) * uc_eval (inverse_qft_phase_ladder n k)) * BaseUCom.proj t n b
    rw [← Matrix.mul_assoc, ih (by omega), Matrix.mul_assoc,
        proj_comm_ladder t k ht (by omega) (by omega) b, ← Matrix.mul_assoc]

/-! ### §4 — H1-remainder: `countdownUCom` IS the real IQFT countdown. -/

/-- **H1-remainder (DONE).**  `countdownUCom n k` is definitionally the real `real_QFTinv_layer.countdown
    n k` — so `proj_comm_countdown` applies to the REAL inverse-QFT, not just the local copy.  Induction
    on the shared recursion via `countdown_zero` / `countdown_succ`. -/
theorem countdownUCom_eq_real (n : Nat) :
    ∀ k, countdownUCom n k = real_QFTinv_layer.countdown n k := by
  intro k
  induction k with
  | zero =>
    show BaseUCom.SKIP = real_QFTinv_layer.countdown n 0
    rw [countdown_zero]
  | succ k ih =>
    rw [countdown_succ]
    show UCom.seq (inverse_qft_phase_ladder n k) (countdownUCom n k)
        = UCom.seq (inverse_qft_phase_ladder n k) (real_QFTinv_layer.countdown n k)
    rw [ih]

/-! ### §5 — the DENSITY-LEVEL deferral tool: a measurement commutes past a later unitary. -/

/-- Conjugation move: if `U · P = P · U` then `U · (P ρ P†) · U† = P · (U ρ U†) · P†` (the diagonal-branch
    swap behind measurement deferral). -/
private theorem conj_move {N : Nat} (U P ρ : Matrix (Fin N) (Fin N) ℂ) (hUP : U * P = P * U) :
    U * (P * ρ * P.conjTranspose) * U.conjTranspose
      = P * (U * ρ * U.conjTranspose) * P.conjTranspose := by
  have h' : P.conjTranspose * U.conjTranspose = U.conjTranspose * P.conjTranspose := by
    have hcg := congrArg Matrix.conjTranspose hUP
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at hcg
  calc U * (P * ρ * P.conjTranspose) * U.conjTranspose
      = (U * P) * ρ * (P.conjTranspose * U.conjTranspose) := by simp only [Matrix.mul_assoc]
    _ = (P * U) * ρ * (U.conjTranspose * P.conjTranspose) := by rw [hUP, h']
    _ = P * (U * ρ * U.conjTranspose) * P.conjTranspose := by simp only [Matrix.mul_assoc]

/-- **★ THE DENSITY DEFERRAL TOOL — a forgetful measurement commutes past a later unitary.**  If the
    computational projector `proj k` commutes with `uc_eval U` (both branches `b`), then
    `c_eval (measure k ; embedU U) ρ = c_eval (embedU U ; measure k) ρ` — the measurement of qubit `k`
    can be deferred PAST the unitary `U` without changing the density.  This is the density-level engine
    that turns the operator commutations (`proj_comm_ladder`, `proj_comm_countdown`) into actual
    measurement deferral. -/
theorem measure_embedU_comm {dim : Nat} (k : Nat) (U : BaseUCom dim) (ρ : DensityMat dim)
    (hc0 : BaseUCom.proj k dim false * uc_eval U = uc_eval U * BaseUCom.proj k dim false)
    (hc1 : BaseUCom.proj k dim true * uc_eval U = uc_eval U * BaseUCom.proj k dim true) :
    BaseCom.c_eval (Com.useq (BaseCom.measure k) (Com.embedU U)) ρ
      = BaseCom.c_eval (Com.useq (Com.embedU U) (BaseCom.measure k)) ρ := by
  show uc_eval U * BaseCom.c_eval (BaseCom.measure k) ρ * (uc_eval U).conjTranspose
      = BaseCom.c_eval (BaseCom.measure k) (uc_eval U * ρ * (uc_eval U).conjTranspose)
  rw [BaseCom.c_eval_measure, BaseCom.c_eval_measure, Matrix.mul_add, Matrix.add_mul,
      conj_move (uc_eval U) (BaseUCom.proj k dim true) ρ hc1.symm,
      conj_move (uc_eval U) (BaseUCom.proj k dim false) ρ hc0.symm]

/-- **★ PER-QUBIT DEFERRAL — measure `k` defers past all later phase ladders.**  The measurement of qubit
    `k` (taken after its Hadamard) commutes past `uc_eval (countdownUCom n k)` — the entire product of the
    later ladders `ladder(k')`, `k' < k` — at the DENSITY level.  Composes the operator-level
    `proj_comm_countdown` with the density tool `measure_embedU_comm`.  This is the single-qubit deferral
    that the full countdown fold (H2-fold, still open) iterates. -/
theorem measure_defers_countdown {n : Nat} (k : Nat) (hk : k < n) (ρ : DensityMat n) :
    BaseCom.c_eval (Com.useq (BaseCom.measure k) (Com.embedU (countdownUCom n k))) ρ
      = BaseCom.c_eval (Com.useq (Com.embedU (countdownUCom n k)) (BaseCom.measure k)) ρ :=
  measure_embedU_comm k (countdownUCom n k) ρ
    (proj_comm_countdown k hk false k (le_refl k))
    (proj_comm_countdown k hk true k (le_refl k))

/-! ### §6 — H2: the FAITHFUL semi-classical single-register inverse-QFT circuit (definitions).

Each stage `scStage n k` is `(⨟_{j=k+1..n-1} scCPhase j k (-π/2^(j-k))) ; H k ; measure k` — the
Griffiths–Niu measure-and-feed-forward stage for target `k`: the classically-controlled phases into `k`
from the higher qubits (via `scCPhase`, whose per-gate deferral `semiClassical_measurement_deferral` is
exactly `controlled_Rz j k ; measure j`), the Hadamard, then the measurement of `k`.  Its coherent
counterpart is EXACTLY `inverse_qft_phase_ladder n k ; measure k`, so the fully-deferred circuit is
`real_QFTinv_layer`'s countdown — the faithfulness bar.  Reuses only `scCPhase`, `Com.embedU (H k)`,
`BaseCom.measure`; no new primitives.  The bit-reversal is placed COHERENTLY at the front (the KEY
DECOMPOSITION that dissolves STEP 4). -/

/-- One semi-classical ladder: classically-controlled phases into `k` from higher qubits, then `H k`. -/
noncomputable def scLadder (n k : Nat) : BaseCom n :=
  Com.useq
    ((List.range' (k + 1) (n - (k + 1))).foldl
      (fun c j => Com.useq c (scCPhase j k (-(Real.pi / (2 ^ (j - k) : ℝ))))) Com.cskip)
    (Com.embedU (BaseUCom.H k))

/-- One semi-classical stage: the ladder for `k`, then measure `k`. -/
noncomputable def scStage (n k : Nat) : BaseCom n :=
  Com.useq (scLadder n k) (BaseCom.measure k)

/-- The semi-classical phase-ladder countdown: stages for `k = n-1 … 0` (recursion mirroring
    `countdownUCom` / `real_QFTinv_layer.countdown`). -/
noncomputable def semiClassicalCountdown (n : Nat) : Nat → BaseCom n
  | 0 => Com.cskip
  | k + 1 => Com.useq (scStage n k) (semiClassicalCountdown n k)

/-- **The faithful semi-classical single-register inverse-QFT** — coherent bit-reversal SWAP cascade at
    the front, then the semi-classical phase-ladder countdown.  The candidate witness for
    `SemiClassicalSingleRegIQFTBornMarginal` once the countdown deferral (H2-fold) + Born landing (H3) are
    assembled. -/
noncomputable def scIQFT (n : Nat) : BaseCom n :=
  Com.useq (Com.embedU (bit_reversal_swaps n)) (semiClassicalCountdown n n)

/-! ### §7 — the `MeasFixed` invariant + the single-`scCPhase` deferral (why re-measurement is a no-op).

The crux subtlety of the H2-fold: at stage `k`, each `scCPhase j k` RE-MEASURES a higher control `j > k`
that is ALREADY measured (diagonal) by the earlier stages.  That re-measurement is idempotent EXACTLY
because `j` is already measured — captured by the invariant `MeasFixed j σ` (`σ` is unchanged by measuring
`j`).  Under it, `scCPhase j k` acts as the coherent `controlled_Rz j k`. -/

/-- `MeasFixed j σ`: the density `σ` is unchanged by measuring qubit `j` (qubit `j` is already measured /
    `σ` is diagonal on qubit `j`).  The induction invariant behind the H2-fold. -/
def MeasFixed {n : Nat} (j : Nat) (σ : DensityMat n) : Prop :=
  BaseCom.c_eval (BaseCom.measure j) σ = σ

/-- **Measure idempotence** (public re-proof of `SemiClassicalQFT`'s private `measure_idem`): measuring
    qubit `j` twice equals measuring once.  From projector idempotence/orthogonality. -/
theorem measure_idem {n : Nat} (j : Nat) (σ : DensityMat n) :
    BaseCom.c_eval (BaseCom.measure j) (BaseCom.c_eval (BaseCom.measure j) σ)
      = BaseCom.c_eval (BaseCom.measure j) σ := by
  have h1d : (BaseUCom.proj j n true).conjTranspose * (BaseUCom.proj j n true).conjTranspose
      = (BaseUCom.proj j n true).conjTranspose := by
    rw [← Matrix.conjTranspose_mul, BaseUCom.proj_mul_proj]
  have h0d : (BaseUCom.proj j n false).conjTranspose * (BaseUCom.proj j n false).conjTranspose
      = (BaseUCom.proj j n false).conjTranspose := by
    rw [← Matrix.conjTranspose_mul, BaseUCom.proj_mul_proj]
  have s11 : BaseUCom.proj j n true
        * (BaseUCom.proj j n true * σ * (BaseUCom.proj j n true).conjTranspose)
        * (BaseUCom.proj j n true).conjTranspose
      = BaseUCom.proj j n true * σ * (BaseUCom.proj j n true).conjTranspose := by
    have e : BaseUCom.proj j n true
          * (BaseUCom.proj j n true * σ * (BaseUCom.proj j n true).conjTranspose)
          * (BaseUCom.proj j n true).conjTranspose
        = (BaseUCom.proj j n true * BaseUCom.proj j n true) * σ
            * ((BaseUCom.proj j n true).conjTranspose * (BaseUCom.proj j n true).conjTranspose) := by
      simp only [Matrix.mul_assoc]
    rw [e, BaseUCom.proj_mul_proj, h1d]
  have s00 : BaseUCom.proj j n false
        * (BaseUCom.proj j n false * σ * (BaseUCom.proj j n false).conjTranspose)
        * (BaseUCom.proj j n false).conjTranspose
      = BaseUCom.proj j n false * σ * (BaseUCom.proj j n false).conjTranspose := by
    have e : BaseUCom.proj j n false
          * (BaseUCom.proj j n false * σ * (BaseUCom.proj j n false).conjTranspose)
          * (BaseUCom.proj j n false).conjTranspose
        = (BaseUCom.proj j n false * BaseUCom.proj j n false) * σ
            * ((BaseUCom.proj j n false).conjTranspose * (BaseUCom.proj j n false).conjTranspose) := by
      simp only [Matrix.mul_assoc]
    rw [e, BaseUCom.proj_mul_proj, h0d]
  have s10 : BaseUCom.proj j n true
        * (BaseUCom.proj j n false * σ * (BaseUCom.proj j n false).conjTranspose)
        * (BaseUCom.proj j n true).conjTranspose = 0 := by
    have e : BaseUCom.proj j n true
          * (BaseUCom.proj j n false * σ * (BaseUCom.proj j n false).conjTranspose)
          * (BaseUCom.proj j n true).conjTranspose
        = (BaseUCom.proj j n true * BaseUCom.proj j n false) * σ
            * ((BaseUCom.proj j n false).conjTranspose * (BaseUCom.proj j n true).conjTranspose) := by
      simp only [Matrix.mul_assoc]
    rw [e, BaseUCom.proj_mul_proj_ne j n true false (by decide)]
    simp only [Matrix.zero_mul]
  have s01 : BaseUCom.proj j n false
        * (BaseUCom.proj j n true * σ * (BaseUCom.proj j n true).conjTranspose)
        * (BaseUCom.proj j n false).conjTranspose = 0 := by
    have e : BaseUCom.proj j n false
          * (BaseUCom.proj j n true * σ * (BaseUCom.proj j n true).conjTranspose)
          * (BaseUCom.proj j n false).conjTranspose
        = (BaseUCom.proj j n false * BaseUCom.proj j n true) * σ
            * ((BaseUCom.proj j n true).conjTranspose * (BaseUCom.proj j n false).conjTranspose) := by
      simp only [Matrix.mul_assoc]
    rw [e, BaseUCom.proj_mul_proj_ne j n false true (by decide)]
    simp only [Matrix.zero_mul]
  simp only [BaseCom.c_eval_measure, Matrix.mul_add, Matrix.add_mul]
  rw [s11, s10, s01, s00]
  simp only [add_zero, zero_add]

/-- Any measured density is `MeasFixed` (direct from `measure_idem`). -/
theorem measFixed_of_measure {n : Nat} (j : Nat) (σ : DensityMat n) :
    MeasFixed j (BaseCom.c_eval (BaseCom.measure j) σ) := measure_idem j σ

/-- `MeasFixed j` is PRESERVED by conjugating with a unitary that commutes with `proj j`.  From the
    density deferral tool `measure_embedU_comm`. -/
theorem measFixed_conj {n : Nat} (j : Nat) (U : BaseUCom n) (σ : DensityMat n) (h : MeasFixed j σ)
    (hc0 : BaseUCom.proj j n false * uc_eval U = uc_eval U * BaseUCom.proj j n false)
    (hc1 : BaseUCom.proj j n true * uc_eval U = uc_eval U * BaseUCom.proj j n true) :
    MeasFixed j (BaseCom.c_eval (Com.embedU U) σ) := by
  unfold MeasFixed at h ⊢
  have key : BaseCom.c_eval (Com.embedU U) (BaseCom.c_eval (BaseCom.measure j) σ)
      = BaseCom.c_eval (BaseCom.measure j) (BaseCom.c_eval (Com.embedU U) σ) :=
    measure_embedU_comm j U σ hc0 hc1
  rw [h] at key
  exact key.symm

/-- **★ THE SINGLE-`scCPhase` DEFERRAL — re-measurement of an already-measured control is a no-op.**  If
    the control `j` is already measured (`MeasFixed j σ`), then the semi-classical `scCPhase j k θ`
    (measure `j`; feed-forward `Rz θ` on `k`) acts EXACTLY as the coherent `controlled_Rz j k θ` on `σ`.
    This is the load-bearing fact that lets the interleaved re-measurements be eliminated in the H2-fold:
    proven from the per-gate deferral `semiClassical_measurement_deferral` (`scCPhase = controlled_Rz ;
    measure j`) composed with `measFixed_conj` (the extra `measure j` is idempotent because `controlled_Rz`
    is diagonal on `j`, preserving `MeasFixed j`). -/
theorem scCPhase_coherent_on_measfixed {n : Nat} (j k : Nat) (hj : j < n) (hk : k < n) (hjk : j ≠ k)
    (θ : ℝ) (σ : DensityMat n) (h : MeasFixed j σ) :
    BaseCom.c_eval (scCPhase j k θ) σ = BaseCom.c_eval (Com.embedU (controlled_Rz j k θ)) σ := by
  rw [semiClassical_measurement_deferral θ hj hk hjk σ]
  show BaseCom.c_eval (BaseCom.measure j)
      (BaseCom.c_eval (Com.embedU (controlled_Rz j k θ)) σ)
    = BaseCom.c_eval (Com.embedU (controlled_Rz j k θ)) σ
  exact measFixed_conj j (controlled_Rz j k θ) σ h
    (proj_comm_controlled_Rz j j k hj hj hk hjk false θ)
    (proj_comm_controlled_Rz j j k hj hj hk hjk true θ)

/-! ### §8 — the SINGLE-STAGE deferral: one ladder acts coherently on the MeasFixed invariant. -/

/-- `MeasFixed x` is preserved through a `controlled_Rz`-fold (each factor is diagonal, commuting with
    `proj x`).  Fold induction on `measFixed_conj`. -/
theorem measFixed_fold_crz {n : Nat} (x k : Nat) (hx : x < n) (hk : k < n) (ang : Nat → ℝ)
    (js : List Nat) (hjs : ∀ j ∈ js, j < n ∧ j ≠ k) (σ : DensityMat n) (h : MeasFixed x σ) :
    MeasFixed x (BaseCom.c_eval
      (js.foldl (fun c j => Com.useq c (Com.embedU (controlled_Rz j k (ang j)))) Com.cskip) σ) := by
  induction js using List.reverseRecOn with
  | nil => exact h
  | append_singleton l y ih =>
    have hy := hjs y (by simp)
    have hl := ih (fun j hj => hjs j (by simp [hj]))
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact measFixed_conj x (controlled_Rz y k (ang y)) _ hl
      (proj_comm_controlled_Rz x y k hx hy.1 hk hy.2 false (ang y))
      (proj_comm_controlled_Rz x y k hx hy.1 hk hy.2 true (ang y))

/-- **The whole `scCPhase`-fold acts coherently under the MeasFixed invariant.**  If every control `j` in
    the ladder body is already measured (`MeasFixed j σ`), the fold of `scCPhase j k` has the same density
    action as the fold of coherent `controlled_Rz j k`.  Fold induction: each step uses
    `scCPhase_coherent_on_measfixed` (the control is still MeasFixed after the earlier coherent factors, by
    `measFixed_fold_crz`). -/
theorem scCPhase_fold_coherent {n : Nat} (k : Nat) (hk : k < n) (ang : Nat → ℝ) (js : List Nat)
    (hjs : ∀ j ∈ js, j < n ∧ j ≠ k) (σ : DensityMat n) (h : ∀ j ∈ js, MeasFixed j σ) :
    BaseCom.c_eval (js.foldl (fun c j => Com.useq c (scCPhase j k (ang j))) Com.cskip) σ
      = BaseCom.c_eval
          (js.foldl (fun c j => Com.useq c (Com.embedU (controlled_Rz j k (ang j)))) Com.cskip) σ := by
  induction js using List.reverseRecOn with
  | nil => rfl
  | append_singleton l y ih =>
    have hy := hjs y (by simp)
    have hl := ih (fun j hj => hjs j (by simp [hj])) (fun j hj => h j (by simp [hj]))
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
    show BaseCom.c_eval (scCPhase y k (ang y))
        (BaseCom.c_eval (l.foldl (fun c j => Com.useq c (scCPhase j k (ang j))) Com.cskip) σ)
      = BaseCom.c_eval (Com.embedU (controlled_Rz y k (ang y)))
        (BaseCom.c_eval
          (l.foldl (fun c j => Com.useq c (Com.embedU (controlled_Rz j k (ang j)))) Com.cskip) σ)
    rw [hl]
    exact scCPhase_coherent_on_measfixed y k hy.1 hk hy.2 (ang y) _
      (measFixed_fold_crz y k hy.1 hk ang l (fun j hj => hjs j (by simp [hj])) σ (h y (by simp)))

/-- The `controlled_Rz`-fold's density action is `M ρ M†` with `M` the left-multiplying matrix fold
    (the same fold appearing in `inverse_qft_phase_ladder_uc_eval_fold`).  Fold induction (embedU merge). -/
theorem c_eval_fold_crz_eq {n : Nat} (k : Nat) (ang : Nat → ℝ) (js : List Nat) (σ : DensityMat n) :
    BaseCom.c_eval
        (js.foldl (fun c j => Com.useq c (Com.embedU (controlled_Rz j k (ang j)))) Com.cskip) σ
      = (js.foldl (fun (M : Square n) j => uc_eval (controlled_Rz j k (ang j)) * M) 1) * σ
          * (js.foldl (fun (M : Square n) j => uc_eval (controlled_Rz j k (ang j)) * M) 1).conjTranspose := by
  induction js using List.reverseRecOn with
  | nil =>
    show σ = 1 * σ * (1 : Square n).conjTranspose
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  | append_singleton l y ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    show uc_eval (controlled_Rz y k (ang y))
        * BaseCom.c_eval
            (l.foldl (fun c j => Com.useq c (Com.embedU (controlled_Rz j k (ang j)))) Com.cskip) σ
        * (uc_eval (controlled_Rz y k (ang y))).conjTranspose
      = uc_eval (controlled_Rz y k (ang y))
          * (l.foldl (fun (M : Square n) j => uc_eval (controlled_Rz j k (ang j)) * M) 1) * σ
          * (uc_eval (controlled_Rz y k (ang y))
              * (l.foldl (fun (M : Square n) j => uc_eval (controlled_Rz j k (ang j)) * M) 1)).conjTranspose
    rw [ih, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- **★★ THE SINGLE-STAGE (LADDER) DEFERRAL.**  Under the invariant that every higher qubit `j > k` is
    already measured (`MeasFixed j σ`), one semi-classical ladder `scLadder n k` acts EXACTLY as the
    coherent `inverse_qft_phase_ladder n k`.  Composes `scCPhase_fold_coherent` (the fold's re-measurements
    are no-ops) + `c_eval_fold_crz_eq` (the `controlled_Rz` fold is `M ρ M†`) +
    `inverse_qft_phase_ladder_uc_eval_fold` (`ladder = H k · M`). -/
theorem scLadder_coherent {n : Nat} (k : Nat) (hk : k < n) (σ : DensityMat n)
    (h : ∀ j, k + 1 ≤ j → j < n → MeasFixed j σ) :
    BaseCom.c_eval (scLadder n k) σ = BaseCom.c_eval (Com.embedU (inverse_qft_phase_ladder n k)) σ := by
  have hjs : ∀ j ∈ List.range' (k + 1) (n - (k + 1)), j < n ∧ j ≠ k := by
    intro j hj; rw [List.mem_range'] at hj; obtain ⟨i, hi, hje⟩ := hj; exact ⟨by omega, by omega⟩
  have hmf : ∀ j ∈ List.range' (k + 1) (n - (k + 1)), MeasFixed j σ := by
    intro j hj; rw [List.mem_range'] at hj; obtain ⟨i, hi, hje⟩ := hj; exact h j (by omega) (by omega)
  simp only [scLadder, BaseCom.c_eval_useq]
  rw [scCPhase_fold_coherent k hk (fun j => -(Real.pi / (2 ^ (j - k) : ℝ)))
        (List.range' (k + 1) (n - (k + 1))) hjs σ hmf,
      c_eval_fold_crz_eq k (fun j => -(Real.pi / (2 ^ (j - k) : ℝ)))
        (List.range' (k + 1) (n - (k + 1))) σ,
      BaseCom.c_eval_embedU, BaseCom.c_eval_embedU,
      inverse_qft_phase_ladder_uc_eval_fold n k, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **★★ THE SINGLE-STAGE DEFERRAL (with measurement).**  Under the high-block-measured invariant, one
    semi-classical STAGE `scStage n k` (ladder then measure `k`) equals the coherent `inverse_qft_phase_
    ladder n k ; measure k`.  Direct from `scLadder_coherent`. -/
theorem scStage_coherent {n : Nat} (k : Nat) (hk : k < n) (σ : DensityMat n)
    (h : ∀ j, k + 1 ≤ j → j < n → MeasFixed j σ) :
    BaseCom.c_eval (scStage n k) σ
      = BaseCom.c_eval (Com.useq (Com.embedU (inverse_qft_phase_ladder n k)) (BaseCom.measure k)) σ := by
  show BaseCom.c_eval (BaseCom.measure k) (BaseCom.c_eval (scLadder n k) σ)
    = BaseCom.c_eval (BaseCom.measure k) (BaseCom.c_eval (Com.embedU (inverse_qft_phase_ladder n k)) σ)
  rw [scLadder_coherent k hk σ h]

/-! ### §9 — `MeasFixed` is preserved by measuring ANOTHER qubit (needed to carry the invariant past the
    per-stage `measure k`). -/

/-- Computational projectors on DIFFERENT wires commute (disjoint-wire; both diagonal). -/
theorem proj_comm_proj_ne {n : Nat} (j k : Nat) (hj : j < n) (hk : k < n) (hjk : j ≠ k) (a b : Bool) :
    BaseUCom.proj j n a * BaseUCom.proj k n b = BaseUCom.proj k n b * BaseUCom.proj j n a := by
  show pad_u n j (BaseUCom.bool_to_matrix a) * pad_u n k (BaseUCom.bool_to_matrix b)
      = pad_u n k (BaseUCom.bool_to_matrix b) * pad_u n j (BaseUCom.bool_to_matrix a)
  exact pad_u_disjoint_comm n j k (BaseUCom.bool_to_matrix a) (BaseUCom.bool_to_matrix b) hj hk hjk

/-- Measuring qubit `k ≠ j` PRESERVES `MeasFixed j` (the two measurements commute; `j` stays diagonal). -/
theorem measFixed_measure_other {n : Nat} (j k : Nat) (hj : j < n) (hk : k < n) (hjk : j ≠ k)
    (σ : DensityMat n) (h : MeasFixed j σ) :
    MeasFixed j (BaseCom.c_eval (BaseCom.measure k) σ) := by
  have swap : ∀ (a b : Bool),
      BaseUCom.proj j n a * (BaseUCom.proj k n b * σ * (BaseUCom.proj k n b).conjTranspose)
          * (BaseUCom.proj j n a).conjTranspose
        = BaseUCom.proj k n b * (BaseUCom.proj j n a * σ * (BaseUCom.proj j n a).conjTranspose)
          * (BaseUCom.proj k n b).conjTranspose := by
    intro a b
    have hc := proj_comm_proj_ne j k hj hk hjk a b
    have hc' : (BaseUCom.proj k n b).conjTranspose * (BaseUCom.proj j n a).conjTranspose
        = (BaseUCom.proj j n a).conjTranspose * (BaseUCom.proj k n b).conjTranspose := by
      rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hc]
    calc BaseUCom.proj j n a * (BaseUCom.proj k n b * σ * (BaseUCom.proj k n b).conjTranspose)
            * (BaseUCom.proj j n a).conjTranspose
        = (BaseUCom.proj j n a * BaseUCom.proj k n b) * σ
            * ((BaseUCom.proj k n b).conjTranspose * (BaseUCom.proj j n a).conjTranspose) := by
          simp only [Matrix.mul_assoc]
      _ = (BaseUCom.proj k n b * BaseUCom.proj j n a) * σ
            * ((BaseUCom.proj j n a).conjTranspose * (BaseUCom.proj k n b).conjTranspose) := by rw [hc, hc']
      _ = BaseUCom.proj k n b * (BaseUCom.proj j n a * σ * (BaseUCom.proj j n a).conjTranspose)
            * (BaseUCom.proj k n b).conjTranspose := by simp only [Matrix.mul_assoc]
  unfold MeasFixed at h ⊢
  have hcomm : BaseCom.c_eval (BaseCom.measure j) (BaseCom.c_eval (BaseCom.measure k) σ)
      = BaseCom.c_eval (BaseCom.measure k) (BaseCom.c_eval (BaseCom.measure j) σ) := by
    simp only [BaseCom.c_eval_measure, Matrix.mul_add, Matrix.add_mul]
    rw [swap true true, swap false true, swap true false, swap false false]
    abel
  rw [hcomm, h]

/-- **THE HEADLINE TARGET `Prop` (now PROVEN — see `semiClassicalSingleRegIQFT_bornMarginal_holds`).**  A
    faithful semi-classical single-register inverse-QFT `BaseCom n` whose first-register Born marginal on
    `ψψ†` equals the coherent IQFT marginal `prob_partial_meas (basis o) (IQFT_matrix n · ψ)`, for every
    outcome `o` and register split.  Existentially quantified over the circuit; the witness is `scIQFT n`. -/
def SemiClassicalSingleRegIQFTBornMarginal (n : Nat) : Prop :=
  ∃ scIQFT : BaseCom n,
    ∀ (m_dim : Nat) (ψ : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) (o : Nat) (ho : o < m_dim)
      (hdvd : m_dim ∣ 2 ^ n),
      (∑ y : Fin (2 ^ n / m_dim),
          ((BaseCom.c_eval scIQFT (ψ * ψ.conjTranspose))
            (FormalRV.SQIRPort.partial_meas_index hdvd ⟨o, ho⟩ y)
            (FormalRV.SQIRPort.partial_meas_index hdvd ⟨o, ho⟩ y)).re)
        = FormalRV.SQIRPort.prob_partial_meas (FormalRV.SQIRPort.basis_vector m_dim o)
            (IQFT_matrix n * ψ)

/-! ### §10 — THE H2-FOLD + BORN LANDING: closing the Prop. -/

/-- **★★★ THE H2-FOLD (invariant-carrying induction).**  For a density `σ` already measured on all qubits
    `≥ k` (`MeasFixed j σ`), the semi-classical `semiClassicalCountdown n k` and the coherent
    `embedU (countdownUCom n k)` produce the SAME computational-basis DIAGONAL.  The invariant is
    load-bearing: it is what makes each stage's `scCPhase j k` re-measurement of the already-measured
    higher control `j` a no-op (`scStage_coherent`); after the stage, `MeasFixed` is re-established on `≥ k`
    (`measFixed_conj` for the ladder, `measFixed_measure_other`/`measFixed_of_measure` for the new
    `measure k`), and the freed `measure k` defers past the rest (`measure_defers_countdown`) to leave the
    coherent diagonal (`measure_diag_preserved`).  Unlike Track A the marginal genuinely TRANSFORMS (the
    non-diagonal `H` gates) — this proves the interleaved measurements do not change the FINAL distribution,
    not that the input diagonal is preserved. -/
theorem h2fold_aux {n : Nat} (hn : 0 < n) (idx : Fin (2 ^ n)) :
    ∀ k, k ≤ n → ∀ (σ : DensityMat n),
      (∀ j, k ≤ j → j < n → MeasFixed j σ) →
      (BaseCom.c_eval (semiClassicalCountdown n k) σ) idx idx
        = (BaseCom.c_eval (Com.embedU (countdownUCom n k)) σ) idx idx := by
  intro k
  induction k with
  | zero =>
    intro _ σ _
    have hskip : uc_eval (BaseUCom.SKIP : BaseUCom n) = 1 := by
      show pad_u n 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id hn]
    show (BaseCom.c_eval Com.cskip σ) idx idx
        = (BaseCom.c_eval (Com.embedU (BaseUCom.SKIP : BaseUCom n)) σ) idx idx
    simp only [BaseCom.c_eval_skip, BaseCom.c_eval_embedU, hskip, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_one]
  | succ k ih =>
    intro hk σ hmf
    have hkn : k < n := by omega
    have hstage : BaseCom.c_eval (scStage n k) σ
        = BaseCom.c_eval (BaseCom.measure k)
            (BaseCom.c_eval (Com.embedU (inverse_qft_phase_ladder n k)) σ) :=
      scStage_coherent k hkn σ (fun j hj hjn => hmf j (by omega) hjn)
    have hτmf : ∀ j, k ≤ j → j < n →
        MeasFixed j (BaseCom.c_eval (BaseCom.measure k)
          (BaseCom.c_eval (Com.embedU (inverse_qft_phase_ladder n k)) σ)) := by
      intro j hjk hjn
      rcases Nat.eq_or_lt_of_le hjk with hjeq | hjgt
      · rw [← hjeq]
        exact measFixed_of_measure k _
      · have hYmf : MeasFixed j (BaseCom.c_eval (Com.embedU (inverse_qft_phase_ladder n k)) σ) :=
          measFixed_conj j (inverse_qft_phase_ladder n k) σ (hmf j (by omega) hjn)
            (proj_comm_ladder j k hjn hkn (by omega) false)
            (proj_comm_ladder j k hjn hkn (by omega) true)
        exact measFixed_measure_other j k hjn hkn (by omega) _ hYmf
    show (BaseCom.c_eval (semiClassicalCountdown n k) (BaseCom.c_eval (scStage n k) σ)) idx idx
        = (BaseCom.c_eval (Com.embedU (countdownUCom n (k + 1))) σ) idx idx
    rw [hstage, ih (by omega) _ hτmf,
        show BaseCom.c_eval (Com.embedU (countdownUCom n k))
              (BaseCom.c_eval (BaseCom.measure k)
                (BaseCom.c_eval (Com.embedU (inverse_qft_phase_ladder n k)) σ))
            = BaseCom.c_eval (BaseCom.measure k)
                (BaseCom.c_eval (Com.embedU (countdownUCom n k))
                  (BaseCom.c_eval (Com.embedU (inverse_qft_phase_ladder n k)) σ))
          from measure_defers_countdown k hkn _,
        measure_diag_preserved k hkn _ idx,
        show BaseCom.c_eval (Com.embedU (countdownUCom n k))
              (BaseCom.c_eval (Com.embedU (inverse_qft_phase_ladder n k)) σ)
            = BaseCom.c_eval (Com.embedU (countdownUCom n (k + 1))) σ
          from congrFun
            (BaseCom.c_equiv_useq_embedU_embedU (inverse_qft_phase_ladder n k) (countdownUCom n k)) σ]

/-- **★★ THE H2-FOLD (top level).**  The full semi-classical phase-ladder countdown and the coherent one
    have the SAME diagonal, for ANY input `σ` (the invariant is vacuous at `k = n`). -/
theorem h2fold {n : Nat} (hn : 0 < n) (σ : DensityMat n) (idx : Fin (2 ^ n)) :
    (BaseCom.c_eval (semiClassicalCountdown n n) σ) idx idx
      = (BaseCom.c_eval (Com.embedU (countdownUCom n n)) σ) idx idx :=
  h2fold_aux hn idx n (le_refl n) σ (fun _ hj hjn => absurd hjn (Nat.not_lt.mpr hj))

/-- **★★★ CLOSED — the single-register semi-classical inverse-QFT reproduces the coherent IQFT Born
    marginal.**  For `0 < n`, `scIQFT n` (the faithful semi-classical circuit) has first-register Born
    marginal on `ψψ†` EQUAL to `prob_partial_meas (basis o) (IQFT_matrix n · ψ)`, for every outcome `o` and
    register split.  Composes the H2-fold (`h2fold`), the KEY DECOMPOSITION (bit-reversal coherently at the
    front, `real_QFTinv_layer_decomp` + `countdownUCom_eq_real`, dissolving STEP 4), the Born bridge
    (`prob_partial_meas_eq_embed_density_diagonal`), and coherent IQFT correctness (`iqft_correct`).  This
    is the SUBSTANTIVE O3 payoff: the non-diagonal `H`-gate content, on the REAL objects, no fiat. -/
theorem semiClassicalSingleRegIQFT_bornMarginal_holds (n : Nat) (hn : 0 < n) :
    SemiClassicalSingleRegIQFTBornMarginal n := by
  refine ⟨scIQFT n, fun m_dim ψ o ho hdvd => ?_⟩
  have hdiag : ∀ idx : Fin (2 ^ n),
      (BaseCom.c_eval (scIQFT n) (ψ * ψ.conjTranspose)) idx idx
        = (BaseCom.c_eval (Com.embedU (IQFT n)) (ψ * ψ.conjTranspose)) idx idx := by
    intro idx
    have hmat : BaseCom.c_eval (Com.embedU (countdownUCom n n))
          (BaseCom.c_eval (Com.embedU (bit_reversal_swaps n)) (ψ * ψ.conjTranspose))
        = BaseCom.c_eval (Com.embedU (IQFT n)) (ψ * ψ.conjTranspose) := by
      calc BaseCom.c_eval (Com.embedU (countdownUCom n n))
              (BaseCom.c_eval (Com.embedU (bit_reversal_swaps n)) (ψ * ψ.conjTranspose))
          = BaseCom.c_eval (Com.embedU (UCom.seq (bit_reversal_swaps n) (countdownUCom n n)))
              (ψ * ψ.conjTranspose) :=
            congrFun (BaseCom.c_equiv_useq_embedU_embedU (bit_reversal_swaps n) (countdownUCom n n)) _
        _ = BaseCom.c_eval
              (Com.embedU (UCom.seq (bit_reversal_swaps n) (real_QFTinv_layer.countdown n n)))
              (ψ * ψ.conjTranspose) := by rw [countdownUCom_eq_real n n]
        _ = BaseCom.c_eval (Com.embedU (real_QFTinv_layer n)) (ψ * ψ.conjTranspose) := by
            rw [← real_QFTinv_layer_decomp n]
        _ = BaseCom.c_eval (Com.embedU (IQFT n)) (ψ * ψ.conjTranspose) := rfl
    show (BaseCom.c_eval (semiClassicalCountdown n n)
          (BaseCom.c_eval (Com.embedU (bit_reversal_swaps n)) (ψ * ψ.conjTranspose))) idx idx
        = (BaseCom.c_eval (Com.embedU (IQFT n)) (ψ * ψ.conjTranspose)) idx idx
    rw [h2fold hn (BaseCom.c_eval (Com.embedU (bit_reversal_swaps n)) (ψ * ψ.conjTranspose)) idx, hmat]
  calc (∑ y : Fin (2 ^ n / m_dim),
          ((BaseCom.c_eval (scIQFT n) (ψ * ψ.conjTranspose))
            (FormalRV.SQIRPort.partial_meas_index hdvd ⟨o, ho⟩ y)
            (FormalRV.SQIRPort.partial_meas_index hdvd ⟨o, ho⟩ y)).re)
      = ∑ y : Fin (2 ^ n / m_dim),
          ((BaseCom.c_eval (Com.embedU (IQFT n)) (ψ * ψ.conjTranspose))
            (FormalRV.SQIRPort.partial_meas_index hdvd ⟨o, ho⟩ y)
            (FormalRV.SQIRPort.partial_meas_index hdvd ⟨o, ho⟩ y)).re :=
        Finset.sum_congr rfl (fun y _ => by rw [hdiag])
    _ = FormalRV.SQIRPort.prob_partial_meas (FormalRV.SQIRPort.basis_vector m_dim o)
          (uc_eval (IQFT n) * ψ) :=
        (prob_partial_meas_eq_embed_density_diagonal (IQFT n) ψ o ho hdvd).symm
    _ = FormalRV.SQIRPort.prob_partial_meas (FormalRV.SQIRPort.basis_vector m_dim o)
          (IQFT_matrix n * ψ) := by rw [iqft_correct n hn]

/-! ### §11 — STATUS + remaining O3 arc (two-register lift only; NOT this file's scope).

★ CLOSED this round: `semiClassicalSingleRegIQFT_bornMarginal_holds` PROVES
`SemiClassicalSingleRegIQFTBornMarginal n` (for `0 < n`) — the single-register semi-classical inverse-QFT
`scIQFT n` reproduces the coherent `IQFT_matrix n` Born marginal.  This is the SUBSTANTIVE O3 payoff (the
non-diagonal `H`-gate content; the marginal genuinely transforms), assembled from: the operator DEFERRAL
ENGINE (`proj_comm_ladder`/`proj_comm_countdown`), the density deferral tool (`measure_embedU_comm`), the
`MeasFixed` invariant + single-gate/stage deferral (`scCPhase_coherent_on_measfixed`/`scStage_coherent` —
re-measurement of an already-measured control is a no-op), the H2-fold induction (`h2fold`), the KEY
DECOMPOSITION (bit-reversal coherently at front, dissolving STEP 4), and the Born landing
(`prob_partial_meas_eq_embed_density_diagonal` + `iqft_correct`).  No fiat; both sides on REAL objects.

HONEST SCOPE: single-register only, fresh-ancilla, marginal-only, `0 < n`.  REMAINING (NOT this file):
  (STEP 3-5) two-register lift — `twoRegQFT = IQFT ⊗ IQFT` via `uc_eval_twoRegQFT_kron`; the
  `bit_reversal_adapter` between registers; lift to the NAMED `liftedTwoRegQFT`.
  (Track B) recycling to one control qubit — needs `DensitySem` partial-trace + outcome-recording. -/

#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_controlled_Rz
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_H_disjoint
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_crz_leftfold
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_ladder
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_countdown
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.countdownUCom_eq_real
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.measure_embedU_comm
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.measure_defers_countdown
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.measure_idem
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.measFixed_conj
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.scCPhase_coherent_on_measfixed
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.scLadder_coherent
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.scStage_coherent
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.measFixed_measure_other
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.h2fold
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.semiClassicalSingleRegIQFT_bornMarginal_holds

end FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify
