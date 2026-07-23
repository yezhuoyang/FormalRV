/-
  FormalRV.QFT.SemiClassical.SemiClassicalQFT
  ════════════════════════════════════════════════════════════════════════════
  D1 — the RECYCLED / semi-classical QFT-measurement circuit (Griffiths–Niu), the qubit-count linchpin
  of GE2021's real circuit.  The success chain runs the COHERENT `liftedTwoRegQFT` on the full
  `(a+b)`-qubit exponent register; GE2021 instead RECYCLES it to ONE control qubit with
  measure-and-classically-controlled phase rotations.  This file builds that as a GENUINE reduced-width
  `BaseCom` with REAL measurement (`Com.meas`), and states the equivalence obstacle (D2) precisely.

  ────────────────────────────────────────────────────────────────────────────
  WHAT THIS FILE ESTABLISHES (D1):
    • `scCPhase ctrl tgt θ = Com.meas ctrl (embedU (Rz θ tgt)) cskip` — the semi-classical replacement for
      the coherent `controlled_Rz ctrl tgt θ`: MEASURE the control, then CLASSICALLY-CONTROLLED `Rz θ` on the
      target (feed-forward).  `scCPhase_c_eval` unfolds its density action to the genuine two-branch
      measurement `c_eval(embedU (Rz θ tgt))(p₁ ρ p₁†) + p₀ ρ p₀†` — real projectors, NOT a no-op.
    • `recycledIterMeas` — the `nStages`-stage iterative measurement circuit reusing ONE control qubit
      (qubit `0`), a `BaseCom (1 + t)`, well-typed.
    • `recycled_width_lt_coherent` — the WIDTH PAYOFF: `1 + t < (a + b) + t` whenever `2 ≤ a + b`, i.e. the
      recycled circuit is provably NARROWER than the coherent `liftedTwoRegQFT a b t`.

  D2-CORE (PROVEN): `semiClassical_measurement_deferral` — the DENSITY-LEVEL Griffiths–Niu
  measurement-deferral, with the SPECIFIC `controlled_Rz` witness:
     `c_eval (scCPhase ctrl tgt θ) = c_eval (embedU (controlled_Rz ctrl tgt θ) ; measure ctrl)`,
  proven from the diagonality of `controlled_Rz` (control-`1` block = `Rz` on target; control-`0` block =
  identity).  NOT a `coherent = semiclassical` hypothesis, NOT a fiat identification.

  REMAINING (un-discharged, stated precisely below): (i) lift over the ladder (`SemiClassicalQFT_obl_ladderLift`,
  a formal Prop); (ii) QFT-angle instantiation; (iii) recycled Born distribution = coherent `prob_partial_meas`
  (the full equivalence); (iv) success-transfer of `≥1/16` to the recycled width (gated on (iii)).  The width
  payoff `recycled_width_lt_coherent` does NOT transfer success until (iii)+(iv).
-/
import FormalRV.Core.DensitySem
import FormalRV.Core.GateDecompositions
import FormalRV.QPE.ControlledGates
import FormalRV.Resource.BaseComResourceVector
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.SemiClassical.SemiClassicalQFT

open FormalRV.Framework
open FormalRV.Resource (BaseComWellTyped)
open FormalRV.SQIRPort (controlled_Rz controlled_Rz_acts_on_basis_correct)

/-! ### D1a — the semi-classical classically-controlled phase (real measure-and-feedforward). -/

/-- **The semi-classical replacement for `controlled_Rz ctrl tgt θ`.**  Measure the control qubit; on
    outcome `1` apply `Rz θ` to the target (feed-forward), on outcome `0` do nothing.  A genuine
    `Com.meas` (density measurement), NOT a coherent 2-qubit gate. -/
noncomputable def scCPhase {dim : Nat} (ctrl tgt : Nat) (θ : ℝ) : BaseCom dim :=
  Com.meas ctrl (Com.embedU (BaseUCom.Rz θ tgt)) Com.cskip

/-- **The genuine measurement action of `scCPhase`** — the two projected branches are applied
    (`p₁ = BaseUCom.proj ctrl dim true`, `p₀ = BaseUCom.proj ctrl dim false`), with `Rz θ` fed forward on the `|1⟩` branch and
    identity on the `|0⟩` branch.  Shows the measurement is REAL (projectors present), not a no-op. -/
theorem scCPhase_c_eval {dim : Nat} (ctrl tgt : Nat) (θ : ℝ)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    BaseCom.c_eval (scCPhase (dim := dim) ctrl tgt θ) ρ
      = BaseCom.c_eval (Com.embedU (BaseUCom.Rz θ tgt))
            (BaseUCom.proj ctrl dim true * ρ * (BaseUCom.proj ctrl dim true).conjTranspose)
        + (BaseUCom.proj ctrl dim false * ρ * (BaseUCom.proj ctrl dim false).conjTranspose) := by
  unfold scCPhase
  simp only [BaseCom.c_eval]

/-- `scCPhase` is well-typed at `dim` when both wires are in range. -/
theorem scCPhase_wellTyped {dim : Nat} (ctrl tgt : Nat) (θ : ℝ)
    (hc : ctrl < dim) (ht : tgt < dim) :
    BaseComWellTyped (scCPhase (dim := dim) ctrl tgt θ) := by
  refine ⟨hc, ?_, trivial⟩
  exact UCom.WellTyped.app1 ht

/-! ### D1b — the recycled iterative measurement circuit (ONE control qubit, width `1 + t`). -/

/-- **One recycled QFT-measurement stage** on the single control qubit `0` of a `1 + t` register: Hadamard
    the control, feed-forward a classically-controlled phase onto wire `tgt`, then measure-and-reset the
    control (`Com.meas 0 (X 0) cskip` = recycle to `|0⟩`).  Reuses qubit `0` across stages — the recycling. -/
noncomputable def recycledStage (t : Nat) (θ : ℝ) (tgt : Nat) : BaseCom (1 + t) :=
  Com.useq (Com.embedU (BaseUCom.H 0))
    (Com.useq (scCPhase 0 tgt θ)
      (Com.meas 0 (Com.embedU (BaseUCom.X 0)) Com.cskip))

/-- **The `nStages`-stage RECYCLED iterative measurement circuit** — a `BaseCom (1 + t)` reusing the single
    control qubit `0` for every stage (the width linchpin).  Left fold of `recycledStage` over the stages. -/
noncomputable def recycledIterMeas (t nStages : Nat) (θ : Nat → ℝ) (tgt : Nat → Nat) : BaseCom (1 + t) :=
  (List.range nStages).foldl (fun c j => Com.useq c (recycledStage t (θ j) (tgt j))) Com.cskip

theorem recycledStage_wellTyped (t : Nat) (θ : ℝ) (tgt : Nat) (ht : tgt < 1 + t) :
    BaseComWellTyped (recycledStage t θ tgt) := by
  refine ⟨?_, ?_, ?_⟩
  · exact UCom.WellTyped.app1 (by omega)
  · exact scCPhase_wellTyped 0 tgt θ (by omega) ht
  · exact ⟨by omega, UCom.WellTyped.app1 (by omega), trivial⟩

/-- **The recycled circuit is well-typed** at width `1 + t`, given every fed-forward target is in range. -/
theorem recycledIterMeas_wellTyped (t nStages : Nat) (θ : Nat → ℝ) (tgt : Nat → Nat)
    (htgt : ∀ j, j < nStages → tgt j < 1 + t) :
    BaseComWellTyped (recycledIterMeas t nStages θ tgt) := by
  unfold recycledIterMeas
  induction nStages with
  | zero => exact trivial
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨ih (fun j hj => htgt j (Nat.lt_succ_of_lt hj)),
      recycledStage_wellTyped t (θ n) (tgt n) (htgt n (Nat.lt_succ_self n))⟩

/-! ### D1c — the WIDTH PAYOFF: the recycled circuit is strictly narrower than the coherent QFT. -/

/-- **★ THE WIDTH PAYOFF.**  The recycled circuit `recycledIterMeas t … : BaseCom (1 + t)` runs on `1 + t`
    qubits — strictly fewer than the coherent `liftedTwoRegQFT a b t : BaseUCom ((a + b) + t)`, whenever the
    coherent exponent register has `≥ 2` qubits (`2 ≤ a + b`, always true at GE2021 scale where `a + b ≈ 3n`).
    The recycled object replaces the whole `(a+b)`-qubit exponent register by ONE recycled control qubit. -/
theorem recycled_width_lt_coherent (a b t : Nat) (hab : 2 ≤ a + b) :
    1 + t < (a + b) + t := by omega

/-! ### D2-core — the per-gate measurement-deferral, PROVEN with the `controlled_Rz` witness.

`controlled_Rz ctrl tgt θ` is DIAGONAL in the computational basis (`controlled_Rz_acts_on_basis_correct`:
phase `e^{iθ}` iff both `ctrl` and `tgt` are `1`), and the framework's `Rz θ` is the phase gate
`diag(1, e^{iθ})` (`f_to_vec_Rz_uc_eval`) — NO global phase.  So on the control-`1` subspace the coherent
`controlled_Rz` acts exactly as `Rz θ` on the target, and on the control-`0` subspace as the identity; hence
it commutes with measuring the control, and the coherent-then-measure action equals the
measure-then-feed-forward action.  This is the Griffiths–Niu deferral, proven — no fiat identification. -/

/-- **Conjugation-commutation algebra.**  If `P * C = A * P`, then conjugating `ρ` by `C` and sandwiching
    with the projector `P` equals conjugating `P ρ P†` by `A` — the measurement-deferral core (a projector
    commuting via `A` with a gate). -/
private theorem conj_comm_by_proj {n : Nat} (P A C ρ : Matrix (Fin n) (Fin n) ℂ) (h : P * C = A * P) :
    P * (C * ρ * C.conjTranspose) * P.conjTranspose
      = A * (P * ρ * P.conjTranspose) * A.conjTranspose := by
  have h' : C.conjTranspose * P.conjTranspose = P.conjTranspose * A.conjTranspose := by
    have := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at this
  calc P * (C * ρ * C.conjTranspose) * P.conjTranspose
      = (P * C) * ρ * (C.conjTranspose * P.conjTranspose) := by simp only [Matrix.mul_assoc]
    _ = (A * P) * ρ * (P.conjTranspose * A.conjTranspose) := by rw [h, h']
    _ = A * (P * ρ * P.conjTranspose) * A.conjTranspose := by simp only [Matrix.mul_assoc]

/-- The control-`1` block: projecting the control onto `1` then applying `controlled_Rz` equals applying
    `Rz θ` on the target then projecting.  (`controlled_Rz` is `Rz` on the target over `ctrl = 1`.) -/
private theorem projTrue_mul_controlled_Rz {dim ctrl tgt : Nat} (θ : ℝ)
    (hc : ctrl < dim) (ht : tgt < dim) (hct : ctrl ≠ tgt) :
    BaseUCom.proj ctrl dim true * uc_eval (controlled_Rz ctrl tgt θ : BaseUCom dim)
      = uc_eval (BaseUCom.Rz θ tgt : BaseUCom dim) * BaseUCom.proj ctrl dim true := by
  apply matrix_eq_of_basis_action
  intro k
  rw [basis_vector_eq_f_to_vec_nat dim k.val k.isLt]
  set f := nat_to_funbool dim k.val
  rw [Matrix.mul_assoc, controlled_Rz_acts_on_basis_correct dim ctrl tgt hc ht hct θ f,
      Matrix.mul_smul, proj_true_on_f_to_vec dim ctrl hc f, Matrix.mul_assoc,
      proj_true_on_f_to_vec dim ctrl hc f]
  by_cases hfc : f ctrl <;> by_cases hft : f tgt <;>
    simp [hfc, hft, f_to_vec_Rz_uc_eval dim tgt ht θ f]

/-- The control-`0` block: projecting the control onto `0` then applying `controlled_Rz` equals just the
    projection (`controlled_Rz` is the identity over `ctrl = 0`). -/
private theorem projFalse_mul_controlled_Rz {dim ctrl tgt : Nat} (θ : ℝ)
    (hc : ctrl < dim) (ht : tgt < dim) (hct : ctrl ≠ tgt) :
    BaseUCom.proj ctrl dim false * uc_eval (controlled_Rz ctrl tgt θ : BaseUCom dim)
      = BaseUCom.proj ctrl dim false := by
  apply matrix_eq_of_basis_action
  intro k
  rw [basis_vector_eq_f_to_vec_nat dim k.val k.isLt]
  set f := nat_to_funbool dim k.val
  rw [Matrix.mul_assoc, controlled_Rz_acts_on_basis_correct dim ctrl tgt hc ht hct θ f, Matrix.mul_smul]
  simp only [proj_false_on_f_to_vec dim ctrl hc f]
  by_cases hfc : f ctrl <;> simp [hfc]

/-- **★★★ D2-CORE (PROVEN) — the Griffiths–Niu per-gate measurement-deferral, with the `controlled_Rz`
    witness.**  The semi-classical measure-then-feed-forward `scCPhase ctrl tgt θ` has the SAME density
    action as applying the COHERENT `controlled_Rz ctrl tgt θ` and then measuring the control.  Proven from
    the diagonality of `controlled_Rz` (the two projected blocks above) — NOT a coherent = semiclassical
    hypothesis, NOT a fiat identification; the witness is the specific `controlled_Rz`. -/
theorem semiClassical_measurement_deferral {dim ctrl tgt : Nat} (θ : ℝ)
    (hc : ctrl < dim) (ht : tgt < dim) (hct : ctrl ≠ tgt)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    BaseCom.c_eval (scCPhase (dim := dim) ctrl tgt θ) ρ
      = BaseCom.c_eval
          (Com.useq (Com.embedU (controlled_Rz ctrl tgt θ)) (BaseCom.measure ctrl)) ρ := by
  have hL1 := projTrue_mul_controlled_Rz θ hc ht hct
  have hL0 := projFalse_mul_controlled_Rz θ hc ht hct
  rw [scCPhase_c_eval]
  show BaseCom.c_eval (Com.embedU (BaseUCom.Rz θ tgt))
        (BaseUCom.proj ctrl dim true * ρ * (BaseUCom.proj ctrl dim true).conjTranspose)
      + (BaseUCom.proj ctrl dim false * ρ * (BaseUCom.proj ctrl dim false).conjTranspose)
    = BaseUCom.proj ctrl dim true
          * (uc_eval (controlled_Rz ctrl tgt θ) * ρ * (uc_eval (controlled_Rz ctrl tgt θ)).conjTranspose)
          * (BaseUCom.proj ctrl dim true).conjTranspose
      + BaseUCom.proj ctrl dim false
          * (uc_eval (controlled_Rz ctrl tgt θ) * ρ * (uc_eval (controlled_Rz ctrl tgt θ)).conjTranspose)
          * (BaseUCom.proj ctrl dim false).conjTranspose
  rw [BaseCom.c_eval_embedU,
      conj_comm_by_proj (BaseUCom.proj ctrl dim true) (uc_eval (BaseUCom.Rz θ tgt))
        (uc_eval (controlled_Rz ctrl tgt θ)) ρ hL1,
      conj_comm_by_proj (BaseUCom.proj ctrl dim false) 1
        (uc_eval (controlled_Rz ctrl tgt θ)) ρ (by rw [Matrix.one_mul]; exact hL0)]
  simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

/-! ### (i) LADDER-LIFT — DISCHARGED (as `ladderLift_deferral`), correcting the Round-94 obligation.

⚠️ CORRECTION: Round-94's `SemiClassicalQFT_obl_ladderLift` (fold of `scCPhase` = fold of `controlled_Rz` ;
measure) was FALSE at the empty fold (`SC [] = id`, but `CO [] ; measure = measure ≠ id`).  The correct,
TRUE statement finalizes BOTH sides with the control measurement — the outcome-distribution equality — and
is DISCHARGED below by induction composing the proven `semiClassical_measurement_deferral`. -/

/-- Mirror of `conj_comm_by_proj`: if `C * P = A * P` then conjugating `P ρ P†` by `C` equals by `A`. -/
private theorem conj_by_gate {n : Nat} (P A C ρ : Matrix (Fin n) (Fin n) ℂ) (h : C * P = A * P) :
    C * (P * ρ * P.conjTranspose) * C.conjTranspose
      = A * (P * ρ * P.conjTranspose) * A.conjTranspose := by
  have h' : P.conjTranspose * C.conjTranspose = P.conjTranspose * A.conjTranspose := by
    have := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at this
  calc C * (P * ρ * P.conjTranspose) * C.conjTranspose
      = (C * P) * ρ * (P.conjTranspose * C.conjTranspose) := by simp only [Matrix.mul_assoc]
    _ = (A * P) * ρ * (P.conjTranspose * A.conjTranspose) := by rw [h, h']
    _ = A * (P * ρ * P.conjTranspose) * A.conjTranspose := by simp only [Matrix.mul_assoc]

/-- `controlled_Rz` on the RIGHT of the control-`1` projector = `Rz` on the target (same diagonality). -/
private theorem controlled_Rz_mul_projTrue {dim ctrl tgt : Nat} (θ : ℝ)
    (hc : ctrl < dim) (ht : tgt < dim) (hct : ctrl ≠ tgt) :
    uc_eval (controlled_Rz ctrl tgt θ : BaseUCom dim) * BaseUCom.proj ctrl dim true
      = uc_eval (BaseUCom.Rz θ tgt : BaseUCom dim) * BaseUCom.proj ctrl dim true := by
  apply matrix_eq_of_basis_action
  intro k
  rw [basis_vector_eq_f_to_vec_nat dim k.val k.isLt]
  set f := nat_to_funbool dim k.val
  rw [Matrix.mul_assoc, proj_true_on_f_to_vec dim ctrl hc f, Matrix.mul_assoc,
      proj_true_on_f_to_vec dim ctrl hc f]
  by_cases hfc : f ctrl <;> by_cases hft : f tgt <;>
    simp [hfc, hft, controlled_Rz_acts_on_basis_correct dim ctrl tgt hc ht hct θ f,
      f_to_vec_Rz_uc_eval dim tgt ht θ f]

/-- `controlled_Rz` on the RIGHT of the control-`0` projector = identity. -/
private theorem controlled_Rz_mul_projFalse {dim ctrl tgt : Nat} (θ : ℝ)
    (hc : ctrl < dim) (ht : tgt < dim) (hct : ctrl ≠ tgt) :
    uc_eval (controlled_Rz ctrl tgt θ : BaseUCom dim) * BaseUCom.proj ctrl dim false
      = BaseUCom.proj ctrl dim false := by
  apply matrix_eq_of_basis_action
  intro k
  rw [basis_vector_eq_f_to_vec_nat dim k.val k.isLt]
  set f := nat_to_funbool dim k.val
  rw [Matrix.mul_assoc, proj_false_on_f_to_vec dim ctrl hc f]
  by_cases hfc : f ctrl <;>
    simp [hfc, controlled_Rz_acts_on_basis_correct dim ctrl tgt hc ht hct θ f]

/-- **Swapped deferral**: measuring the control THEN applying `controlled_Rz` has the same density action as
    `scCPhase` (same diagonality, other order). -/
theorem measure_then_controlled_Rz {dim ctrl tgt : Nat} (θ : ℝ)
    (hc : ctrl < dim) (ht : tgt < dim) (hct : ctrl ≠ tgt)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    BaseCom.c_eval (Com.useq (BaseCom.measure ctrl) (Com.embedU (controlled_Rz ctrl tgt θ))) ρ
      = BaseCom.c_eval (scCPhase ctrl tgt θ) ρ := by
  have hR1 := controlled_Rz_mul_projTrue θ hc ht hct
  have hR0 := controlled_Rz_mul_projFalse θ hc ht hct
  rw [scCPhase_c_eval]
  show uc_eval (controlled_Rz ctrl tgt θ)
        * (BaseUCom.proj ctrl dim true * ρ * (BaseUCom.proj ctrl dim true).conjTranspose
            + BaseUCom.proj ctrl dim false * ρ * (BaseUCom.proj ctrl dim false).conjTranspose)
        * (uc_eval (controlled_Rz ctrl tgt θ)).conjTranspose
      = BaseCom.c_eval (Com.embedU (BaseUCom.Rz θ tgt))
          (BaseUCom.proj ctrl dim true * ρ * (BaseUCom.proj ctrl dim true).conjTranspose)
        + (BaseUCom.proj ctrl dim false * ρ * (BaseUCom.proj ctrl dim false).conjTranspose)
  rw [Matrix.mul_add, Matrix.add_mul, BaseCom.c_eval_embedU,
      conj_by_gate (BaseUCom.proj ctrl dim true) (uc_eval (BaseUCom.Rz θ tgt))
        (uc_eval (controlled_Rz ctrl tgt θ)) ρ hR1,
      conj_by_gate (BaseUCom.proj ctrl dim false) 1
        (uc_eval (controlled_Rz ctrl tgt θ)) ρ (by rw [Matrix.one_mul]; exact hR0)]
  simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

/-- The control measurement is idempotent (the measure-and-forget channel).  Each measured branch is a
    projector sandwich `P σ P†`; measuring again keeps its own branch (`P P = P`, `P†P† = P†`) and kills the
    cross branch (`P₁ P₀ = 0`). -/
private theorem measure_idem {dim : Nat} (ctrl : Nat)
    (σ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    BaseCom.c_eval (BaseCom.measure ctrl) (BaseCom.c_eval (BaseCom.measure ctrl) σ)
      = BaseCom.c_eval (BaseCom.measure ctrl) σ := by
  have h1d : (BaseUCom.proj ctrl dim true).conjTranspose * (BaseUCom.proj ctrl dim true).conjTranspose
      = (BaseUCom.proj ctrl dim true).conjTranspose := by
    rw [← Matrix.conjTranspose_mul, BaseUCom.proj_mul_proj]
  have h0d : (BaseUCom.proj ctrl dim false).conjTranspose * (BaseUCom.proj ctrl dim false).conjTranspose
      = (BaseUCom.proj ctrl dim false).conjTranspose := by
    rw [← Matrix.conjTranspose_mul, BaseUCom.proj_mul_proj]
  have h10d : (BaseUCom.proj ctrl dim false).conjTranspose * (BaseUCom.proj ctrl dim true).conjTranspose = 0 := by
    rw [← Matrix.conjTranspose_mul, BaseUCom.proj_mul_proj_ne ctrl dim true false (by decide),
        Matrix.conjTranspose_zero]
  have h01d : (BaseUCom.proj ctrl dim true).conjTranspose * (BaseUCom.proj ctrl dim false).conjTranspose = 0 := by
    rw [← Matrix.conjTranspose_mul, BaseUCom.proj_mul_proj_ne ctrl dim false true (by decide),
        Matrix.conjTranspose_zero]
  have s11 : BaseUCom.proj ctrl dim true
        * (BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose)
        * (BaseUCom.proj ctrl dim true).conjTranspose
      = BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose := by
    have e : BaseUCom.proj ctrl dim true
          * (BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose)
          * (BaseUCom.proj ctrl dim true).conjTranspose
        = (BaseUCom.proj ctrl dim true * BaseUCom.proj ctrl dim true) * σ
            * ((BaseUCom.proj ctrl dim true).conjTranspose * (BaseUCom.proj ctrl dim true).conjTranspose) := by
      simp only [Matrix.mul_assoc]
    rw [e, BaseUCom.proj_mul_proj, h1d]
  have s00 : BaseUCom.proj ctrl dim false
        * (BaseUCom.proj ctrl dim false * σ * (BaseUCom.proj ctrl dim false).conjTranspose)
        * (BaseUCom.proj ctrl dim false).conjTranspose
      = BaseUCom.proj ctrl dim false * σ * (BaseUCom.proj ctrl dim false).conjTranspose := by
    have e : BaseUCom.proj ctrl dim false
          * (BaseUCom.proj ctrl dim false * σ * (BaseUCom.proj ctrl dim false).conjTranspose)
          * (BaseUCom.proj ctrl dim false).conjTranspose
        = (BaseUCom.proj ctrl dim false * BaseUCom.proj ctrl dim false) * σ
            * ((BaseUCom.proj ctrl dim false).conjTranspose * (BaseUCom.proj ctrl dim false).conjTranspose) := by
      simp only [Matrix.mul_assoc]
    rw [e, BaseUCom.proj_mul_proj, h0d]
  have s10 : BaseUCom.proj ctrl dim true
        * (BaseUCom.proj ctrl dim false * σ * (BaseUCom.proj ctrl dim false).conjTranspose)
        * (BaseUCom.proj ctrl dim true).conjTranspose = 0 := by
    have e : BaseUCom.proj ctrl dim true
          * (BaseUCom.proj ctrl dim false * σ * (BaseUCom.proj ctrl dim false).conjTranspose)
          * (BaseUCom.proj ctrl dim true).conjTranspose
        = (BaseUCom.proj ctrl dim true * BaseUCom.proj ctrl dim false) * σ
            * ((BaseUCom.proj ctrl dim false).conjTranspose * (BaseUCom.proj ctrl dim true).conjTranspose) := by
      simp only [Matrix.mul_assoc]
    rw [e, BaseUCom.proj_mul_proj_ne ctrl dim true false (by decide)]
    simp only [Matrix.zero_mul]
  have s01 : BaseUCom.proj ctrl dim false
        * (BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose)
        * (BaseUCom.proj ctrl dim false).conjTranspose = 0 := by
    have e : BaseUCom.proj ctrl dim false
          * (BaseUCom.proj ctrl dim true * σ * (BaseUCom.proj ctrl dim true).conjTranspose)
          * (BaseUCom.proj ctrl dim false).conjTranspose
        = (BaseUCom.proj ctrl dim false * BaseUCom.proj ctrl dim true) * σ
            * ((BaseUCom.proj ctrl dim true).conjTranspose * (BaseUCom.proj ctrl dim false).conjTranspose) := by
      simp only [Matrix.mul_assoc]
    rw [e, BaseUCom.proj_mul_proj_ne ctrl dim false true (by decide)]
    simp only [Matrix.zero_mul]
  simp only [BaseCom.c_eval_measure, Matrix.mul_add, Matrix.add_mul]
  rw [s11, s10, s01, s00]
  simp only [add_zero, zero_add]

/-- The control measurement commutes with `controlled_Rz` on that control (diagonality). -/
private theorem crz_measure_comm {dim ctrl tgt : Nat} (θ : ℝ)
    (hc : ctrl < dim) (ht : tgt < dim) (hct : ctrl ≠ tgt)
    (σ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    BaseCom.c_eval (BaseCom.measure ctrl) (BaseCom.c_eval (Com.embedU (controlled_Rz ctrl tgt θ)) σ)
      = BaseCom.c_eval (Com.embedU (controlled_Rz ctrl tgt θ)) (BaseCom.c_eval (BaseCom.measure ctrl) σ) :=
  (semiClassical_measurement_deferral θ hc ht hct σ).symm.trans
    (measure_then_controlled_Rz θ hc ht hct σ).symm

/-- **★★★ (i) LADDER-LIFT — DISCHARGED.**  For a whole fold of semi-classical stages `scCPhase ctrl tgt_i θ_i`
    on the SHARED control `ctrl`, finalized by measuring `ctrl`, the density action equals the coherent fold
    of `controlled_Rz` finalized by the SAME measurement — the measurement deferred past the entire fold.
    Proven by induction composing `semiClassical_measurement_deferral` (per gate) with idempotency and the
    control-commutation of `controlled_Rz`. -/
theorem ladderLift_deferral {dim ctrl : Nat} (stages : List (Nat × ℝ))
    (hc : ctrl < dim) (hst : ∀ s ∈ stages, s.1 < dim ∧ ctrl ≠ s.1)
    (ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) :
    BaseCom.c_eval
        (Com.useq (stages.foldl (fun c s => Com.useq c (scCPhase ctrl s.1 s.2)) Com.cskip)
          (BaseCom.measure ctrl)) ρ
      = BaseCom.c_eval
          (Com.useq (stages.foldl (fun u s => Com.useq u (Com.embedU (controlled_Rz ctrl s.1 s.2))) Com.cskip)
            (BaseCom.measure ctrl)) ρ := by
  induction stages using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    obtain ⟨hxlt, hxne⟩ := hst x (by simp)
    have ihl : BaseCom.c_eval (BaseCom.measure ctrl)
          (BaseCom.c_eval (l.foldl (fun c s => Com.useq c (scCPhase ctrl s.1 s.2)) Com.cskip) ρ)
        = BaseCom.c_eval (BaseCom.measure ctrl)
          (BaseCom.c_eval (l.foldl (fun u s => Com.useq u (Com.embedU (controlled_Rz ctrl s.1 s.2))) Com.cskip) ρ) :=
      ih (fun s hs => hst s (by simp [hs]))
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    show BaseCom.c_eval (BaseCom.measure ctrl)
          (BaseCom.c_eval (scCPhase ctrl x.1 x.2)
            (BaseCom.c_eval (l.foldl (fun c s => Com.useq c (scCPhase ctrl s.1 s.2)) Com.cskip) ρ))
        = BaseCom.c_eval (BaseCom.measure ctrl)
          (BaseCom.c_eval (Com.embedU (controlled_Rz ctrl x.1 x.2))
            (BaseCom.c_eval (l.foldl (fun u s => Com.useq u (Com.embedU (controlled_Rz ctrl s.1 s.2))) Com.cskip) ρ))
    rw [semiClassical_measurement_deferral x.2 hc hxlt hxne]
    show BaseCom.c_eval (BaseCom.measure ctrl)
          (BaseCom.c_eval (BaseCom.measure ctrl)
            (BaseCom.c_eval (Com.embedU (controlled_Rz ctrl x.1 x.2))
              (BaseCom.c_eval (l.foldl (fun c s => Com.useq c (scCPhase ctrl s.1 s.2)) Com.cskip) ρ))) = _
    rw [measure_idem ctrl, crz_measure_comm x.2 hc hxlt hxne, ihl,
        ← crz_measure_comm x.2 hc hxlt hxne]

/-! ### (ii) COHERENT-SIDE regrouping enablers — DISCHARGED (in `FormalRV/QFT/ControlledRzCommute.lean`),
    plus the PRECISELY-NAMED remaining gaps (iii)/(iv) and the still-open coherent obligations.

With D2-core (`semiClassical_measurement_deferral`) and the fold-lift (`ladderLift_deferral`) DISCHARGED, the
Round-96 deliverable adds the COHERENT-side (unitary/matrix) enablers of the by-target → by-control regrouping,
on the REAL objects at the REAL QFT angles (all kernel-clean in `FormalRV.QFT.ControlledRzCommute`):

  * `controlled_Rz_comm` — any two `controlled_Rz` COMMUTE (diagonality; NO wire-disjointness needed, so it
    covers the QFT-by-control case of a shared target with different controls);
  * `crz_fold_comm_head` — one `controlled_Rz` commutes past a whole identity-seeded fold of `controlled_Rz`;
  * `inverse_qft_phase_ladder_uc_eval_fold` — the REAL `inverse_qft_phase_ladder n target`, at the REAL angles
    `-(π / 2^(j-target))`, `= uc_eval (H target) * (fold of controlled_Rz over j = target+1 … n-1)`.

These prove the ladder IS a `controlled_Rz` fold on the true object and that such folds reorder freely.  What
they do NOT do — stated precisely, NOT papered over (the honest remaining gap):

  COHERENT side (still open):
  (COH-1) CROSS-LADDER regroup.  The above reorder `controlled_Rz` WITHIN one ladder and pull ONE ladder's `H`
     out; they do NOT move a `controlled_Rz` past the `H` gates (non-diagonal!) or other-control gates of the
     OTHER ladders in the full `real_QFTinv_layer n = ladder(n-1);…;ladder(0)`.  The by-target → by-control
     reindex of the WHOLE product is therefore NOT yet a proven matrix identity.
  (COH-2) `bit_reversal_swaps` prefix of `real_QFTinv_layer` — untouched.
  (COH-3) two-register `twoRegQFT`/`liftedTwoRegQFT` composition — untouched.
  (COH-4) the multi-CONTROL `ladderLift` variant (each control `c` measured then reset; cross-control
     commutation of disjoint-wire coherent gates) — named, NOT built.  Note: for a fixed control `c`, the
     by-control stage list `{(t, -π/2^(c-t)) : t < c}` DOES land in `ladderLift_deferral`'s shape (`c ≠ t`
     holds since `t < c`) — but this is only a shape-match OBSERVATION, gated on COH-1/COH-4, NOT a reduction.

  DENSITY side — obligation (iii):  the COHERENT ENDPOINT is now DISCHARGED; the equality's other endpoint
  and the bridge between them remain open.
  (iii-COHERENT ENDPOINT — DISCHARGED) `DenIIIBornBridge.prob_partial_meas_eq_embed_density_diagonal`:
     the REAL coherent `prob_partial_meas (basis_vector m_dim s) (uc_eval C · ψ)` EQUALS the slice-sum of the
     DIAGONAL of the density matrix `c_eval (Com.embedU C) (ψ ψ†)`, on the REAL `prob_partial_meas` / REAL
     matrix `uc_eval` / REAL `c_eval`+`embedU` — i.e. the coherent Born quantity re-expressed as a
     density-matrix diagonal (the state→density embedding — pure-state constructor `ψψ†`, Born=diagonal,
     evolution-embed — in operational form).  Kernel-clean, non-vacuous at every edge (`2^dim/m_dim ≥ 1`).
  (iii-STILL OPEN) The FULL equality `⟨recycled Born distribution⟩ = ⟨coherent prob_partial_meas⟩` needs, on
     top of the coherent endpoint above:
       • RECYCLED-ENDPOINT READ: that the recycled outcome distribution is the diagonal of
         `c_eval (recycledIterMeas …) ρ₀`.  A stepping stone is that measure-and-forget PRESERVES the
         computational-basis diagonal — `(c_eval (BaseCom.measure n) ρ) k k = ρ k k` — which is TRUE only for
         `n < dim` (for `n ≥ dim` the padded projectors vanish and the channel is `0 ≠ ρ`; so an unconditional
         form would be FALSE — the R94 false-at-edge lesson), and needs the not-yet-derived `proj n dim b`
         diagonal-entry formula from `pad_u_apply_reindex`.  ⚠️ NOT proven.
       • RESET-RECYCLE COMPOSITION: measure control `c` + `X`-reset returns qubit 0 to a clean `|0⟩` PRODUCT
         factor — needs a density partial-trace / tensor-factor operator that `DensitySem` does NOT have.
       • INDEX ALIGNMENT: bijection between the iterated single-qubit outcome tuple and the
         `partial_meas_index` slice `s` (Griffiths–Niu endianness).
       • plus COH-1 above to identify `C` with the by-control decomposition the recycled circuit implements.
     ⚠️ The full DEN-iii equality is NOT claimed; only its coherent endpoint is discharged.
  (iv) SUCCESS-TRANSFER [GATED ON (iii)]: the `≥ 1/16` per-run success on the coherent `liftedTwoRegQFT`
     (`EkeraHastadEndToEnd`) transferring to the recycled `1 + t`-qubit circuit.  ⚠️ NOT claimed until (iii);
     `recycled_width_lt_coherent` does NOT transfer success on its own. -/

#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFT.projTrue_mul_controlled_Rz
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFT.projFalse_mul_controlled_Rz
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFT.semiClassical_measurement_deferral
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFT.measure_then_controlled_Rz
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFT.ladderLift_deferral
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFT.scCPhase_c_eval
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFT.scCPhase_wellTyped
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFT.recycledStage_wellTyped
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFT.recycledIterMeas_wellTyped
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFT.recycled_width_lt_coherent

end FormalRV.QFT.SemiClassical.SemiClassicalQFT
