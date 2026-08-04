/-
  FormalRV.Descent.OpNormBridge — M2: the OPERATOR-NORM → STATE-DISTANCE bridge.
  ════════════════════════════════════════════════════════════════════════════

  ## The gap this closes

  `FormalRV/Descent/` proves circuit-approximation bounds in the **L2 operator norm** on
  matrices — e.g. `LayerWeld.real_QFTinv_layer_banded_error_circuit`:

      ‖uc_eval (real_QFTinv_layer n) − uc_eval (bandedQFTinvLayer n c)‖ ≤ n · 2π/2^c .

  `FormalRV/Shor/ApproxTransfer.lean` consumes an **ℓ² STATE distance**
  (`l2dist s₁ s₂ = √(∑ᵢ ‖s₁ᵢ − s₂ᵢ‖²)`) and turns it into a success-probability bound
  (`prob_of_success_transfer_l2`, Lipschitz constant `2`).

  Before this file **nothing in the repo converted one into the other.**  The scoped instance
  `Matrix.Norms.L2Operator` was opened in exactly seven `Descent/` modules, none of which
  mentions `QState`, `l2dist`, `pmDist` or `prob_partial_meas`; conversely every state-distance
  bound in `Audit/GidneyEkera2021/Deviation/` is derived from agree-off-a-bad-set + Born mass,
  never from an operator norm.  This module supplies the missing link:

      **`l2dist_mul_le_opNorm`  :  l2dist (U * ψ) (V * ψ) ≤ ‖U − V‖ · l2norm ψ**

  and its circuit-level / unit-norm specialisations, plus the single most reusable artifact
  here: `l2norm_eq_euclidean`, which identifies `ApproxTransfer`'s hand-rolled `l2norm` with
  Mathlib's `EuclideanSpace` norm, so that *any* Mathlib ℓ² fact becomes available to the
  Shor/Descent state layer by one rewrite.

  ## What is proved (all kernel-clean, all `#verify_clean`-gated at the bottom)

  §1  ℓ² ⟷ Mathlib `EuclideanSpace`
      · `l2norm_eq_euclidean`, `l2dist_eq_l2norm_sub`, `l2dist_eq_euclidean_dist`.
  §2  ★ THE BRIDGE
      · `l2norm_mul_le`             : `l2norm (A * ψ) ≤ ‖A‖ · l2norm ψ`
      · `l2dist_mul_le_opNorm`      : **M2**
      · `l2dist_mul_le_opNorm_of_unit`, `l2dist_mul_le_opNorm_of_le` (plug-in forms)
      · `l2opNorm_one`, `l2dist_mul_opNorm_tight` — the constant is ATTAINED, so the
        bridge is not lossy.
  §3  Circuit form (`SQIRPort.uc_eval`), and discharge of the `l2norm ≤ 1` side condition
      · `l2dist_uc_eval_le`, `l2dist_uc_eval_le_of_opNorm`
      · `l2norm_eq_one_of_pure`, `l2norm_basis_vector`, `l2norm_uc_eval_le_one_of_wellTyped`
        — the `l2norm _ ≤ 1` hypothesis that `ApproxTransfer.prob_of_success_transfer_l2` and
        `aqft_transfer_compose` carry is, before this file, a HYPOTHESIS everywhere in the
        repo and a conclusion nowhere.  These three make it dischargeable for pure inputs
        under a well-typed circuit.
  §4  Concrete landing + non-vacuity witness
      · `bandedQFTinvLayer_state_error` — `LayerWeld`'s operator bound, transported to states.
      · `opNormBridge_witness` — a JOINT, hypothesis-free witness at `n = 3, c = 2` on a
        genuine unit vector (`l2norm = 1`, so NOT the degenerate zero state).

  ## HONEST SCOPE — what this file does NOT do

  1. **It does not touch the success probability.**  The output is an `l2dist` bound.  Feeding
     it into `probability_of_success` needs M1 (the state-level generalisation of
     `ApproxTransfer`), which lives in another module.  Nothing here mentions
     `probability_of_success`, `probSuccessOfState`, `r_found` or `prob_partial_meas`.
  2. **`bandedQFTinvLayer_state_error` is about ONE STAGE, not the whole program.**  It bounds
     the state deviation caused by replacing the inverse-QFT *layer* `real_QFTinv_layer n`
     acting on its own `n` wires.  It is NOT a bound on `Shor_final_state`, and it is NOT
     composed with the oracle stage.  Composing stages needs `ApproxError.prod_dist_le` on the
     operator side first; that composition is not performed here.
  3. **The numbers are not asserted to be useful.**  `n · 2π/2^c` exceeds the free
     two-unitary ceiling `2` for every `c ≤ 2` and `n ≥ 2` (`LayerWeld.
     cliffordT_and_informative_incompatible`).  §4's witness is a *satisfiability* witness,
     not a claim that the certified bound is informative at `c = 2`.  It is not.
  4. **`real_QFTinv_layer` here is `FormalRV.SQIRPort.real_QFTinv_layer`
     (QFT/IQFTDefinitions.lean:113), pinned at `dim = n`.**  The inverse QFT actually inside
     `QPE_var_lsb` / `Shor_final_state` is the `{dim}`-polymorphic
     `FormalRV.Framework.BaseUCom.real_QFTinv_layer` (QPE/QPE.lean:84).  These are two
     PARALLEL definitions (the `dim` index of `UCom` is phantom, so `BaseUCom n` and
     `BaseUCom D` are different types) and **no bridge between them exists in the repo**.
     §2/§3 are `{d}`/`{n}`-generic and unaffected; §4's concrete instance inherits this gap.
     Nothing in this file claims to have closed it.
  5. **Pure ℓ²-geometry lemmas are deliberately NOT restated here.**  `l2dist_comm`,
     `l2dist_triangle`, `l2dist_le_add_l2norm`, `sqrt_sum_sq_mono`, and the two unifiers
     `l2norm_eq_pmNorm` / `l2dist_eq_pmDist` (which identify `ApproxTransfer`'s `l2norm` /
     `l2dist` with `Approx.GracefulDegradation`'s `pmNorm` / `pmDist`, and thereby expose
     `PmDistTelescope`'s `pmDist_triangle` / `pmDist_matrix_unitary_invariant` / `pmDist_cast`
     and the GE2021 deviation machinery to `l2dist` consumers) all live in
     `FormalRV/Descent/StateTransfer.lean` (:346, :354, :366, :338, :386, :392).  Earlier
     drafts of this module carried copies; they were removed once `StateTransfer` landed.
     This module is NOT coupled to `StateTransfer` by an import — nothing here needs those
     lemmas — so the two bricks can be landed in either order.
  6. **No unitary-invariance lemma is added.**  `l2dist (U*u) (U*v) = l2dist u v` for unitary
     `U` already exists as `Approx.pmDist_matrix_unitary_invariant`
     (PmDistTelescope.lean:81), reachable via `StateTransfer.l2dist_eq_pmDist`.  Duplicating
     it here was deliberately declined.
  7. **`toEuc` is not imported.**  `FormalRV.Shor.Approx.toEuc` (PmDistTelescope.lean:57) is
     definitionally the `EuclideanSpace` coercion used in §1, but `PmDistTelescope` drags
     `GidneyInPlace/Primitives/` and `GidneyInPlace/QPE/` into the `Descent` import cone.  §1
     therefore spells the coercion inline rather than introducing a competing NAME; no new
     definition is added by this module at all (0 `def`s, 16 `theorem`s, 16 gates).

  Kernel-clean: no `sorry`, no `axiom`, no `native_decide`, no `admit`.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import FormalRV.Shor.ApproxTransfer
import FormalRV.Descent.LayerWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.OpNormBridge

open scoped Matrix.Norms.L2Operator
open scoped BigOperators
open FormalRV.SQIRPort.ApproxTransfer

set_option maxHeartbeats 1000000

/-! ## §1.  `ApproxTransfer.l2norm` / `l2dist` ARE Mathlib's `EuclideanSpace` norm and distance.

`l2norm` (ApproxTransfer.lean:291) is the hand-rolled `√(∑ᵢ ‖sᵢ‖²)` on a `Fin d × Fin 1`
column matrix.  The lemmas below identify it with `‖·‖` on `EuclideanSpace ℂ (Fin d)`, which
is what unlocks the whole Mathlib ℓ² API — in particular `Matrix.l2_opNorm_mulVec`, the
operator-norm lemma §2 rests on.

The coercion is written inline as `(EuclideanSpace.equiv (Fin d) ℂ).symm (fun i => s i 0)`.
It is *definitionally* `FormalRV.Shor.Approx.toEuc s` (PmDistTelescope.lean:57); we do not
import that module (see HONEST SCOPE 7) and we deliberately do not introduce a rival name. -/

/-- **★ The reusable ℓ² bridge.**  `ApproxTransfer.l2norm` is Mathlib's `EuclideanSpace` norm.

    Load-bearing detail: after `EuclideanSpace.norm_eq` the two sides are closed by `rfl`,
    because `((EuclideanSpace.equiv (Fin d) ℂ).symm f).ofLp` reduces to `f`.  A Mathlib bump
    that changes the `WithLp` representation is the one thing that would break this line. -/
theorem l2norm_eq_euclidean {d : Nat} (s : Matrix (Fin d) (Fin 1) ℂ) :
    l2norm s = ‖(EuclideanSpace.equiv (Fin d) ℂ).symm (fun i => s i 0)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- `l2dist` is `l2norm` of the difference.  (True by `rfl`: `Matrix.sub_apply` is definitional
    on the `Fin d × Fin 1` column type.)  This is the shape §2 rewrites through. -/
theorem l2dist_eq_l2norm_sub {d : Nat} (u v : Matrix (Fin d) (Fin 1) ℂ) :
    l2dist u v = l2norm (u - v) := rfl

/-- `l2dist` is Mathlib's `EuclideanSpace` distance. -/
theorem l2dist_eq_euclidean_dist {d : Nat} (u v : Matrix (Fin d) (Fin 1) ℂ) :
    l2dist u v
      = dist ((EuclideanSpace.equiv (Fin d) ℂ).symm (fun i => u i 0))
             ((EuclideanSpace.equiv (Fin d) ℂ).symm (fun i => v i 0)) := by
  rw [l2dist_eq_l2norm_sub, l2norm_eq_euclidean, dist_eq_norm]
  rfl

/-! ## §2.  ★ M2 — the operator norm bounds the state distance.

Everything is stated over `Matrix (Fin d) (Fin 1) ℂ` rather than `QState d`.  `QState` is a
plain `def` (QuantumPrimitives.lean:80), so `HMul`/`HSub` instances do not transfer through it;
this is the same convention `Approx.pmDist_matrix_unitary_invariant` already uses.  The two
agree definitionally, so `QState` arguments are accepted at every call site. -/

/-- Sub-multiplicativity of the L2 operator norm against a column vector, in the repo's
    `l2norm`.  Transported from Mathlib's `Matrix.l2_opNorm_mulVec`
    (Mathlib/Analysis/CStarAlgebra/Matrix.lean) across §1's bridge; the transport step is
    the `hEq := rfl` below (column-matrix `*` and `Matrix.mulVec` agree entrywise). -/
theorem l2norm_mul_le {d : Nat} (A : Matrix (Fin d) (Fin d) ℂ)
    (s : Matrix (Fin d) (Fin 1) ℂ) :
    l2norm (A * s) ≤ ‖A‖ * l2norm s := by
  have h := Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv (Fin d) ℂ).symm (fun i => s i 0))
  have hEq : (EuclideanSpace.equiv (Fin d) ℂ).symm
        (A.mulVec ((EuclideanSpace.equiv (Fin d) ℂ).symm (fun i => s i 0)).ofLp)
      = (EuclideanSpace.equiv (Fin d) ℂ).symm (fun i => (A * s) i 0) := rfl
  rw [hEq] at h
  rw [l2norm_eq_euclidean, l2norm_eq_euclidean]
  exact h

/-- **★ M2 — OPERATOR NORM ⇒ STATE DISTANCE.**

        `l2dist (U · ψ) (V · ψ) ≤ ‖U − V‖ · l2norm ψ`

    for arbitrary matrices `U V` and an arbitrary column state `ψ` — no unitarity, no
    normalisation, no diagonality hypothesis.  This is the missing link between
    `Descent`'s operator-level approximation bounds (`ApproxError`, `LadderProd`,
    `LadderIdentify`, `LayerWeld`) and `ApproxTransfer`'s state-level Born transfer. -/
theorem l2dist_mul_le_opNorm {d : Nat} (U V : Matrix (Fin d) (Fin d) ℂ)
    (s : Matrix (Fin d) (Fin 1) ℂ) :
    l2dist (U * s) (V * s) ≤ ‖U - V‖ * l2norm s := by
  rw [l2dist_eq_l2norm_sub, ← Matrix.sub_mul]
  exact l2norm_mul_le (U - V) s

/-- M2 specialised to a (sub)normalised input state — the form M1/M4 actually consume, since
    `prob_of_success_transfer_l2` already carries `l2norm _ ≤ 1`. -/
theorem l2dist_mul_le_opNorm_of_unit {d : Nat} (U V : Matrix (Fin d) (Fin d) ℂ)
    (s : Matrix (Fin d) (Fin 1) ℂ) (hs : l2norm s ≤ 1) :
    l2dist (U * s) (V * s) ≤ ‖U - V‖ := by
  refine le_trans (l2dist_mul_le_opNorm U V s) ?_
  nlinarith [l2norm_nonneg s, norm_nonneg (U - V)]

/-- Plug-in form: an operator-norm budget `ε` becomes a state-distance budget `ε`. -/
theorem l2dist_mul_le_opNorm_of_le {d : Nat} (U V : Matrix (Fin d) (Fin d) ℂ)
    (s : Matrix (Fin d) (Fin 1) ℂ) (ε : ℝ) (hop : ‖U - V‖ ≤ ε) (hs : l2norm s ≤ 1) :
    l2dist (U * s) (V * s) ≤ ε :=
  le_trans (l2dist_mul_le_opNorm_of_unit U V s hs) hop

/-- `‖1‖ = 1` in the L2 operator norm at a NONEMPTY index type.  `Descent.UnitaryNorm` only
    proves `‖1‖ ≤ 1` (`norm_one_le_one`, :62) because at `d = 0` the matrix ring is trivial and
    `‖1‖ = 0`; the sharp equality is what the tightness statement below needs. -/
theorem l2opNorm_one {d : Nat} (hd : 0 < d) : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ = 1 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  simp

/-- **The M2 constant is ATTAINED, hence not improvable.**  At `U = 1`, `V = 0` the inequality
    of `l2dist_mul_le_opNorm` is an EQUALITY for every state `ψ` (in particular for unit
    vectors).  So `‖U − V‖ · l2norm ψ` is the exact worst case, not a lossy over-estimate. -/
theorem l2dist_mul_opNorm_tight {d : Nat} (hd : 0 < d) (s : Matrix (Fin d) (Fin 1) ℂ) :
    l2dist ((1 : Matrix (Fin d) (Fin d) ℂ) * s) ((0 : Matrix (Fin d) (Fin d) ℂ) * s)
      = ‖(1 : Matrix (Fin d) (Fin d) ℂ) - (0 : Matrix (Fin d) (Fin d) ℂ)‖ * l2norm s := by
  rw [l2dist_eq_l2norm_sub, Matrix.one_mul, Matrix.zero_mul, sub_zero, sub_zero,
      l2opNorm_one hd, one_mul]

/-! ## §3.  Circuit form, and discharging the `l2norm ≤ 1` side condition.

`FormalRV.SQIRPort.uc_eval c ψ` (QuantumPrimitives.lean:92) is *by definition*
`FormalRV.Framework.uc_eval c * ψ`, so §2 applies to circuits with no extra work. -/

/-- M2 at the circuit layer: the ℓ² deviation of two circuits on a common input is bounded by
    their operator-norm distance.  The `‖·‖` here is exactly the norm `Descent/ApproxError`,
    `Descent/UnitaryNorm`, `Descent/LadderProd`, `Descent/LadderIdentify` and
    `Descent/LayerWeld` already work in (same scoped `Matrix.Norms.L2Operator` instance), so
    their bounds compose with this with no norm-translation layer. -/
theorem l2dist_uc_eval_le {n : Nat} (c₁ c₂ : FormalRV.Framework.BaseUCom n)
    (s : FormalRV.SQIRPort.QState (2 ^ n)) :
    l2dist (FormalRV.SQIRPort.uc_eval c₁ s) (FormalRV.SQIRPort.uc_eval c₂ s)
      ≤ ‖(FormalRV.Framework.uc_eval c₁ : FormalRV.Framework.Square n)
          - FormalRV.Framework.uc_eval c₂‖ * l2norm s :=
  l2dist_mul_le_opNorm _ _ s

/-- The plug-in circuit form: an operator-norm budget `ε` on two circuits plus a
    (sub)normalised input yields the exact `l2dist … ≤ ε` hypothesis that
    `ApproxTransfer.aqft_transfer_compose` (and M1's state-level version) consumes. -/
theorem l2dist_uc_eval_le_of_opNorm {n : Nat} (c₁ c₂ : FormalRV.Framework.BaseUCom n)
    (s : FormalRV.SQIRPort.QState (2 ^ n)) (ε : ℝ)
    (hop : ‖(FormalRV.Framework.uc_eval c₁ : FormalRV.Framework.Square n)
              - FormalRV.Framework.uc_eval c₂‖ ≤ ε)
    (hs : l2norm s ≤ 1) :
    l2dist (FormalRV.SQIRPort.uc_eval c₁ s) (FormalRV.SQIRPort.uc_eval c₂ s) ≤ ε := by
  refine le_trans (l2dist_uc_eval_le c₁ c₂ s) ?_
  nlinarith [l2norm_nonneg s,
    norm_nonneg ((FormalRV.Framework.uc_eval c₁ : FormalRV.Framework.Square n)
      - FormalRV.Framework.uc_eval c₂)]

/-- A `Pure_State_Vector` (`∑ᵢ ‖ψᵢ‖² = 1`, QuantumLib.lean:452) has `l2norm = 1`.  Before this
    file the `l2norm _ ≤ 1` / `pmNorm _ ≤ 1` side condition appears in ≥ 10 places in the repo
    and is a HYPOTHESIS in every one of them; this is the elementary discharge. -/
theorem l2norm_eq_one_of_pure {d : Nat} (s : Matrix (Fin d) (Fin 1) ℂ)
    (h : FormalRV.Framework.Pure_State_Vector s) : l2norm s = 1 := by
  unfold l2norm
  have hs : (∑ i : Fin d, ‖s i 0‖ ^ 2) = 1 := by
    rw [← h]
    exact Finset.sum_congr rfl (fun i _ => (Complex.normSq_eq_norm_sq _).symm)
  rw [hs, Real.sqrt_one]

/-- A computational basis vector is a unit vector in `l2norm`.  NOTE the `k < d` hypothesis:
    `basis_vector d k` is the ZERO vector when `k ≥ d`, and then `l2norm = 0`.  Any
    `l2norm _ ≤ 1` discharge must therefore avoid the degenerate branch — this is the same
    trap as `Shor_initial_state m 0 anc = 0`. -/
theorem l2norm_basis_vector {d k : Nat} (h : k < d) :
    l2norm (FormalRV.SQIRPort.basis_vector d k) = 1 :=
  l2norm_eq_one_of_pure _ (FormalRV.Framework.Pure_State_Vector_basis_vector d k h)

/-- A well-typed circuit does not increase `l2norm`.  Combined with `l2norm_eq_one_of_pure`
    this discharges the normalisation side condition of
    `ApproxTransfer.prob_of_success_transfer_l2` for any pure input under any well-typed
    circuit.  Reuses `Descent.UnitaryNorm.norm_uc_eval_le_one` (UnitaryNorm.lean:95); no
    unitarity argument is reproved here. -/
theorem l2norm_uc_eval_le_one_of_wellTyped {n : Nat} (c : FormalRV.Framework.BaseUCom n)
    (hwt : FormalRV.Framework.UCom.WellTyped n c)
    (s : FormalRV.SQIRPort.QState (2 ^ n)) (hs : l2norm s ≤ 1) :
    l2norm (FormalRV.SQIRPort.uc_eval c s) ≤ 1 := by
  have hop : ‖(FormalRV.Framework.uc_eval c : FormalRV.Framework.Square n)‖ ≤ 1 :=
    FormalRV.Descent.UnitaryNorm.norm_uc_eval_le_one c hwt
  have hmul : l2norm (FormalRV.SQIRPort.uc_eval c s)
      ≤ ‖(FormalRV.Framework.uc_eval c : FormalRV.Framework.Square n)‖ * l2norm s :=
    l2norm_mul_le _ s
  nlinarith [l2norm_nonneg s, norm_nonneg (FormalRV.Framework.uc_eval c :
    FormalRV.Framework.Square n)]

/-! ## §4.  Concrete landing on `LayerWeld`'s banded inverse-QFT bound, and the witness. -/

/-- **The bridge in action.**  `LayerWeld.real_QFTinv_layer_banded_error_circuit` (:280) is a
    pure operator-norm statement about the exact vs. band-`c` inverse-QFT layer.  Through M2 it
    becomes a STATE-distance statement — the form M1's success transfer can consume.

    HONEST SCOPE (see also items 2–4 of the header): this is the inverse-QFT LAYER on its own
    `n` wires, for the `FormalRV.SQIRPort` copy of `real_QFTinv_layer`.  It is not composed
    with the oracle stage, it is not about `Shor_final_state`, and at `c ≤ 2` (the exactly
    Clifford+T band) the right-hand side exceeds the free two-unitary ceiling `2` whenever
    `n ≥ 2`, so it is a correct but numerically uninformative bound there. -/
theorem bandedQFTinvLayer_state_error (n c : Nat) (hn : 0 < n) (hc : 1 ≤ c)
    (s : FormalRV.SQIRPort.QState (2 ^ n)) (hs : l2norm s ≤ 1) :
    l2dist (FormalRV.SQIRPort.uc_eval (FormalRV.SQIRPort.real_QFTinv_layer n) s)
           (FormalRV.SQIRPort.uc_eval (FormalRV.Descent.LayerWeld.bandedQFTinvLayer n c) s)
      ≤ (n : ℝ) * (2 * Real.pi / 2 ^ c) :=
  l2dist_uc_eval_le_of_opNorm _ _ s _
    (FormalRV.Descent.LayerWeld.real_QFTinv_layer_banded_error_circuit n c hn hc) hs

/-- **NON-VACUITY WITNESS (hypothesis-free).**  At `n = 3`, `c = 2` on the computational basis
    state `|0⟩`, the hypotheses of `bandedQFTinvLayer_state_error` are JOINTLY satisfied by a
    genuinely non-degenerate state: `l2norm = 1`, so it is not the zero vector (which would
    satisfy `l2norm ≤ 1` trivially and make every distance bound vacuous).

    This certifies satisfiability only.  It does NOT claim the numeric bound
    `3 · 2π/4 ≈ 4.71` is useful — it is larger than the trivial ceiling `2`. -/
theorem opNormBridge_witness :
    l2norm (FormalRV.SQIRPort.basis_vector (2 ^ 3) 0) = 1
    ∧ l2dist
        (FormalRV.SQIRPort.uc_eval (FormalRV.SQIRPort.real_QFTinv_layer 3)
          (FormalRV.SQIRPort.basis_vector (2 ^ 3) 0))
        (FormalRV.SQIRPort.uc_eval (FormalRV.Descent.LayerWeld.bandedQFTinvLayer 3 2)
          (FormalRV.SQIRPort.basis_vector (2 ^ 3) 0))
      ≤ (3 : ℝ) * (2 * Real.pi / 2 ^ 2) := by
  have hone : l2norm (FormalRV.SQIRPort.basis_vector (2 ^ 3) 0) = 1 :=
    l2norm_basis_vector (by norm_num)
  exact ⟨hone, bandedQFTinvLayer_state_error 3 2 (by norm_num) (by norm_num) _
    (le_of_eq hone)⟩

/-! ## §5.  Verification gates. -/

#verify_clean FormalRV.Descent.OpNormBridge.l2norm_eq_euclidean
#verify_clean FormalRV.Descent.OpNormBridge.l2dist_eq_l2norm_sub
#verify_clean FormalRV.Descent.OpNormBridge.l2dist_eq_euclidean_dist
#verify_clean FormalRV.Descent.OpNormBridge.l2norm_mul_le
#verify_clean FormalRV.Descent.OpNormBridge.l2dist_mul_le_opNorm
#verify_clean FormalRV.Descent.OpNormBridge.l2dist_mul_le_opNorm_of_unit
#verify_clean FormalRV.Descent.OpNormBridge.l2dist_mul_le_opNorm_of_le
#verify_clean FormalRV.Descent.OpNormBridge.l2opNorm_one
#verify_clean FormalRV.Descent.OpNormBridge.l2dist_mul_opNorm_tight
#verify_clean FormalRV.Descent.OpNormBridge.l2dist_uc_eval_le
#verify_clean FormalRV.Descent.OpNormBridge.l2dist_uc_eval_le_of_opNorm
#verify_clean FormalRV.Descent.OpNormBridge.l2norm_eq_one_of_pure
#verify_clean FormalRV.Descent.OpNormBridge.l2norm_basis_vector
#verify_clean FormalRV.Descent.OpNormBridge.l2norm_uc_eval_le_one_of_wellTyped
#verify_clean FormalRV.Descent.OpNormBridge.bandedQFTinvLayer_state_error
#verify_clean FormalRV.Descent.OpNormBridge.opNormBridge_witness

end FormalRV.Descent.OpNormBridge
