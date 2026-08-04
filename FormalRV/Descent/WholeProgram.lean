/-
  FormalRV.Descent.WholeProgram
  ─────────────────────────────
  **M4 — the QPE measurement-basis stage made a PARAMETER, and the success transfer closed
  around it.**

  ## What this file is, stated without inflation

  `FormalRV.SQIRPort.probability_of_success a r N m n anc f`
  (`Shor/MainAlgorithm/QuantumAndContinuedFractions/ShorStatesAndHeadlineStatements.lean:81`)
  varies ONLY in the oracle family `f`.  The QPE skeleton — Hadamard prep, controlled powers,
  and in particular the inverse QFT — is baked into `Shor_final_state`.  So before M1 there was
  no way even to STATE a success bound for a program whose QFT stage had been replaced.

  This module punches ONE hole in that skeleton (`qpeSkel`), transfers the Born bound across the
  hole (§5), and — new in this revision — DISCHARGES the well-typedness side conditions the
  first revision carried as named hypotheses (§4).

  ## ⚠⚠⚠ THE ONE THING TO READ BEFORE CITING ANYTHING HERE

  **`Q` is a free `BaseUCom`, i.e. an arbitrary unitary AST.  It is NOT a `PPMProg`, NOT a
  `List Rot`, NOT a `Gate`, and this file contains NO compilation relation whatsoever.**  No
  theorem in this file mentions `PPMProg`, `IsCliffordT`, `RAngle`, or a T-count.  Consequently:

  > **This file does NOT prove "the whole program, including the QFT, lives in PPM and still
  > succeeds."**  It proves the *transfer half* of that statement: whatever object you eventually
  > put in the QFT slot, if you can bound its operator distance to `QFTinv m` by `ε`, the whole
  > program's success probability drops by at most `2ε`.  Supplying such an object, with a PPM
  > realization and a T-count, is the SYNTHESIS OBLIGATION and it lives in
  > `FormalRV/Descent/SynthesisObligation.lean` (agent A2), not here.  The first revision of this
  > file carried a `structure SynthesisContract` that was (i) orphaned — no theorem took it as a
  > hypothesis or concluded it — and (ii) defective (a factor-4 angle-convention collision, and
  > satisfiable by `eps = 10⁻¹⁰⁰` at `tcount = 0`).  **It has been DELETED, not repaired here.**

  ## Delivered

  §0–§1 `QState.cast` plumbing and `shorInitial_l2norm_le_one` — the Shor input state is
     (sub)normalised UNCONDITIONALLY (the `n = 0` degenerate branch, where `Shor_initial_state`
     is the ZERO vector, is handled, not assumed away).

  §2 `qpeSkel m anc f Q` — the repo's own `QPE_var_lsb` with the measurement-basis stage left as
     a parameter (two `rfl` anchors; nothing is redefined), and `qpeSkel_opError_le`: replacing
     that ONE stage moves the whole three-stage program's operator by at most the change in that
     stage — Lipschitz constant **1**, no `2^m` blow-up.

  §3 `wholeFinalState` — the corresponding final state, `rfl`-anchored to `Shor_final_state`.

  §4 **WELL-TYPEDNESS, DISCHARGED.**  `qpePhase_wellTyped`, `qpePhase_norm_le_one`,
     `qpe_var_lsb_wellTyped`, `qpeSkel_wellTyped`, and `compilerOracleFamily_wellTyped`.  The
     first revision of this file asserted in its HONEST SCOPE that `controlled_powers` "has no
     well-typedness lemma anywhere in the repo (grep-verified)".  **That claim was FALSE and is
     retracted.**  Every ingredient already existed:
       * `FormalRV.Framework.BaseUCom.npar_well_typed`      (`Core/UnitaryOps.lean:850`)
       * `FormalRV.SQIRPort.control_well_typed`             (`QPE/ControlWellTyped.lean:35`)
       * `FormalRV.SQIRPort.is_fresh_map_qubits_shift`      (`QPE/PhaseKickback/ShiftedCascade.lean:14`)
       * `FormalRV.SQIRPort.wellTyped_map_qubits_shift`     (`QPE/PhaseKickback/ShiftedCascade.lean:28`)
       * `FormalRV.Shor.QFTinvWellTyped.QFTinv_well_typed`  (`Shor/QFTinvWellTyped.lean:74`)
     The `is_fresh` direction the retracted claim said was missing — control BELOW the shifted
     block — is exactly `is_fresh_map_qubits_shift`, which has been in the repo all along.

  §5 `wholeProgram_succeeds_param` — the transfer, with `ε` explicit: success `≥ P₀ − 2ε`.
     Its oracle-side and QFT-side well-typedness hypotheses are now about the CALLER's own
     objects (`hf`, `hwtQ`) and both are discharged for the compiler's oracle family in
     `wholeProgram_shor_succeeds_param_wt`.
     §5.5 gives a joint witness at `m = 8`, `ε > 0`, `P₀ > 0`, odd `N = 15`, whose conclusion is
     STRICTLY POSITIVE — replacing the first revision's `m = 0, ε = 0, P₀ = 0` certificate.

  §6 `wholeProgram_probSuccess_of_qft_stage_uc_eval_eq` — a pure SUBSTITUTION lemma: equal
     operators ⇒ equal states ⇒ equal Born probabilities.  No compilation, no angle, no depth.
     Its `ε = 0` antecedent is PROVABLY INCOMPATIBLE with "and `Q` is Clifford+T" for `m ≥ 4`;
     see §6's docstring and the TODO for `Descent/ExactSynthesisImpossible`.

  §7 `wholeProgram_at_15_consistency_anchor` — a CONSISTENCY ANCHOR, **not** a witness.  Its
     proof term is literally `SuccessBound.compilerOracle_success_at_15`, and
     `wholeProgram_at_15_statement_eq_oracle_statement` puts that defeq on the record by `rfl`.
     New mathematical content: ZERO.  (The first revision advertised this as "the thing that
     could not previously be said at all".  It was not.)

  §8 The band obstruction, consumed from M5 — **not reproved.**  The first revision duplicated
     `BandVacuity`'s `κ` numerics and negativity result wholesale; that duplication is deleted.
     §8 states only what is NEW: the whole-program certificate at band `c` IS
     `BandVacuity.certifiedBoundL`, and at `c ≤ 2` it is strictly WEAKER than the free bound
     `0 ≤ probSuccessOfState` (M1's `probSuccessOfState_nonneg`).

  ═══════════════════════════════════════════════════════════════════════════════════════════
  ## ⚠⚠ HONEST SCOPE
  ═══════════════════════════════════════════════════════════════════════════════════════════

  **(a) What remains a hypothesis, and why.**

  1. `hwtQ : UCom.WellTyped (m + (n+anc)) Q` — well-typedness of whatever occupies the QFT slot.
     This is irreducible: `Q` is a parameter.  It is discharged at every concrete instantiation
     in this file via `QFTinvWellTyped.QFTinv_well_typed`.
  2. `hop : ‖uc_eval Q − uc_eval (QFTinv m)‖ ≤ ε` — the band/synthesis budget.  **The repo's
     supplier for this is `LayerWeld.real_QFTinv_layer_banded_error_circuit`
     (`Descent/LayerWeld.lean:280`), and it does NOT type-transfer to here.**  That theorem is
     about `FormalRV.SQIRPort.real_QFTinv_layer n : BaseUCom n`, pinned at `dim = n`, whereas
     `QPE_var_lsb` uses the `{dim}`-polymorphic `FormalRV.Framework.BaseUCom.real_QFTinv_layer`
     at `dim = m + anc`.  I re-checked: the bridge named in `QFT/IQFTDefinitions.lean:88` as
     `SQIRPort_inverse_qft_phase_ladder_eq_Framework` **does not exist** — `grep` over
     `FormalRV/` returns exactly two hits, that docstring and this paragraph.  Re-stating
     `LadderIdentify` + `LayerWeld` at general `dim` is the largest single residual on this arc.
     ⚠ **The same gap infects §8**: `BandVacuity.bandEps` is anchored (`bandEps_is_layerweld_budget`)
     to the `SQIRPort` layer at `dim = m`, while §8 feeds it to a `Q` at `dim = m + (n+anc)`.
     §8 therefore takes `hop` as a hypothesis and does NOT claim the anchor transfers.
  3. `hf : ∀ j, UCom.WellTyped anc (f j)` in the generic §5 statements — a property of the
     caller's oracle family.  DISCHARGED for the compiler's own family
     (`compilerOracleFamily_wellTyped`) from `VerifiedCircuitSizing N bits` together with
     `0 < N`; and `compilerOracleFamily_wellTyped_of_setting` takes that `0 < N` from
     `BasicSettingRelaxed`'s `a < N`, so at the Shor target NO new hypothesis is introduced.

  **(b) What this file does NOT contain.**  No `PPMProg`, no `IsCliffordT`, no `RAngle`, no
  T-count, no synthesis contract, no `run`-semantics, and no theorem whose conclusion mentions a
  compiled object.  "The whole program lives in PPM" is NOT proved here and no theorem name in
  this file should be read as claiming it.

  **(c) The `ε = 0` route is not a route to PPM.**  §6's antecedent `uc_eval Q = uc_eval (QFTinv m)`
  cannot be combined with "`Q` is exactly Clifford+T" for `m ≥ 4`: exactly-Clifford+T operators
  have entries in `ℤ[1/√2, i]` (Kliuchnikov–Maslov–Mosca / Giles–Selinger), a degree-4 extension
  of `ℚ`, while `QFTinv m` for `m ≥ 4` contains `exp(2πi/16)`, of degree `φ(16) = 8`.  §6 is a
  substitution lemma and nothing more; the only route to a PPM object is `ε > 0`.

  **(d) HOW THIS FILE WAS CHECKED.**  `Descent/StateTransfer.lean` (M1),
  `Descent/OpNormBridge.lean` (M2) and `Descent/BandVacuity.lean` (M5) had **no `.olean`** when
  this revision was written (verified by listing `.lake/build/lib/lean/FormalRV/Descent/`), so
  `lean_diagnostic_messages` on this file reports only "Imports are out of date" and cannot check
  it.  Running `lake build` is prohibited here (concurrent agents).  Every declaration below was
  therefore elaborated via `lean_run_code` against the repo's real `.olean`s, with the M1/M2/M5
  results this file consumes introduced as *stub declarations* in the throwaway snippet.  So the
  proof TERMS are checked against real signatures, and the residual risk is confined to import
  resolution and to those signatures being exactly as read from the sibling sources.
  **This file has NOT itself been elaborated by the compiler and its `#verify_clean` gates have
  NOT been run.**  First build after the siblings land is the real check.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Descent.StateTransfer
import FormalRV.Descent.OpNormBridge
import FormalRV.Descent.BandVacuity
import FormalRV.Descent.SuccessBound
import FormalRV.QPE.ControlWellTyped
import FormalRV.Shor.QFTinvWellTyped
import FormalRV.Verifier.ProofGate

-- TODO (blocked on agent A3): once `FormalRV/Descent/ExactSynthesisImpossible.lean` lands, add
--   `import FormalRV.Descent.ExactSynthesisImpossible`
-- and turn §6's prose paragraph (c) into a cited corollary, roughly
--   `qftinv_not_cliffordT (m) (hm : 4 ≤ m) : ∀ Q, uc_eval Q = uc_eval (BaseUCom.QFTinv m) →
--       ¬ IsCliffordT Q`.
-- The file did NOT exist when this revision was written (checked: `ls` reports no such file), so
-- the impossibility is stated in this file ONLY as prose, and NO theorem here asserts it.

set_option maxHeartbeats 1000000

namespace FormalRV.Descent.WholeProgram

open FormalRV.Framework
open FormalRV.SQIRPort.ApproxTransfer
open FormalRV.Descent.StateTransfer
open FormalRV.Descent.OpNormBridge
open scoped Matrix.Norms.L2Operator

/-! ## §0. `QState.cast` plumbing for the ℓ² layer.

`Shor_final_state` lives at dimension `2^m · 2^n · 2^anc` but the circuit acts at
`2^(m+(n+anc))`, so every state-level statement about it goes through `QState.cast`.  M1 needs
`2^m ∣ full_dim` at the PRODUCT dimension, M2 delivers its bound at the POWER dimension, and
these two lemmas are the (trivial) bridge.  `MeasuredQPE.prob_partial_meas_cast`
(`MeasuredQPE.lean:130`) is the existing precedent for the same `subst h; rfl` move on the Born
side; the `l2norm`/`l2dist` twins did not exist. -/

/-- `QState.cast` (a `Fin` reindex) preserves `l2norm`. -/
theorem l2norm_cast {A B : Nat} (h : A = B) (φ : FormalRV.SQIRPort.QState A) :
    l2norm (FormalRV.SQIRPort.QState.cast h φ) = l2norm φ := by
  subst h; rfl

/-- `QState.cast` preserves `l2dist`.  (The `pmDist` analogue is
`PmDistTelescope.pmDist_cast`, `:106`; this is the `ApproxTransfer` spelling.) -/
theorem l2dist_cast {A B : Nat} (h : A = B) (φ ψ : FormalRV.SQIRPort.QState A) :
    l2dist (FormalRV.SQIRPort.QState.cast h φ) (FormalRV.SQIRPort.QState.cast h ψ)
      = l2dist φ ψ := by
  subst h; rfl

/-! ## §1. The Shor input state is (sub)normalised — unconditionally.

M1's `state_transfer_compose` carries `l2norm Θ ≤ 1` for BOTH states; M2 reduces those to
`l2norm (Shor_initial_state m n anc) ≤ 1` plus well-typedness.  This section discharges the
input-state half outright.

⚠ The `n = 0` trap is real and is handled here rather than assumed away: `basis_vector (2^0) 1`
is the ZERO vector (index `1 ≥ 1 = 2^0`), so `Shor_initial_state m 0 anc = 0` and every
`l2norm ≤ 1` hypothesis would be satisfied VACUOUSLY.  `sum_normSq_basis_vector_le_one` covers
both branches, so the lemma below is true at every `n` and non-degenerate at `n ≥ 1`. -/

/-- `∑ᵢ ‖·‖²` is invariant under `QState.cast`. -/
theorem sum_normSq_QState_cast {A B : Nat} (h : A = B) (v : FormalRV.SQIRPort.QState A) :
    (∑ i : Fin B, Complex.normSq (FormalRV.SQIRPort.QState.cast h v i 0))
      = ∑ i : Fin A, Complex.normSq (v i 0) := by
  subst h; rfl

/-- A computational basis vector has total mass `≤ 1` — mass `1` when the index is in range
(`Pure_State_Vector_basis_vector`, `Core/QuantumLib.lean:674`) and mass `0` when it is not.
The second branch is the `n = 0` degeneracy. -/
theorem sum_normSq_basis_vector_le_one (d k : Nat) :
    (∑ i : Fin d, Complex.normSq (FormalRV.Framework.basis_vector d k i 0)) ≤ 1 := by
  by_cases h : k < d
  · exact le_of_eq (FormalRV.Framework.Pure_State_Vector_basis_vector d k h)
  · have hz : ∀ i : Fin d, Complex.normSq (FormalRV.Framework.basis_vector d k i 0) = 0 := by
      intro i
      rw [FormalRV.Framework.basis_vector_apply, if_neg (by omega : ¬ (i.val = k))]
      simp
    rw [Finset.sum_congr rfl (fun i _ => hz i)]
    simp

/-- Total mass of the Shor input state `|0⟩_m ⊗ |1⟩_n ⊗ |0⟩_anc` is `≤ 1`, at every
`(m, n, anc)`.  Reuses `kron_vec_normSq_sum` (`QuantumLib.lean:352`) and
`Pure_State_Vector_kron_zeros` (`:695`) — the tensor mass factorisation is not reproved. -/
theorem sum_normSq_Shor_initial_state_le_one (m n anc : Nat) :
    (∑ i : Fin (2 ^ (m + (n + anc))),
        Complex.normSq (FormalRV.SQIRPort.Shor_initial_state m n anc i 0)) ≤ 1 := by
  unfold FormalRV.SQIRPort.Shor_initial_state
  rw [sum_normSq_QState_cast, FormalRV.Framework.kron_vec_normSq_sum,
      FormalRV.Framework.kron_vec_normSq_sum,
      FormalRV.Framework.Pure_State_Vector_kron_zeros m,
      FormalRV.Framework.Pure_State_Vector_kron_zeros anc, one_mul, mul_one]
  exact sum_normSq_basis_vector_le_one (2 ^ n) 1

/-- **★ The Shor input state is (sub)normalised, with NO hypotheses.**  This is one of the two
`l2norm _ ≤ 1` side conditions that appear as HYPOTHESES in ≥ 10 places across the repo
(`Shor/Approx/SuccessStable.lean:30,31`,
`Shor/GidneyInPlace/Deviation/Proof/E2SuccessDeviation.lean:193,194`, …); combined with
`OpNormBridge.l2norm_uc_eval_le_one_of_wellTyped` it discharges the final-state half too.

⚠ Not novel in kind, and the previous revision's "a HYPOTHESIS in every one of them" was FALSE:
`pmNorm _ ≤ 1` is already a CONCLUSION at
`Audit/GidneyEkera2021/Deviation/Resource/EHResourceRealCircuitCapstone.lean:155,201`,
`Audit/GidneyEkera2021/Modexp/MulFold/EHMulSuccess.lean:354` and
`Audit/GidneyEkera2021/Modexp/TwoBaseFold/EHTwoBaseFoldNorm.lean:149` (all four verified).
What is new here is only the `l2norm` spelling for `Shor_initial_state` specifically. -/
theorem shorInitial_l2norm_le_one (m n anc : Nat) :
    l2norm (FormalRV.SQIRPort.Shor_initial_state m n anc) ≤ 1 := by
  unfold l2norm
  rw [show (∑ i : Fin (2 ^ (m + (n + anc))),
        ‖FormalRV.SQIRPort.Shor_initial_state m n anc i 0‖ ^ 2)
      = ∑ i : Fin (2 ^ (m + (n + anc))),
          Complex.normSq (FormalRV.SQIRPort.Shor_initial_state m n anc i 0) from
    Finset.sum_congr rfl (fun i _ => (Complex.normSq_eq_norm_sq _).symm)]
  rw [show (1:ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (sum_normSq_Shor_initial_state_le_one m n anc)

/-! ## §2. The QPE skeleton with a PARAMETRIC measurement-basis stage.

`QPE_var_lsb m anc f` (`QuantumPrimitives.lean:186`) unfolds to `QPE_var m anc (f ∘ revIndex m)`
= `BaseUCom.QPE m anc (fun i => map_qubits (·+m) (f (revIndex m i)))`
= `npar_H m ⨾ controlled_powers … m ⨾ QFTinv m` (`QPE/QPE.lean:251`) — THREE circuit stages.

`qpeSkel` is that term with the third stage as a parameter.  Both anchors below are `rfl`:
NOTHING is redefined, the hole is punched in the repo's own object. -/

/-- The controlled-powers (phase-kickback) stage of `QPE_var_lsb`, named so its contractivity
can be quoted as a single lemma. -/
noncomputable def qpePhase (m anc : Nat) (f : Nat → FormalRV.Framework.BaseUCom anc) :
    FormalRV.Framework.BaseUCom (m + anc) :=
  BaseUCom.controlled_powers
    (fun i => FormalRV.SQIRPort.map_qubits (fun q => m + q) (f (FormalRV.SQIRPort.revIndex m i))) m

/-- **The QPE skeleton with the measurement-basis stage `Q` left as a parameter.**
⚠ `Q` is an arbitrary `BaseUCom`.  Nothing in this file constrains it to be a compiled object. -/
noncomputable def qpeSkel (m anc : Nat) (f : Nat → FormalRV.Framework.BaseUCom anc)
    (Q : FormalRV.Framework.BaseUCom (m + anc)) : FormalRV.Framework.BaseUCom (m + anc) :=
  UCom.seq (BaseUCom.npar_H m) (UCom.seq (qpePhase m anc f) Q)

/-- **ANCHOR 1 (`rfl`).**  At `Q := QFTinv m` the skeleton IS the repo's `QPE_var_lsb`.  So
every statement below about `qpeSkel` is a statement about the object `Shor_final_state` and
`probability_of_success` are built from — not a parallel construction. -/
theorem qpeSkel_QFTinv (m anc : Nat) (f : Nat → FormalRV.Framework.BaseUCom anc) :
    qpeSkel m anc f (BaseUCom.QFTinv m) = FormalRV.SQIRPort.QPE_var_lsb m anc f := rfl

/-- **ANCHOR 2 (`rfl`).**  The three-factor matrix form (`uc_eval` composes right-to-left). -/
theorem uc_eval_qpeSkel (m anc : Nat) (f : Nat → FormalRV.Framework.BaseUCom anc)
    (Q : FormalRV.Framework.BaseUCom (m + anc)) :
    (uc_eval (qpeSkel m anc f Q) : Square (m + anc))
      = uc_eval Q * uc_eval (qpePhase m anc f) * uc_eval (BaseUCom.npar_H m) := rfl

/-- The Hadamard prep stage is a contraction.  Reuses `BaseUCom.npar_H_well_typed` and
`UnitaryNorm.norm_uc_eval_le_one` (`Descent/UnitaryNorm.lean:95`). -/
theorem norm_uc_eval_npar_H_le_one (m anc : Nat) (hd : 0 < m + anc) :
    ‖(uc_eval (BaseUCom.npar_H m) : Square (m + anc))‖ ≤ 1 :=
  FormalRV.Descent.UnitaryNorm.norm_uc_eval_le_one _
    (BaseUCom.npar_H_well_typed m (Nat.le_add_right m anc) hd)

/-- **★★ THE PROPAGATION LEMMA — the QFT-stage error IS the whole-program error.**

Replacing only the measurement-basis stage changes the whole three-stage program's operator by
at most the change in that stage — Lipschitz constant **1**, no `2^m` blow-up, no telescoping.
This is what makes a bound proved about the inverse-QFT LAYER alone control the entire program.

`hphase` is DISCHARGED by §4's `qpePhase_norm_le_one` for any well-typed oracle family; it is
kept as a hypothesis here only so that the lemma stays usable at an `f` for which the caller has
contractivity by some other route. -/
theorem qpeSkel_opError_le (m anc : Nat) (f : Nat → FormalRV.Framework.BaseUCom anc)
    (Q Q' : FormalRV.Framework.BaseUCom (m + anc)) (hd : 0 < m + anc)
    (hphase : ‖(uc_eval (qpePhase m anc f) : Square (m + anc))‖ ≤ 1) :
    ‖(uc_eval (qpeSkel m anc f Q) : Square (m + anc)) - uc_eval (qpeSkel m anc f Q')‖
      ≤ ‖(uc_eval Q : Square (m + anc)) - uc_eval Q'‖ := by
  set A : Square (m + anc) := uc_eval Q with hA
  set B : Square (m + anc) := uc_eval Q' with hB
  set P : Square (m + anc) := uc_eval (qpePhase m anc f) with hP
  set H : Square (m + anc) := uc_eval (BaseUCom.npar_H m) with hH
  have hHn : ‖H‖ ≤ 1 := norm_uc_eval_npar_H_le_one m anc hd
  rw [uc_eval_qpeSkel, uc_eval_qpeSkel]
  have hsub : A * P * H - B * P * H = (A - B) * P * H := by
    rw [Matrix.sub_mul, Matrix.sub_mul]
  rw [hsub]
  calc ‖(A - B) * P * H‖ ≤ ‖(A - B) * P‖ * ‖H‖ := norm_mul_le _ _
    _ ≤ (‖A - B‖ * ‖P‖) * ‖H‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (‖A - B‖ * 1) * 1 := by
        refine mul_le_mul ?_ hHn (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hphase (norm_nonneg _)
    _ = ‖A - B‖ := by ring

/-- Plug-in form: an operator budget `ε` on the QFT stage is an operator budget `ε` on the
whole program. -/
theorem qpeSkel_opError_le_of_bound (m anc : Nat) (f : Nat → FormalRV.Framework.BaseUCom anc)
    (Q Q' : FormalRV.Framework.BaseUCom (m + anc)) (ε : ℝ) (hd : 0 < m + anc)
    (hphase : ‖(uc_eval (qpePhase m anc f) : Square (m + anc))‖ ≤ 1)
    (hop : ‖(uc_eval Q : Square (m + anc)) - uc_eval Q'‖ ≤ ε) :
    ‖(uc_eval (qpeSkel m anc f Q) : Square (m + anc)) - uc_eval (qpeSkel m anc f Q')‖ ≤ ε :=
  le_trans (qpeSkel_opError_le m anc f Q Q' hd hphase) hop

/-! ## §3. The final state with the parametric measurement-basis stage. -/

/-- **The final state of the skeleton with stage `Q`.**  `Shor_final_state`
(`ShorStatesAndHeadlineStatements.lean:73`) with the measurement-basis stage replaced by `Q`.
The `QState.cast` and its proof are copied verbatim from `Shor_final_state` so that the anchor
below is `rfl`. -/
noncomputable def wholeFinalState (m n anc : Nat)
    (f : Nat → FormalRV.Framework.BaseUCom (n + anc))
    (Q : FormalRV.Framework.BaseUCom (m + (n + anc))) :
    FormalRV.SQIRPort.QState (2 ^ m * 2 ^ n * 2 ^ anc) :=
  FormalRV.SQIRPort.QState.cast (by rw [pow_add, pow_add, mul_assoc])
    (FormalRV.SQIRPort.uc_eval (qpeSkel m (n + anc) f Q)
      (FormalRV.SQIRPort.Shor_initial_state m n anc))

/-- **ANCHOR 3 (`rfl`).**  At the ideal QFT stage this state IS `Shor_final_state`. -/
theorem wholeFinalState_QFTinv (m n anc : Nat)
    (f : Nat → FormalRV.Framework.BaseUCom (n + anc)) :
    wholeFinalState m n anc f (BaseUCom.QFTinv m) = FormalRV.SQIRPort.Shor_final_state m n anc f :=
  rfl

/-- The whole-program operator error, from the QFT-stage operator error. -/
theorem wholeProgram_opError_le (m n anc : Nat)
    (f : Nat → FormalRV.Framework.BaseUCom (n + anc))
    (Q : FormalRV.Framework.BaseUCom (m + (n + anc))) (ε : ℝ) (hd : 0 < m + (n + anc))
    (hphase : ‖(uc_eval (qpePhase m (n + anc) f) : Square (m + (n + anc)))‖ ≤ 1)
    (hop : ‖(uc_eval Q : Square (m + (n + anc))) - uc_eval (BaseUCom.QFTinv m)‖ ≤ ε) :
    ‖(uc_eval (qpeSkel m (n + anc) f Q) : Square (m + (n + anc)))
        - uc_eval (FormalRV.SQIRPort.QPE_var_lsb m (n + anc) f)‖ ≤ ε := by
  rw [← qpeSkel_QFTinv m (n + anc) f]
  exact qpeSkel_opError_le_of_bound m (n + anc) f Q (BaseUCom.QFTinv m) ε hd hphase hop

/-- **M2 IN ACTION.**  The whole-program operator error becomes an ℓ² STATE distance, at the
product dimension M1 consumes.  Reuses `OpNormBridge.l2dist_uc_eval_le_of_opNorm` (`:231`) and
§1's unconditional input-state bound. -/
theorem wholeFinalState_l2dist_le (m n anc : Nat)
    (f : Nat → FormalRV.Framework.BaseUCom (n + anc))
    (Q : FormalRV.Framework.BaseUCom (m + (n + anc))) (ε : ℝ)
    (hskel : ‖(uc_eval (qpeSkel m (n + anc) f Q) : Square (m + (n + anc)))
        - uc_eval (FormalRV.SQIRPort.QPE_var_lsb m (n + anc) f)‖ ≤ ε) :
    l2dist (wholeFinalState m n anc f Q) (FormalRV.SQIRPort.Shor_final_state m n anc f) ≤ ε := by
  rw [← wholeFinalState_QFTinv m n anc f]
  unfold wholeFinalState
  rw [l2dist_cast]
  exact l2dist_uc_eval_le_of_opNorm _ _ _ ε hskel (shorInitial_l2norm_le_one m n anc)

/-- The parametric final state is (sub)normalised whenever the skeleton is well typed.
Reuses `OpNormBridge.l2norm_uc_eval_le_one_of_wellTyped` (`:266`). -/
theorem wholeFinalState_l2norm_le_one (m n anc : Nat)
    (f : Nat → FormalRV.Framework.BaseUCom (n + anc))
    (Q : FormalRV.Framework.BaseUCom (m + (n + anc)))
    (hwt : UCom.WellTyped (m + (n + anc)) (qpeSkel m (n + anc) f Q)) :
    l2norm (wholeFinalState m n anc f Q) ≤ 1 := by
  unfold wholeFinalState
  rw [l2norm_cast]
  exact l2norm_uc_eval_le_one_of_wellTyped _ hwt _ (shorInitial_l2norm_le_one m n anc)

/-- The IDEAL final state is (sub)normalised whenever `QPE_var_lsb` is well typed — and §4
discharges that hypothesis outright. -/
theorem shorFinal_l2norm_le_one (m n anc : Nat)
    (f : Nat → FormalRV.Framework.BaseUCom (n + anc))
    (hwt : UCom.WellTyped (m + (n + anc)) (FormalRV.SQIRPort.QPE_var_lsb m (n + anc) f)) :
    l2norm (FormalRV.SQIRPort.Shor_final_state m n anc f) ≤ 1 := by
  rw [← wholeFinalState_QFTinv m n anc f]
  exact wholeFinalState_l2norm_le_one m n anc f _ (by rw [qpeSkel_QFTinv]; exact hwt)

/-! ## §4. WELL-TYPEDNESS OF THE SKELETON — DISCHARGED.

The previous revision of this file claimed, in its HONEST SCOPE (a)(1), that
`BaseUCom.controlled_powers` has "no well-typedness lemma anywhere in the repo (grep-verified)"
and that the needed `is_fresh` direction was missing.  **Both halves of that claim were false.**
`is_fresh_map_qubits_shift` (`QPE/PhaseKickback/ShiftedCascade.lean:14`) is exactly the
control-below-the-shifted-block direction, and the assembly pattern below is the same one
already used at `Shor/GidneyInPlace/QPE/Spec/QpeStageWellTyped.lean:107`.  Nothing here is new
mathematics; it is a reuse the previous revision failed to find.

⚠ Note what the section does NOT remove: `hwtQ` for the parametric stage `Q` is irreducible
(`Q` is a parameter), and `hop` is untouched. -/

/-- **The controlled-powers stage is well typed**, given a well-typed oracle family.
`npar_well_typed` (`Core/UnitaryOps.lean:850`) over `control_well_typed`
(`QPE/ControlWellTyped.lean:35`), whose two side conditions are `is_fresh_map_qubits_shift`
(`ShiftedCascade.lean:14`, needs the loop index `k < m`) and `wellTyped_map_qubits_shift`
(`ShiftedCascade.lean:28`). -/
theorem qpePhase_wellTyped (m anc : Nat) (f : Nat → FormalRV.Framework.BaseUCom anc)
    (hd : 0 < m + anc) (hf : ∀ j, UCom.WellTyped anc (f j)) :
    UCom.WellTyped (m + anc) (qpePhase m anc f) := by
  unfold qpePhase BaseUCom.controlled_powers
  refine BaseUCom.npar_well_typed m _ hd (fun k hk => ?_)
  exact FormalRV.SQIRPort.control_well_typed k _ (by omega)
    (FormalRV.SQIRPort.is_fresh_map_qubits_shift _ hk)
    (FormalRV.SQIRPort.wellTyped_map_qubits_shift _ (hf _))

/-- **★ `hphase` DISCHARGED.**  The controlled-powers stage is a contraction whenever the oracle
family is well typed — no longer a named hypothesis of the arc. -/
theorem qpePhase_norm_le_one (m anc : Nat) (f : Nat → FormalRV.Framework.BaseUCom anc)
    (hd : 0 < m + anc) (hf : ∀ j, UCom.WellTyped anc (f j)) :
    ‖(uc_eval (qpePhase m anc f) : Square (m + anc))‖ ≤ 1 :=
  FormalRV.Descent.UnitaryNorm.norm_uc_eval_le_one _ (qpePhase_wellTyped m anc f hd hf)

/-- **`hwt_comp` DISCHARGED, modulo `Q`.**  The parametric skeleton is well typed given the
oracle family and the stage `Q`. -/
theorem qpeSkel_wellTyped (m anc : Nat) (f : Nat → FormalRV.Framework.BaseUCom anc)
    (Q : FormalRV.Framework.BaseUCom (m + anc)) (hd : 0 < m + anc)
    (hf : ∀ j, UCom.WellTyped anc (f j)) (hwtQ : UCom.WellTyped (m + anc) Q) :
    UCom.WellTyped (m + anc) (qpeSkel m anc f Q) :=
  UCom.WellTyped.seq (BaseUCom.npar_H_well_typed m (Nat.le_add_right m anc) hd)
    (UCom.WellTyped.seq (qpePhase_wellTyped m anc f hd hf) hwtQ)

/-- **★ `hwt_ideal` DISCHARGED.**  `QPE_var_lsb m anc f` is well typed at every `m`, `anc`,
given a well-typed oracle family — via ANCHOR 1 and
`QFTinvWellTyped.QFTinv_well_typed` (`Shor/QFTinvWellTyped.lean:74`). -/
theorem qpe_var_lsb_wellTyped (m anc : Nat) (f : Nat → FormalRV.Framework.BaseUCom anc)
    (hd : 0 < m + anc) (hf : ∀ j, UCom.WellTyped anc (f j)) :
    UCom.WellTyped (m + anc) (FormalRV.SQIRPort.QPE_var_lsb m anc f) :=
  qpeSkel_wellTyped m anc f (BaseUCom.QFTinv m) hd hf
    (FormalRV.Shor.QFTinvWellTyped.QFTinv_well_typed m (Nat.le_add_right m anc) hd)

/-- The Shor register is nonempty at every `m` and `bits`, because
`sqir_modmult_rev_anc bits = 3·bits + 11 ≥ 11`.  So `hd` is free at the Shor target. -/
theorem shorDim_pos (m bits : Nat) :
    0 < m + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits) := by
  unfold FormalRV.BQAlgo.sqir_modmult_rev_anc
  omega

/-- **★★ `hf` DISCHARGED at the compiler's own oracle family.**  Every iterate of
`SuccessBound.compilerOracleFamily` is well typed, from `VerifiedCircuitSizing`'s three
inequalities plus `0 < N` — no new hypothesis at the Shor target, since `BasicSettingRelaxed`
already carries `a < N`.

Route, all reused: `SuccessBound.compilerOracle_toGate` (`SuccessBound.lean:78`) rewrites the
family's gate to `modmult_MCP_gate`; `BQAlgo.modmult_MCP_gate_wellTyped`
(`ModMult/Internal/AccumulatorRange/CleanBundleAndAdapter.lean:455`) types it; and
`BQAlgo.wellTyped_toUCom_of_Gate_WellTyped` (`Arithmetic/GateToUCom.lean:500`) transports to
`UCom.WellTyped`.  `modmult_total_dim bits = bits + sqir_modmult_rev_anc bits` definitionally
(`ModMult/ModMultDef.lean:81`). -/
theorem compilerOracleFamily_wellTyped (a ainv N bits : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) (j : Nat) :
    UCom.WellTyped (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
      (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits j) := by
  unfold FormalRV.Descent.SuccessBound.compilerOracleFamily
  rw [FormalRV.Descent.SuccessBound.compilerOracle_toGate]
  exact FormalRV.BQAlgo.wellTyped_toUCom_of_Gate_WellTyped _ _
    (FormalRV.BQAlgo.modmult_MCP_gate_wellTyped bits N _ _ hbits hN_pos hN hN2)

/-- The same, packaged from the two predicates the relaxed capstone already carries. -/
theorem compilerOracleFamily_wellTyped_of_setting (a ainv r N m bits : Nat)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N m bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits) (j : Nat) :
    UCom.WellTyped (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
      (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits j) :=
  compilerOracleFamily_wellTyped a ainv N bits h_sizing.1
    (Nat.lt_of_le_of_lt (Nat.zero_le a) h_basic_r.1.2) h_sizing.2.1 h_sizing.2.2 j

/-!
### Where the synthesis obligation went

The previous revision defined `structure SynthesisContract` and `def trivialSynthesis` here.
Both are **DELETED**.  They were orphaned (no theorem in the file took the structure as a
hypothesis or concluded it) and defective: the `synth_accurate` field fed `RAngleN.val = π/2^exp`
straight into `controlled_Rz`'s `lam`, colliding by a factor of 4 with the convention
`Prims.lean:835-843` states (rung at distance `d` is `controlled_Rz(−π/2^d)`, whose single-qubit
Pauli angle is `π/2^(d+2)`) and `QPE/QPE.lean:50-54` implements (`controlled_Rz q t lam` halves
`lam` into its `Rz` factors), and the field set was satisfiable by
`eps = 10⁻¹⁰⁰` at `tcount = 0` (nothing related `tcount` to `eps`, and nothing related `ppm` to
`synth`).  The repaired obligation lives in `FormalRV/Descent/SynthesisObligation.lean`
(agent A2).  **Do not re-add a contract to this file.** -/

/-! ## §5. THE TRANSFER — success across the parametric stage, with `ε` explicit. -/

/-- **★★ M4 TRANSFER THEOREM (state level).**  The three-stage program `npar_H ⨾ qpePhase ⨾ Q`
succeeds with probability at least `P₀ − 2ε`, where `ε` is the operator-norm distance from `Q`
to `QFTinv m`.

⚠ `Q` is an arbitrary `BaseUCom`.  This theorem contains no compilation relation and says
nothing about `Q` living in any IR.

The route: `hop` (QFT-stage operator error) → §2 `qpeSkel_opError_le` (whole-program operator
error, constant 1) → M2 `OpNormBridge.l2dist_uc_eval_le_of_opNorm` (state distance) → M1
`StateTransfer.state_transfer_compose` (Born transfer, constant 2).

The three hypotheses the previous revision carried (`hphase`, `hwt_ideal`, `hwt_comp`) are gone:
they are all derived from §4 out of `hf` — a property of the caller's own oracle family, itself
discharged for the compiler's family by `compilerOracleFamily_wellTyped`. -/
theorem wholeProgram_succeeds_param (a r N m n anc : Nat)
    (f : Nat → FormalRV.Framework.BaseUCom (n + anc))
    (Q : FormalRV.Framework.BaseUCom (m + (n + anc))) (P₀ ε : ℝ)
    (hd : 0 < m + (n + anc))
    (h_ideal : FormalRV.SQIRPort.probability_of_success a r N m n anc f ≥ P₀)
    (hf : ∀ j, UCom.WellTyped (n + anc) (f j))
    (hwtQ : UCom.WellTyped (m + (n + anc)) Q)
    (hop : ‖(uc_eval Q : Square (m + (n + anc))) - uc_eval (BaseUCom.QFTinv m)‖ ≤ ε) :
    probSuccessOfState a r N m (wholeFinalState m n anc f Q) ≥ P₀ - 2 * ε := by
  have hphase : ‖(uc_eval (qpePhase m (n + anc) f) : Square (m + (n + anc)))‖ ≤ 1 :=
    qpePhase_norm_le_one m (n + anc) f hd hf
  refine state_transfer_compose a r N m (FormalRV.Shor.Approx.shor_dvd m n anc)
    (wholeFinalState m n anc f Q) (FormalRV.SQIRPort.Shor_final_state m n anc f) P₀ ε
    h_ideal
    (wholeFinalState_l2norm_le_one m n anc f Q (qpeSkel_wellTyped m (n + anc) f Q hd hf hwtQ))
    (shorFinal_l2norm_le_one m n anc f (qpe_var_lsb_wellTyped m (n + anc) f hd hf))
    ?_
  exact wholeFinalState_l2dist_le m n anc f Q ε
    (wholeProgram_opError_le m n anc f Q ε hd hphase hop)

/-- **★★ THE TRANSFER AT THE SHOR TARGET.**  `P₀ = κ/(log₂N)⁴` supplied by
`SuccessBound.compilerOracle_success_bound_relaxed` — the RELAXED, odd-modulus-admitting route
(`VanillaRelaxed.strict_hyps_force_pow2` proves the strict hypotheses force `N` to be a power of
two).  The oracle family is the one the `Descent` compiler consumes.

Only TWO hypotheses about circuits survive, and both are about `Q`: `hwtQ` and `hop`.  Oracle
well-typedness and register nonemptiness are discharged internally. -/
theorem wholeProgram_shor_succeeds_param
    (a ainv r N m bits : Nat)
    (Q : FormalRV.Framework.BaseUCom
          (m + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits))) (ε : ℝ)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N m bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1)
    (hwtQ : UCom.WellTyped (m + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)) Q)
    (hop : ‖(uc_eval Q : Square (m + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)))
        - uc_eval (BaseUCom.QFTinv m)‖ ≤ ε) :
    probSuccessOfState a r N m
        (wholeFinalState m bits (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits) Q)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 - 2 * ε :=
  wholeProgram_succeeds_param a r N m bits (FormalRV.BQAlgo.sqir_modmult_rev_anc bits) _ Q _ ε
    (shorDim_pos m bits)
    (FormalRV.Descent.SuccessBound.compilerOracle_success_bound_relaxed
      a ainv r N m bits h_basic_r h_sizing h_inv)
    (compilerOracleFamily_wellTyped_of_setting a ainv r N m bits h_basic_r h_sizing)
    hwtQ hop

/-! ### §5.5 — A NON-DEGENERATE JOINT WITNESS.

The previous revision's satisfiability certificate fired only at `m = 0`, `ε = 0`, `P₀ = 0` —
precisely the degeneracy the arc was written to defeat.  With §4 in place a genuinely
non-degenerate one is available: `m = 8` phase wires, `ε > 0` STRICTLY, odd modulus `N = 15`,
and a conclusion that is STRICTLY POSITIVE.

⚠ HONESTY, spelled out: the witness instantiates `Q := QFTinv 8`, i.e. the ideal stage.  It is
non-degenerate in `m`, in `ε`, in `P₀`, and in `N` — but it does NOT exhibit a compiled `Q`.
No object in this repo currently carries a PROVED operator bound against
`Framework.BaseUCom.QFTinv m` at `dim = m + anc`; see HONEST SCOPE (a)(2). -/

/-- The `N = 15` register is nonempty and `QFTinv 8` is well typed on it. -/
theorem qftinv8_wellTyped_at_15 :
    UCom.WellTyped (8 + (5 + FormalRV.BQAlgo.sqir_modmult_rev_anc 5))
      (BaseUCom.QFTinv 8) :=
  FormalRV.Shor.QFTinvWellTyped.QFTinv_well_typed 8
    (by unfold FormalRV.BQAlgo.sqir_modmult_rev_anc; omega) (shorDim_pos 8 5)

/-- **A JOINT WITNESS FOR THE STATEMENT FORM — but the `ε` is SLACK, not approximation.**

`m = 8 ≥ 1`, odd `N = 15`, and every hypothesis of `wholeProgram_shor_succeeds_param` is PROVED,
not assumed.  That much is real, and it is strictly more than the previous revision's
`m = 0, ε = 0, P₀ = 0` certificate.

⚠ **HONEST SCOPE (audit 2026-07-29).**  Do NOT read this as exercising the `ε > 0` route.  The
exhibited `Q` is `BaseUCom.QFTinv 8` — the IDEAL inverse QFT — whose TRUE operator error is
**zero**; that is why `hop` is discharged by `simp only [sub_self, norm_zero]`.  The `ε = κ/324` is
a freely chosen parameter of the *statement*, so the conclusion is a strict WEAKENING of the
pre-existing `SuccessBound.compilerOracle_success_at_15`, and an auditor derived it from that
theorem plus `κ_pos` by a single `linarith`.  New mathematical content at this instance: none.

An honest `ε > 0` witness requires a `Q` with PROVED NONZERO distance to `QFTinv`, which needs the
dimension bridge named in §8 (`bandEps` is anchored at `dim = m`; this `Q` lives at
`dim = m + (n + anc)`).  Named, not hidden. -/
theorem param_witness_at_15 :
    probSuccessOfState 2 4 15 8
        (wholeFinalState 8 5 (FormalRV.BQAlgo.sqir_modmult_rev_anc 5)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily 2 8 15 5)
          (BaseUCom.QFTinv 8))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 - 2 * (FormalRV.SQIRPort.κ / 324) := by
  refine wholeProgram_shor_succeeds_param 2 8 4 15 8 5 (BaseUCom.QFTinv 8)
    (FormalRV.SQIRPort.κ / 324)
    FormalRV.Shor.ProgramAdapters.witness15_basic
    FormalRV.Shor.ProgramAdapters.witness15_sizing
    FormalRV.Shor.ProgramAdapters.witness15_inv
    qftinv8_wellTyped_at_15 ?_
  have hκ := FormalRV.SQIRPort.κ_pos
  simp only [sub_self, norm_zero]
  linarith

/-- **The two numeric positivity facts behind `param_witness_at_15`'s parameters.**

`0 < κ/324` and `0 < κ/(log₂ 15)⁴ − 2·(κ/324)`, so the bound `param_witness_at_15` states is not
trivially true.  `Nat.log2 15 = 3` is reused from `BandVacuity.log2_15`, not reproved.

⚠ **HONEST SCOPE (audit 2026-07-29).**  This is ARITHMETIC ONLY — no state, no circuit, no
`probSuccessOfState` appears in the statement.  It was previously named `…_nondegenerate`, which
overclaimed: positivity of a chosen `ε` does not make the WITNESS non-degenerate, because the `Q`
it exhibits has true error zero (see `param_witness_at_15`). -/
theorem param_witness_at_15_bound_positive :
    (0:ℝ) < FormalRV.SQIRPort.κ / 324 ∧
      (0:ℝ) < FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 - 2 * (FormalRV.SQIRPort.κ / 324) := by
  have hκ := FormalRV.SQIRPort.κ_pos
  refine ⟨by linarith, ?_⟩
  rw [FormalRV.Descent.BandVacuity.log2_15]
  norm_num
  linarith

/-- **The reduction shape for supplying `ε` from the repo's AQFT budget.**

`ApproxQFT.aqft_ladder_error_budget` (`Core/ApproxQFT.lean:75`) →
`LadderProd.compileLadder_error_le_tail` (`:311`) →
`LadderIdentify.real_QFTinv_layer_banded_error` (`:435`) →
`LayerWeld.real_QFTinv_layer_banded_error_circuit` (`:280`) delivers exactly
`‖uc_eval (real_QFTinv_layer m) − uc_eval (bandedQFTinvLayer m c)‖ ≤ m·(2π/2^c)`.

⚠⚠ It does NOT type-transfer into this file: that chain is about
`FormalRV.SQIRPort.real_QFTinv_layer m : BaseUCom m`, while `QPE_var_lsb` uses the
`{dim}`-polymorphic `Framework.BaseUCom.real_QFTinv_layer` at `dim = m + anc`.  See HONEST
SCOPE (a)(2).  This lemma therefore takes the layer bound as a HYPOTHESIS and records the
plug-in; when the `SQIRPort ↔ Framework` layer bridge lands, `hlayer` is discharged. -/
theorem banded_eps_of_layer_bound (m n anc c : Nat)
    (f : Nat → FormalRV.Framework.BaseUCom (n + anc))
    (Q : FormalRV.Framework.BaseUCom (m + (n + anc)))
    (hd : 0 < m + (n + anc))
    (hf : ∀ j, UCom.WellTyped (n + anc) (f j))
    (hlayer : ‖(uc_eval Q : Square (m + (n + anc))) - uc_eval (BaseUCom.QFTinv m)‖
        ≤ (m : ℝ) * (2 * Real.pi / 2 ^ c)) :
    l2dist (wholeFinalState m n anc f Q) (FormalRV.SQIRPort.Shor_final_state m n anc f)
      ≤ (m : ℝ) * (2 * Real.pi / 2 ^ c) :=
  wholeFinalState_l2dist_le m n anc f Q _
    (wholeProgram_opError_le m n anc f Q _ hd (qpePhase_norm_le_one m (n + anc) f hd hf) hlayer)

/-! ## §6. THE SUBSTITUTION LEMMA — equal operators, equal Born probabilities.

⚠⚠ **This section is NOT a compilation result and NOT an "exact synthesis" result.**  It says
only: if two circuits induce the SAME matrix in the QFT slot, the resulting final states are
equal, hence their success probabilities are equal.  There is no angle, no depth, no IR, and no
claim that any Clifford+T or PPM object satisfies the antecedent.

Indeed the antecedent CANNOT be satisfied by an exactly-Clifford+T `Q` once `m ≥ 4`: such
operators have all entries in `ℤ[1/√2, i]` (Kliuchnikov–Maslov–Mosca / Giles–Selinger), which is
degree 4 over `ℚ`, whereas `QFTinv m` for `m ≥ 4` contains `exp(2πi/16)`, of degree `φ(16) = 8`.
So `uc_eval Q = uc_eval (QFTinv m)` and `IsCliffordT Q` are JOINTLY UNSATISFIABLE for `m ≥ 4`,
and the only route to a fault-tolerant realization is `ε > 0` through the synthesis obligation.

⚠ That impossibility is stated here as PROSE ONLY.  It is agent A3's deliverable in
`FormalRV/Descent/ExactSynthesisImpossible.lean`, which did not exist when this revision was
written.  **No theorem in this file asserts it.**  See the TODO comment above the namespace. -/

/-- Congruence of the state action along an operator equality.  Needed because
`FormalRV.SQIRPort.uc_eval c ψ` is `Framework.uc_eval c * ψ` at a `def`-wrapped `QState`, so the
`HMul` instance does not synthesise if the product is written out explicitly. -/
theorem uc_eval_state_congr {d : Nat} (c₁ c₂ : FormalRV.Framework.BaseUCom d)
    (h : (uc_eval c₁ : Square d) = uc_eval c₂) (ψ : FormalRV.SQIRPort.QState (2 ^ d)) :
    FormalRV.SQIRPort.uc_eval c₁ ψ = FormalRV.SQIRPort.uc_eval c₂ ψ := by
  unfold FormalRV.SQIRPort.uc_eval
  rw [h]

/-- If the stage in the QFT slot has the same operator as `QFTinv m`, the final state IS
`Shor_final_state`.  A substitution fact; no compilation content. -/
theorem wholeFinalState_eq_of_uc_eval_eq (m n anc : Nat)
    (f : Nat → FormalRV.Framework.BaseUCom (n + anc))
    (Q : FormalRV.Framework.BaseUCom (m + (n + anc)))
    (hQ : (uc_eval Q : Square (m + (n + anc))) = uc_eval (BaseUCom.QFTinv m)) :
    wholeFinalState m n anc f Q = FormalRV.SQIRPort.Shor_final_state m n anc f := by
  have hskel : (uc_eval (qpeSkel m (n + anc) f Q) : Square (m + (n + anc)))
      = uc_eval (qpeSkel m (n + anc) f (BaseUCom.QFTinv m)) := by
    rw [uc_eval_qpeSkel, uc_eval_qpeSkel, hQ]
  rw [← wholeFinalState_QFTinv m n anc f]
  unfold wholeFinalState
  congr 1
  exact uc_eval_state_congr _ _ hskel _

/-- **SUBSTITUTION LEMMA.**  Equal operators in the QFT slot ⇒ equal Born probabilities, so any
ideal success bound transfers verbatim.  No normalisation hypotheses and no well-typedness are
needed, because nothing is approximated.

⚠ Read the section docstring: the antecedent `uc_eval Q = uc_eval (QFTinv m)` is not reachable
by an exactly-Clifford+T `Q` for `m ≥ 4`.  This lemma is therefore useful for re-associations,
paddings and definitional variants of the ideal stage — NOT as a fault-tolerance result. -/
theorem wholeProgram_probSuccess_of_qft_stage_uc_eval_eq (a r N m n anc : Nat)
    (f : Nat → FormalRV.Framework.BaseUCom (n + anc))
    (Q : FormalRV.Framework.BaseUCom (m + (n + anc))) (P₀ : ℝ)
    (hQ : (uc_eval Q : Square (m + (n + anc))) = uc_eval (BaseUCom.QFTinv m))
    (h_ideal : FormalRV.SQIRPort.probability_of_success a r N m n anc f ≥ P₀) :
    probSuccessOfState a r N m (wholeFinalState m n anc f Q) ≥ P₀ := by
  rw [wholeFinalState_eq_of_uc_eval_eq m n anc f Q hQ]
  rw [← FormalRV.Descent.StateTransfer.probability_of_success_eq_probSuccessOfState]
  exact h_ideal

/-- The substitution lemma at the Shor target: `κ/(log₂N)⁴` transfers to any `Q` with the ideal
stage's operator. -/
theorem shor_probSuccess_of_qft_stage_uc_eval_eq
    (a ainv r N m bits : Nat)
    (Q : FormalRV.Framework.BaseUCom
          (m + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)))
    (hQ : (uc_eval Q : Square (m + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)))
        = uc_eval (BaseUCom.QFTinv m))
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N m bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1) :
    probSuccessOfState a r N m
        (wholeFinalState m bits (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits) Q)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 :=
  wholeProgram_probSuccess_of_qft_stage_uc_eval_eq a r N m bits
    (FormalRV.BQAlgo.sqir_modmult_rev_anc bits) _ Q _ hQ
    (FormalRV.Descent.SuccessBound.compilerOracle_success_bound_relaxed
      a ainv r N m bits h_basic_r h_sizing h_inv)

/-! ## §7. THE `N = 15` CONSISTENCY ANCHOR — and its exact relationship to the pre-existing
theorem, on the record.

The previous revision shipped this as "★★★ THE NON-DEGENERATE, HYPOTHESIS-FREE WITNESS … the
thing that could not previously be said at all".  **That was an overclaim.**  At `Q := QFTinv 8`
the statement is DEFINITIONALLY `SuccessBound.compilerOracle_success_at_15`
(`SuccessBound.lean:157`) — three `rfl`s compose: ANCHOR 3
(`wholeFinalState _ _ _ _ (QFTinv m) = Shor_final_state _ _ _ _`) and M1's
`probability_of_success_eq_probSuccessOfState`.  New mathematical content: **ZERO**.

It is kept only as a CONSISTENCY ANCHOR: it certifies that the parametric plumbing of §2–§3
did not silently change the object.  The theorem below makes the defeq explicit rather than
hiding it in a proof term, and the anchor's proof term IS the pre-existing theorem. -/

/-- **THE DEFEQ, ON THE RECORD (`rfl`).**  The `N = 15` statement of this file and the
pre-existing `SuccessBound.compilerOracle_success_at_15` are the SAME `Prop`. -/
theorem wholeProgram_at_15_statement_eq_oracle_statement :
    (probSuccessOfState 2 4 15 8
        (wholeFinalState 8 5 (FormalRV.BQAlgo.sqir_modmult_rev_anc 5)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily 2 8 15 5)
          (BaseUCom.QFTinv 8))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4)
    = (FormalRV.SQIRPort.probability_of_success 2 4 15 8 5
          (FormalRV.BQAlgo.sqir_modmult_rev_anc 5)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily 2 8 15 5)
        ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4) := rfl

/-- **CONSISTENCY ANCHOR, NOT A WITNESS.**  Its proof term is literally
`SuccessBound.compilerOracle_success_at_15`; it carries no new content.  The genuinely new
non-degenerate statement in this file is `param_witness_at_15` (§5.5), which has `ε > 0`. -/
theorem wholeProgram_at_15_consistency_anchor :
    probSuccessOfState 2 4 15 8
        (wholeFinalState 8 5 (FormalRV.BQAlgo.sqir_modmult_rev_anc 5)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily 2 8 15 5)
          (BaseUCom.QFTinv 8))
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 :=
  FormalRV.Descent.SuccessBound.compilerOracle_success_at_15

/-! ## §8. THE BAND OBSTRUCTION — CONSUMED FROM M5, NOT REPROVED.

The previous revision re-proved `κ < 2`, `1 ≤ log₂ N`, `κ/(log₂N)⁴ < 2` and the negativity of
the certified bound inside this file, duplicating `Descent/BandVacuity.lean` (`kappa_lt`,
`one_le_log2`, `target_le_kappa`, `band_le_two_bound_negative`) with neither file citing the
other.  **All of that duplication is deleted.**  What follows is only what is genuinely new:
the identification of the whole-program certificate with `BandVacuity.certifiedBoundL`, and the
consequence of pairing M5's negativity with M1's nonnegativity.

⚠ `BandVacuity.bandEps` is anchored (`bandEps_is_layerweld_budget`) to
`FormalRV.SQIRPort.real_QFTinv_layer m : BaseUCom m`, i.e. at `dim = m`.  The `Q` below lives at
`dim = m + (n+anc)`.  The theorem therefore takes `hop` as a HYPOTHESIS and makes NO claim that
M5's anchor transfers to it; see HONEST SCOPE (a)(2). -/

/-- **The whole-program certificate at band `c` IS `BandVacuity.certifiedBoundL`.**  This is the
bridge that lets M5's arithmetic be read as a statement about the whole program rather than
about the isolated layer. -/
theorem wholeProgram_shor_succeeds_at_band
    (a ainv r N m bits c : Nat)
    (Q : FormalRV.Framework.BaseUCom
          (m + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)))
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N m bits)
    (h_sizing : FormalRV.BQAlgo.VerifiedCircuitSizing N bits)
    (h_inv : a * ainv % N = 1)
    (hwtQ : UCom.WellTyped (m + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)) Q)
    (hop : ‖(uc_eval Q : Square (m + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)))
        - uc_eval (BaseUCom.QFTinv m)‖ ≤ FormalRV.Descent.BandVacuity.bandEps m c) :
    probSuccessOfState a r N m
        (wholeFinalState m bits (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits) Q)
      ≥ FormalRV.Descent.BandVacuity.certifiedBoundL (Nat.log2 N) m c := by
  unfold FormalRV.Descent.BandVacuity.certifiedBoundL
  exact wholeProgram_shor_succeeds_param a ainv r N m bits Q _ h_basic_r h_sizing h_inv hwtQ hop

/-- **★★ AT THE T-ONLY BAND THE WHOLE-PROGRAM CERTIFICATE IS WEAKER THAN SAYING NOTHING.**

`BandVacuity.band_le_two_bound_negative` makes the band-`c ≤ 2` certificate strictly negative;
M1's `probSuccessOfState_nonneg` makes `0` a free lower bound for EVERY state.  Composing them:
at `c ≤ 2` the guarantee produced by `wholeProgram_shor_succeeds_at_band` is strictly below the
bound you get for nothing.  So the exactly-Clifford+T band cannot certify the whole program, and
the synthesis obligation (`Descent/SynthesisObligation.lean`) is not optional.

Neither input is reproved here; this is the composition, which is new. -/
theorem wholeProgram_band_certificate_below_trivial {full_dim : Nat}
    (a r N m c : Nat) (Θ : FormalRV.SQIRPort.QState full_dim)
    (hN : 2 ≤ N) (hm : 1 ≤ m) (hc : c ≤ 2) :
    FormalRV.Descent.BandVacuity.certifiedBoundL (Nat.log2 N) m c
      < probSuccessOfState a r N m Θ :=
  lt_of_lt_of_le
    (FormalRV.Descent.BandVacuity.band_le_two_bound_negative (Nat.log2 N) m c
      (FormalRV.Descent.BandVacuity.one_le_log2 N hN) hm hc)
    (FormalRV.Descent.StateTransfer.probSuccessOfState_nonneg a r N m Θ)

/-! ## §9. Verification gates. -/

#verify_clean FormalRV.Descent.WholeProgram.l2norm_cast
#verify_clean FormalRV.Descent.WholeProgram.l2dist_cast
#verify_clean FormalRV.Descent.WholeProgram.sum_normSq_QState_cast
#verify_clean FormalRV.Descent.WholeProgram.sum_normSq_basis_vector_le_one
#verify_clean FormalRV.Descent.WholeProgram.sum_normSq_Shor_initial_state_le_one
#verify_clean FormalRV.Descent.WholeProgram.shorInitial_l2norm_le_one
#verify_clean FormalRV.Descent.WholeProgram.qpeSkel_QFTinv
#verify_clean FormalRV.Descent.WholeProgram.uc_eval_qpeSkel
#verify_clean FormalRV.Descent.WholeProgram.norm_uc_eval_npar_H_le_one
#verify_clean FormalRV.Descent.WholeProgram.qpeSkel_opError_le
#verify_clean FormalRV.Descent.WholeProgram.qpeSkel_opError_le_of_bound
#verify_clean FormalRV.Descent.WholeProgram.wholeFinalState_QFTinv
#verify_clean FormalRV.Descent.WholeProgram.wholeProgram_opError_le
#verify_clean FormalRV.Descent.WholeProgram.wholeFinalState_l2dist_le
#verify_clean FormalRV.Descent.WholeProgram.wholeFinalState_l2norm_le_one
#verify_clean FormalRV.Descent.WholeProgram.shorFinal_l2norm_le_one
#verify_clean FormalRV.Descent.WholeProgram.qpePhase_wellTyped
#verify_clean FormalRV.Descent.WholeProgram.qpePhase_norm_le_one
#verify_clean FormalRV.Descent.WholeProgram.qpeSkel_wellTyped
#verify_clean FormalRV.Descent.WholeProgram.qpe_var_lsb_wellTyped
#verify_clean FormalRV.Descent.WholeProgram.shorDim_pos
#verify_clean FormalRV.Descent.WholeProgram.compilerOracleFamily_wellTyped
#verify_clean FormalRV.Descent.WholeProgram.compilerOracleFamily_wellTyped_of_setting
#verify_clean FormalRV.Descent.WholeProgram.wholeProgram_succeeds_param
#verify_clean FormalRV.Descent.WholeProgram.wholeProgram_shor_succeeds_param
#verify_clean FormalRV.Descent.WholeProgram.qftinv8_wellTyped_at_15
#verify_clean FormalRV.Descent.WholeProgram.param_witness_at_15
#verify_clean FormalRV.Descent.WholeProgram.param_witness_at_15_bound_positive
#verify_clean FormalRV.Descent.WholeProgram.banded_eps_of_layer_bound
#verify_clean FormalRV.Descent.WholeProgram.uc_eval_state_congr
#verify_clean FormalRV.Descent.WholeProgram.wholeFinalState_eq_of_uc_eval_eq
#verify_clean FormalRV.Descent.WholeProgram.wholeProgram_probSuccess_of_qft_stage_uc_eval_eq
#verify_clean FormalRV.Descent.WholeProgram.shor_probSuccess_of_qft_stage_uc_eval_eq
#verify_clean FormalRV.Descent.WholeProgram.wholeProgram_at_15_statement_eq_oracle_statement
#verify_clean FormalRV.Descent.WholeProgram.wholeProgram_at_15_consistency_anchor
#verify_clean FormalRV.Descent.WholeProgram.wholeProgram_shor_succeeds_at_band
#verify_clean FormalRV.Descent.WholeProgram.wholeProgram_band_certificate_below_trivial

end FormalRV.Descent.WholeProgram
