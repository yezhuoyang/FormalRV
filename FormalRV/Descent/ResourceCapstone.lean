/-
  FormalRV.Descent.ResourceCapstone
  ═════════════════════════════════
  **THE ε-PARAMETRIC RESOURCE + SUCCESS CAPSTONE.**

  Given one Ross–Selinger contract instance per deep rotation of the compiled Shor program's
  inverse-QFT stage, at total accuracy `ε`:

    * the SYNTHESIZED whole-program operator succeeds with probability
      `≥ κ/(log₂ N)⁴ − 2ε`  (`synthShorOp_succeeds`), and
    * the synthesized inverse-QFT stage has an explicit T-count
      `freeTCount + Σᵢ tcountᵢ`, measured by the shared counter `Resource.countMagicT` on the
      emitted `PPMProg`, which on THAT program is the complete magic bill
      (`synthProgram_magicT`, `synthProgram_deepMagicCount_zero`).

  Nothing above is re-derived: the success side is
  `FixedBridgeProof.frameSuccessProb_ge_kappa` (the compiled `PPMProg`'s OWN Born weights)
  transported by `StateTransfer.state_transfer_compose` through
  `OpNormBridge.l2dist_mul_le_opNorm_of_le`; the error/T-count side is
  `RossSelinger.resynthProgram_error_le` / `resynthProgram_magicT`.

  ## What was actually missing, and is proved here

  The two sides could not be composed before, because the RS bound lives on the width-`m`
  rotation-layer factor `RotN.denoteSeq m` while the success bound lives on the whole register
  `Square (m + (n+anc))`, where that factor appears PADDED as `kronSq · 1`
  (`WholeProgramExact.shorProgramOp`).  **The repo had no operator-norm bound for that padding**
  (grep-verified: no `kronSq` norm lemma anywhere, and Mathlib has no Kronecker/`reindex`
  operator-norm lemma either).  §0 supplies it:

      `norm_kronSq_one_right_le : ‖kronSq A (1 : Square b)‖ ≤ ‖A‖`

  proved from `Matrix.l2_opNorm_mulVec` by splitting the composite index with the repo's own
  `kronEquiv` / `kron_vec_combine` bijection — one column of the `2^b` fibre at a time.  With it,
  §2's `norm_shorProgramOp_sub_le` gives **Lipschitz constant 1**: replacing the QFT stage moves
  the whole three-stage program's operator by at most the change in that stage, with no `2^m`
  blow-up and no `√(2^b)` Frobenius loss.

  ## Sections

  §0  The padding lemma (`norm_kronSq_one_right_le`) + `kronSq_sub_left`, and the two small
      `EuclideanSpace` facts it needs.
  §1  The success ε-transfer at the OPERATOR level: `probSuccessOfOp_transfer`
      (`P₀ − 2ε`, both normalisation side conditions DISCHARGED from `‖U‖ ≤ 1`).
  §2  The QFT stage is the only stage that moves: `norm_shorProgramOp_le`,
      `norm_shorProgramOp_sub_le`.
  §3  The synthesized stage: `idealStage`, `synthStage`, the `rfl` anchor
      `verifiedOp_is_shorProgramOp_idealStage`, the unit-modulus scalar (`norm_iqftScalar`), and
      `synthStage_error_le`.
  §4  ★★★ THE HEADLINE: `verifiedOp_succeeds` (P_ideal, from the PPM capstone),
      `synthShorOp_succeeds`, and `synth_resource_capstone` (success ∧ T-count ∧ magic bill).
  §5  The ε that makes the bound POSITIVE, and the T-count it implies:
      `synth_bound_pos` (`ε ≤ 1/(37·L⁴)` suffices, `L = log₂ N`), `synthEps_uniform`,
      `synthTCount_uniform_le`, `tcount_at_positivity_threshold`, and the `N = 15` instances
      (`D = 63` deep rotations, `ε ≤ 1/2997`, `T ≤ freeT + 63·(K + 3·log₂ 188811)`).
  §6  The ANCILLA count with `ctrlAnc1`: `ctrlFold_snd_eq` (the fresh-ancilla pad in closed form,
      `= Σᵢ toffCount(bodyᵢ)`), the shared-wire fold `ctrlFold1` with `ctrlFold1_width_le`
      (`≤ base + 1`) and `ctrlFold1_restores`, and `famAnc_eq_sum_toffCount` /
      `famWidth_ctrlFold1_saving` at the REAL Shor cascade.

  ═══════════════════════════════════════════════════════════════════════════════════════════
  ## ⚠⚠⚠ HONEST SCOPE — read before citing anything here
  ═══════════════════════════════════════════════════════════════════════════════════════════

  1. **ROSS–SELINGER IS NOT DISCHARGED.**  `RossSelinger.RSInstance` is a `structure`, never an
     `axiom`, and nothing in this repo constructs an RS synthesizer or proves that
     `K + 3·log₂(1/ε)` T gates suffice for any angle.  EVERY theorem in §4 and §5 that mentions a
     T-count or an accuracy takes a supplied family of instances `rsOf` as a hypothesis.  This is
     a **CONDITIONAL RESOURCE THEOREM**: read it as "*if* a synthesizer meeting the named contract
     is supplied, *then* the compiled program's resource bill and success probability are these".
     No name in this file is of the form `..._is_the_tcount` or `..._unconditional`.

  2. **`Resource.countMagicT` UNDERCOUNTS the UNSYNTHESIZED program.**  On
     `ExactShorPPM.exactShorPPM` it counts `useT` markers, but at magic depth `≥ 4` the consumed
     state is not a `|T⟩`; `ExactShorPPM.exactShorPPM_magic_is_not_all_T` proves the deficit is
     strictly positive.  **The T-count in this file is quoted only for the RESYNTHESIZED program**,
     where `synthProgram_deepMagicCount_zero` proves the deficit is exactly `0`, so there the
     counter is the complete magic bill.  Do not carry any number here back to the exact program.

  3. **The success bound is the CRUDE operator-norm budget, transfer constant 2.**  `ε` is an
     operator-norm distance and the Born transfer costs a factor `2`
     (`StateTransfer.probSuccessOfState_transfer_l2`; the constant is `2`, not `2^m` — the joint
     index is reindexed once).  Nothing here claims that constant is tight, and nothing here
     improves it.

  4. **The T-count is a count of the QFT STAGE's rotation program, not of the whole circuit.**
     `synthProgramPPM m rsOf = ExactShorPPM.lowerFlatN m 0 (resynthProgram rsOf (exactIQFTRots m))`
     is the PPM lowering of exactly the rotation list whose `RotN.denoteSeq` occurs in
     `synthStage`; the tie is `ExactShorPPM.lowerFlatN_denote`, a theorem.  The ORACLE stage's T
     bill is NOT included (it is a `Gate` cascade, counted by `Resource.countToffoli` — see §6),
     and `PPMProg.wf` of the lowered stage is not claimed: it needs `AxisOK` for the FREE rungs of
     `exactIQFTRots m` as well, which is `ExactShorPPM`'s business and is not discharged here.

  5. **§6 is a WIDTH result.**  `ctrlFold1` shares one wire across the whole controlled-power
     cascade and `ctrlFold1_width_le` proves `width ≤ base + 1`.  **Semantic equality of
     `ctrlFold1` with `ctrlFold` is NOT proved here.**  Per-BLOCK equality on the clean sector is
     `CtrlAncReuse.applyNat_ctrlAnc1_eq_ctrlAnc`, and `ctrlFold1_restores` supplies the invariant a
     fold-level lift would consume, but the lift is not performed.  So §6 says: the shared-wire
     cascade *fits in one extra wire*, and the fresh-ancilla cascade *provably does not*
     (`ctrlFold_snd_eq`).  It does not yet say the two compute the same thing.

  6. **`FixedBridgeProof.frameSuccessProb_ge_kappa` is untouched.**  Nothing here perturbs it; §4
     CONSUMES it as `P_ideal` (through `frameSuccessProb_eq_probSuccessOfOp`, whose right-hand side
     is `WholeProgramExact.probSuccessOfOp` at `FamBridgeProof.verifiedOp`).  The three surviving
     hypotheses of §4 are exactly that capstone's minimised three (`h_basic_r`, `hN2`, `h_inv`,
     via `FixedBridgeProof.sizing_of_basicRelaxed`).

  7. **THE CONTRACT-SIDE HYPOTHESES OF §5'S `N = 15` INSTANCE ARE NOT WITNESSED.**  §5.0 separates
     the two halves: `shor_side_hypotheses_at_15` exhibits the Shor-side ones at the odd modulus
     `N = 15`; NO `rsOf` supplying the 63 instances at accuracy `1/188811` is constructed, because
     constructing one *is* Ross–Selinger.  `rs_window_nonempty_at_15` shows only that the
     contract's floor and ceiling do not contradict each other at that accuracy.  Non-contradiction
     is not satisfaction, and no theorem here says otherwise.

  8. **Ancilla-assisted synthesis is allowed only within the phase register.**  `RSInstance 8` at
     `N = 15` lets a realizer address any of the 8 phase wires (`RSInstance.target_fits` requires
     only `target.width ≤ w`) plus `lowerFlatN`'s own magic ancillas above `w`.  A realizer wanting
     scratch space in the DATA register would need `RSInstance` at the larger width and a
     correspondingly re-framed `idealStage`; that is not done here.

  9. **Not wired into `FormalRV.lean`** — the lead owns the build root.  Imports
     `Descent/RossSelinger`, `Descent/FixedBridgeProof`, `Descent/WholeProgram`,
     `Descent/CtrlAncReuse`.

  No `sorry`, no `axiom`, no `native_decide`, no `admit`.  `#verify_clean` on every theorem.
-/
import FormalRV.Descent.RossSelinger
import FormalRV.Descent.FixedBridgeProof
import FormalRV.Descent.WholeProgram
import FormalRV.Descent.CtrlAncReuse
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.ResourceCapstone

open FormalRV.Framework
open FormalRV.Shor.ShiftBaseCom
open FormalRV.SQIRPort.ApproxTransfer
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.RotN
open FormalRV.Descent.Dictionary
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Descent.RossSelinger
open FormalRV.Descent.WholeProgramExact
open FormalRV.Descent.StateTransfer
open FormalRV.Descent.CtrlAncReuse
open FormalRV.Descent.CtrlAncSideConditions (wiresIn toffCount ctrlAnc_snd_eq)
open FormalRV.Descent.DepthPrice (isDeep deepCount rsFloor)
open FormalRV.Resource (width countMagicT)
open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 2000000

/-! ## §0.  THE PADDING LEMMA — `‖A ⊗ 1‖ ≤ ‖A‖` in the L2 operator norm.

This is the one piece of linear algebra the arc was missing.  `WholeProgramExact.shorProgramOp`
puts the measurement-basis stage in the register as `kronSq Q (1 : Square anc)`, so an
operator-norm bound on `Q` is useless until the padding is known to be norm-non-increasing.

* The repo has `kronSq_mul`, `kronSq_conjTranspose`, `kronSq_add_right`, `kronSq_one`,
  `kronSq_zero_right` (`Shor/ShiftBaseCom.lean:50-78`) — **no norm lemma**.
* Mathlib's L2-operator-norm API (`Mathlib/Analysis/CStarAlgebra/Matrix.lean:185-250`) has
  `l2_opNorm_mul`, `l2_opNorm_conjTranspose`, `l2_opNorm_mulVec`, `l2_opNorm_diagonal` — **no
  Kronecker, `reindex` or `blockDiagonal` lemma**.

The proof is the textbook one: `kronSq A 1` acts on the `2^b` fibres of the composite index
independently, so its norm is the fibrewise norm of `A`.  The fibre decomposition is the repo's
own `kronEquiv` / `kron_vec_combine` bijection, so no new index convention is introduced. -/

/-- Squares determine order against a nonnegative bound.  (Kept local: the Mathlib spellings
churn.) -/
theorem le_of_sq_le_sq' {L R : ℝ} (h : L ^ 2 ≤ R ^ 2) (hR : 0 ≤ R) : L ≤ R := by
  nlinarith [h, hR, sq_nonneg (L - R), sq_nonneg (L + R)]

/-- The squared `EuclideanSpace` norm of a tuple is the sum of squared moduli. -/
theorem euclid_norm_sq {d : Nat} (f : Fin d → ℂ) :
    ‖(EuclideanSpace.equiv (Fin d) ℂ).symm f‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by positivity))]
  rfl

/-- **The fibre formula.**  `kronSq A 1` applied to a vector, read at a composite index, is `A`
applied to the LOW-index fibre of that vector, read at the HIGH index.  This is the whole content
of "`A ⊗ 1` acts fibrewise". -/
theorem kronSq_one_right_mulVec_apply {a b : Nat} (A : Square a) (v : Fin (2 ^ (a + b)) → ℂ)
    (i : Fin (2 ^ (a + b))) :
    ((kronSq A (1 : Square b)) *ᵥ v) i
      = (A *ᵥ (fun k => v (kron_vec_combine k (kron_vec_low i)))) (kron_vec_high i) := by
  show (∑ j, kronSq A (1 : Square b) i j * v j)
      = ∑ k, A (kron_vec_high i) k * v (kron_vec_combine k (kron_vec_low i))
  rw [← (Fintype.sum_equiv (kronEquiv a b)
        (fun p => kronSq A (1 : Square b) i (kron_vec_combine p.1 p.2)
          * v (kron_vec_combine p.1 p.2))
        (fun j => kronSq A (1 : Square b) i j * v j) (fun p => rfl))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_eq_single (kron_vec_low i)]
  · rw [kronSq_apply, kron_vec_high_combine, kron_vec_low_combine, Matrix.one_apply_eq, mul_one]
  · intro l _ hne
    rw [kronSq_apply, kron_vec_low_combine, Matrix.one_apply_ne (Ne.symm hne), mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Reindex a sum over the composite index as an iterated sum, the LOW (fibre) index outermost. -/
theorem sum_split_low_outer {a b : Nat} (g : Fin (2 ^ (a + b)) → ℝ) :
    ∑ i, g i = ∑ l : Fin (2 ^ b), ∑ k : Fin (2 ^ a), g (kron_vec_combine k l) := by
  rw [← Fintype.sum_equiv ((Equiv.prodComm (Fin (2 ^ b)) (Fin (2 ^ a))).trans (kronEquiv a b))
    (fun p => g (kron_vec_combine p.2 p.1)) g (fun p => rfl), Fintype.sum_prod_type]

/-- **★★★ THE PADDING LEMMA.**  Tensoring on the right with the identity does not increase the
L2 operator norm.  Consequently an operator-norm budget proved about a width-`m` stage is a budget
about that stage sitting inside a `(m + anc)`-wire register — which is what
`WholeProgramExact.shorProgramOp` does with it.

Not in the repo, not in Mathlib (see the section header). -/
theorem norm_kronSq_one_right_le {a b : Nat} (A : Square a) :
    ‖kronSq A (1 : Square b)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (fun x => ?_)
  show ‖(EuclideanSpace.equiv (Fin (2 ^ (a + b))) ℂ).symm
      ((kronSq A (1 : Square b)) *ᵥ x)‖ ≤ ‖A‖ * ‖x‖
  have hcol : ∀ l : Fin (2 ^ b),
      (∑ k : Fin (2 ^ a), ‖(A *ᵥ (fun k' => (x : Fin (2 ^ (a + b)) → ℂ)
            (kron_vec_combine k' l))) k‖ ^ 2)
        ≤ ‖A‖ ^ 2
            * ∑ k : Fin (2 ^ a), ‖(x : Fin (2 ^ (a + b)) → ℂ) (kron_vec_combine k l)‖ ^ 2 := by
    intro l
    have h := Matrix.l2_opNorm_mulVec A
      ((EuclideanSpace.equiv (Fin (2 ^ a)) ℂ).symm
        (fun k => (x : Fin (2 ^ (a + b)) → ℂ) (kron_vec_combine k l)))
    have hy : ‖(EuclideanSpace.equiv (Fin (2 ^ a)) ℂ).symm
        (fun k => (x : Fin (2 ^ (a + b)) → ℂ) (kron_vec_combine k l))‖ ^ 2
        = ∑ k : Fin (2 ^ a), ‖(x : Fin (2 ^ (a + b)) → ℂ) (kron_vec_combine k l)‖ ^ 2 :=
      euclid_norm_sq _
    have hAy : ‖(EuclideanSpace.equiv (Fin (2 ^ a)) ℂ).symm
        (A *ᵥ ((EuclideanSpace.equiv (Fin (2 ^ a)) ℂ).symm
          (fun k => (x : Fin (2 ^ (a + b)) → ℂ) (kron_vec_combine k l))))‖ ^ 2
        = ∑ k : Fin (2 ^ a), ‖(A *ᵥ (fun k' => (x : Fin (2 ^ (a + b)) → ℂ)
            (kron_vec_combine k' l))) k‖ ^ 2 := euclid_norm_sq _
    rw [← hAy, ← hy]
    nlinarith [h, norm_nonneg A, norm_nonneg ((EuclideanSpace.equiv (Fin (2 ^ a)) ℂ).symm
        (fun k => (x : Fin (2 ^ (a + b)) → ℂ) (kron_vec_combine k l))),
      norm_nonneg ((EuclideanSpace.equiv (Fin (2 ^ a)) ℂ).symm
        (A *ᵥ ((EuclideanSpace.equiv (Fin (2 ^ a)) ℂ).symm
          (fun k => (x : Fin (2 ^ (a + b)) → ℂ) (kron_vec_combine k l)))))]
  refine le_of_sq_le_sq' ?_ (by positivity)
  rw [euclid_norm_sq, sum_split_low_outer]
  have hx2 : ‖x‖ ^ 2 = ∑ i, ‖(x : Fin (2 ^ (a + b)) → ℂ) i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by positivity))]
  rw [mul_pow, hx2, sum_split_low_outer, Finset.mul_sum]
  refine Finset.sum_le_sum (fun l _ => ?_)
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun k _ => ?_))) (hcol l)
  rw [kronSq_one_right_mulVec_apply, kron_vec_high_combine, kron_vec_low_combine]

/-- `kronSq` is additive in its LEFT factor.  (`ShiftBaseCom` has only `kronSq_add_right`.) -/
theorem kronSq_sub_left {a b : Nat} (A B : Square a) (C : Square b) :
    kronSq (A - B) C = kronSq A C - kronSq B C := by
  ext i j
  simp only [kronSq_apply, Matrix.sub_apply, sub_mul]

/-! ## §1.  THE SUCCESS ε-TRANSFER AT THE OPERATOR LEVEL.

`WholeProgramExact.probSuccessOfOp a r N m n anc U` IS
`StateTransfer.probSuccessOfState a r N m (finalStateOfOp m n anc U)` — by `rfl`, since both are
the same `r_found`-weighted Born sum.  So M1's transfer applies verbatim once the two ℓ² side
conditions are supplied, and §1 supplies both from a single operator-norm bound `‖U‖ ≤ 1`. -/

/-- `probSuccessOfOp` IS `probSuccessOfState` of `finalStateOfOp` (`rfl`).  Recorded so §1 is
visibly a transfer of the repo's own headline quantity and not a look-alike. -/
theorem probSuccessOfOp_eq_probSuccessOfState (a r N m n anc : Nat)
    (U : Square (m + (n + anc))) :
    probSuccessOfOp a r N m n anc U
      = probSuccessOfState a r N m (finalStateOfOp m n anc U) := rfl

/-- A contractive whole-program operator produces a (sub)normalised final state.  The input-state
half is `WholeProgram.shorInitial_l2norm_le_one` (unconditional, `n = 0` degeneracy handled). -/
theorem l2norm_finalStateOfOp_le_one (m n anc : Nat) (U : Square (m + (n + anc)))
    (hU : ‖U‖ ≤ 1) : l2norm (finalStateOfOp m n anc U) ≤ 1 := by
  unfold finalStateOfOp
  rw [FormalRV.Descent.WholeProgram.l2norm_cast]
  refine le_trans (FormalRV.Descent.OpNormBridge.l2norm_mul_le U _) ?_
  nlinarith [FormalRV.Descent.WholeProgram.shorInitial_l2norm_le_one m n anc,
    l2norm_nonneg (FormalRV.SQIRPort.Shor_initial_state m n anc), norm_nonneg U]

/-- An operator-norm budget on the whole program is an ℓ² budget on its final state — M2
(`OpNormBridge.l2dist_mul_le_opNorm_of_le`) plus the `QState.cast` plumbing. -/
theorem l2dist_finalStateOfOp_le (m n anc : Nat) (U V : Square (m + (n + anc))) (ε : ℝ)
    (hop : ‖U - V‖ ≤ ε) :
    l2dist (finalStateOfOp m n anc U) (finalStateOfOp m n anc V) ≤ ε := by
  unfold finalStateOfOp
  rw [FormalRV.Descent.WholeProgram.l2dist_cast]
  exact FormalRV.Descent.OpNormBridge.l2dist_mul_le_opNorm_of_le U V _ ε hop
    (FormalRV.Descent.WholeProgram.shorInitial_l2norm_le_one m n anc)

/-- **★★ THE OPERATOR-LEVEL SUCCESS TRANSFER.**  Two whole-program operators within
operator-norm `ε`, both contractive: the success probability drops by at most `2ε`.

Both ℓ² normalisation side conditions of `StateTransfer.state_transfer_compose` are DISCHARGED
here (they are hypotheses everywhere else in the tree); what remains is one operator-norm
inequality per operator, which §2/§3 supply structurally. -/
theorem probSuccessOfOp_transfer (a r N m n anc : Nat)
    (U V : Square (m + (n + anc))) (P₀ ε : ℝ)
    (h_ideal : probSuccessOfOp a r N m n anc V ≥ P₀)
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hop : ‖U - V‖ ≤ ε) :
    probSuccessOfOp a r N m n anc U ≥ P₀ - 2 * ε :=
  state_transfer_compose a r N m (FormalRV.Shor.Approx.shor_dvd m n anc)
    (finalStateOfOp m n anc U) (finalStateOfOp m n anc V) P₀ ε h_ideal
    (l2norm_finalStateOfOp_le_one m n anc U hU)
    (l2norm_finalStateOfOp_le_one m n anc V hV)
    (l2dist_finalStateOfOp_le m n anc U V ε hop)

/-! ## §2.  THE QFT STAGE IS THE ONLY STAGE THAT MOVES — LIPSCHITZ CONSTANT 1.

`shorProgramOp m anc f Q = kronSq Q 1 · uc_eval (shorOracleStage) · uc_eval (npar_H)`.  The two
right factors are contractions for a well-typed oracle family (`WholeProgram.qpePhase_norm_le_one`
— note `shorOracleStage = WholeProgram.qpePhase` by `rfl` — and
`WholeProgram.norm_uc_eval_npar_H_le_one`), and §0 makes the padding a contraction relative to `Q`.
No `2^m` blow-up. -/

/-- `WholeProgramExact.shorOracleStage` IS `WholeProgram.qpePhase` (`rfl`), so the latter's
contractivity lemma applies to the former with no restatement. -/
theorem shorOracleStage_eq_qpePhase (m anc : Nat) (f : Nat → BaseUCom anc) :
    shorOracleStage m anc f = FormalRV.Descent.WholeProgram.qpePhase m anc f := rfl

/-- The whole program is no more expansive than its measurement-basis stage. -/
theorem norm_shorProgramOp_le (m anc : Nat) (f : Nat → BaseUCom anc) (Q : Square m)
    (hd : 0 < m + anc) (hf : ∀ j, UCom.WellTyped anc (f j)) :
    ‖shorProgramOp m anc f Q‖ ≤ ‖Q‖ := by
  have hP : ‖(uc_eval (shorOracleStage m anc f) : Square (m + anc))‖ ≤ 1 :=
    FormalRV.Descent.WholeProgram.qpePhase_norm_le_one m anc f hd hf
  have hH : ‖(uc_eval (BaseUCom.npar_H m) : Square (m + anc))‖ ≤ 1 :=
    FormalRV.Descent.WholeProgram.norm_uc_eval_npar_H_le_one m anc hd
  have hK : ‖kronSq Q (1 : Square anc)‖ ≤ ‖Q‖ := norm_kronSq_one_right_le Q
  have h1 : ‖kronSq Q (1 : Square anc)‖
      * ‖(uc_eval (shorOracleStage m anc f) : Square (m + anc))‖ ≤ ‖Q‖ * 1 :=
    mul_le_mul hK hP (norm_nonneg _) (norm_nonneg Q)
  unfold shorProgramOp
  calc ‖kronSq Q (1 : Square anc) * uc_eval (shorOracleStage m anc f)
          * uc_eval (BaseUCom.npar_H m)‖
      ≤ ‖kronSq Q (1 : Square anc) * uc_eval (shorOracleStage m anc f)‖
          * ‖(uc_eval (BaseUCom.npar_H m) : Square (m + anc))‖ := norm_mul_le _ _
    _ ≤ (‖kronSq Q (1 : Square anc)‖
          * ‖(uc_eval (shorOracleStage m anc f) : Square (m + anc))‖)
          * ‖(uc_eval (BaseUCom.npar_H m) : Square (m + anc))‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (‖Q‖ * 1) * 1 := mul_le_mul h1 hH (norm_nonneg _) (by positivity)
    _ = ‖Q‖ := by ring

/-- **★★ THE PROPAGATION LEMMA, AT THE MATRIX-STAGE LAYER.**  Replacing the measurement-basis
stage moves the whole three-stage program's operator by at most the change in that stage.

This is the matrix-stage twin of `WholeProgram.qpeSkel_opError_le`, which needs the replacement to
be a `BaseUCom`.  The synthesized stage of §3 is a rotation-program DENOTATION, i.e. a matrix, so
that version does not apply and this one is what the arc needs. -/
theorem norm_shorProgramOp_sub_le (m anc : Nat) (f : Nat → BaseUCom anc) (Q Q' : Square m)
    (hd : 0 < m + anc) (hf : ∀ j, UCom.WellTyped anc (f j)) :
    ‖shorProgramOp m anc f Q - shorProgramOp m anc f Q'‖ ≤ ‖Q - Q'‖ := by
  have hsub : shorProgramOp m anc f Q - shorProgramOp m anc f Q'
      = shorProgramOp m anc f (Q - Q') := by
    unfold shorProgramOp
    rw [kronSq_sub_left, Matrix.sub_mul, Matrix.sub_mul]
  rw [hsub]
  exact norm_shorProgramOp_le m anc f (Q - Q') hd hf

/-! ## §3.  THE SYNTHESIZED INVERSE-QFT STAGE.

`idealStage m` is, letter for letter, the matrix `FamBridgeProof.verifiedOp` puts in the QFT slot
(`verifiedOp_is_shorProgramOp_idealStage`, `rfl`).  `synthStage m rsOf` is the same expression with
`exactIQFTRots m` replaced by `RossSelinger.resynthProgram rsOf (exactIQFTRots m)` — free rungs
untouched, each deep rung replaced by its contract's Clifford+T realizer. -/

/-- The EXACT rotation-level inverse-QFT stage of the compiled program. -/
noncomputable def idealStage (m : Nat) : Square m :=
  ((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m) • (revPerm m * denoteSeq m (exactIQFTRots m))

/-- The SYNTHESIZED inverse-QFT stage: the same frame and scalar, with every deep rung replaced by
its Ross–Selinger realizer. -/
noncomputable def synthStage (m : Nat) (rsOf : RotN → RSInstance m) : Square m :=
  ((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m)
    • (revPerm m * denoteSeq m (resynthProgram rsOf (exactIQFTRots m)))

/-- **ANCHOR (`rfl`) — THE SUBJECT IS THE REPO'S OWN VERIFIED OPERATOR.**  The operator whose Born
success `FixedBridgeProof.frameSuccessProb_eq_probSuccessOfOp` computes IS
`shorProgramOp` at `idealStage`.  So §4 perturbs that object and not a parallel construction. -/
theorem verifiedOp_is_shorProgramOp_idealStage (k bits N a ainv : Nat) :
    FormalRV.Descent.FamBridgeProof.verifiedOp k bits N a ainv
      = shorProgramOp (k + 1) (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
          (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits)
          (idealStage (k + 1)) := rfl

theorem normSq_sqrt2_half_c : Complex.normSq ((Real.sqrt 2 / 2 : ℂ)) = 1 / 2 := by
  rw [show (Real.sqrt 2 / 2 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.normSq_ofReal]
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith [h]

/-- **THE STAGE SCALAR IS A UNIT.**  `|(√2/2)^m / exactIQFTPhase m| = 1`: the `2^(−m/2)` of the
Hadamard layer is exactly cancelled by `|exactIQFTPhase m|`
(`FixedBridgeProof.normSq_exactIQFTPhase`).  Without this the stage difference would be scaled and
the ε budget would not transfer. -/
theorem norm_iqftScalar (m : Nat) :
    ‖((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m)‖ = 1 := by
  have hns : Complex.normSq ((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m) = 1 := by
    rw [map_div₀, map_pow, normSq_sqrt2_half_c,
      FormalRV.Descent.FixedBridgeProof.normSq_exactIQFTPhase,
      div_self (by positivity : (1 / 2 : ℝ) ^ m ≠ 0)]
  have h2 : ‖((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m)‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]; exact hns
  nlinarith [h2, norm_nonneg ((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m)]

/-- The MSB/LSB frame permutation is unitary, hence a contraction. -/
theorem norm_revPerm_le_one (m : Nat) : ‖revPerm m‖ ≤ 1 :=
  FormalRV.Descent.UnitaryNorm.norm_le_one_of_unitary _ (revPerm_unitary m)

/-- Any stage of this shape is a contraction: unit scalar, unitary frame, contractive rotation
product (`RossSelinger.norm_denoteSeq_le_one`). -/
theorem norm_stageOf_le_one (m : Nat) (rs : List RotN) :
    ‖((Real.sqrt 2 / 2 : ℂ) ^ m / exactIQFTPhase m) • (revPerm m * denoteSeq m rs)‖ ≤ 1 := by
  refine le_trans (norm_smul_le _ _) ?_
  rw [norm_iqftScalar, one_mul]
  refine le_trans (norm_mul_le _ _) ?_
  exact mul_le_one₀ (norm_revPerm_le_one m) (norm_nonneg _) (norm_denoteSeq_le_one m rs)

theorem norm_synthStage_le_one (m : Nat) (rsOf : RotN → RSInstance m) :
    ‖synthStage m rsOf‖ ≤ 1 := norm_stageOf_le_one m _

theorem norm_idealStage_le_one (m : Nat) : ‖idealStage m‖ ≤ 1 := norm_stageOf_le_one m _

/-- **The total accuracy of a supplied family: the sum of the per-DEEP-RUNG accuracies.**  Free
rungs cost nothing because they are reproduced exactly. -/
noncomputable def synthEps (m : Nat) (rsOf : RotN → RSInstance m) : ℝ :=
  (((exactIQFTRots m).filter isDeep).map (fun ρ => (rsOf ρ).eps)).sum

/-- **★★ THE STAGE ERROR.**  The synthesized stage is within `synthEps` of the exact one, in the
operator norm — `RossSelinger.resynthProgram_error_le` carried through the unit scalar and the
unitary frame. -/
theorem synthStage_error_le (m : Nat) (rsOf : RotN → RSInstance m)
    (htgt : ∀ ρ ∈ exactIQFTRots m, isDeep ρ = true → (rsOf ρ).target = ρ) :
    ‖synthStage m rsOf - idealStage m‖ ≤ synthEps m rsOf := by
  unfold synthStage idealStage synthEps
  rw [← smul_sub, ← Matrix.mul_sub]
  refine le_trans (norm_smul_le _ _) ?_
  rw [norm_iqftScalar, one_mul]
  refine le_trans (norm_mul_le _ _) ?_
  have herr := resynthProgram_error_le rsOf (exactIQFTRots m) htgt
  nlinarith [norm_revPerm_le_one m, herr, norm_nonneg (revPerm m),
    norm_nonneg (denoteSeq m (resynthProgram rsOf (exactIQFTRots m))
      - denoteSeq m (exactIQFTRots m))]

/-! ## §4.  ★★★ THE HEADLINE — ε-PARAMETRIC SUCCESS OF THE SYNTHESIZED COMPILED PROGRAM. -/

/-- **P_ideal, FROM THE COMPILED `PPMProg`'S OWN BORN WEIGHTS.**
`FixedBridgeProof.frameSuccessProb_ge_kappa_minimal` is about the ratio of
`PPMSuccess.ppmAcceptWeight` to `PPMBorn.bornTotalPPM` of `exactShorPPMFrame`;
`frameSuccessProb_eq_probSuccessOfOp` identifies that ratio with `probSuccessOfOp` at
`FamBridgeProof.verifiedOp`.  Composing the two puts the PPM capstone in the operator-indexed form
§1 consumes.  Three hypotheses, exactly the minimised three. -/
theorem verifiedOp_succeeds (a ainv r N bits k : Nat)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1) :
    probSuccessOfOp a r N (k + 1) bits (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
        (FormalRV.Descent.FamBridgeProof.verifiedOp k bits N a ainv)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 := by
  obtain ⟨hN_pos, hN, hbits, -⟩ :=
    FormalRV.Descent.FixedBridgeProof.sizing_of_basicRelaxed h_basic_r hN2
  rw [← FormalRV.Descent.FixedBridgeProof.frameSuccessProb_eq_probSuccessOfOp
    a ainv r N bits k 0 hbits hN_pos hN hN2]
  exact FormalRV.Descent.FixedBridgeProof.frameSuccessProb_ge_kappa_minimal
    a ainv r N bits k 0 h_basic_r hN2 h_inv

/-- **THE SYNTHESIZED WHOLE-PROGRAM OPERATOR.**  The compiled Shor program with its inverse-QFT
stage replaced by the Clifford+T resynthesis of the supplied contracts. -/
noncomputable def synthShorOp (k bits N a ainv : Nat) (rsOf : RotN → RSInstance (k + 1)) :
    Square ((k + 1) + (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)) :=
  shorProgramOp (k + 1) (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
    (FormalRV.Descent.SuccessBound.compilerOracleFamily a ainv N bits) (synthStage (k + 1) rsOf)

/-- The whole-program operator error, from the stage error: constant 1. -/
theorem synthShorOp_error_le (a ainv r N bits k : Nat) (rsOf : RotN → RSInstance (k + 1))
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits)
    (htgt : ∀ ρ ∈ exactIQFTRots (k + 1), isDeep ρ = true → (rsOf ρ).target = ρ) :
    ‖synthShorOp k bits N a ainv rsOf
        - FormalRV.Descent.FamBridgeProof.verifiedOp k bits N a ainv‖
      ≤ synthEps (k + 1) rsOf := by
  obtain ⟨-, -, -, h_sizing⟩ :=
    FormalRV.Descent.FixedBridgeProof.sizing_of_basicRelaxed h_basic_r hN2
  rw [verifiedOp_is_shorProgramOp_idealStage, synthShorOp]
  refine le_trans (norm_shorProgramOp_sub_le (k + 1)
    (bits + FormalRV.BQAlgo.sqir_modmult_rev_anc bits) _ _ _
    (FormalRV.Descent.WholeProgram.shorDim_pos (k + 1) bits)
    (FormalRV.Descent.WholeProgram.compilerOracleFamily_wellTyped_of_setting
      a ainv r N (k + 1) bits h_basic_r h_sizing)) ?_
  exact synthStage_error_le (k + 1) rsOf htgt

theorem norm_synthShorOp_le_one (a ainv r N bits k : Nat) (rsOf : RotN → RSInstance (k + 1))
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits) :
    ‖synthShorOp k bits N a ainv rsOf‖ ≤ 1 := by
  obtain ⟨-, -, -, h_sizing⟩ :=
    FormalRV.Descent.FixedBridgeProof.sizing_of_basicRelaxed h_basic_r hN2
  exact le_trans (norm_shorProgramOp_le (k + 1) _ _ _
    (FormalRV.Descent.WholeProgram.shorDim_pos (k + 1) bits)
    (FormalRV.Descent.WholeProgram.compilerOracleFamily_wellTyped_of_setting
      a ainv r N (k + 1) bits h_basic_r h_sizing)) (norm_synthStage_le_one (k + 1) rsOf)

theorem norm_verifiedOp_le_one (a ainv r N bits k : Nat)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits) :
    ‖FormalRV.Descent.FamBridgeProof.verifiedOp k bits N a ainv‖ ≤ 1 := by
  obtain ⟨-, -, -, h_sizing⟩ :=
    FormalRV.Descent.FixedBridgeProof.sizing_of_basicRelaxed h_basic_r hN2
  rw [verifiedOp_is_shorProgramOp_idealStage]
  exact le_trans (norm_shorProgramOp_le (k + 1) _ _ _
    (FormalRV.Descent.WholeProgram.shorDim_pos (k + 1) bits)
    (FormalRV.Descent.WholeProgram.compilerOracleFamily_wellTyped_of_setting
      a ainv r N (k + 1) bits h_basic_r h_sizing)) (norm_idealStage_le_one (k + 1))

/-- **★★★★ THE ε-PARAMETRIC SUCCESS BOUND FOR THE SYNTHESIZED PROGRAM.**

The compiled Shor program whose inverse-QFT stage has been replaced by the Clifford+T resynthesis
of the supplied Ross–Selinger contracts succeeds with probability at least
`κ/(log₂ N)⁴ − 2·(Σ over deep rungs of εᵢ)`.

Hypotheses: the three of `FixedBridgeProof.frameSuccessProb_ge_kappa_minimal`, plus `htgt` — that
each supplied instance really targets the rung it is asked to replace.  ⚠ CONDITIONAL on the
supplied instances: see HONEST SCOPE 1. -/
theorem synthShorOp_succeeds (a ainv r N bits k : Nat) (rsOf : RotN → RSInstance (k + 1))
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1)
    (htgt : ∀ ρ ∈ exactIQFTRots (k + 1), isDeep ρ = true → (rsOf ρ).target = ρ) :
    probSuccessOfOp a r N (k + 1) bits (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
        (synthShorOp k bits N a ainv rsOf)
      ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 - 2 * synthEps (k + 1) rsOf :=
  probSuccessOfOp_transfer a r N (k + 1) bits _ _ _ _ _
    (verifiedOp_succeeds a ainv r N bits k h_basic_r hN2 h_inv)
    (norm_synthShorOp_le_one a ainv r N bits k rsOf h_basic_r hN2)
    (norm_verifiedOp_le_one a ainv r N bits k h_basic_r hN2)
    (synthShorOp_error_le a ainv r N bits k rsOf h_basic_r hN2 htgt)

/-! ### §4.1  The T-count of the synthesized stage. -/

/-- The emitted `PPMProg` of the synthesized inverse-QFT stage: the repo's own verified lowering
of exactly the rotation list whose `denoteSeq` occurs in `synthStage`.  The denotational tie is
`ExactShorPPM.lowerFlatN_denote` (a theorem), which is why no abstract compiler can be blind
here. -/
def synthProgramPPM (m : Nat) (rsOf : RotN → RSInstance m) : FormalRV.PPM.Prog.PPMProg :=
  FormalRV.Descent.ExactShorPPM.lowerFlatN m 0 (resynthProgram rsOf (exactIQFTRots m))

/-- **★★ THE T-COUNT, ON THE SHARED COUNTER, SPLIT HONESTLY.**  `freeTCount` is what the program
already owed (free rungs at depth exactly 3 are `π/8` rotations and still consume a `|T⟩`);
`synthTCount` is the Ross–Selinger bill. -/
theorem synthProgram_magicT (m : Nat) (rsOf : RotN → RSInstance m) :
    countMagicT (synthProgramPPM m rsOf)
      = freeTCount (exactIQFTRots m) + synthTCount rsOf (exactIQFTRots m) :=
  resynthProgram_magicT rsOf (exactIQFTRots m)

/-- **★★ THE SYNTHESIZED STAGE IS CLIFFORD+T.**  Free rungs are at depth `≤ 3` by definition of
`isDeep`; deep rungs have been replaced by realizers with `magicDepth ≤ 3`. -/
theorem synthProgram_cliffordT (m : Nat) (rsOf : RotN → RSInstance m) :
    magicDepth (resynthProgram rsOf (exactIQFTRots m)) ≤ 3 := by
  rw [magicDepth_le_iff]
  intro ρ hρ
  rw [resynthProgram, List.mem_flatten] at hρ
  obtain ⟨rs, hrs, hρ'⟩ := hρ
  obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hrs
  by_cases hd : isDeep σ = true
  · rw [resynth_of_deep rsOf hd] at hρ'
    exact (magicDepth_le_iff (rsOf σ).rots 3).1 (rsOf σ).rots_cliffordT ρ hρ'
  · rw [resynth_of_free rsOf (by simpa using hd)] at hρ'
    rw [List.mem_singleton] at hρ'
    subst hρ'
    have : ¬ (4 ≤ ρ.angle.exp) := by
      simpa [isDeep] using hd
    omega

/-- **★★★ AND THEREFORE THE COUNT IS THE COMPLETE MAGIC BILL, not an under-count.**
`ExactShorPPM.deepMagicCount` — the ledger of consumed magic states that are NOT `|T⟩` — is ZERO
on the synthesized stage.  Contrast `ExactShorPPM.exactShorPPM_magic_is_not_all_T`, which proves
the ledger is strictly POSITIVE on the unsynthesized program (HONEST SCOPE 2). -/
theorem synthProgram_deepMagicCount_zero (m : Nat) (rsOf : RotN → RSInstance m) :
    FormalRV.Descent.ExactShorPPM.deepMagicCount (resynthProgram rsOf (exactIQFTRots m)) = 0 := by
  refine List.sum_eq_zero ?_
  intro x hx
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hx
  have := (magicDepth_le_iff (resynthProgram rsOf (exactIQFTRots m)) 3).1
    (synthProgram_cliffordT m rsOf) ρ hρ
  omega

/-- **★★★★★ THE ε-PARAMETRIC RESOURCE + SUCCESS CAPSTONE.**

On the SAME supplied family of Ross–Selinger contracts, all four at once:

1. the synthesized compiled program succeeds with probability `≥ κ/(log₂ N)⁴ − 2·Σεᵢ`;
2. its synthesized inverse-QFT stage's T-count, on the shared counter `Resource.countMagicT`
   applied to the emitted `PPMProg`, is exactly `freeTCount + Σᵢ tcountᵢ`;
3. that count is the COMPLETE magic bill (`deepMagicCount = 0`);
4. every instance meets the information-theoretic floor `log₂(1/εᵢ) ≤ tcountᵢ`.

⚠ CONDITIONAL: Ross–Selinger is a NAMED CONTRACT in this repo, not a theorem.  Clause 2 is the
T-count the supplied contracts declare AND their emitted fragments pay — not a proof that
Clifford+T synthesis achieves it. -/
theorem synth_resource_capstone (a ainv r N bits k : Nat) (rsOf : RotN → RSInstance (k + 1))
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r N (k + 1) bits)
    (hN2 : 2 * N ≤ 2 ^ bits) (h_inv : a * ainv % N = 1)
    (htgt : ∀ ρ ∈ exactIQFTRots (k + 1), isDeep ρ = true → (rsOf ρ).target = ρ) :
    probSuccessOfOp a r N (k + 1) bits (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
          (synthShorOp k bits N a ainv rsOf)
        ≥ FormalRV.SQIRPort.κ / (Nat.log2 N : ℝ) ^ 4 - 2 * synthEps (k + 1) rsOf
    ∧ countMagicT (synthProgramPPM (k + 1) rsOf)
        = freeTCount (exactIQFTRots (k + 1)) + synthTCount rsOf (exactIQFTRots (k + 1))
    ∧ FormalRV.Descent.ExactShorPPM.deepMagicCount
        (resynthProgram rsOf (exactIQFTRots (k + 1))) = 0
    ∧ (∀ ρ, rsFloor (rsOf ρ).eps ≤ ((rsOf ρ).tcount : ℝ)) :=
  ⟨synthShorOp_succeeds a ainv r N bits k rsOf h_basic_r hN2 h_inv htgt,
   synthProgram_magicT (k + 1) rsOf,
   synthProgram_deepMagicCount_zero (k + 1) rsOf,
   fun ρ => (rsOf ρ).tcount_ge_rsFloor⟩

/-! ## §5.  THE ε THAT MAKES THE BOUND POSITIVE, AND THE T-COUNT IT IMPLIES.

`κ = 4·exp(−2)/π² ≈ 0.0548493`, and `BandVacuity.kappa_gt` proves `0.0547 < κ`.  Since
`2/37 = 0.054054… < 0.0547`, the crude threshold

    ε ≤ 1/(37·L⁴),    L = log₂ N

is enough to make `κ/L⁴ − 2ε` STRICTLY POSITIVE at every `L ≥ 1`.  At `N = 15` (`L = 3`,
`L⁴ = 81`) that is `ε ≤ 1/2997 ≈ 3.34·10⁻⁴`, against an ideal bound `κ/81 ≈ 6.77·10⁻⁴`. -/

/-- **★★ THE POSITIVITY THRESHOLD, PARAMETRIC IN `L = log₂ N`.**  `ε ≤ 1/(37·L⁴)` suffices. -/
theorem synth_bound_pos (Lg : Nat) (hL : 1 ≤ Lg) (eps : ℝ)
    (hle : eps ≤ 1 / (37 * (Lg : ℝ) ^ 4)) :
    0 < FormalRV.SQIRPort.κ / (Lg : ℝ) ^ 4 - 2 * eps := by
  have h1 : (1 : ℝ) ≤ (Lg : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (Lg : ℝ) ^ 4 := pow_pos (by linarith) 4
  have hstep : 2 * eps ≤ 2 / (37 * (Lg : ℝ) ^ 4) := by
    rw [show (2 : ℝ) / (37 * (Lg : ℝ) ^ 4) = 2 * (1 / (37 * (Lg : ℝ) ^ 4)) by ring]
    linarith
  have hkey : 2 / (37 * (Lg : ℝ) ^ 4) < FormalRV.SQIRPort.κ / (Lg : ℝ) ^ 4 := by
    rw [div_lt_div_iff₀ (by positivity) hLpos]
    nlinarith [FormalRV.Descent.BandVacuity.kappa_gt, hLpos]
  linarith

/-- The `N = 15` threshold, with `Nat.log2 15 = 3` reused from `BandVacuity.log2_15`. -/
theorem synth_bound_pos_at_15 (eps : ℝ) (hle : eps ≤ 1 / 2997) :
    0 < FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 - 2 * eps := by
  rw [FormalRV.Descent.BandVacuity.log2_15]
  refine synth_bound_pos 3 (by norm_num) eps ?_
  norm_num
  linarith

/-- The number of deep rungs of the inverse-QFT stage, in closed form: three per unordered pair of
wires at distance `≥ 2`.  `RossSelinger.two_mul_deepCount_exactIQFTRots`, division-free. -/
theorem deepCount_exactIQFTRots_at_15 : deepCount (exactIQFTRots 8) = 63 := by
  have h := two_mul_deepCount_exactIQFTRots 8
  omega

/-- The length of the deep-rung filter IS `deepCount`. -/
theorem length_filter_isDeep (rs : List RotN) :
    (rs.filter isDeep).length = deepCount rs := List.countP_eq_length_filter.symm

/-- **THE UNIFORM BUDGET, ERROR SIDE.**  `D` deep rungs, each bought at `ε/D`: total error is
exactly `ε` — the SUM of the per-rung accuracies, not `D · max ε`. -/
theorem synthEps_uniform (m : Nat) (rsOf : RotN → RSInstance m) (eps : ℝ)
    (hD : 0 < deepCount (exactIQFTRots m))
    (heps : ∀ ρ, isDeep ρ = true → (rsOf ρ).eps = eps / (deepCount (exactIQFTRots m) : ℝ)) :
    synthEps m rsOf = eps := by
  have hDne : ((deepCount (exactIQFTRots m) : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (deepCount (exactIQFTRots m) : ℝ) := by exact_mod_cast hD
    exact ne_of_gt this
  unfold synthEps
  rw [sum_map_const (fun ρ : RotN => (rsOf ρ).eps)
    (eps / (deepCount (exactIQFTRots m) : ℝ)) ((exactIQFTRots m).filter isDeep)
    (fun ρ hρ => heps ρ (List.of_mem_filter hρ)), length_filter_isDeep]
  field_simp

/-- **THE UNIFORM BUDGET, T-COUNT SIDE.**  Each instance at accuracy `ε/D` with RS constant at
most `K` pays at most `K + 3·log₂(D/ε)`, so the synthesis bill is at most `D·(K + 3·log₂(D/ε))`.

⚠ This is the bound the CONTRACTS DECLARE (`RSInstance.tcount_ceiling`) and whose emitted
fragments pay it — not a proof that Clifford+T synthesis achieves it. -/
theorem synthTCount_uniform_le (m : Nat) (rsOf : RotN → RSInstance m) (eps K : ℝ)
    (heps : ∀ ρ, isDeep ρ = true → (rsOf ρ).eps = eps / (deepCount (exactIQFTRots m) : ℝ))
    (hK : ∀ ρ, isDeep ρ = true → ((rsOf ρ).rsK : ℝ) ≤ K) :
    ((synthTCount rsOf (exactIQFTRots m) : ℝ))
      ≤ (deepCount (exactIQFTRots m) : ℝ)
          * (K + 3 * Real.logb 2 ((deepCount (exactIQFTRots m) : ℝ) / eps)) := by
  unfold synthTCount
  rw [cast_sum_map (fun ρ : RotN => (rsOf ρ).tcount)]
  have hpt : ∀ ρ ∈ (exactIQFTRots m).filter isDeep,
      ((rsOf ρ).tcount : ℝ)
        ≤ K + 3 * Real.logb 2 ((deepCount (exactIQFTRots m) : ℝ) / eps) := by
    intro ρ hρ
    have hd := List.of_mem_filter hρ
    have h1 := (rsOf ρ).tcount_ceiling
    rw [heps ρ hd, rsFloor_div] at h1
    have h2 := hK ρ hd
    exact le_trans h1 (by linarith)
  have hb := sum_le_length_mul (fun ρ : RotN => ((rsOf ρ).tcount : ℝ))
    (K + 3 * Real.logb 2 ((deepCount (exactIQFTRots m) : ℝ) / eps))
    ((exactIQFTRots m).filter isDeep) hpt
  rw [length_filter_isDeep] at hb
  exact hb

/-- **★★★ THE T-COUNT AT EXACTLY THE ε THAT MAKES THE SUCCESS BOUND POSITIVE.**

Take `ε = 1/(37·L⁴)`, the threshold of `synth_bound_pos`, split evenly over the `D` deep rungs.
Then the synthesized inverse-QFT stage's total T-count — the shared counter on the emitted
`PPMProg`, and the COMPLETE magic bill by `synthProgram_deepMagicCount_zero` — obeys

    countMagicT ≤ freeTCount + D · (K + 3·log₂(37·D·L⁴)).

At `N = 15` (`L = 3`, `D = 63`, `37·63·81 = 188811`) that is
`freeTCount + 63·(K + 3·log₂ 188811) ≈ freeTCount + 63·(K + 52.6)`. -/
theorem tcount_at_positivity_threshold (m : Nat) (rsOf : RotN → RSInstance m) (Lg : Nat) (K : ℝ)
    (hL : 1 ≤ Lg)
    (heps : ∀ ρ, isDeep ρ = true →
      (rsOf ρ).eps = (1 / (37 * (Lg : ℝ) ^ 4)) / (deepCount (exactIQFTRots m) : ℝ))
    (hK : ∀ ρ, isDeep ρ = true → ((rsOf ρ).rsK : ℝ) ≤ K) :
    ((countMagicT (synthProgramPPM m rsOf) : ℝ))
      ≤ (freeTCount (exactIQFTRots m) : ℝ)
        + (deepCount (exactIQFTRots m) : ℝ)
            * (K + 3 * Real.logb 2
                (37 * (deepCount (exactIQFTRots m) : ℝ) * (Lg : ℝ) ^ 4)) := by
  have h1 : (1 : ℝ) ≤ (Lg : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (Lg : ℝ) ^ 4 := pow_pos (by linarith) 4
  have harg : (deepCount (exactIQFTRots m) : ℝ) / (1 / (37 * (Lg : ℝ) ^ 4))
      = 37 * (deepCount (exactIQFTRots m) : ℝ) * (Lg : ℝ) ^ 4 := by
    rw [div_div_eq_mul_div, div_one]
    ring
  have hbill := synthTCount_uniform_le m rsOf (1 / (37 * (Lg : ℝ) ^ 4)) K heps hK
  rw [harg] at hbill
  rw [synthProgram_magicT]
  push_cast
  linarith

/-- **★★★★ THE `N = 15` NUMERIC INSTANCE — success STRICTLY POSITIVE, with an explicit T-count.**

`k = 7` (eight phase wires), odd modulus `N = 15`, `D = 63` deep rungs, each Ross–Selinger
instance at accuracy `(1/2997)/63 = 1/188811`.  Then the synthesized compiled program's success
bound is STRICTLY POSITIVE and its synthesized inverse-QFT stage pays at most
`freeTCount + 63·(K + 3·log₂ 188811)` T gates. -/
theorem synth_capstone_at_15 (a ainv r bits : Nat) (rsOf : RotN → RSInstance 8) (K : ℝ)
    (h_basic_r : FormalRV.BQAlgo.BasicSettingRelaxed a r 15 (7 + 1) bits)
    (hN2 : 2 * 15 ≤ 2 ^ bits) (h_inv : a * ainv % 15 = 1)
    (htgt : ∀ ρ ∈ exactIQFTRots 8, isDeep ρ = true → (rsOf ρ).target = ρ)
    (heps : ∀ ρ, isDeep ρ = true → (rsOf ρ).eps = (1 / (37 * (3 : ℝ) ^ 4)) / 63)
    (hK : ∀ ρ, isDeep ρ = true → ((rsOf ρ).rsK : ℝ) ≤ K) :
    probSuccessOfOp a r 15 8 bits (FormalRV.BQAlgo.sqir_modmult_rev_anc bits)
          (synthShorOp 7 bits 15 a ainv rsOf)
        ≥ FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 - 2 * synthEps 8 rsOf
    ∧ 0 < FormalRV.SQIRPort.κ / (Nat.log2 15 : ℝ) ^ 4 - 2 * synthEps 8 rsOf
    ∧ ((countMagicT (synthProgramPPM 8 rsOf) : ℝ))
        ≤ (freeTCount (exactIQFTRots 8) : ℝ) + 63 * (K + 3 * Real.logb 2 188811) := by
  have hD : deepCount (exactIQFTRots 8) = 63 := deepCount_exactIQFTRots_at_15
  have heps' : ∀ ρ, isDeep ρ = true →
      (rsOf ρ).eps = (1 / (37 * ((3 : Nat) : ℝ) ^ 4)) / (deepCount (exactIQFTRots 8) : ℝ) := by
    intro ρ hρ
    rw [heps ρ hρ, hD]
    norm_num
  refine ⟨synthShorOp_succeeds a ainv r 15 bits 7 rsOf h_basic_r hN2 h_inv htgt, ?_, ?_⟩
  · have hsum : synthEps 8 rsOf = 1 / 2997 := by
      rw [synthEps_uniform 8 rsOf (1 / (37 * (3 : ℝ) ^ 4)) (by rw [hD]; norm_num)
        (fun ρ hρ => by rw [heps ρ hρ, hD]; norm_num)]
      norm_num
    rw [hsum]
    exact synth_bound_pos_at_15 (1 / 2997) (by norm_num)
  · have h := tcount_at_positivity_threshold 8 rsOf 3 K (by norm_num) heps' hK
    rw [hD] at h
    refine le_trans h (le_of_eq ?_)
    norm_num

/-! ### §5.0  ⚠ WHICH HALF OF §5'S HYPOTHESES IS WITNESSED, AND WHICH IS NOT.

`#verify_clean` cannot see vacuity, and this repo has shipped an axiom-clean capstone whose
hypotheses were jointly contradictory.  So the two halves of §4/§5's hypothesis set are separated
here explicitly.

* **The SHOR-side hypotheses ARE witnessed** — `shor_side_hypotheses_at_15`, at
  `(a, ainv, r, N, bits, k) = (2, 8, 4, 15, 5, 7)`, odd modulus, from the repo's own
  `ProgramAdapters.witness15_*`.
* **The CONTRACT-side hypotheses are NOT witnessed.**  No `rsOf` supplying 63 Ross–Selinger
  instances at accuracy `1/188811` is constructed anywhere — CONSTRUCTING ONE *IS* RS, which this
  repo does not prove (HONEST SCOPE 1).  What `rs_window_nonempty_at_15` does show is that the
  contract's own numeric window at that accuracy is NON-EMPTY: the floor forces `tcount ≥ 18` and
  the RS ceiling permits up to `rsK + 3·log₂ 188811 ≈ rsK + 52.6`, so the fields are not jointly
  contradictory.  **"Not contradictory" is not "witnessed", and this file does not claim it is.** -/

/-- The Shor-side hypotheses of §4/§5, at the odd modulus `N = 15` — jointly satisfiable, from the
repo's own witnesses. -/
theorem shor_side_hypotheses_at_15 :
    FormalRV.BQAlgo.BasicSettingRelaxed 2 4 15 (7 + 1) 5 ∧ 2 * 15 ≤ 2 ^ 5 ∧ 2 * 8 % 15 = 1 :=
  ⟨FormalRV.Shor.ProgramAdapters.witness15_basic, by norm_num,
   FormalRV.Shor.ProgramAdapters.witness15_inv⟩

/-- **THE CONTRACT'S NUMERIC WINDOW AT `N = 15` IS NON-EMPTY.**  At the per-rung accuracy
`ε/D = 1/188811` demanded by `synth_capstone_at_15`, `RSInstance.tcount_floor` forces
`tcount ≥ 18` (`2^(−18) ≤ 1/188811`) and `RSInstance.tcount_ceiling` permits
`3·log₂ 188811 ≥ 18` even at `rsK = 0`.  So the two fields do not contradict each other.

⚠ This is a CONSISTENCY check on the declared numbers, NOT a witness: it exhibits no `rsOf`, no
realizer and no accuracy proof.  See §5.0. -/
theorem rs_window_nonempty_at_15 :
    1 / (2 : ℝ) ^ 18 ≤ 1 / 188811 ∧ (18 : ℝ) ≤ 3 * rsFloor (1 / 188811) := by
  refine ⟨by norm_num, ?_⟩
  have h1 : rsFloor (1 / 188811) = Real.logb 2 188811 := by rw [rsFloor]; norm_num
  rw [h1]
  have h64 : Real.logb 2 ((2 : ℝ) ^ 6) = 6 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (b := (2 : ℝ))]
    · norm_num
    · norm_num
  have hmono : Real.logb 2 ((2 : ℝ) ^ 6) ≤ Real.logb 2 188811 :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num)
  rw [h64] at hmono
  linarith

/-! ### §5.1  The arithmetic behind §5's numbers, as decidable guards.

Each guard pins one Nat identity used above; none of them restates a Lean-computed
`deepCount` (that comes from `two_mul_deepCount_exactIQFTRots`, a THEOREM at every `m`). -/

-- the positivity threshold at N = 15: L = log₂ 15 = 3, L⁴ = 81, 37·81 = 2997
#guard Nat.log2 15 == 3
#guard 3 ^ 4 == 81
#guard 37 * 3 ^ 4 == 2997
-- the deep-rung count at m = 8 (the theorem's own equation, division-free)
#guard 2 * 63 == 3 * (7 * 6)
-- NEGATIVE CONTROL: the adjacent counts do NOT satisfy it, so the guard above is not vacuous
#guard !(2 * 62 == 3 * (7 * 6))
#guard !(2 * 64 == 3 * (7 * 6))
-- the RS log argument at N = 15: 37·D·L⁴ = 37·63·81
#guard 63 * 2997 == 188811
#guard 37 * 63 * 3 ^ 4 == 188811
-- RSA-2048 shape: L = 2047, m = 4096, k = 4095, D = 3·k·(k−1)/2 = 25 147 395
#guard 2 * 25147395 == 3 * (4095 * 4094)
#guard !(2 * 25147394 == 3 * (4095 * 4094))

/-! ## §6.  THE ANCILLA COUNT WITH `ctrlAnc1`, AND THE IMPROVEMENT OVER `ctrlAnc`.

`PPMSuccessFam.ctrlFold base body n` builds the cascade of `n` controlled powers with `ctrlAnc`,
threading a FRESH ancilla counter.  §6.1 puts that counter in closed form; §6.2 defines the
shared-wire fold and bounds its width by `base + 1`; §6.3 lands both at the real Shor cascade.

⚠ WIDTH ONLY — see HONEST SCOPE 5. -/

/-! ### §6.1  The fresh-ancilla pad, in closed form. -/

/-- **★★ THE FRESH-ANCILLA CASCADE'S REGISTER, EXACTLY.**  `ctrlFold`'s threaded counter advances
by the Toffoli count of every body, so the cascade of `n` controlled powers consumes
`Σ_{i<n} toffCount (body i)` ancilla wires above `base`.  `CtrlAncSideConditions.ctrlAnc_snd_eq`
gives one block; this is the fold. -/
theorem ctrlFold_snd_eq (base : Nat) (body : Nat → Gate) :
    ∀ n, (FormalRV.Descent.PPMSuccessFam.ctrlFold base body n).2
      = base + ∑ i ∈ Finset.range n, toffCount (body i) := by
  intro n
  induction n with
  | zero => simp [FormalRV.Descent.PPMSuccessFam.ctrlFold]
  | succ n ih =>
      rw [FormalRV.Descent.PPMSuccessFam.ctrlFold_succ, ctrlAnc_snd_eq, ih,
        Finset.sum_range_succ]
      omega

/-- The block-level improvement factor, cited from `CtrlAncReuse` rather than reproved: the fresh
scheme consumes `toffCount g` wires per controlled body, the shared scheme exactly one. -/
theorem per_block_improvement (c anc : Nat) (g : Gate) (h : 0 < toffCount g) :
    ancCount1 g = 1 ∧ (FormalRV.Descent.ctrlAnc c anc g).2 - anc = toffCount g * ancCount1 g :=
  ancilla_improvement_factor c anc g h

/-- **AND IT IS FREE.**  `CtrlAncReuse.tcount_ctrlAnc1_eq_ctrlAnc`: the shared-wire emission has
the SAME T-count as the fresh-ancilla one, on the shared `Resource`/`Gate` counters.  So the
register saving hides no space/time trade. -/
theorem per_block_tcount_unchanged (c anc : Nat) (g : Gate) :
    Gate.tcount (ctrlAnc1 c anc g) = Gate.tcount (FormalRV.Descent.ctrlAnc c anc g).1 :=
  tcount_ctrlAnc1_eq_ctrlAnc c anc g

/-! ### §6.2  The shared-wire fold. -/

/-- **THE SHARED-WIRE CASCADE.**  Every controlled power is emitted with `CtrlAncReuse.ctrlAnc1`
against the SAME ancilla wire `anc`; there is no counter to thread, because
`CtrlAncReuse.ctrlAnc1_restores` puts the wire back to `0` after each block. -/
def ctrlFold1 (anc : Nat) (body : Nat → Gate) : Nat → Gate
  | 0 => Gate.I
  | i + 1 => Gate.seq (ctrlFold1 anc body i) (ctrlAnc1 i anc (body i))

theorem ctrlFold1_zero (anc : Nat) (body : Nat → Gate) : ctrlFold1 anc body 0 = Gate.I := rfl

theorem ctrlFold1_succ (anc : Nat) (body : Nat → Gate) (i : Nat) :
    ctrlFold1 anc body (i + 1)
      = Gate.seq (ctrlFold1 anc body i) (ctrlAnc1 i anc (body i)) := rfl

/-- **★★★ ONE EXTRA WIRE FOR THE WHOLE CASCADE.**  Whatever the Toffoli counts of the bodies, the
shared-wire cascade fits in `anc + 1` wires.  Compare `ctrlFold_snd_eq`:
`base + Σᵢ toffCount (bodyᵢ)`. -/
theorem ctrlFold1_width_le (lo hi anc : Nat) (hanc : hi ≤ anc) (body : Nat → Gate) :
    ∀ n, (∀ i, i < n → i < lo) → (∀ i, i < n → wiresIn lo hi (body i) = true) →
      width (ctrlFold1 anc body n) ≤ anc + 1 := by
  intro n
  induction n with
  | zero => intro _ _; simp [ctrlFold1, width]
  | succ n ih =>
      intro hlo hw
      have h1 := ih (fun i hi => hlo i (by omega)) (fun i hi => hw i (by omega))
      have h2 := width_ctrlAnc1_le_succ n lo hi anc (hlo n (by omega)) hanc (body n)
        (hw n (by omega))
      simp only [ctrlFold1_succ, width, Nat.max_le]
      exact ⟨h1, h2⟩

/-- **THE INVARIANT THAT MAKES ONE WIRE ENOUGH, LIFTED TO THE FOLD.**  After the whole cascade the
shared wire — and every wire above it — is back to `0`.  `CtrlAncReuse.ctrlAnc1_restores` is the
per-block statement; this threads it. -/
theorem ctrlFold1_restores (anc : Nat) (body : Nat → Gate)
    (hbw : ∀ i, width (body i) ≤ anc)
    (hbo : ∀ i, FormalRV.PauliRotation.opsOK (body i) = true) :
    ∀ n, (∀ i, i < n → i < anc) → (∀ i, i < n → FormalRV.Descent.avoids i (body i) = true) →
      ∀ (f : Nat → Bool), (∀ j, anc ≤ j → f j = false) →
        ∀ j, anc ≤ j → FormalRV.BQAlgo.Gate.applyNat (ctrlFold1 anc body n) f j = false := by
  intro n
  induction n with
  | zero => intro _ _ f hf j hj; exact hf j hj
  | succ n ih =>
      intro hlt hav f hf j hj
      have hstep := ih (fun i hi => hlt i (by omega)) (fun i hi => hav i (by omega)) f hf
      show FormalRV.BQAlgo.Gate.applyNat (ctrlAnc1 n anc (body n))
        (FormalRV.BQAlgo.Gate.applyNat (ctrlFold1 anc body n) f) j = false
      exact ctrlAnc1_restores n anc (hlt n (by omega)) (body n) _ (hbw n) (hav n (by omega))
        (hbo n) hstep j hj

/-! ### §6.3  At the REAL Shor cascade. -/

/-- **★★★ THE REAL PAD, IN CLOSED FORM.**  `FamWidthTransport.famAnc` — the block of control
ancillas the shipped family program allocates — is exactly the total Toffoli count of the `k+1`
controlled multipliers.  This is the number `PPMSuccessFam`'s own resource warning describes as
"wildly pessimistic"; here it is a theorem rather than a warning. -/
theorem famAnc_eq_sum_toffCount (k bits N a ainv : Nat) :
    FormalRV.Descent.FamWidthTransport.famAnc k bits N a ainv
      = ∑ i ∈ Finset.range (k + 1),
          toffCount (FormalRV.Descent.PPMSuccessFam.famBody (k + 1) bits N a ainv i) := by
  unfold FormalRV.Descent.FamWidthTransport.famAnc FormalRV.Descent.PPMSuccessFam.famWidth
  rw [ctrlFold_snd_eq]
  omega

/-- **★★★★ THE REGISTER SAVING AT THE REAL CASCADE.**  The shipped fresh-ancilla cascade needs
`realWidth + Σᵢ toffCount(bodyᵢ)` wires; the shared-wire cascade over the same bodies needs at most
`realWidth + 1`.

⚠ WIDTH ONLY (HONEST SCOPE 5): this compares the two objects' widths, and the semantic equality of
`ctrlFold1` with `ctrlFold` is not proved here. -/
theorem famWidth_ctrlFold1_saving (k bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits) :
    width (ctrlFold1 (FormalRV.Descent.RealOracleInstance.realWidth k bits)
        (FormalRV.Descent.PPMSuccessFam.famBody (k + 1) bits N a ainv) (k + 1))
        ≤ FormalRV.Descent.RealOracleInstance.realWidth k bits + 1
    ∧ FormalRV.Descent.PPMSuccessFam.famWidth k bits N a ainv
        = FormalRV.Descent.RealOracleInstance.realWidth k bits
          + ∑ i ∈ Finset.range (k + 1),
              toffCount (FormalRV.Descent.PPMSuccessFam.famBody (k + 1) bits N a ainv i) := by
  refine ⟨?_, ?_⟩
  · exact ctrlFold1_width_le (k + 1) (FormalRV.Descent.RealOracleInstance.realWidth k bits)
      (FormalRV.Descent.RealOracleInstance.realWidth k bits) le_rfl _ (k + 1)
      (fun i hi => hi)
      (fun i _ => FormalRV.Descent.PPMSuccessFam.famBody_wiresIn k bits N a ainv i
        hbits hN_pos hN hN2)
  · unfold FormalRV.Descent.PPMSuccessFam.famWidth
    rw [ctrlFold_snd_eq]

/-! ## §7.  Verification gates. -/

#verify_clean FormalRV.Descent.ResourceCapstone.le_of_sq_le_sq'
#verify_clean FormalRV.Descent.ResourceCapstone.euclid_norm_sq
#verify_clean FormalRV.Descent.ResourceCapstone.kronSq_one_right_mulVec_apply
#verify_clean FormalRV.Descent.ResourceCapstone.sum_split_low_outer
#verify_clean FormalRV.Descent.ResourceCapstone.norm_kronSq_one_right_le
#verify_clean FormalRV.Descent.ResourceCapstone.kronSq_sub_left
#verify_clean FormalRV.Descent.ResourceCapstone.probSuccessOfOp_eq_probSuccessOfState
#verify_clean FormalRV.Descent.ResourceCapstone.l2norm_finalStateOfOp_le_one
#verify_clean FormalRV.Descent.ResourceCapstone.l2dist_finalStateOfOp_le
#verify_clean FormalRV.Descent.ResourceCapstone.probSuccessOfOp_transfer
#verify_clean FormalRV.Descent.ResourceCapstone.shorOracleStage_eq_qpePhase
#verify_clean FormalRV.Descent.ResourceCapstone.norm_shorProgramOp_le
#verify_clean FormalRV.Descent.ResourceCapstone.norm_shorProgramOp_sub_le
#verify_clean FormalRV.Descent.ResourceCapstone.verifiedOp_is_shorProgramOp_idealStage
#verify_clean FormalRV.Descent.ResourceCapstone.normSq_sqrt2_half_c
#verify_clean FormalRV.Descent.ResourceCapstone.norm_iqftScalar
#verify_clean FormalRV.Descent.ResourceCapstone.norm_revPerm_le_one
#verify_clean FormalRV.Descent.ResourceCapstone.norm_stageOf_le_one
#verify_clean FormalRV.Descent.ResourceCapstone.norm_synthStage_le_one
#verify_clean FormalRV.Descent.ResourceCapstone.norm_idealStage_le_one
#verify_clean FormalRV.Descent.ResourceCapstone.synthStage_error_le
#verify_clean FormalRV.Descent.ResourceCapstone.verifiedOp_succeeds
#verify_clean FormalRV.Descent.ResourceCapstone.synthShorOp_error_le
#verify_clean FormalRV.Descent.ResourceCapstone.norm_synthShorOp_le_one
#verify_clean FormalRV.Descent.ResourceCapstone.norm_verifiedOp_le_one
#verify_clean FormalRV.Descent.ResourceCapstone.synthShorOp_succeeds
#verify_clean FormalRV.Descent.ResourceCapstone.synthProgram_magicT
#verify_clean FormalRV.Descent.ResourceCapstone.synthProgram_cliffordT
#verify_clean FormalRV.Descent.ResourceCapstone.synthProgram_deepMagicCount_zero
#verify_clean FormalRV.Descent.ResourceCapstone.synth_resource_capstone
#verify_clean FormalRV.Descent.ResourceCapstone.synth_bound_pos
#verify_clean FormalRV.Descent.ResourceCapstone.synth_bound_pos_at_15
#verify_clean FormalRV.Descent.ResourceCapstone.deepCount_exactIQFTRots_at_15
#verify_clean FormalRV.Descent.ResourceCapstone.length_filter_isDeep
#verify_clean FormalRV.Descent.ResourceCapstone.shor_side_hypotheses_at_15
#verify_clean FormalRV.Descent.ResourceCapstone.rs_window_nonempty_at_15
#verify_clean FormalRV.Descent.ResourceCapstone.synthEps_uniform
#verify_clean FormalRV.Descent.ResourceCapstone.synthTCount_uniform_le
#verify_clean FormalRV.Descent.ResourceCapstone.tcount_at_positivity_threshold
#verify_clean FormalRV.Descent.ResourceCapstone.synth_capstone_at_15
#verify_clean FormalRV.Descent.ResourceCapstone.ctrlFold_snd_eq
#verify_clean FormalRV.Descent.ResourceCapstone.ctrlFold1_zero
#verify_clean FormalRV.Descent.ResourceCapstone.ctrlFold1_succ
#verify_clean FormalRV.Descent.ResourceCapstone.ctrlFold1_width_le
#verify_clean FormalRV.Descent.ResourceCapstone.ctrlFold1_restores
#verify_clean FormalRV.Descent.ResourceCapstone.famAnc_eq_sum_toffCount
#verify_clean FormalRV.Descent.ResourceCapstone.famWidth_ctrlFold1_saving
#verify_clean FormalRV.Descent.ResourceCapstone.per_block_improvement
#verify_clean FormalRV.Descent.ResourceCapstone.per_block_tcount_unchanged

end FormalRV.Descent.ResourceCapstone
