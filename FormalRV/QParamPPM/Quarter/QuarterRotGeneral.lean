/-
  FormalRV/QParamPPM/QuarterRotGeneral.lean — **(b2) AT *EVERY* AXIS.**

  ★★★★★ WHAT THIS CLOSES.  `QuarterRotChannel.lean` proves the four-branch π/4 gadget realises the
  rotation at the single-qubit `Z` axis (§2) and the single-qubit `X` axis (§4), by explicit `4×4`
  matrix computation — one theorem per branch, per axis.  Its §5 records the general case as a HAND
  DERIVATION, says outright that "nothing below is checked by Lean", and estimates that a proof
  would need tensor-product infrastructure over `Fin (2^(n+1))`.

  ⚠⚠ THAT ESTIMATE IS WRONG, AND THE DIRECTION IT IS WRONG IN IS THE USEFUL ONE.  **The gadget does
  not need the tensor structure at all.**  Everything the four branches use is five equations
  between the three operators involved and one equation pinning the prepared state:

      A  = the measured joint Pauli `P ⊗ Z_anc`      A * A = 1
      B  = the ancilla's `X_anc`                     B * B = 1        (⚠ unused — see below)
      C  = the correction `P ⊗ I`                    C * C = 1
                                                     A * B = -(B * A)   A anticommutes with B
                                                     C * A =   A * C    C commutes with A
      Ψ  = the prepared state `|ψ⟩ ⊗ |Y+⟩`           B * Ψ = i • (C * (A * Ψ))

  and the LAST line is the whole of "the ancilla is in `|Y+⟩`": since `C * A = P·P ⊗ Z = I ⊗ Z`, it
  reads `X_anc Ψ = i · Z_anc Ψ`, i.e. `Y_anc Ψ = Ψ`.

  ⇒ **THE AXIS SIZE NEVER ENTERS.**  `D` below is an arbitrary dimension, `A`/`B`/`C` arbitrary
  matrices satisfying the relations, and `Ψ` an arbitrary vector satisfying the last one — not
  necessarily a product state.  A one-qubit `Z`, a two-qubit `Z⊗X` (what every `CX` compiles to)
  and a sixty-four-qubit product are the SAME theorem, proved once.

  ## ⚠ WHAT IS AND IS NOT DISCHARGED HERE

  ★ PROVED: the four branches, at every axis, from the relations alone (§2); that the operator the
    gadget realises is a genuine quarter rotation, unitary, of order eight up to phase (§3); and
    that the extra `frame` the emitter appends for a NEGATIVE rotation inverts it (§3) — the
    channel-level content behind `QuarterRotAlgebra.neg_arm_flips_parity`.

  ⚠ NOT PROVED HERE: that a given concrete axis SATISFIES the relations.  For `P ⊗ Z_anc` and
    `P ⊗ I` with `P` a Pauli product those are five one-line Pauli facts, but they are facts about
    the repo's `kron`, and §4 discharges them only for the two concrete axes `QuarterRotChannel`
    already carries — which is exactly the anti-vacuity this file owes: the hypotheses are not
    empty, and they hold of the gadget the corpus actually emits.
    ⚠ THE GENERAL `P ⊗ Z` INSTANCE IS THEREFORE STILL OPEN, and it is now the ONLY open piece of
    (b2).  It is index bookkeeping over `kron`, not physics.

  ⚠ AND `B * B = 1` TURNS OUT NOT TO BE NEEDED — the branch proofs never square `B`, because `hY`
    rewrites every `B` away before one could.  It is not assumed below.  Stated here rather than
    quietly omitted: a hypothesis list that carries an unused equation invites the reader to think
    the result is narrower than it is.

  ## ⚠⚠⚠ PROVENANCE — READ THIS BEFORE EXTENDING THE FILE

  **ON 2026-08-28 THE OWNER HAD THE PPM SPEC-PROOF LANE DELETED** (`7a6907f8`, `fc401acd`): "the
  owner judged the proof path wrong and asked for it removed so the approach can be redesigned",
  keeping only the SYNTAX pins and the obligation DEFINITION.  Among the ~30 files swept was
  `QParamPPM/QuarterRotGeneralAxis.lean`.  **DO NOT REBUILD THAT LANE WITHOUT ASKING.**

  ★ THIS FILE IS INSIDE THE KEPT SCOPE, and deliberately so.  The sweep's criterion was to delete
  proved `.qppm` ROWS and "the density machinery they rest on"; it KEPT `QuarterRotChannel.lean`
  and `QuarterRotAlgebra.lean`, which are exactly this kind of file — a matrix identity about the
  gadget, with no row and no density matrix.  Checked, not assumed: nothing here mentions
  `ppmSpecSat`, `specTriple`, `DensityMat`, `c_eval`, `forgetRest`, `toBaseCom` or `toCircFresh`,
  and no theorem below concludes an obligation about any artifact.

  ⚠ AND IT IS NOT THE DELETED FILE COMING BACK.  `QuarterRotGeneralAxis` proved the SCALAR
  branch-selection algebra in an abstract ℂ-algebra, and its own header said what it did not do:
  *"NOT PROVED HERE … that the two PROJECTORS actually put the state in that form, which needs
  `P ⊗ Z` and `I ⊗ X` as matrices with the high/low split … the general case is still open."*
  **That open half is what §2 below proves** — and it turns out not to need the split at all.

  ★★ MEASURED BEFORE IT WAS WRITTEN.  The relations were checked to be SUFFICIENT — not merely
  true — by taking `A`, `B`, `C` to be an arbitrary unitary conjugation of the Pauli triple and `Ψ`
  a generic vector in the `+1` eigenspace of `i·B·C·A`, so that no tensor structure and no product
  state survives: 450 such triples at 1, 2 and 3 data qubits, all four branches.  A check that only
  ever fed it Pauli tensors could not have distinguished "follows from the relations" from "follows
  from being Paulis", which is the entire claim of this file.
-/
import FormalRV.QParamPPM.Quarter.QuarterRotChannel
-- ⚠ (b1) TOO.  `QuarterRotAlgebra` had NO importer in the whole tree — the XOR-parity theorem was
--   unreachable from every build target.  §3 below cites `neg_arm_flips_parity`; importing it makes
--   that citation a dependency instead of prose, and puts (b1) back in a build.
import FormalRV.QParamPPM.Quarter.QuarterRotAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamPPM.QuarterRotGeneral

open Complex

variable {D : ℕ}

/-! ## §1 THE ONE DERIVED RELATION

★ (2026-09-01) §1–§2 ARE STATED FOR `v : Matrix (Fin D) n ℂ` WITH `n` ARBITRARY, not for a column
vector.  Nothing in the proofs is about `Fin 1`, and the DENSITY-level leaf
(`QuarterRotEncapsulation.lean`) applies them to a SQUARE matrix — the padded preparation
operator `W_A = pad_u A (S·H·P₀)` — so that the four branches collapse on the operator once and
never per input state.  The `Fin 4` consumers in §4 unify at `n := Fin 1` unchanged.

Every branch below needs `B` moved past `A` and onto `Ψ`, and that is where the anticommutation and
`A * A = 1` are both spent.  Doing it once keeps the four branch proofs to pure expansion. -/

/-- ★★ **`B·A·Ψ = −i·C·Ψ`** — the companion of the `|Y+⟩` relation `B·Ψ = i·C·A·Ψ`.

Read physically: the prepared ancilla ties `X_anc` to `Z_anc`, and `A` flips the tie's sign because
it carries a `Z_anc` of its own.  ★ The proof spends exactly `A*B = -(B*A)`, `C*A = A*C` and
`A*A = 1`; nothing else, and in particular nothing about what `A`, `B`, `C` ARE. -/
theorem BA_apply {A B C : Matrix (Fin D) (Fin D) ℂ} {n : Type} {v : Matrix (Fin D) n ℂ}
    (hA : A * A = 1) (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hY : B * v = I • (C * (A * v))) :
    B * (A * v) = -(I • (C * v)) := by
  -- `B` past `A` (anticommutation), then `A` past `C` (commutation), then `A * A = 1`.
  -- ⚠ `neg_neg` does not fire under `rw`/`simp` on a `Matrix` here (the type synonym hides
  --   the `Neg` instance from the pattern); supplying the term directly is the reliable form.
  have hBA : B * A = -(A * B) := by rw [hAB]; exact (neg_neg _).symm
  have key : A * (C * (A * v)) = C * v := by
    rw [← Matrix.mul_assoc A C (A * v), ← hCA, Matrix.mul_assoc C A (A * v),
        ← Matrix.mul_assoc A A v, hA, Matrix.one_mul]
  rw [← Matrix.mul_assoc B A v, hBA, Matrix.neg_mul, Matrix.mul_assoc A B v, hY,
      Matrix.mul_smul, key]

/-! ## §2 ★★★★ THE FOUR BRANCHES, AT EVERY AXIS

`(1 ± A)` is twice the joint-measurement projector, `(1 ± B)` twice the ancilla one, and
`1 - i·C` is `√2 · exp(-iπP/4)`.  ★ THE HALVES AND THE `√2` ARE CLEARED ON BOTH SIDES, exactly as
`QuarterRotChannel` §4 clears them for the `X` axis and for the same reason: `√2 · √2 = 2` is not
something `ring` knows, and folding the scale into the amplitude keeps every constant rational.

So each branch reads: *the measured-and-corrected state is the ROTATED state on the same projected
ancilla, times a unit scalar* — and the scalar depends only on the PARITY, which is the whole
reason the correction is an XOR. -/

/-- **Branch `m₀ = 0`, `m₁ = 0`** — parity `0`, NO correction; scalar `1`. -/
theorem branch_00 {A B C : Matrix (Fin D) (Fin D) ℂ} {n : Type} {v : Matrix (Fin D) n ℂ}
    (hA : A * A = 1) (hC : C * C = 1) (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hY : B * v = I • (C * (A * v))) :
    (1 + B) * ((1 + A) * v) = (1 - I • C) * ((1 + B) * v) := by
  have hBA := BA_apply hA hAB hCA hY
  have hCC : ∀ w : Matrix (Fin D) n ℂ, C * (C * w) = w := by
    intro w; rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
             Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, hY, hBA, hCC]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]

/-- **Branch `m₀ = 0`, `m₁ = 1`** — parity `1`, so `C` is applied; scalar `i`. -/
theorem branch_01 {A B C : Matrix (Fin D) (Fin D) ℂ} {n : Type} {v : Matrix (Fin D) n ℂ}
    (hA : A * A = 1) (hC : C * C = 1) (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hY : B * v = I • (C * (A * v))) :
    C * ((1 - B) * ((1 + A) * v)) = I • ((1 - I • C) * ((1 - B) * v)) := by
  have hBA := BA_apply hA hAB hCA hY
  have hCC : ∀ w : Matrix (Fin D) n ℂ, C * (C * w) = w := by
    intro w; rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
             Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, hY, hBA, hCC]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]

/-- **Branch `m₀ = 1`, `m₁ = 0`** — parity `1`, so `C` is applied; scalar `i`. -/
theorem branch_10 {A B C : Matrix (Fin D) (Fin D) ℂ} {n : Type} {v : Matrix (Fin D) n ℂ}
    (hA : A * A = 1) (hC : C * C = 1) (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hY : B * v = I • (C * (A * v))) :
    C * ((1 + B) * ((1 - A) * v)) = I • ((1 - I • C) * ((1 + B) * v)) := by
  have hBA := BA_apply hA hAB hCA hY
  have hCC : ∀ w : Matrix (Fin D) n ℂ, C * (C * w) = w := by
    intro w; rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
             Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, hY, hBA, hCC]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]

/-- **Branch `m₀ = 1`, `m₁ = 1`** — parity `0`, NO correction; scalar `1`. -/
theorem branch_11 {A B C : Matrix (Fin D) (Fin D) ℂ} {n : Type} {v : Matrix (Fin D) n ℂ}
    (hA : A * A = 1) (hC : C * C = 1) (hAB : A * B = -(B * A)) (hCA : C * A = A * C)
    (hY : B * v = I • (C * (A * v))) :
    (1 - B) * ((1 - A) * v) = (1 - I • C) * ((1 - B) * v) := by
  have hBA := BA_apply hA hAB hCA hY
  have hCC : ∀ w : Matrix (Fin D) n ℂ, C * (C * w) = w := by
    intro w; rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
             Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, hY, hBA, hCC]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]

/-! ## §3 ★★★ WHAT THE OPERATOR ON THE RIGHT-HAND SIDE **IS**

Every branch lands on `(1 - i·C) * (…)`.  Three facts pin that factor as a genuine quarter
rotation, and each needs only `C * C = 1`:

* it is `√2` times a UNITARY (`V_mul_Vinv`), so it does not shrink or grow the state;
* its square is `-2i·C` (`V_sq`), i.e. `(V/√2)² = -i·C` — the operator has order EIGHT up to
  phase, which is what "quarter rotation" means and what an operator merely *commuting* with `C`
  would not satisfy;
* `C * V = -i · Vᐨ` (`C_mul_V`), i.e. applying the correction ONE MORE TIME inverts the rotation.

★ THE THIRD IS THE `neg` ARM.  `CoherentPPM.quarterRot` appends a bare `frame ⟨P⟩` when the
rotation is negative; `QuarterRotAlgebra.neg_arm_flips_parity` proves that flips the parity, and
this is the same statement one level down — at the ROTATION rather than at the correction. -/

/-- `1 + i·C` — the inverse rotation, up to the same `√2`.  ⚠ Written out rather than as `Vᴴ`: the
conjugate transpose would need `Cᴴ = C`, a hypothesis §2 never uses and this section does not
need either. -/
def Vinv {D : ℕ} (C : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ := 1 + I • C

/-- ★★ **`(1 - i·C)(1 + i·C) = 2`** — the rotation is `√2` times a unitary. -/
theorem V_mul_Vinv {C : Matrix (Fin D) (Fin D) ℂ} (hC : C * C = 1) :
    (1 - I • C) * Vinv C = (2 : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
  simp only [Vinv, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
             Matrix.smul_mul, Matrix.mul_smul, smul_smul, hC]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- ★★★ **`(1 - i·C)² = -2i·C`** — so `(V/√2)² = -i·C` and the gadget's operator has order eight up
to phase.  ⚠ THIS IS THE LINE THAT SAYS IT IS A *QUARTER* ROTATION and not some other unitary that
happens to fix the branches: squaring it gives the Pauli, squaring again gives the identity. -/
theorem V_sq {C : Matrix (Fin D) (Fin D) ℂ} (hC : C * C = 1) :
    (1 - I • C) * (1 - I • C) = ((-2) * I : ℂ) • C := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
             Matrix.smul_mul, Matrix.mul_smul, smul_smul, hC]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]

/-- ★★ **`C · (1 - i·C) = -i · (1 + i·C)`** — the correction applied once more INVERTS the rotation.

This is `exp(-iπP/4) · P = -i · exp(+iπP/4)` with the `√2` cleared, and it is why the emitter's
`neg` arm is a single extra `frame` rather than a different gadget. -/
theorem C_mul_V {C : Matrix (Fin D) (Fin D) ℂ} (hC : C * C = 1) :
    C * (1 - I • C) = (-I : ℂ) • Vinv C := by
  simp only [Vinv, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hC, smul_add, smul_smul]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]

/-! ## §4 ★★★★★ THE ANTI-VACUITY — THE RELATIONS HOLD OF THE GADGET THE CORPUS EMITS

⚠⚠ **§2 IS FIVE HYPOTHESES AND A CONCLUSION.  IF NOTHING SATISFIES THEM IT PROVES NOTHING**, and it
would still elaborate, still be axiom-clean, and still read as a general theorem.  This corpus has
shipped that failure before — a `∀ k` cell hypothesis no `k` satisfied.

★ So the relations are discharged HERE for the two axes `QuarterRotChannel` already carries as
explicit `4×4` computations, against ITS OWN matrices — `projZZ0`, `projIX0`, `Zhigh`, `Xhigh`,
`yKet`.  Nothing is restated: if those definitions change, this section goes red.

★★ AND §4.3 CLOSES THE LOOP: `quarterRot_00`, the concrete `Z`-axis branch theorem, is RE-DERIVED
from `branch_00` plus these relations.  That is what makes the general theorem a generalisation
rather than a different statement that happens to look similar. -/

open FormalRV.Framework
open FormalRV.QParamPPM.QuarterRotChannel

/-! ### §4.1 The `Z` axis -/

/-- `Z ⊗ Z` — the joint Pauli the `Z`-axis gadget measures.  `projZZ0 = (1 + zzOp)/2`. -/
def zzOp : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0,  0, 0;
     0, -1, 0, 0;
     0, 0, -1, 0;
     0, 0,  0, 1]

/-- `I ⊗ X` — the ancilla measurement, shared by BOTH axes.  `projIX0 = (1 + ixOp)/2`. -/
def ixOp : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

/-- `X ⊗ Z` — the joint Pauli the `X`-axis gadget measures.  `projXZ0 = (1 + xzOp)/2`. -/
def xzOp : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1,  0;
     0, 0, 0, -1;
     1, 0, 0,  0;
     0, -1, 0, 0]

/-- ★ The projectors ARE the halves of `1 ± A` — so §2's `(1 ± A)` really is twice
`QuarterRotChannel`'s projector and not a differently-normalised lookalike. -/
theorem projZZ0_eq : projZZ0 = ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + zzOp) := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [projZZ0, zzOp, Matrix.one_apply, Matrix.smul_apply] <;> norm_num

theorem projIX0_eq : projIX0 = ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + ixOp) := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [projIX0, ixOp, Matrix.one_apply, Matrix.smul_apply] <;> norm_num

theorem projXZ0_eq : projXZ0 = ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + xzOp) := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [projXZ0, xzOp, Matrix.one_apply, Matrix.smul_apply] <;> norm_num

/-- **`A * A = 1` at the `Z` axis.** -/
theorem zzOp_sq : zzOp * zzOp = 1 := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [zzOp, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

/-- **`C * C = 1` at the `Z` axis.** -/
theorem Zhigh_sq : Zhigh * Zhigh = 1 := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [Zhigh, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

/-- **`A` anticommutes with `B` at the `Z` axis** — the joint `Z⊗Z` against the ancilla's `X`. -/
theorem zzOp_anticomm_ixOp : zzOp * ixOp = -(ixOp * zzOp) := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [zzOp, ixOp, Matrix.mul_apply, Fin.sum_univ_four, Matrix.neg_apply]

/-- **`C` commutes with `A` at the `Z` axis** — both carry the same `Z` on the data wire. -/
theorem Zhigh_comm_zzOp : Zhigh * zzOp = zzOp * Zhigh := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [Zhigh, zzOp, Matrix.mul_apply, Fin.sum_univ_four]

/-- ★★★ **THE `|Y+⟩` RELATION AT THE `Z` AXIS** — `X_anc Ψ = i · Z_anc Ψ`, which is `Y_anc Ψ = Ψ`.
⚠ THIS is the hypothesis that is about the STATE rather than the operators, and it is the one a
reader should check hardest: it is where "the ancilla was prepared in `|Y+⟩`" enters, and it holds
for EVERY data state `ψ` because the ancilla factorises. -/
theorem hY_Z (ψ : StateVec 1) :
    ixOp * (ψ ⊗ᵥ yKet) = I • (Zhigh * (zzOp * (ψ ⊗ᵥ yKet))) := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [ixOp, Zhigh, zzOp, yKet, Matrix.mul_apply, Fin.sum_univ_four, kron_vec_apply,
          kron_vec_high, kron_vec_low, Matrix.smul_apply, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-! ### §4.2 The `X` axis — the other half of `H` -/

theorem xzOp_sq : xzOp * xzOp = 1 := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [xzOp, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem Xhigh_sq : Xhigh * Xhigh = 1 := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [Xhigh, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem xzOp_anticomm_ixOp : xzOp * ixOp = -(ixOp * xzOp) := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [xzOp, ixOp, Matrix.mul_apply, Fin.sum_univ_four, Matrix.neg_apply]

theorem Xhigh_comm_xzOp : Xhigh * xzOp = xzOp * Xhigh := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [Xhigh, xzOp, Matrix.mul_apply, Fin.sum_univ_four]

/-- **THE `|Y+⟩` RELATION AT THE `X` AXIS.**  ⚠ Same ancilla, different data Pauli — which is
exactly the point: the relation does not mention the data Pauli's kind. -/
theorem hY_X (ψ : StateVec 1) :
    ixOp * (ψ ⊗ᵥ yKet) = I • (Xhigh * (xzOp * (ψ ⊗ᵥ yKet))) := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [ixOp, Xhigh, xzOp, yKet, Matrix.mul_apply, Fin.sum_univ_four, kron_vec_apply,
          kron_vec_high, kron_vec_low, Matrix.smul_apply, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-! ### §4.3 ★★★★★ THE LOOP CLOSED — the shipped `Z`-axis theorem, RE-DERIVED FROM §2

⚠⚠ WITHOUT THIS, §2 AND `QuarterRotChannel` §2 WOULD BE TWO STATEMENTS THAT MERELY LOOK ALIKE.
`quarterRot_00` is proved by `fin_cases` over a `4×4` matrix; `branch_00` is proved from five
equations and knows nothing about matrices.  Deriving the first FROM the second is the only thing
that shows they are the same claim — and therefore that generalising is what happened, rather than
a second, parallel account of the gadget being added beside the first. -/

/-- The `Z`-axis rotation, computed once: `(1 - i·Z)` applied to the projected ancilla state is
twice `S|ψ⟩ ⊗ |+⟩`.  ★ THIS IS THE ONLY PLACE THE TARGET `Sdata`/`plusKet` ENTERS — §2 never names
a rotated state, it names `(1 - i·C) * (…)`, and what that operator IS at a concrete axis is a
separate, concrete fact. -/
theorem rot_target_Z (ψ : StateVec 1) :
    ((1 : Matrix (Fin 4) (Fin 4) ℂ) - I • Zhigh)
        * (((1 : Matrix (Fin 4) (Fin 4) ℂ) + ixOp) * (ψ ⊗ᵥ yKet))
      = (2 : ℂ) • (Sdata ψ ⊗ᵥ plusKet) := by
  funext i j; fin_cases i <;> fin_cases j <;>
    simp [ixOp, Zhigh, yKet, Sdata, plusKet, Matrix.mul_apply, Fin.sum_univ_four, kron_vec_apply,
          kron_vec_high, kron_vec_low, Matrix.smul_apply, Matrix.vecMul, dotProduct,
          Matrix.one_apply, Matrix.sub_apply, Matrix.add_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- ★★★★★ **`quarterRot_00`, OBTAINED FROM THE GENERAL BRANCH THEOREM.**

The chain is: the two projectors are the halves of `1 ± A` (§4.1), the `Z`-axis relations hold
(§4.1), so `branch_00` applies verbatim, and `rot_target_Z` says what its right-hand side is.

★ Nothing here is axis-specific except §4.1 and `rot_target_Z`.  Swap in a `64`-qubit `P` and the
SAME four lines run — which is the whole claim of this file. -/
theorem quarterRot_00_general (ψ : StateVec 1) :
    projIX0 * (projZZ0 * (ψ ⊗ᵥ yKet)) = (1/2 : ℂ) • (Sdata ψ ⊗ᵥ plusKet) := by
  have hb := branch_00 (A := zzOp) (B := ixOp) (C := Zhigh) (v := ψ ⊗ᵥ yKet)
    zzOp_sq Zhigh_sq zzOp_anticomm_ixOp Zhigh_comm_zzOp (hY_Z ψ)
  rw [projIX0_eq, projZZ0_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hb, rot_target_Z, smul_smul]
  norm_num

/-- ⚠ **AND IT IS THE SAME STATEMENT AS THE SHIPPED ONE**, not a lookalike: both terms below are
checked against ONE written type, so if `QuarterRotChannel.quarterRot_00` ever changes shape this
goes red rather than quietly describing something else. -/
example : (∀ ψ : StateVec 1,
    projIX0 * (projZZ0 * (ψ ⊗ᵥ yKet)) = (1/2 : ℂ) • (Sdata ψ ⊗ᵥ plusKet)) := quarterRot_00

example : (∀ ψ : StateVec 1,
    projIX0 * (projZZ0 * (ψ ⊗ᵥ yKet)) = (1/2 : ℂ) • (Sdata ψ ⊗ᵥ plusKet)) := quarterRot_00_general

end FormalRV.QParamPPM.QuarterRotGeneral
