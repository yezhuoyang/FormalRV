/-
  FormalRV.Descent.PPMBorn
  ────────────────────────
  **THE BORN LAYER OVER PPM BRANCHES.**

  `PauliRotation/Compiler/ToPPM/Lowering.lean:67 progDenote` is a PER-BRANCH operator: it takes an
  outcome stream `ω : Nat → Bool` and returns the matrix of the one measurement branch that stream
  selects.  Until this file the repo had NO functional summing those operators into a probability —
  no `∑ ω` anywhere, no normalisation, no marginal.  Every capstone in `Descent/` was therefore
  per-branch and un-normalised.

  This file supplies the missing layer, in the GENERIC form:

    §1  `sumSlots F k c ω` — the sum of `F` over all `2^k` settings of the outcome slots
        `c … c+k−1`.  Indexed to match `progDenote`'s own recursion (it peels ONE slot at
        the absolute position `outs.length`), so no `Fin (2^k)`/`testBit` shifting is ever needed.
    §2  `nrm2` — the squared ℓ² norm of a `mulVec` vector, and its unitary invariance.
    §3  `axisMat` is a Hermitian involution ⇒ unitary; `projHalf` of one splits the norm.
    §4  `stmtDenote_cases` — EVERY PPM statement is either an `axisMat` (binding no slot) or a
        `projHalf` of an `axisMat` (binding one).  Eight constructors, two shapes.
    §5  **`progDenote_born_complete`** — ★ the branch operators of EVERY `PPMProg` form a POVM:
        `∑_ω ‖branch_ω · v‖² = ‖v‖²`, with NO hypotheses on the program.
    §6  `bornWeightPPM` / `bornTotalPPM` and the normalisation `bornTotalPPM_eq`; plus
        `sumSlots_const` (there really are `2^cwidth` branches) and `progDenote_omega_congr`
        (the branch operator reads only the slots the program binds).

  and then the SPECIALISATION to the exact Shor/QPE program of `Descent/ExactShorPPM`:

    §7  `nrm2_tensorHigh` / `nrm2_stateOver` — the data⊗ancilla norm splits off a factor that
        depends only on the ancilla amplitude MODULI.
    §8  `ancOutAmpsN_normSq` — every collapsed magic amplitude has the SAME modulus as the one it
        replaces, so that factor is branch-INDEPENDENT.  (This is what makes the ancillas cancel;
        it is not true "by unitarity", it is a fact about the tables.)
    §9  **`sum_branchScalarN_normSq`** — ★★ `∑_ω |branchScalarN ω rs 0|² = 1`, the scalar-table
        POVM completeness — DERIVED from §5 and the pre-existing `lowerFlatN_denote`, not
        re-proved by a per-block table induction.
    §10 **`exactShorPPM_phase_marginal`** — ★★★ the phase-register MARGINAL: summing the Born
        weight over the ROTATION slots (the sweep slots are untouched, so its outcomes are still
        free) gives the sweep's own weight on the IDEAL QPE state
        `(denoteSeq n (exactIQFTRots (k+1)) · applyMat n g · hLayerMat n (k+1)) · ψ`, times
        TWO EXPLICIT BRANCH-FREE CONSTANTS: `|gphase g · ((−i)(√2/2))^(k+1)|²` (the H layer of
        `hLayerMat` is UNNORMALISED — §5 note) and the `stateFactor` of the ancilla dressing.
        Every branch produces the SAME data-register state, so up to those two constants the
        marginal of the `PPMProg` IS the marginal of the ideal operator — no band, no ε.

  ## ⚠ HONEST SCOPE — read before citing

  1. **What §10 does NOT do.**  It does not reach `StateTransfer.probSuccessOfState`, and it does
     not close `exactShorPPM_wf_exact_conj_bound`'s conjunct 3.  Two things stand between them and
     both are OUTSIDE this file: (a) the `kronSq` width transport plus the `revPerm`
     bit-reversal residual (the G2 gap named in `ExactShorPPM` §B.2), and (b) the ENDIANNESS
     mismatch — the sweep measures the LOW `k+1` wires (`tensorHigh` is LSB-first) while
     `QuantumPrimitives.prob_partial_meas` scores the HIGH bits of its index.  §10 is stated on
     the sweep operator itself precisely so that it makes no claim about either.
  2. **§9 is an equality of real numbers, derived.**  It is NOT proved from the per-block scalar
     tables; it is deduced from the generic §5 together with `ExactShorPPM.lowerFlatN_denote`.
     That is strictly stronger evidence than a table induction would be — the table never enters —
     but it means §9 inherits `lowerFlatN_denote`'s hypotheses (`sortedStrict`, `width ≤ n`,
     Z/X kinds), which is why it takes them.
  3. **Nothing here touches the resource story.**  `ExactShorPPM.exactShorPPM_magic_is_not_all_T`
     stands unchanged: the depth-`≥ 4` blocks consume magic states that are NOT T states.  A Born
     layer prices no magic; it only says the branches sum to one.  Expressibility exact; fault
     tolerance still PRICED.
  4. **The two constants in §10 are not decoration.**  `hLayerMat` is built from the UNNORMALISED
     `hadSum = Z_q + X_q`, so the bracketed operator has norm `2^((k+1)/2)` and only the
     scalar•operator composite is an isometry; and `stateOver` genuinely enlarges the norm by one
     `1 + |bᵢ|²` per magic wire.  Dropping either factor would be off by `2^(k+1)` or by the
     ancilla count.  They are branch-free — that is the content — but they are not `1`.
  5. **§11 is validation, not proof.**  The computable ℚ model, its `#guard`s and its three
     negative controls exist so that §9 can be spot-checked numerically.  No theorem in §1–§10
     depends on §11.

  ## Reuse (nothing below is re-proved here)

  `Lowering.lean:46,67` `stmtDenote`/`progDenote`.  `TBlock.lean:36,40` `projHalf`/`projHalf_mulVec`.
  `Semantics/Core.lean` `axisMat_mul_self`, `BasisAction.lean` `opsMat_one`.
  `DepthPrice.lean:168,191` `axisMat_conjTranspose`/`rotOf_unitary`.
  `Induction.lean:30,37,84` `ampsWidth`/`stateOver`/`progDenote_stateOver`.
  `TensorHigh.lean:41` `tensorHigh`.  `RotStep.lean:54,61` `ancInAmp`/`ancOutAmp`.
  `LowerRotN.lean:689,892,925,935,945` `xAncOut`/`tAmps`/`tAnc`/`tailOut`.
  `ExactShorPPM.lean:163,168,542` `ancAmpsN`/`ancOutAmpsN`/`lowerFlatN_denote`.
  `MeasureStage.lean:254,274` `afterTrace`/`progDenote_append_sweep_mulVec`.

  No `sorry`, no `axiom`, no `native_decide`, no `admit`.  Every theorem is `#verify_clean`-gated.
-/
import FormalRV.Descent.ExactShorPPM
import FormalRV.Verifier.ProofGate

set_option maxHeartbeats 1600000
set_option maxRecDepth 400000

namespace FormalRV.Descent.PPMBorn

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.BQCode
open Matrix

/-! ## §1. `sumSlots` — the branch index set.

`progDenote d ω outs p` reads `ω` at the absolute slot positions `outs.length …
outs.length + PPMProg.cwidth p − 1`, peeling ONE slot at a time from the front.  A branch sum must
match that recursion, so it is indexed by a START POSITION and a COUNT, and it peels the same
slot the program does.  (An index by `Fin (2^k)` would need a bit shift on every peel; an index by
`Fin k → Bool` would need an `append` equivalence for the list induction.  Neither is needed here.) -/

/-- Sum a branch functional over all `2^k` settings of the outcome slots `c … c+k−1`. -/
noncomputable def sumSlots (F : (Nat → Bool) → ℝ) : Nat → Nat → (Nat → Bool) → ℝ
  | 0,     _, ω => F ω
  | k + 1, c, ω =>
      sumSlots F k (c + 1) (Function.update ω c false)
        + sumSlots F k (c + 1) (Function.update ω c true)

theorem sumSlots_zero (F : (Nat → Bool) → ℝ) (c : Nat) (ω : Nat → Bool) :
    sumSlots F 0 c ω = F ω := rfl

theorem sumSlots_succ (F : (Nat → Bool) → ℝ) (k c : Nat) (ω : Nat → Bool) :
    sumSlots F (k + 1) c ω
      = sumSlots F k (c + 1) (Function.update ω c false)
        + sumSlots F k (c + 1) (Function.update ω c true) := rfl

theorem sumSlots_funext {F G : (Nat → Bool) → ℝ} (h : ∀ ω', F ω' = G ω')
    (k c : Nat) (ω : Nat → Bool) : sumSlots F k c ω = sumSlots G k c ω := by
  rw [funext h]

/-- **The branch sum only cares about the functional on the streams it actually visits.**  Every
stream `sumSlots … k c ω` evaluates `F` at agrees with `ω` OUTSIDE the window `[c, c+k)` — below
it and above it.  Both halves are load-bearing: the "below" half identifies the outcome the
current statement was given, the "above" half says the branch sum leaves the LATER slots
(e.g. the measurement sweep's) untouched. -/
theorem sumSlots_congr (F G : (Nat → Bool) → ℝ) :
    ∀ (k c : Nat) (ω : Nat → Bool),
      (∀ ω' : Nat → Bool, (∀ j, j < c → ω' j = ω j) → (∀ j, c + k ≤ j → ω' j = ω j) →
        F ω' = G ω') →
      sumSlots F k c ω = sumSlots G k c ω := by
  intro k
  induction k with
  | zero => intro c ω h; exact h ω (fun _ _ => rfl) (fun _ _ => rfl)
  | succ k ih =>
      intro c ω h
      have key : ∀ b : Bool,
          sumSlots F k (c + 1) (Function.update ω c b)
            = sumSlots G k (c + 1) (Function.update ω c b) := by
        intro b
        refine ih (c + 1) (Function.update ω c b)
          (fun ω' hlo hhi => h ω' (fun j hj => ?_) (fun j hj => ?_))
        · rw [hlo j (Nat.lt_succ_of_lt hj), Function.update_of_ne (by omega : j ≠ c)]
        · rw [hhi j (by omega), Function.update_of_ne (by omega : j ≠ c)]
      rw [sumSlots_succ, key false, key true, sumSlots_succ]

theorem sumSlots_mul_const (F : (Nat → Bool) → ℝ) (a : ℝ) :
    ∀ (k c : Nat) (ω : Nat → Bool),
      sumSlots (fun ω' => F ω' * a) k c ω = sumSlots F k c ω * a := by
  intro k
  induction k with
  | zero => intro c ω; rfl
  | succ k ih => intro c ω; rw [sumSlots_succ, ih, ih, sumSlots_succ]; ring

/-- **NON-DEGENERACY: the sum really ranges over `2^k` branches.** -/
theorem sumSlots_const (a : ℝ) :
    ∀ (k c : Nat) (ω : Nat → Bool), sumSlots (fun _ => a) k c ω = 2 ^ k * a := by
  intro k
  induction k with
  | zero => intro c ω; show a = 2 ^ 0 * a; ring
  | succ k ih =>
      intro c ω
      rw [sumSlots_succ, ih, ih, pow_succ]
      ring

/-- Splitting a branch sum into an OUTER block of `k₁` slots and an INNER block of `k₂`. -/
theorem sumSlots_split (F : (Nat → Bool) → ℝ) :
    ∀ (k₁ k₂ c : Nat) (ω : Nat → Bool),
      sumSlots F (k₁ + k₂) c ω
        = sumSlots (fun ω' => sumSlots F k₂ (c + k₁) ω') k₁ c ω := by
  intro k₁
  induction k₁ with
  | zero => intro k₂ c ω; rw [Nat.zero_add]; rfl
  | succ k₁ ih =>
      intro k₂ c ω
      rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 from by omega, sumSlots_succ, ih, ih, sumSlots_succ,
        show c + 1 + k₁ = c + (k₁ + 1) from by omega]

/-! ## §2. `nrm2` — the squared ℓ² norm, and unitary invariance. -/

/-- The squared ℓ² norm of a state vector. -/
noncomputable def nrm2 {d : Nat} (v : Fin d → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem nrm2_nonneg {d : Nat} (v : Fin d → ℂ) : 0 ≤ nrm2 v :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (v i))

theorem nrm2_smul {d : Nat} (c : ℂ) (v : Fin d → ℂ) :
    nrm2 (c • v) = Complex.normSq c * nrm2 v := by
  unfold nrm2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show Complex.normSq (c * v i) = _
  rw [Complex.normSq_mul]

theorem nrm2_coe {d : Nat} (v : Fin d → ℂ) :
    ((nrm2 v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  unfold nrm2
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show ((Complex.normSq (v i) : ℝ) : ℂ) = star (v i) * v i
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

/-- **A unitary `mulVec` preserves the squared norm.** -/
theorem nrm2_mulVec_of_unitary {d : Nat} (M : Matrix (Fin d) (Fin d) ℂ)
    (hU : Mᴴ * M = 1) (v : Fin d → ℂ) : nrm2 (M.mulVec v) = nrm2 v := by
  have h : ((nrm2 (M.mulVec v) : ℝ) : ℂ) = ((nrm2 v : ℝ) : ℂ) := by
    rw [nrm2_coe, nrm2_coe, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  exact_mod_cast h

/-! ## §3. Axes are Hermitian involutions; `projHalf` of one splits the norm. -/

theorem axisMat_unitary (d : Nat) (Q : PauliProduct) :
    (axisMat d Q)ᴴ * axisMat d Q = 1 := by
  rw [FormalRV.Descent.DepthPrice.axisMat_conjTranspose]
  exact axisMat_mul_self d Q

theorem normSq_parallelogram (a b : ℂ) :
    Complex.normSq (a + b) + Complex.normSq (a - b)
      = 2 * Complex.normSq a + 2 * Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im]
  ring

/-- **★ THE TWO BRANCHES OF A MEASUREMENT SUM TO THE WHOLE NORM.**  For any unitary Hermitian
involution `A` (which every `axisMat` is), `‖P₊v‖² + ‖P₋v‖² = ‖v‖²` — the parallelogram law. -/
theorem nrm2_projHalf_add {d : Nat} (A : Matrix (Fin d) (Fin d) ℂ)
    (hU : Aᴴ * A = 1) (v : Fin d → ℂ) :
    nrm2 ((projHalf A false).mulVec v) + nrm2 ((projHalf A true).mulVec v) = nrm2 v := by
  have hA : nrm2 (A.mulVec v) = nrm2 v := nrm2_mulVec_of_unitary A hU v
  have hpar : nrm2 (v + A.mulVec v) + nrm2 (v + (-1 : ℂ) • A.mulVec v)
      = 2 * nrm2 v + 2 * nrm2 (A.mulVec v) := by
    unfold nrm2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show Complex.normSq (v i + (A.mulVec v) i)
        + Complex.normSq (v i + (-1 : ℂ) * (A.mulVec v) i) = _
    rw [show v i + (-1 : ℂ) * (A.mulVec v) i = v i - (A.mulVec v) i from by ring]
    exact normSq_parallelogram (v i) ((A.mulVec v) i)
  have hq : Complex.normSq (2⁻¹ : ℂ) = 1 / 4 := by
    rw [Complex.normSq_inv]
    norm_num [Complex.normSq_apply]
  rw [projHalf_mulVec, projHalf_mulVec, nrm2_smul, nrm2_smul, hq]
  simp only [Bool.false_eq_true, if_false, if_true, one_smul]
  rw [hA] at hpar
  linarith

/-! ## §4. Every PPM statement is an axis, or a `projHalf` of one. -/

/-- **THE CLASSIFICATION.**  All eight `PPMStmt` constructors fall into exactly two shapes: those
binding NO outcome slot denote a fixed `axisMat` (frames, fired corrections, and the semantically
inert magic markers, whose `1` is `axisMat d []`), and those binding ONE denote the branch
projector `projHalf` of a fixed `axisMat`.  The axis may depend on the trace `outs`; it never
depends on the outcome.  This is the ONLY input §5 needs about PPM syntax. -/
theorem stmtDenote_cases (d : Nat) (outs : List Bool) (st : PPMStmt) :
    (∃ Q, st.binds = 0 ∧ ∀ b, stmtDenote d outs b st = axisMat d Q)
    ∨ (∃ Q, st.binds = 1 ∧ ∀ b, stmtDenote d outs b st = projHalf (axisMat d Q) b) := by
  cases st with
  | measure dst P => exact Or.inr ⟨P, rfl, fun _ => rfl⟩
  | measureSel sel dst Pt Pe =>
      exact Or.inr ⟨if xorParity outs sel then Pt else Pe, rfl, fun _ => rfl⟩
  | measureSel2 s1 s2 dst P00 P01 P10 P11 =>
      exact Or.inr ⟨(if xorParity outs s1 then (if xorParity outs s2 then P11 else P10)
        else (if xorParity outs s2 then P01 else P00)), rfl, fun _ => rfl⟩
  | frame P => exact Or.inl ⟨P, rfl, fun _ => rfl⟩
  | correct par thn els =>
      refine Or.inl ⟨if xorParity outs par then thn else els, rfl, fun b => ?_⟩
      show (if xorParity outs par then axisMat d thn else axisMat d els) = _
      by_cases h : xorParity outs par = true
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
  | correctQ mons thn els =>
      refine Or.inl ⟨if qParity outs mons then thn else els, rfl, fun b => ?_⟩
      show (if qParity outs mons then axisMat d thn else axisMat d els) = _
      by_cases h : qParity outs mons = true
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
  | useT q => exact Or.inl ⟨[], rfl, fun _ => (opsMat_one d).symm⟩
  | useCCZ a b c => exact Or.inl ⟨[], rfl, fun _ => (opsMat_one d).symm⟩

/-! ## §5. ★★★ THE POVM COMPLETENESS OF EVERY `PPMProg`. -/

/-- **★★★ THE BRANCH OPERATORS OF EVERY `PPMProg` FORM A POVM.**  Summing the squared norm of the
branch-`ω` output over all `2^(cwidth p)` settings of the slots the program binds returns the input
squared norm exactly — for EVERY program, at EVERY width, with NO hypotheses.

This is the missing Born layer.  It holds because `stmtDenote` is, by §4, either a unitary
(`axisMat` is a Hermitian involution) or the outcome-`b` branch projector of one — so the induction
alternates "norm preserved" and "the two branches split the norm" (§3), and never touches the
rotation tables, the lowering, or the QPE structure. -/
theorem progDenote_born_complete (d : Nat) :
    ∀ (p : PPMProg) (outs : List Bool) (ω : Nat → Bool) (v : Fin (2 ^ d) → ℂ),
      sumSlots (fun ω' => nrm2 ((progDenote d ω' outs p).mulVec v))
          (PPMProg.cwidth p) outs.length ω
        = nrm2 v := by
  intro p
  induction p with
  | nil =>
      intro outs ω v
      show nrm2 ((1 : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ).mulVec v) = nrm2 v
      rw [Matrix.one_mulVec]
  | cons st p ih =>
      intro outs ω v
      rcases stmtDenote_cases d outs st with ⟨Q, hb, hst⟩ | ⟨Q, hb, hst⟩
      · -- the statement binds no slot: it is a unitary factor
        have hcw : PPMProg.cwidth (st :: p) = PPMProg.cwidth p := by
          show st.binds + PPMProg.cwidth p = _
          rw [hb, Nat.zero_add]
        have hfun : ∀ ω' : Nat → Bool,
            nrm2 ((progDenote d ω' outs (st :: p)).mulVec v)
              = nrm2 ((progDenote d ω' outs p).mulVec ((axisMat d Q).mulVec v)) := by
          intro ω'
          show nrm2 ((progDenote d ω' (outs ++ List.replicate st.binds (ω' outs.length)) p
              * stmtDenote d outs (ω' outs.length) st).mulVec v) = _
          rw [hb, hst, List.replicate, List.append_nil, ← Matrix.mulVec_mulVec]
        rw [hcw, sumSlots_funext hfun, ih outs ω ((axisMat d Q).mulVec v),
          nrm2_mulVec_of_unitary _ (axisMat_unitary d Q) v]
      · -- the statement binds one slot: peel it, the two branches split the norm
        have hcw : PPMProg.cwidth (st :: p) = PPMProg.cwidth p + 1 := by
          show st.binds + PPMProg.cwidth p = _
          rw [hb]; omega
        have key : ∀ b : Bool,
            sumSlots (fun ω' => nrm2 ((progDenote d ω' outs (st :: p)).mulVec v))
                (PPMProg.cwidth p) (outs.length + 1) (Function.update ω outs.length b)
              = nrm2 ((projHalf (axisMat d Q) b).mulVec v) := by
          intro b
          have hcg : sumSlots (fun ω' => nrm2 ((progDenote d ω' outs (st :: p)).mulVec v))
              (PPMProg.cwidth p) (outs.length + 1) (Function.update ω outs.length b)
            = sumSlots (fun ω' => nrm2 ((progDenote d ω' (outs ++ [b]) p).mulVec
                ((projHalf (axisMat d Q) b).mulVec v)))
              (PPMProg.cwidth p) (outs.length + 1) (Function.update ω outs.length b) := by
            refine sumSlots_congr _ _ _ _ _ (fun ω' hω' _ => ?_)
            have hb' : ω' outs.length = b := by
              rw [hω' outs.length (Nat.lt_succ_self _), Function.update_self]
            show nrm2 ((progDenote d ω' (outs ++ List.replicate st.binds (ω' outs.length)) p
                * stmtDenote d outs (ω' outs.length) st).mulVec v) = _
            rw [hb, hst, hb', show List.replicate 1 b = [b] from rfl,
              ← Matrix.mulVec_mulVec]
          rw [hcg]
          have h := ih (outs ++ [b]) (Function.update ω outs.length b)
            ((projHalf (axisMat d Q) b).mulVec v)
          rw [List.length_append, List.length_cons, List.length_nil] at h
          exact h
        rw [hcw, sumSlots_succ, key false, key true,
          nrm2_projHalf_add _ (axisMat_unitary d Q) v]

/-! ## §6. The Born functional. -/

/-- The Born weight of ONE branch: the squared norm the branch operator produces. -/
noncomputable def bornWeightPPM (d : Nat) (p : PPMProg) (v : Fin (2 ^ d) → ℂ)
    (ω : Nat → Bool) : ℝ :=
  nrm2 ((progDenote d ω [] p).mulVec v)

/-- The total Born weight, over every one of the program's `2^(cwidth p)` branches. -/
noncomputable def bornTotalPPM (d : Nat) (p : PPMProg) (v : Fin (2 ^ d) → ℂ) : ℝ :=
  sumSlots (bornWeightPPM d p v) (PPMProg.cwidth p) 0 (fun _ => false)

/-- **★ NORMALISATION.**  The total Born weight of any `PPMProg` on any input is the input's own
squared norm: no probability leaks and none is created. -/
theorem bornTotalPPM_eq (d : Nat) (p : PPMProg) (v : Fin (2 ^ d) → ℂ) :
    bornTotalPPM d p v = nrm2 v :=
  progDenote_born_complete d p [] (fun _ => false) v

theorem bornWeightPPM_nonneg (d : Nat) (p : PPMProg) (v : Fin (2 ^ d) → ℂ) (ω : Nat → Bool) :
    0 ≤ bornWeightPPM d p v ω := nrm2_nonneg _

/-- **LOCALITY.**  A program's branch operator reads `ω` only at the slots it binds: streams that
agree on `[outs.length, outs.length + cwidth p)` give the SAME operator.  Without this the branch
"sum over `2^cwidth`" would not be a sum over the program's own outcomes. -/
theorem stmtDenote_outcome_irrel (d : Nat) (outs : List Bool) (st : PPMStmt)
    (h0 : st.binds = 0) (b b' : Bool) :
    stmtDenote d outs b st = stmtDenote d outs b' st := by
  rcases stmtDenote_cases d outs st with ⟨Q, _, hst⟩ | ⟨_, h1, _⟩
  · rw [hst, hst]
  · exact absurd (h0.symm.trans h1) (by decide)

theorem progDenote_omega_congr (d : Nat) (ω₁ ω₂ : Nat → Bool) :
    ∀ (p : PPMProg) (outs : List Bool),
      (∀ j, outs.length ≤ j → j < outs.length + PPMProg.cwidth p → ω₁ j = ω₂ j) →
      progDenote d ω₁ outs p = progDenote d ω₂ outs p := by
  intro p
  induction p with
  | nil => intro outs _; rfl
  | cons st p ih =>
      intro outs h
      have hcw : PPMProg.cwidth (st :: p) = st.binds + PPMProg.cwidth p := rfl
      have hbind : st.binds ≤ 1 := by cases st <;> simp [PPMStmt.binds]
      show progDenote d ω₁ (outs ++ List.replicate st.binds (ω₁ outs.length)) p
          * stmtDenote d outs (ω₁ outs.length) st
        = progDenote d ω₂ (outs ++ List.replicate st.binds (ω₂ outs.length)) p
          * stmtDenote d outs (ω₂ outs.length) st
      rcases Nat.lt_or_ge st.binds 1 with hlt | hge
      · have h0 : st.binds = 0 := by omega
        rw [h0]
        simp only [List.replicate_zero, List.append_nil]
        rw [stmtDenote_outcome_irrel d outs st h0 (ω₁ outs.length) (ω₂ outs.length),
          ih outs (fun j hj hj' => h j hj (by rw [hcw, h0]; omega))]
      · have h1 : st.binds = 1 := by omega
        have he : ω₁ outs.length = ω₂ outs.length :=
          h outs.length (Nat.le_refl _) (by rw [hcw, h1]; omega)
        rw [he]
        refine congrArg (· * stmtDenote d outs (ω₂ outs.length) st) ?_
        refine ih (outs ++ List.replicate st.binds (ω₂ outs.length)) (fun j hj hj' => ?_)
        rw [List.length_append, List.length_replicate, h1] at hj hj'
        exact h j (by omega) (by rw [hcw, h1]; omega)

/-! ## §7. The data⊗ancilla norm splits.

`Induction.lean:37 stateOver` wraps a data vector in one ancilla wire per listed amplitude, each at
the HIGH wire of its stage (`TensorHigh.lean:41 tensorHigh`).  The squared norm therefore factors
into a purely-amplitude part and the data part — and the amplitude part depends on the amplitudes
only through their MODULI, which is what makes §9 and §10 work. -/

open FormalRV.Descent.AngleDepth (RotN)
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.RotN (denote denoteSeq denoteSeq_cons)
open FormalRV.Descent.ExactQFTInPPM
open FormalRV.Descent.ExactShorPPM

/-- **The high-wire split of the squared norm.** -/
theorem nrm2_tensorHigh (n : Nat) (α β : ℂ) (ψ : Fin (2 ^ n) → ℂ) :
    nrm2 (tensorHigh n α β ψ)
      = (Complex.normSq α + Complex.normSq β) * nrm2 ψ := by
  have hdim : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ]; ring
  let e : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) := finProdFinEquiv.trans (finCongr hdim)
  have hval : ∀ (hi : Fin 2) (lo : Fin (2 ^ n)),
      ((e (hi, lo) : Fin (2 ^ (n + 1))) : Nat) = (lo : Nat) + 2 ^ n * (hi : Nat) :=
    fun _ _ => rfl
  have hterm : ∀ (hi : Fin 2) (lo : Fin (2 ^ n)),
      Complex.normSq (tensorHigh n α β ψ (e (hi, lo)))
        = (if (hi : Nat) = 1 then Complex.normSq β else Complex.normSq α)
          * Complex.normSq (ψ lo) := by
    intro hi lo
    have hlo : (lo : Nat) < 2 ^ n := lo.isLt
    have hhi : (hi : Nat) < 2 := hi.isLt
    have hb : ((e (hi, lo) : Fin (2 ^ (n + 1))) : Nat).testBit n = decide ((hi : Nat) = 1) := by
      rw [testBit_high_of_lt n (e (hi, lo)), hval]
      by_cases h1 : (hi : Nat) = 1
      · rw [h1]
        simp only [decide_true, Nat.mul_one]
        exact decide_eq_true (by omega)
      · have h0 : (hi : Nat) = 0 := by omega
        rw [h0]
        simp only [Nat.mul_zero, Nat.add_zero]
        exact decide_eq_false (by omega)
    have hl : lowBits n (e (hi, lo)) = lo := by
      apply Fin.ext
      show ((e (hi, lo) : Fin (2 ^ (n + 1))) : Nat) % 2 ^ n = (lo : Nat)
      rw [hval]
      by_cases h1 : (hi : Nat) = 1
      · rw [h1, Nat.mul_one, Nat.add_mod_right, Nat.mod_eq_of_lt hlo]
      · have h0 : (hi : Nat) = 0 := by omega
        rw [h0, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hlo]
    show Complex.normSq ((if ((e (hi, lo) : Fin (2 ^ (n + 1))) : Nat).testBit n then β else α)
        * ψ (lowBits n (e (hi, lo)))) = _
    rw [hb, hl, Complex.normSq_mul]
    by_cases h1 : (hi : Nat) = 1
    · simp only [h1, decide_true, if_true]
    · simp only [h1, decide_false, Bool.false_eq_true, if_false]
  unfold nrm2
  rw [← Equiv.sum_comp e (fun i => Complex.normSq (tensorHigh n α β ψ i)),
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [hterm]
  norm_num
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-- The amplitude factor a `stateOver` wrapping contributes: one `1 + |bᵢ|²` per ancilla wire
(and `1` for the `|0⟩`-padded wires past the end of the amplitude list). -/
noncomputable def stateFactor : List ℂ → List ℂ → ℝ
  | [],        _       => 1
  | _ :: skel, []      => stateFactor skel []
  | _ :: skel, b :: bs => (1 + Complex.normSq b) * stateFactor skel bs

theorem stateFactor_pos (skel : List ℂ) : ∀ (bs : List ℂ), 0 < stateFactor skel bs := by
  induction skel with
  | nil => intro bs; exact one_pos
  | cons a skel ih =>
      intro bs
      cases bs with
      | nil => exact ih []
      | cons b bs =>
          show 0 < (1 + Complex.normSq b) * stateFactor skel bs
          exact mul_pos (by linarith [Complex.normSq_nonneg b]) (ih bs)

/-- **The `stateOver` norm.** -/
theorem nrm2_stateOver (skel : List ℂ) :
    ∀ (bs : List ℂ) (m : Nat) (ψ : Fin (2 ^ m) → ℂ),
      nrm2 (stateOver skel bs m ψ) = stateFactor skel bs * nrm2 ψ := by
  induction skel with
  | nil => intro bs m ψ; show nrm2 ψ = 1 * nrm2 ψ; ring
  | cons a skel ih =>
      intro bs m ψ
      cases bs with
      | nil =>
          show nrm2 (stateOver skel [] (m + 1) (tensorHigh m 1 0 ψ)) = stateFactor skel [] * nrm2 ψ
          rw [ih [] (m + 1) _, nrm2_tensorHigh, Complex.normSq_one, Complex.normSq_zero]
          ring
      | cons b bs =>
          show nrm2 (stateOver skel bs (m + 1) (tensorHigh m 1 b ψ))
              = (1 + Complex.normSq b) * stateFactor skel bs * nrm2 ψ
          rw [ih bs (m + 1) _, nrm2_tensorHigh, Complex.normSq_one]
          ring

/-- **The factor sees only the MODULI.** -/
theorem stateFactor_congr (skel : List ℂ) :
    ∀ (bs bs' : List ℂ), bs.map Complex.normSq = bs'.map Complex.normSq →
      stateFactor skel bs = stateFactor skel bs' := by
  induction skel with
  | nil => intro _ _ _; rfl
  | cons a skel ih =>
      intro bs bs' h
      cases bs with
      | nil =>
          cases bs' with
          | nil => rfl
          | cons b' bs' => simp only [List.map_nil, List.map_cons] at h; exact absurd h.symm (by simp)
      | cons b bs =>
          cases bs' with
          | nil => simp only [List.map_nil, List.map_cons] at h; exact absurd h (by simp)
          | cons b' bs' =>
              simp only [List.map_cons, List.cons.injEq] at h
              show (1 + Complex.normSq b) * stateFactor skel bs
                  = (1 + Complex.normSq b') * stateFactor skel bs'
              rw [h.1, ih bs bs' h.2]

/-- The rotation-layer denotation is unitary — a product of Pauli rotations about Hermitian
involutions (`DepthPrice.lean:191 rotOf_unitary`, reused). -/
theorem denoteSeq_unitary (n : Nat) :
    ∀ (rs : List RotN), (denoteSeq n rs)ᴴ * denoteSeq n rs = 1 := by
  intro rs
  induction rs with
  | nil => show (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ * 1 = 1; simp
  | cons r rs ih =>
      have hr : (denote n r)ᴴ * denote n r = 1 :=
        FormalRV.Descent.DepthPrice.rotOf_unitary r.theta (axisMat n r.axis)
          (FormalRV.Descent.DepthPrice.axisMat_conjTranspose n r.axis)
          (axisMat_mul_self n r.axis)
      rw [denoteSeq_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (denoteSeq n rs)ᴴ, ih, Matrix.one_mul, hr]

theorem nrm2_single {d : Nat} (i : Fin d) : nrm2 (Pi.single i (1 : ℂ)) = 1 := by
  unfold nrm2
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, Complex.normSq_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Complex.normSq_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-! ## §8. The collapsed magic amplitudes have the SAME moduli as the ones they replace.

This is a fact about the TABLES, not a consequence of unitarity: every magic amplitude the
lowering consumes or produces has modulus 1 (`I`, `±1`, `±I`, `phaseC θ`), except the shared `|0⟩`
flag, which is `0` going in and `0` coming out.  It is what makes the ancilla contribution to the
Born weight branch-INDEPENDENT. -/

theorem normSq_phaseC (θ : ℝ) : Complex.normSq (phaseC θ) = 1 := by
  show Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1
  rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith [h]

theorem normSq_ancOutAmp_quarter (neg : Bool) (ax : PauliProduct) (o₁ o₂ : Bool) :
    Complex.normSq (ancOutAmp (⟨neg, RAngle.piQuarter, ax⟩ : Rot) o₁ o₂) = 1 := by
  show Complex.normSq (if o₂ then -1 else 1) = 1
  cases o₂ <;> simp

theorem normSq_ancOutAmp_eighth (neg : Bool) (ax : PauliProduct) (o₁ o₂ : Bool) :
    Complex.normSq (ancOutAmp (⟨neg, RAngle.piEighth, ax⟩ : Rot) o₁ o₂) = 1 := by
  show Complex.normSq (if o₁ then (if o₂ then -Complex.I else Complex.I)
      else (if o₂ then -1 else 1)) = 1
  cases o₁ <;> cases o₂ <;> simp

theorem normSq_xAncOut (b : Bool) : Complex.normSq (xAncOut b) = 1 := by
  show Complex.normSq (if b then -1 else 1) = 1
  cases b <;> simp

/-- Every entry of a cascade's collapsed magic list has the same modulus as the input it
replaced — an induction along the cascade's own recursion. -/
theorem tailOut_normSq (neg : Bool) (ω : Nat → Bool) :
    ∀ (j c : Nat) (sel : Bool),
      (tailOut neg ω j c sel).map Complex.normSq
        = (tAmps neg j).map Complex.normSq := by
  intro j
  induction j with
  | zero => intro c sel; rfl
  | succ j ih =>
      intro c sel
      match j with
      | 0 =>
          show [Complex.normSq (if sel then tAnc neg (ω c) (ω (c + 1))
              else phaseC (2 * tTheta neg 1))] = [Complex.normSq (phaseC (2 * tTheta neg 1))]
          rw [normSq_phaseC]
          cases sel with
          | false => simp only [Bool.false_eq_true, if_false, normSq_phaseC]
          | true =>
              simp only [if_true]
              show [Complex.normSq (ancOutAmp (⟨neg, RAngle.piEighth, []⟩ : Rot)
                (ω c) (ω (c + 1)))] = [(1 : ℝ)]
              rw [normSq_ancOutAmp_eighth]
      | (i + 1) =>
          show (Complex.normSq (if sel then xAncOut (ω (c + 1))
                  else phaseC (2 * tTheta neg (i + 2))))
              :: (tailOut neg ω (i + 1) (c + 2) (if sel then ω c else false)).map Complex.normSq
            = Complex.normSq (phaseC (2 * tTheta neg (i + 2)))
              :: (tAmps neg (i + 1)).map Complex.normSq
          rw [ih (c + 2) (if sel then ω c else false), normSq_phaseC]
          cases sel with
          | false => simp only [Bool.false_eq_true, if_false, normSq_phaseC]
          | true => simp only [if_true, normSq_xAncOut]

theorem rotOutAmpsN_normSq (ω : Nat → Bool) (r : RotN) (c : Nat) :
    (rotOutAmpsN ω r c).map Complex.normSq = (rotAmpsN r).map Complex.normSq := by
  obtain ⟨rneg, ⟨e⟩, rax⟩ := r
  match e with
  | 0 => rfl
  | 1 => rfl
  | 2 =>
      show [Complex.normSq (ancOutAmp (⟨rneg, RAngle.piQuarter, rax⟩ : Rot) (ω c) (ω (c + 1)))]
        = [Complex.normSq (ancInAmp (⟨rneg, RAngle.piQuarter, rax⟩ : Rot))]
      rw [normSq_ancOutAmp_quarter]
      show [(1 : ℝ)] = [Complex.normSq Complex.I]
      rw [Complex.normSq_I]
  | 3 =>
      show [Complex.normSq (ancOutAmp (⟨rneg, RAngle.piEighth, rax⟩ : Rot) (ω c) (ω (c + 1)))]
        = [Complex.normSq (ancInAmp (⟨rneg, RAngle.piEighth, rax⟩ : Rot))]
      rw [normSq_ancOutAmp_eighth]
      show [(1 : ℝ)] = [Complex.normSq (if rneg then phaseC (-(Real.pi / 4))
        else phaseC (Real.pi / 4))]
      cases rneg <;> simp only [Bool.false_eq_true, if_false, if_true, normSq_phaseC]
  | (i + 4) =>
      show Complex.normSq (0 : ℂ) :: (tailOut rneg ω (i + 2) c true).map Complex.normSq
        = Complex.normSq (0 : ℂ) :: (tAmps rneg (i + 2)).map Complex.normSq
      rw [tailOut_normSq]

/-- **★ THE ANCILLA FACTOR IS BRANCH-INDEPENDENT.** -/
theorem ancOutAmpsN_normSq (ω : Nat → Bool) :
    ∀ (rs : List RotN) (c : Nat),
      (ancOutAmpsN ω rs c).map Complex.normSq = (ancAmpsN rs).map Complex.normSq := by
  intro rs
  induction rs with
  | nil => intro c; rfl
  | cons r rs ih =>
      intro c
      show ((rotOutAmpsN ω r c ++ ancOutAmpsN ω rs (c + rotSlotsN r))).map Complex.normSq
        = (rotAmpsN r ++ ancAmpsN rs).map Complex.normSq
      rw [List.map_append, List.map_append, rotOutAmpsN_normSq, ih]

/-! ## §9. ★★ THE SCALAR-TABLE POVM COMPLETENESS — DERIVED, not tabulated.

The recon route for this was a per-block induction over the depth-`e` scalar tables
(`rotScalar`, `xScal`, `skipScal`, `tScal`, `tailScal`), block by block and chirality by
chirality.  It is unnecessary.  §5 already says the branch operators of the LOWERED program form a
POVM; `ExactShorPPM.lowerFlatN_denote` already says each of those operators is
`branchScalarN ω rs c • (ancilla-collapsed ideal state)`; §7–§8 say the ancilla dressing
contributes the SAME positive factor on every branch.  Cancelling gives the identity, with the
table never entering the proof. -/

/-- **★★ `∑_ω |branchScalarN ω rs 0|² = 1`.**  The branch scalars of the depth-parametric adaptive
teleport cascade are a probability distribution over its `∑ rotSlotsN` outcome slots — no leak, no
excess.  Hypotheses are exactly `lowerFlatN_denote`'s. -/
theorem sum_branchScalarN_normSq (n : Nat) (rs : List RotN)
    (h1 : ∀ r ∈ rs, sortedStrict r.axis = true)
    (h2 : ∀ r ∈ rs, PauliProduct.width r.axis ≤ n)
    (h3 : ∀ r ∈ rs, ∀ f ∈ r.axis, f.kind = PKind.z ∨ f.kind = PKind.x)
    (ω : Nat → Bool) :
    sumSlots (fun ω' => Complex.normSq (branchScalarN ω' rs 0))
        ((rs.map rotSlotsN).sum) 0 ω = 1 := by
  have hzero : (0 : Nat) < 2 ^ n := Nat.two_pow_pos n
  have hnψ : nrm2 (Pi.single (⟨0, hzero⟩ : Fin (2 ^ n)) (1 : ℂ)) = 1 := nrm2_single _
  have hKpos : 0 < stateFactor (ancAmpsN rs) (ancAmpsN rs) := stateFactor_pos _ _
  have hgen := progDenote_born_complete (ampsWidth n (ancAmpsN rs)) (lowerFlatN n 0 rs) []
    ω (stateOver (ancAmpsN rs) (ancAmpsN rs) n (Pi.single (⟨0, hzero⟩ : Fin (2 ^ n)) (1 : ℂ)))
  rw [lowerFlatN_cwidth] at hgen
  simp only [List.length_nil] at hgen
  have hper : ∀ ω' : Nat → Bool,
      nrm2 ((progDenote (ampsWidth n (ancAmpsN rs)) ω' [] (lowerFlatN n 0 rs)).mulVec
          (stateOver (ancAmpsN rs) (ancAmpsN rs) n
            (Pi.single (⟨0, hzero⟩ : Fin (2 ^ n)) (1 : ℂ))))
        = Complex.normSq (branchScalarN ω' rs 0) * stateFactor (ancAmpsN rs) (ancAmpsN rs) := by
    intro ω'
    have hd := lowerFlatN_denote rs n (Pi.single (⟨0, hzero⟩ : Fin (2 ^ n)) (1 : ℂ)) ω' []
      h1 h2 h3
    simp only [List.length_nil] at hd
    rw [hd, nrm2_smul, nrm2_stateOver,
      stateFactor_congr (ancAmpsN rs) (ancOutAmpsN ω' rs 0) (ancAmpsN rs)
        (ancOutAmpsN_normSq ω' rs 0),
      nrm2_mulVec_of_unitary _ (denoteSeq_unitary n rs) _, hnψ]
    ring
  rw [sumSlots_funext hper, sumSlots_mul_const, nrm2_stateOver, hnψ, mul_one] at hgen
  exact mul_right_cancel₀ (ne_of_gt hKpos) (by rw [hgen, one_mul])

/-! ## §10. ★★★ THE PHASE-REGISTER MARGINAL.

The capstone `ExactShorPPM.exactShorProgram_compiles_and_realizes_exactly` says every branch of the
compiled program produces the SAME data-register state — the ideal QPE vector
`(denoteSeq n (exactIQFTRots (k+1)) · applyMat n g · hLayerMat n (k+1)) · ψ` — differing only by a
scalar and by which magic states the ancillas collapsed to.  §8 makes the ancilla contribution
branch-free, §9 makes the scalars sum to one, and §5 supplies the completeness.  So summing the
Born weight over the ROTATION slots collapses the whole adaptive cascade and leaves exactly the
measurement sweep acting on the IDEAL state.

That is the marginal statement: the phase-register readout distribution of the `PPMProg` IS the
readout distribution of the ideal operator, at every `ω`, exactly — no band, no ε. -/

/-- The sweep's branch operator depends on the outcome trace only through its LENGTH.  (Its
`correct` statements read the slot each `measure` just bound; nothing reaches back into the
rotation prefix.)  Proved on basis states — `measurePhasePPM_denote_basis_exact` pins the output
index bit by bit and the scalar to `0`/`1`, so the two operators agree column by column. -/
theorem measurePhasePPM_trace_congr (d m : Nat) (hm : m ≤ d) (a s : Nat) (ω : Nat → Bool)
    (outs outs' : List Bool) (hs : outs.length = s) (hs' : outs'.length = s) :
    progDenote d ω outs (Prims.measurePhasePPM a s m)
      = progDenote d ω outs' (Prims.measurePhasePPM a s m) := by
  refine Matrix.ext_of_mulVec_single (fun x => ?_)
  obtain ⟨y, hy, hyv⟩ := MeasureStage.measurePhasePPM_denote_basis_exact d m hm a ω outs x
  obtain ⟨y', hy', hyv'⟩ := MeasureStage.measurePhasePPM_denote_basis_exact d m hm a ω outs' x
  rw [hs] at hyv
  rw [hs'] at hyv'
  have hyy : y = y' := by
    refine Fin.ext (Nat.eq_of_testBit_eq (fun b => ?_))
    rw [hy b, hy' b]
  rw [hyv, hyv', hyy]

/-- The sweep touches only the wires it measures, so it acts through every ancilla split. -/
theorem measurePhasePPM_stmtLow (n a s : Nat) :
    ∀ (m : Nat), m ≤ n → ∀ st ∈ Prims.measurePhasePPM a s m, stmtLow n st = true := by
  intro m
  induction m with
  | zero => intro _ st hst; cases hst
  | succ m ih =>
      intro hm st hst
      rw [MeasureStage.measurePhasePPM_succ] at hst
      rcases List.mem_append.mp hst with h | h
      · exact ih (by omega) st h
      · simp only [FormalRV.PauliRotation.EGateLowering.lowerMz, List.mem_cons,
          List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · show (sortedStrict [(⟨m, PKind.z⟩ : PFactor)]
              && decide (PauliProduct.width [(⟨m, PKind.z⟩ : PFactor)] ≤ n)) = true
          simp only [sortedStrict, PauliProduct.width, Bool.true_and, decide_eq_true_eq]
          omega
        · show (sortedStrict [(⟨m, PKind.x⟩ : PFactor)]
              && decide (PauliProduct.width [(⟨m, PKind.x⟩ : PFactor)] ≤ n)
              && sortedStrict ([] : PauliProduct)
              && decide (PauliProduct.width ([] : PauliProduct) ≤ n)) = true
          simp only [sortedStrict, PauliProduct.width, Bool.true_and, Bool.and_true,
            decide_eq_true_eq, Nat.zero_le, decide_true]
          omega

/-- **★★★ THE PHASE-REGISTER MARGINAL OF THE COMPILED PROGRAM IS THE IDEAL ONE.**

Summing the Born weight of `exactShorPPM n k m anc g` over the `∑ rotSlotsN` outcome slots of the
adaptive teleport cascade — i.e. marginalising away everything the cascade measured, and keeping
only the phase-register sweep's own outcomes, which the sum does not touch — gives

    |gphase g · ((−i)(√2/2))^(k+1)|²  ·  (the branch-free ancilla factor)
      ·  ‖ sweep_ω · (ideal QPE state) ‖²

with the ideal QPE state `(denoteSeq n (exactIQFTRots (k+1)) · applyMat n g · hLayerMat n (k+1)) · ψ`
at the FULL register width `n` and the EXACT, unbanded ladder.  Nothing about the compiled program
survives on the right except its sweep: the whole adaptive cascade — every magic-state injection,
every conditional correction, every chirality — has been marginalised into the two constants.

⚠ SCOPE.  This is the marginal of the sweep OPERATOR, not of `prob_partial_meas`: the sweep reads
the LOW `k+1` wires (`tensorHigh` is LSB-first) whereas `QuantumPrimitives.prob_partial_meas`
scores the HIGH bits of its index, and the `revPerm` bit-reversal residual of the exact ladder is
still outstanding (`ExactShorPPM` §B.2).  Both are named gaps OUTSIDE this file; the statement
below deliberately makes no claim about either. -/
theorem exactShorPPM_phase_marginal
    (n k m anc : Nat) (g : FormalRV.Framework.Gate)
    (hops : opsOK g = true) (hw : FormalRV.Resource.width g ≤ n) (hk : k + 1 ≤ n) (hm : m ≤ n)
    (ω : Nat → Bool) (ψ : Fin (2 ^ n) → ℂ) :
    sumSlots
        (bornWeightPPM (ampsWidth n (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g))))
          (exactShorPPM n k m anc g)
          (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g))) n ψ))
        (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) 0 ω
      = Complex.normSq (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
        * (stateFactor (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
          * nrm2 ((progDenote n ω
                (List.replicate
                  (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) false)
                (Prims.measurePhasePPM anc
                  (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) m)).mulVec
              ((denoteSeq n (exactIQFTRots (k + 1)) * applyMat n g
                  * hLayerMat n (k + 1)).mulVec ψ))) := by
  have hax := exactQpeRotsN_axisOK k n hk g hops hw
  have hlow : ∀ st ∈ Prims.measurePhasePPM anc
      (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) m,
      stmtLow n st = true :=
    measurePhasePPM_stmtLow n anc _ m hm
  have hrep : (List.replicate
      (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) false).length
      = PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g))) :=
    List.length_replicate
  -- (1) per branch: the capstone closed form, the sweep pushed through the ancilla splits, the
  --     sweep's trace and stream both replaced by canonical ones
  have hper : ∀ ω' : Nat → Bool,
      (∀ j, j < 0 → ω' j = ω j) →
      (∀ j, 0 + PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g))) ≤ j →
        ω' j = ω j) →
      bornWeightPPM (ampsWidth n (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g))))
          (exactShorPPM n k m anc g)
          (stateOver (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
            (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g))) n ψ) ω'
        = Complex.normSq (branchScalarN ω' (exactQpeRotsN (k + 1) (gateRots g)) 0)
          * (Complex.normSq
                (gphase g * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1))
            * (stateFactor (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
                  (ancAmpsN (exactQpeRotsN (k + 1) (gateRots g)))
              * nrm2 ((progDenote n ω
                    (List.replicate (PPMProg.cwidth
                      (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) false)
                    (Prims.measurePhasePPM anc (PPMProg.cwidth
                      (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) m)).mulVec
                  ((denoteSeq n (exactIQFTRots (k + 1)) * applyMat n g
                      * hLayerMat n (k + 1)).mulVec ψ)))) := by
    intro ω' _ hhi
    rw [bornWeightPPM,
      exactShorProgram_compiles_and_realizes_exactly n k m anc g hops hw hk ω' ψ,
      nrm2_smul, progDenote_stateOver _ _ n _ hlow, nrm2_stateOver,
      stateFactor_congr _ (ancOutAmpsN ω' (exactQpeRotsN (k + 1) (gateRots g)) 0) _
        (ancOutAmpsN_normSq ω' (exactQpeRotsN (k + 1) (gateRots g)) 0)]
    have htrace := measurePhasePPM_trace_congr n m hm anc
      (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) ω'
      (MeasureStage.afterTrace ω' [] (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g))))
      (List.replicate
        (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) false)
      (by rw [MeasureStage.afterTrace_length, List.length_nil, Nat.zero_add]) hrep
    have homega : progDenote n ω'
        (List.replicate
          (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) false)
        (Prims.measurePhasePPM anc (PPMProg.cwidth
          (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) m)
      = progDenote n ω
        (List.replicate
          (PPMProg.cwidth (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) false)
        (Prims.measurePhasePPM anc (PPMProg.cwidth
          (lowerFlatN n 0 (exactQpeRotsN (k + 1) (gateRots g)))) m) := by
      refine progDenote_omega_congr n ω' ω _ _ (fun j hj _ => hhi j ?_)
      rw [hrep] at hj
      omega
    rw [htrace, homega, Complex.normSq_mul]
    ring
  -- (2) the branch sum: pull the constants out and apply §9
  rw [sumSlots_congr _ _ _ _ _ hper, sumSlots_mul_const, lowerFlatN_cwidth,
    sum_branchScalarN_normSq n (exactQpeRotsN (k + 1) (gateRots g))
      (fun r hr => (hax r hr).1) (fun r hr => (hax r hr).2.1)
      (fun r hr => (hax r hr).2.2.2) ω,
    one_mul]

/-! ## §11. THE COMPUTABLE ℚ MODEL — `#guard` validation with negative controls.

§9 is proved without ever touching the scalar tables.  That is a strength of the proof but a
weakness of the EVIDENCE: nothing in it is executable, so nothing in it can be spot-checked.  This
section closes that by giving a COMPUTABLE ℚ model of `|branchScalarN|²` and PROVING it is the
real thing (`normSq_branchScalarN`).  The `#guard`s below then check §9 numerically at concrete
rotation lists and concrete depths — and, crucially, three NEGATIVE CONTROLS check that a
perturbed table FAILS to normalise, so a green guard is not an artefact of the recursion's shape.

⚠ The model is used for VALIDATION ONLY.  No theorem in §1–§10 depends on it. -/

theorem normSq_half : Complex.normSq (2⁻¹ : ℂ) = 1 / 4 := by
  rw [Complex.normSq_inv]
  norm_num [Complex.normSq_apply]

theorem normSq_half_mul_phase (θ : ℝ) : Complex.normSq ((2⁻¹ : ℂ) * phaseC θ) = 1 / 4 := by
  rw [Complex.normSq_mul, normSq_phaseC, mul_one, normSq_half]

theorem normSq_neg_half_mul_phase (θ : ℝ) :
    Complex.normSq (-(2⁻¹ : ℂ) * phaseC θ) = 1 / 4 := by
  rw [neg_mul, Complex.normSq_neg, normSq_half_mul_phase]

theorem normSq_rotScalar_pi (neg : Bool) (ax : PauliProduct) (o₁ o₂ : Bool) :
    Complex.normSq (rotScalar (⟨neg, RAngle.pi, ax⟩ : Rot) o₁ o₂) = 1 := by
  show Complex.normSq (-1 : ℂ) = 1
  simp

theorem normSq_rotScalar_piHalf (neg : Bool) (ax : PauliProduct) (o₁ o₂ : Bool) :
    Complex.normSq (rotScalar (⟨neg, RAngle.piHalf, ax⟩ : Rot) o₁ o₂) = 1 := by
  show Complex.normSq (if neg then -Complex.I else Complex.I) = 1
  cases neg <;> simp

theorem normSq_rotScalar_piQuarter (neg : Bool) (ax : PauliProduct) (o₁ o₂ : Bool) :
    Complex.normSq (rotScalar (⟨neg, RAngle.piQuarter, ax⟩ : Rot) o₁ o₂) = 1 / 4 := by
  show Complex.normSq ((if neg then -Complex.I else 1) *
      (if o₁ then
        (if o₂ then (2⁻¹ : ℂ) * phaseC (-(Real.pi / 4))
         else -(2⁻¹ : ℂ) * phaseC (-(Real.pi / 4)))
       else (2⁻¹ : ℂ) * phaseC (Real.pi / 4))) = 1 / 4
  rw [Complex.normSq_mul]
  have hz : Complex.normSq (if neg then -Complex.I else (1 : ℂ)) = 1 := by cases neg <;> simp
  rw [hz, one_mul]
  cases o₁ <;> cases o₂ <;>
    simp only [Bool.false_eq_true, if_false, if_true] <;>
    first
      | exact normSq_half_mul_phase _
      | exact normSq_neg_half_mul_phase _

theorem normSq_rotScalar_piEighth (neg : Bool) (ax : PauliProduct) (o₁ o₂ : Bool) :
    Complex.normSq (rotScalar (⟨neg, RAngle.piEighth, ax⟩ : Rot) o₁ o₂) = 1 / 4 := by
  show Complex.normSq
      (if neg then
        (if o₁ then
          (if o₂ then (2⁻¹ : ℂ) * phaseC (Real.pi / 8)
           else -(2⁻¹ : ℂ) * phaseC (Real.pi / 8))
         else (2⁻¹ : ℂ) * phaseC (-(Real.pi / 8)))
       else
        (if o₁ then
          (if o₂ then -(2⁻¹ : ℂ) * phaseC (-(Real.pi / 8))
           else (2⁻¹ : ℂ) * phaseC (-(Real.pi / 8)))
         else (2⁻¹ : ℂ) * phaseC (Real.pi / 8))) = 1 / 4
  cases neg <;> cases o₁ <;> cases o₂ <;>
    simp only [Bool.false_eq_true, if_false, if_true] <;>
    first
      | exact normSq_half_mul_phase _
      | exact normSq_neg_half_mul_phase _

theorem normSq_xScal (θ : ℝ) (a b : Bool) : Complex.normSq (xScal θ a b) = 1 / 4 := by
  show Complex.normSq ((if a && b then -(2⁻¹ : ℂ) else (2⁻¹ : ℂ)) * phaseC θ) = 1 / 4
  cases a <;> cases b <;>
    simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      if_false, if_true] <;>
    first
      | exact normSq_half_mul_phase _
      | exact normSq_neg_half_mul_phase _

theorem normSq_skipScal (ω : Nat → Bool) (c : Nat) :
    Complex.normSq (skipScal ω c) = if ω c || ω (c + 1) then 0 else 1 := by
  show Complex.normSq (if ω c || ω (c + 1) then 0 else 1) = _
  by_cases h : (ω c || ω (c + 1)) = true
  · rw [if_pos h, if_pos h, Complex.normSq_zero]
  · rw [if_neg h, if_neg h, Complex.normSq_one]

/-- Computable ℚ mirror of `sumSlots`, slot for slot. -/
def sumSlotsQ (F : (Nat → Bool) → ℚ) : Nat → Nat → (Nat → Bool) → ℚ
  | 0,     _, ω => F ω
  | k + 1, c, ω =>
      sumSlotsQ F k (c + 1) (Function.update ω c false)
        + sumSlotsQ F k (c + 1) (Function.update ω c true)

theorem sumSlotsQ_succ (F : (Nat → Bool) → ℚ) (k c : Nat) (ω : Nat → Bool) :
    sumSlotsQ F (k + 1) c ω
      = sumSlotsQ F k (c + 1) (Function.update ω c false)
        + sumSlotsQ F k (c + 1) (Function.update ω c true) := rfl

theorem sumSlots_ratCast (F : (Nat → Bool) → ℚ) :
    ∀ (k c : Nat) (ω : Nat → Bool),
      sumSlots (fun ω' => ((F ω' : ℚ) : ℝ)) k c ω = ((sumSlotsQ F k c ω : ℚ) : ℝ) := by
  intro k
  induction k with
  | zero => intro c ω; rfl
  | succ k ih =>
      intro c ω
      rw [sumSlots_succ, ih, ih, sumSlotsQ_succ]
      push_cast
      ring

/-- Computable ℚ model of `|tailScal|²`: `1/4` per live block, `0`/`1` for the `|0⟩` flag of a
skipped one.  **It does not mention the chirality** — that the moduli are chirality-independent is
part of what `normSq_tailScal` proves. -/
def tailScalSqQ (ω : Nat → Bool) : Nat → Nat → Bool → ℚ
  | 0,     _, _   => 1
  | 1,     c, sel => if sel then 1 / 4 else (if ω c || ω (c + 1) then 0 else 1)
  | k + 2, c, sel =>
      if sel then (1 / 4) * tailScalSqQ ω (k + 1) (c + 2) (ω c)
      else (if ω c || ω (c + 1) then 0 else 1) * tailScalSqQ ω (k + 1) (c + 2) false

/-- Computable ℚ model of `|rotScalN|²`, indexed by the rotation's DEPTH alone. -/
def rotScalSqQ (ω : Nat → Bool) : Nat → Nat → ℚ
  | 0,     _ => 1
  | 1,     _ => 1
  | 2,     _ => 1 / 4
  | 3,     _ => 1 / 4
  | k + 4, c => tailScalSqQ ω (k + 2) c true

/-- Computable ℚ model of `|branchScalarN|²`. -/
def branchScalarSqQ (ω : Nat → Bool) : List RotN → Nat → ℚ
  | [],      _ => 1
  | r :: rs, c => rotScalSqQ ω r.angle.exp c * branchScalarSqQ ω rs (c + rotSlotsN r)

theorem tailScalSqQ_zero (ω : Nat → Bool) (c : Nat) (sel : Bool) :
    tailScalSqQ ω 0 c sel = 1 := rfl

theorem branchScalarSqQ_nil (ω : Nat → Bool) (c : Nat) : branchScalarSqQ ω [] c = 1 := rfl

theorem branchScalarSqQ_cons (ω : Nat → Bool) (r : RotN) (rs : List RotN) (c : Nat) :
    branchScalarSqQ ω (r :: rs) c
      = rotScalSqQ ω r.angle.exp c * branchScalarSqQ ω rs (c + rotSlotsN r) := rfl

theorem normSq_tailScal (neg : Bool) (ω : Nat → Bool) :
    ∀ (j c : Nat) (sel : Bool),
      Complex.normSq (tailScal neg ω j c sel) = ((tailScalSqQ ω j c sel : ℚ) : ℝ) := by
  intro j
  induction j with
  | zero =>
      intro c sel
      show Complex.normSq (1 : ℂ) = _
      rw [Complex.normSq_one, tailScalSqQ_zero]
      norm_num
  | succ j ih =>
      intro c sel
      match j with
      | 0 =>
          show Complex.normSq (if sel then tScal neg (ω c) (ω (c + 1)) else skipScal ω c)
            = ((if sel then 1 / 4 else (if ω c || ω (c + 1) then 0 else 1) : ℚ) : ℝ)
          cases sel with
          | false =>
              simp only [Bool.false_eq_true, if_false]
              rw [normSq_skipScal]
              by_cases h : (ω c || ω (c + 1)) = true
              · rw [if_pos h, if_pos h]; norm_num
              · rw [if_neg h, if_neg h]; norm_num
          | true =>
              simp only [if_true]
              show Complex.normSq (rotScalar (⟨neg, RAngle.piEighth, []⟩ : Rot)
                (ω c) (ω (c + 1))) = _
              rw [normSq_rotScalar_piEighth]
              norm_num
      | (i + 1) =>
          show Complex.normSq
              (if sel then xScal (tTheta neg (i + 2)) (ω c) (ω (c + 1))
                  * tailScal neg ω (i + 1) (c + 2) (ω c)
               else skipScal ω c * tailScal neg ω (i + 1) (c + 2) false)
            = ((if sel then (1 / 4) * tailScalSqQ ω (i + 1) (c + 2) (ω c)
                 else (if ω c || ω (c + 1) then 0 else 1)
                   * tailScalSqQ ω (i + 1) (c + 2) false : ℚ) : ℝ)
          cases sel with
          | false =>
              simp only [Bool.false_eq_true, if_false]
              rw [Complex.normSq_mul, normSq_skipScal, ih (c + 2) false]
              push_cast
              by_cases h : (ω c || ω (c + 1)) = true
              · rw [if_pos h, if_pos h]; norm_num
              · rw [if_neg h, if_neg h]; norm_num
          | true =>
              simp only [if_true]
              rw [Complex.normSq_mul, normSq_xScal, ih (c + 2) (ω c)]
              push_cast
              ring

theorem normSq_rotScalN (ω : Nat → Bool) (r : RotN) (c : Nat) :
    Complex.normSq (rotScalN ω r c) = ((rotScalSqQ ω r.angle.exp c : ℚ) : ℝ) := by
  obtain ⟨rneg, ⟨e⟩, rax⟩ := r
  match e with
  | 0 =>
      show Complex.normSq (rotScalar (⟨rneg, RAngle.pi, rax⟩ : Rot) (ω c) (ω (c + 1)))
        = ((1 : ℚ) : ℝ)
      rw [normSq_rotScalar_pi]; norm_num
  | 1 =>
      show Complex.normSq (rotScalar (⟨rneg, RAngle.piHalf, rax⟩ : Rot) (ω c) (ω (c + 1)))
        = ((1 : ℚ) : ℝ)
      rw [normSq_rotScalar_piHalf]; norm_num
  | 2 =>
      show Complex.normSq (rotScalar (⟨rneg, RAngle.piQuarter, rax⟩ : Rot) (ω c) (ω (c + 1)))
        = ((1 / 4 : ℚ) : ℝ)
      rw [normSq_rotScalar_piQuarter]; norm_num
  | 3 =>
      show Complex.normSq (rotScalar (⟨rneg, RAngle.piEighth, rax⟩ : Rot) (ω c) (ω (c + 1)))
        = ((1 / 4 : ℚ) : ℝ)
      rw [normSq_rotScalar_piEighth]; norm_num
  | (i + 4) =>
      show Complex.normSq (tailScal rneg ω (i + 2) c true)
        = ((tailScalSqQ ω (i + 2) c true : ℚ) : ℝ)
      exact normSq_tailScal rneg ω (i + 2) c true

/-- **The model IS the squared modulus.** -/
theorem normSq_branchScalarN (ω : Nat → Bool) :
    ∀ (rs : List RotN) (c : Nat),
      Complex.normSq (branchScalarN ω rs c) = ((branchScalarSqQ ω rs c : ℚ) : ℝ) := by
  intro rs
  induction rs with
  | nil =>
      intro c
      show Complex.normSq (1 : ℂ) = _
      rw [Complex.normSq_one, branchScalarSqQ_nil]
      norm_num
  | cons r rs ih =>
      intro c
      show Complex.normSq (rotScalN ω r c * branchScalarN ω rs (c + rotSlotsN r)) = _
      rw [Complex.normSq_mul, normSq_rotScalN, ih (c + rotSlotsN r), branchScalarSqQ_cons]
      push_cast
      ring

/-- **★ THE EXECUTABLE FORM OF §9.**  The branch sum of the squared branch scalars equals the
model's own branch sum — so `sumSlotsQ (branchScalarSqQ · rs 0) (∑ rotSlotsN rs) 0 ω` is a
COMPUTABLE number that §9 forces to be `1`, and the `#guard`s below check exactly that. -/
theorem sumSlots_normSq_branchScalarN_eq_model (rs : List RotN) (k c : Nat) (ω : Nat → Bool) :
    sumSlots (fun ω' => Complex.normSq (branchScalarN ω' rs c)) k c ω
      = ((sumSlotsQ (fun ω' => branchScalarSqQ ω' rs c) k c ω : ℚ) : ℝ) := by
  rw [sumSlots_funext (fun ω' => normSq_branchScalarN ω' rs c) k c ω, sumSlots_ratCast]

/-! ### §11.1 The guards.

`ω₀` is the all-`false` stream; `sumSlotsQ` overwrites every slot in the window, so the starting
stream is irrelevant to the value (that is `sumSlots_congr`) and only fixes the type. -/

/-- Depth-`e` single rotation, `Z` on wire 0. -/
private def gRot (neg : Bool) (e : Nat) : RotN := ⟨neg, ⟨e⟩, [⟨0, PKind.z⟩]⟩

private def gω : Nat → Bool := fun _ => false

-- the branch COUNT is what it should be: `2^k` settings, not fewer (non-degeneracy)
#guard sumSlotsQ (fun _ => (1 : ℚ)) 0 0 gω == 1
#guard sumSlotsQ (fun _ => (1 : ℚ)) 6 0 gω == 64
#guard sumSlotsQ (fun _ => (1 : ℚ)) 10 3 gω == 1024

-- ★ §9 at a single rotation, every depth `0 … 8`, BOTH chiralities: the branch scalars normalise
#guard sumSlotsQ (fun ω => branchScalarSqQ ω [gRot false 0] 0)
        ((([gRot false 0] : List RotN).map rotSlotsN).sum) 0 gω == 1
#guard sumSlotsQ (fun ω => branchScalarSqQ ω [gRot true 1] 0)
        ((([gRot true 1] : List RotN).map rotSlotsN).sum) 0 gω == 1
#guard sumSlotsQ (fun ω => branchScalarSqQ ω [gRot false 2] 0)
        ((([gRot false 2] : List RotN).map rotSlotsN).sum) 0 gω == 1
#guard sumSlotsQ (fun ω => branchScalarSqQ ω [gRot true 3] 0)
        ((([gRot true 3] : List RotN).map rotSlotsN).sum) 0 gω == 1
#guard sumSlotsQ (fun ω => branchScalarSqQ ω [gRot false 4] 0)
        ((([gRot false 4] : List RotN).map rotSlotsN).sum) 0 gω == 1
#guard sumSlotsQ (fun ω => branchScalarSqQ ω [gRot true 4] 0)
        ((([gRot true 4] : List RotN).map rotSlotsN).sum) 0 gω == 1
#guard sumSlotsQ (fun ω => branchScalarSqQ ω [gRot false 6] 0)
        ((([gRot false 6] : List RotN).map rotSlotsN).sum) 0 gω == 1
#guard sumSlotsQ (fun ω => branchScalarSqQ ω [gRot true 7] 0)
        ((([gRot true 7] : List RotN).map rotSlotsN).sum) 0 gω == 1

-- ★ §9 on MIXED lists (deep + shallow, both chiralities interleaved)
#guard sumSlotsQ (fun ω => branchScalarSqQ ω [gRot false 5, gRot true 3, gRot false 1] 0)
        ((([gRot false 5, gRot true 3, gRot false 1] : List RotN).map rotSlotsN).sum) 0 gω == 1
#guard sumSlotsQ (fun ω => branchScalarSqQ ω [gRot true 2, gRot false 6] 0)
        ((([gRot true 2, gRot false 6] : List RotN).map rotSlotsN).sum) 0 gω == 1

/-- A DELIBERATELY BROKEN model, used only as a negative control.  `flagBroken` deletes the
`|0⟩`-flag zero of a SKIPPED block (the branch a `|0⟩` ancilla makes impossible); `sqBroken` uses
the modulus instead of the modulus SQUARED.  Setting both to `false` recovers `tailScalSqQ`
exactly — see the guard immediately below — so any failure of the perturbed sums is caused by the
perturbation and not by a different recursion. -/
private def tailScalSqQBad (flagBroken sqBroken : Bool) (ω : Nat → Bool) : Nat → Nat → Bool → ℚ
  | 0,     _, _   => 1
  | 1,     c, sel =>
      if sel then (if sqBroken then 1 / 2 else 1 / 4)
      else (if flagBroken then 1 else (if ω c || ω (c + 1) then 0 else 1))
  | k + 2, c, sel =>
      if sel then (if sqBroken then 1 / 2 else 1 / 4)
          * tailScalSqQBad flagBroken sqBroken ω (k + 1) (c + 2) (ω c)
      else (if flagBroken then 1 else (if ω c || ω (c + 1) then 0 else 1))
          * tailScalSqQBad flagBroken sqBroken ω (k + 1) (c + 2) false

-- the perturbation is a perturbation OF THE SAME recursion
#guard tailScalSqQBad false false gω 5 0 true == tailScalSqQ gω 5 0 true
#guard tailScalSqQBad false false (fun i => i % 3 == 0) 5 2 false
        == tailScalSqQ (fun i => i % 3 == 0) 5 2 false

-- ★★ NEGATIVE CONTROL 1 — delete the `|0⟩` flag's zero: the sum OVERSHOOTS, at every depth ≥ 2
#guard (sumSlotsQ (fun ω => tailScalSqQBad true false ω 2 0 true) 4 0 gω == 1) == false
#guard (sumSlotsQ (fun ω => tailScalSqQBad true false ω 3 0 true) 6 0 gω == 1) == false
#guard (sumSlotsQ (fun ω => tailScalSqQBad true false ω 4 0 true) 8 0 gω == 1) == false
-- … and the same window with the flag INTACT is exactly 1 (the adjacent-band control)
#guard sumSlotsQ (fun ω => tailScalSqQ ω 2 0 true) 4 0 gω == 1
#guard sumSlotsQ (fun ω => tailScalSqQ ω 3 0 true) 6 0 gω == 1
#guard sumSlotsQ (fun ω => tailScalSqQ ω 4 0 true) 8 0 gω == 1

-- ★★ NEGATIVE CONTROL 2 — forget to square the modulus: the sum overshoots
#guard (sumSlotsQ (fun ω => tailScalSqQBad false true ω 2 0 true) 4 0 gω == 1) == false
#guard (sumSlotsQ (fun ω => tailScalSqQBad false true ω 4 0 true) 8 0 gω == 1) == false

-- ★★ NEGATIVE CONTROL 3 — sum over the WRONG window: too few slots leaves a partial sum,
-- too many multiplies it by the leftover branch count.  So the slot count in §9 is load-bearing.
#guard (sumSlotsQ (fun ω => tailScalSqQ ω 4 0 true) 6 0 gω == 1) == false
#guard (sumSlotsQ (fun ω => tailScalSqQ ω 4 0 true) 10 0 gω == 1) == false
#guard sumSlotsQ (fun ω => tailScalSqQ ω 4 0 true) 10 0 gω == 4

/-! ## §12. NON-DEGENERACY.

§9 and §10 both take hypotheses, so both must be shown non-vacuous.  The witness is
`ExactShorPPM` §10's own: `N = 15`, `m = k+1 = 8` phase wires, eleven register wires, and the
small explicit Toffoli-class oracle `demoOracle15`.  At `m = 8` the exact ladder is DEEP
(`ExactQFTInPPM.exactIQFT_magicDepth 8 = 9`), so the branch sums genuinely range over the
depth-`≥ 4` adaptive cascade and not only over the four Clifford+T arms. -/

/-- **★ §9 WITH NO HYPOTHESES LEFT**, on the REAL `N = 15` rotation list of `exactShorPPM`. -/
theorem sum_branchScalarN_normSq_at_15 (ω : Nat → Bool) :
    sumSlots (fun ω' => Complex.normSq
        (branchScalarN ω' (exactQpeRotsN (7 + 1) (gateRots demoOracle15)) 0))
      (((exactQpeRotsN (7 + 1) (gateRots demoOracle15)).map rotSlotsN).sum) 0 ω = 1 :=
  sum_branchScalarN_normSq 11 (exactQpeRotsN (7 + 1) (gateRots demoOracle15))
    (fun r hr => (exactQpeRotsN_axisOK 7 11 (by norm_num) demoOracle15 demoOracle15_opsOK
      demoOracle15_width r hr).1)
    (fun r hr => (exactQpeRotsN_axisOK 7 11 (by norm_num) demoOracle15 demoOracle15_opsOK
      demoOracle15_width r hr).2.1)
    (fun r hr => (exactQpeRotsN_axisOK 7 11 (by norm_num) demoOracle15 demoOracle15_opsOK
      demoOracle15_width r hr).2.2.2) ω

/-- **§10's four hypotheses are jointly satisfiable** at `n = 11, k = 7, m = 8, anc = 11` with
`g = demoOracle15`.  Combined with `sumSlots_const` (the sum ranges over `2^k` branches, not zero
of them) this rules out vacuity.  It does NOT claim anything about the N = 15 SUCCESS
PROBABILITY — the oracle here is the toy gate, exactly as in `ExactShorPPM` §10. -/
theorem phase_marginal_hypotheses_at_15 :
    opsOK demoOracle15 = true ∧ FormalRV.Resource.width demoOracle15 ≤ 11
      ∧ 7 + 1 ≤ 11 ∧ 8 ≤ 11 :=
  ⟨demoOracle15_opsOK, demoOracle15_width, by norm_num, by norm_num⟩

/-! ## §13. THE `#verify_clean` GATE. -/

#verify_clean FormalRV.Descent.PPMBorn.sumSlots_congr
#verify_clean FormalRV.Descent.PPMBorn.sumSlots_const
#verify_clean FormalRV.Descent.PPMBorn.sumSlots_split
#verify_clean FormalRV.Descent.PPMBorn.sumSlots_mul_const
#verify_clean FormalRV.Descent.PPMBorn.nrm2_smul
#verify_clean FormalRV.Descent.PPMBorn.nrm2_mulVec_of_unitary
#verify_clean FormalRV.Descent.PPMBorn.axisMat_unitary
#verify_clean FormalRV.Descent.PPMBorn.normSq_parallelogram
#verify_clean FormalRV.Descent.PPMBorn.nrm2_projHalf_add
#verify_clean FormalRV.Descent.PPMBorn.stmtDenote_cases
#verify_clean FormalRV.Descent.PPMBorn.progDenote_born_complete
#verify_clean FormalRV.Descent.PPMBorn.bornTotalPPM_eq
#verify_clean FormalRV.Descent.PPMBorn.bornWeightPPM_nonneg
#verify_clean FormalRV.Descent.PPMBorn.stmtDenote_outcome_irrel
#verify_clean FormalRV.Descent.PPMBorn.progDenote_omega_congr
#verify_clean FormalRV.Descent.PPMBorn.nrm2_tensorHigh
#verify_clean FormalRV.Descent.PPMBorn.stateFactor_pos
#verify_clean FormalRV.Descent.PPMBorn.nrm2_stateOver
#verify_clean FormalRV.Descent.PPMBorn.stateFactor_congr
#verify_clean FormalRV.Descent.PPMBorn.denoteSeq_unitary
#verify_clean FormalRV.Descent.PPMBorn.nrm2_single
#verify_clean FormalRV.Descent.PPMBorn.normSq_phaseC
#verify_clean FormalRV.Descent.PPMBorn.tailOut_normSq
#verify_clean FormalRV.Descent.PPMBorn.rotOutAmpsN_normSq
#verify_clean FormalRV.Descent.PPMBorn.ancOutAmpsN_normSq
#verify_clean FormalRV.Descent.PPMBorn.sum_branchScalarN_normSq
#verify_clean FormalRV.Descent.PPMBorn.measurePhasePPM_trace_congr
#verify_clean FormalRV.Descent.PPMBorn.measurePhasePPM_stmtLow
#verify_clean FormalRV.Descent.PPMBorn.exactShorPPM_phase_marginal
#verify_clean FormalRV.Descent.PPMBorn.sumSlots_ratCast
#verify_clean FormalRV.Descent.PPMBorn.normSq_xScal
#verify_clean FormalRV.Descent.PPMBorn.normSq_skipScal
#verify_clean FormalRV.Descent.PPMBorn.normSq_tailScal
#verify_clean FormalRV.Descent.PPMBorn.normSq_rotScalN
#verify_clean FormalRV.Descent.PPMBorn.normSq_branchScalarN
#verify_clean FormalRV.Descent.PPMBorn.sumSlots_normSq_branchScalarN_eq_model

#verify_clean FormalRV.Descent.PPMBorn.sumSlots_zero
#verify_clean FormalRV.Descent.PPMBorn.sumSlots_succ
#verify_clean FormalRV.Descent.PPMBorn.sumSlots_funext
#verify_clean FormalRV.Descent.PPMBorn.nrm2_nonneg
#verify_clean FormalRV.Descent.PPMBorn.nrm2_coe
#verify_clean FormalRV.Descent.PPMBorn.normSq_ancOutAmp_quarter
#verify_clean FormalRV.Descent.PPMBorn.normSq_ancOutAmp_eighth
#verify_clean FormalRV.Descent.PPMBorn.normSq_xAncOut
#verify_clean FormalRV.Descent.PPMBorn.normSq_half
#verify_clean FormalRV.Descent.PPMBorn.normSq_half_mul_phase
#verify_clean FormalRV.Descent.PPMBorn.normSq_neg_half_mul_phase
#verify_clean FormalRV.Descent.PPMBorn.normSq_rotScalar_pi
#verify_clean FormalRV.Descent.PPMBorn.normSq_rotScalar_piHalf
#verify_clean FormalRV.Descent.PPMBorn.normSq_rotScalar_piQuarter
#verify_clean FormalRV.Descent.PPMBorn.normSq_rotScalar_piEighth
#verify_clean FormalRV.Descent.PPMBorn.sumSlotsQ_succ
#verify_clean FormalRV.Descent.PPMBorn.tailScalSqQ_zero
#verify_clean FormalRV.Descent.PPMBorn.branchScalarSqQ_nil
#verify_clean FormalRV.Descent.PPMBorn.branchScalarSqQ_cons
#verify_clean FormalRV.Descent.PPMBorn.sum_branchScalarN_normSq_at_15
#verify_clean FormalRV.Descent.PPMBorn.phase_marginal_hypotheses_at_15

end FormalRV.Descent.PPMBorn
