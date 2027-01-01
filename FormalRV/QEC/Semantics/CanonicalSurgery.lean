import FormalRV.QEC.Semantics.PPMInstrument
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Ideal semantics of the canonical single-ancilla merge and split

This module gives the ideal state semantics of the compiler's canonical single-ancilla merge and
split. The fresh surgery ancilla is explicitly prepared in `|+⟩` (`plusState`). The merge measures
`P ⊗ X` and `I ⊗ X` (`mergeBranch`), and the split measures the ancilla in Z and discards it
(`splitBranch`, `discardAncilla`). Summing the internal outcomes with their declared XOR readout
implements exactly the source branch `Π_b ρ Π_b` (`run`, `run_eq_source`). The data index is
arbitrary, so it may include arbitrary entangled spectator registers.

## Syndrome extraction and repeated rounds

The checks may also be extracted by explicit check ancillas: `controlledCheck` and `extractCheck`
(`extractCheck_eq`) realize a check from a `|+⟩` ancilla and X readout,
`zeroPreparedCheck_does_nothing` shows why the preparation basis must be named, and
`runExtracted_eq_source` gives the merge and split with extracted checks. Parent-code checks between
merge and split act trivially on codespace inputs (`extractParents_merge`,
`runExtractedWithParents_eq_source`, `runExtractedWithParentRounds_eq_source`), and repeated merged
rounds (`runRepeatedExtractedWithParents_eq_source`, `runRepeatedThenParents_eq_source`,
`runRepeatedThenParentRounds_eq_source`) implement the same source branch.

This is an ideal instrument theorem, independent of code distance and noise. It does not identify a
general stabilizer row-span witness with a nondestructive instrument.
-/

namespace FormalRV.QEC.Semantics.CanonicalSurgery

open Matrix FormalRV.PauliRotation FormalRV.QEC.Semantics.Instr
open scoped Kronecker

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Density matrix of the explicitly required fresh `|+⟩` surgery ancilla. -/
noncomputable def plusState : Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ (2 : ℂ)⁻¹

theorem X_mul_plus : X1 * plusState = plusState := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X1, plusState, Matrix.mul_apply, Fin.sum_univ_succ]

theorem plus_mul_X : plusState * X1 = plusState := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X1, plusState, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Discard only the fresh surgery ancilla, retaining the entire data density matrix. -/
noncomputable def discardAncilla (ρ : Matrix (d × Fin 2) (d × Fin 2) ℂ) :
    Matrix d d ℂ := fun i j ↦ ∑ a : Fin 2, ρ (i, a) (j, a)

/-- The actual Z-basis split branch before releasing the ancilla. -/
noncomputable def splitBranch (z : Bool) (ρ : Matrix (d × Fin 2) (d × Fin 2) ℂ) :
    Matrix d d ℂ :=
  discardAncilla ((1 ⊗ₖ projHalf Z1 z) * ρ * (1 ⊗ₖ projHalf Z1 z))

/-- Both merged generators are measured, with their individual syndrome bits retained. -/
noncomputable def mergeBranch (P ρ : Matrix d d ℂ) (connection bare : Bool) :
    Matrix (d × Fin 2) (d × Fin 2) ℂ :=
  instrument [P ⊗ₖ X1, 1 ⊗ₖ X1] [connection, bare] (ρ ⊗ₖ plusState)

/-- Release the ancilla and report the XOR of the two merged-check outcomes. -/
noncomputable def run (P ρ : Matrix d d ℂ) (b : Bool) : Matrix d d ℂ :=
  ∑ bare : Bool, ∑ z : Bool, splitBranch z (mergeBranch P ρ (xor b bare) bare)

theorem connection_left (P R : Matrix d d ℂ) (b : Bool) :
    projHalf (P ⊗ₖ X1) b * (R ⊗ₖ plusState) =
      (projHalf P b * R) ⊗ₖ plusState := by
  simp only [projHalf_norm, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    ← Matrix.mul_kronecker_mul, X_mul_plus, Matrix.add_kronecker,
    Matrix.smul_kronecker]

theorem connection_right (P R : Matrix d d ℂ) (b : Bool) :
    (R ⊗ₖ plusState) * projHalf (P ⊗ₖ X1) b =
      (R * projHalf P b) ⊗ₖ plusState := by
  simp only [projHalf_norm, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    ← Matrix.mul_kronecker_mul, plus_mul_X, Matrix.add_kronecker,
    Matrix.smul_kronecker]

theorem bare_left (R : Matrix d d ℂ) (b : Bool) :
    projHalf ((1 : Matrix d d ℂ) ⊗ₖ X1) b * (R ⊗ₖ plusState) =
      if b then 0 else R ⊗ₖ plusState := by
  rw [connection_left]
  cases b <;> simp only [projHalf_norm, sgn_false, sgn_true, Matrix.add_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.add_kronecker, Matrix.smul_kronecker,
    Bool.false_eq_true, ite_false, ite_true] <;> module

theorem bare_right (R : Matrix d d ℂ) (b : Bool) :
    (R ⊗ₖ plusState) * projHalf ((1 : Matrix d d ℂ) ⊗ₖ X1) b =
      if b then 0 else R ⊗ₖ plusState := by
  rw [connection_right]
  cases b <;> simp only [projHalf_norm, sgn_false, sgn_true, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_one, Matrix.add_kronecker, Matrix.smul_kronecker,
    Bool.false_eq_true, ite_false, ite_true] <;> module

/-- Prepared `|+⟩` fixes the bare-check outcome and leaves exactly the source projector. -/
theorem mergeBranch_eq (P ρ : Matrix d d ℂ) (connection bare : Bool) :
    mergeBranch P ρ connection bare =
      if bare then 0 else (projHalf P connection * ρ * projHalf P connection) ⊗ₖ plusState := by
  unfold mergeBranch instrument
  simp only [bigProj_cons, bigProj_nil_left, Matrix.mul_one]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc
    (projHalf ((1 : Matrix d d ℂ) ⊗ₖ X1) bare), bare_left]
  cases bare <;> simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.mul_zero,
    Matrix.zero_mul]
  rw [← Matrix.mul_assoc, connection_left, ← Matrix.mul_assoc, connection_right, bare_right]
  rfl

theorem splitBranch_tensor (R : Matrix d d ℂ) (z : Bool) :
    splitBranch z (R ⊗ₖ plusState) = (2⁻¹ : ℂ) • R := by
  unfold splitBranch
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  ext i j
  cases z <;> simp only [discardAncilla, projHalf_Z1_false, projHalf_Z1_true,
    Fin.sum_univ_succ, Matrix.kroneckerMap_apply,
    Matrix.mul_apply, plusState, Matrix.smul_apply, smul_eq_mul] <;> norm_num <;> ring

theorem splitBranch_zero (z : Bool) : splitBranch (d := d) z 0 = 0 := by
  unfold splitBranch
  simp only [Matrix.mul_zero, Matrix.zero_mul]
  ext i j
  simp [discardAncilla]

/-- The complete canonical merge and Z-split implements the source Pauli-measurement branch.

This identity holds on all input matrices, including entangled data and spectators. For a
Hermitian involution `P`, the right side is its physical projective measurement instrument.
-/
theorem run_eq_source (P ρ : Matrix d d ℂ) (b : Bool) :
    run P ρ b = projHalf P b * ρ * projHalf P b := by
  simp only [run, Fintype.sum_bool, mergeBranch_eq, ite_true, splitBranch_zero,
    Bool.xor_false, Bool.false_eq_true, ite_false, splitBranch_tensor]
  module

/-- A fresh check ancilla controls the measured observable, independently of code geometry. -/
noncomputable def controlledCheck (P : Matrix d d ℂ) :
    Matrix (d × Fin 2) (d × Fin 2) ℂ :=
  1 ⊗ₖ projHalf Z1 false + P ⊗ₖ projHalf Z1 true

/-- Prepare the check ancilla in `|+⟩`, apply the controlled observable, and read it in X.
For a Hermitian observable the controlled matrix is Hermitian as well, so this is its
ordinary density-matrix conjugation followed by measurement and release. -/
noncomputable def extractCheck (P ρ : Matrix d d ℂ) (b : Bool) : Matrix d d ℂ :=
  discardAncilla ((1 ⊗ₖ projHalf X1 b) *
    (controlledCheck P * (ρ ⊗ₖ plusState) * (controlledCheck P).conjTranspose) *
      (1 ⊗ₖ projHalf X1 b))

omit [Fintype d] in
theorem controlledCheck_hermitian (P : Matrix d d ℂ) (hP : P.conjTranspose = P) :
    (controlledCheck P).conjTranspose = controlledCheck P := by
  have hz : ∀ b, (projHalf Z1 b).conjTranspose = projHalf Z1 b := by
    intro b
    cases b <;> simp only [projHalf_Z1_false, projHalf_Z1_true] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp
  simp [controlledCheck, Matrix.conjTranspose_kronecker, hP, hz]

theorem controlledCheck_involution (P : Matrix d d ℂ) (hP : P * P = 1) :
    controlledCheck P * controlledCheck P = 1 := by
  have hz : projHalf Z1 false * projHalf Z1 true = 0 := by
    rw [projHalf_Z1_false, projHalf_Z1_true]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two]
  simp only [controlledCheck, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hP,
    projHalf_idem Z1_inv, projHalf_orth Z1_inv, hz, Matrix.kronecker_zero,
    zero_add, add_zero, ← Matrix.kronecker_add, projHalf_add, Matrix.one_kronecker_one]

omit [Fintype d] [DecidableEq d] in
theorem discardAncilla_add (A B : Matrix (d × Fin 2) (d × Fin 2) ℂ) :
    discardAncilla (A + B) = discardAncilla A + discardAncilla B := by
  ext i j
  simp [discardAncilla, Finset.sum_add_distrib]

omit [Fintype d] [DecidableEq d] in
theorem discardAncilla_tensor (R : Matrix d d ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    discardAncilla (R ⊗ₖ A) = Matrix.trace A • R := by
  ext i j
  simp only [discardAncilla, Matrix.kroneckerMap_apply, Matrix.trace,
    Matrix.diag, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private theorem check_coefficient (b x y : Bool) :
    Matrix.trace (projHalf X1 b * (projHalf Z1 x *
      (plusState * (projHalf Z1 y * projHalf X1 b)))) =
        (4⁻¹ : ℂ) * (if x then sgn b else 1) * (if y then sgn b else 1) := by
  have hx : ∀ c, projHalf X1 c =
      !![(2⁻¹ : ℂ), 2⁻¹ * sgn c; 2⁻¹ * sgn c, 2⁻¹] := by
    intro c
    ext i j
    fin_cases i <;> fin_cases j <;> cases c <;>
      simp [projHalf, X1, sgn]
  have hp : plusState = !![(2⁻¹ : ℂ), 2⁻¹; 2⁻¹, 2⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  cases b <;> cases x <;> cases y <;>
    norm_num [hx, hp, projHalf_Z1_false, projHalf_Z1_true, Matrix.mul_fin_two,
      Matrix.trace_fin_two, sgn]

/-- The specified check-ancilla preparation and X readout realize the desired projector. -/
theorem extractCheck_eq (P ρ : Matrix d d ℂ) (hP : P.conjTranspose = P) (b : Bool) :
    extractCheck P ρ b = projHalf P b * ρ * projHalf P b := by
  unfold extractCheck
  rw [controlledCheck_hermitian P hP]
  simp only [controlledCheck,
    Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    discardAncilla_add, discardAncilla_tensor, Matrix.mul_assoc, check_coefficient]
  simp only [projHalf_norm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  cases b <;> simp only [sgn_false, sgn_true, Bool.false_eq_true, ite_false, ite_true] <;>
    module

/-- With a Z-prepared check ancilla the controlled interaction does nothing to the data.
This is why an extraction instruction must name its preparation basis. -/
theorem zeroPreparedCheck_does_nothing (P ρ : Matrix d d ℂ)
    (hP : P.conjTranspose = P) :
    controlledCheck P * (ρ ⊗ₖ projHalf Z1 false) * (controlledCheck P).conjTranspose =
      ρ ⊗ₖ projHalf Z1 false := by
  have hz : projHalf Z1 false * projHalf Z1 true = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [projHalf_Z1_false, projHalf_Z1_true, Matrix.mul_fin_two]
  rw [controlledCheck_hermitian P hP]
  simp only [controlledCheck, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    projHalf_idem Z1_inv, projHalf_orth Z1_inv, hz, Matrix.kronecker_zero,
    add_zero]

/-- The two merged checks each use their own fresh `|+⟩` check ancilla and X readout. -/
noncomputable def extractedMergeBranch (P ρ : Matrix d d ℂ) (connection bare : Bool) :
    Matrix (d × Fin 2) (d × Fin 2) ℂ :=
  extractCheck (1 ⊗ₖ X1) (extractCheck (P ⊗ₖ X1) (ρ ⊗ₖ plusState) connection) bare

theorem extractedMergeBranch_eq (P ρ : Matrix d d ℂ) (hP : P.conjTranspose = P)
    (connection bare : Bool) :
    extractedMergeBranch P ρ connection bare = mergeBranch P ρ connection bare := by
  have hx : X1.conjTranspose = X1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X1]
  have hpx : (P ⊗ₖ X1).conjTranspose = P ⊗ₖ X1 := by
    simp only [Matrix.conjTranspose_kronecker, hP, hx]
  have hix : ((1 : Matrix d d ℂ) ⊗ₖ X1).conjTranspose = 1 ⊗ₖ X1 := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hx]
  have hcomm : (P ⊗ₖ X1) * ((1 : Matrix d d ℂ) ⊗ₖ X1) =
      ((1 : Matrix d d ℂ) ⊗ₖ X1) * (P ⊗ₖ X1) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hproj := comm_projHalf ((comm_projHalf hcomm bare).symm) connection
  unfold extractedMergeBranch
  rw [extractCheck_eq _ _ hpx, extractCheck_eq _ _ hix]
  unfold mergeBranch instrument
  simp only [bigProj_cons, bigProj_nil_left, Matrix.mul_one]
  calc
    _ = (projHalf ((1 : Matrix d d ℂ) ⊗ₖ X1) bare * projHalf (P ⊗ₖ X1) connection) *
        (ρ ⊗ₖ plusState) *
        (projHalf (P ⊗ₖ X1) connection * projHalf (1 ⊗ₖ X1) bare) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hproj]

/-- The full merge-and-split operation, now with explicit abstract syndrome circuits. -/
noncomputable def runExtracted (P ρ : Matrix d d ℂ) (b : Bool) : Matrix d d ℂ :=
  ∑ bare : Bool, ∑ z : Bool,
    splitBranch z (extractedMergeBranch P ρ (xor b bare) bare)

/-- Fresh check-ancilla extraction, canonical merge, XOR readout and Z split implement
the source instrument on the complete data register. -/
theorem runExtracted_eq_source (P ρ : Matrix d d ℂ) (hP : P.conjTranspose = P) (b : Bool) :
    runExtracted P ρ b = projHalf P b * ρ * projHalf P b := by
  simpa only [runExtracted, extractedMergeBranch_eq P ρ hP] using! run_eq_source P ρ b

/-- A check that stabilizes both sides of a density matrix has deterministic positive
syndrome. This is an exact subnormalized-branch identity, including the impossible branch. -/
theorem extractCheck_fixed (S ρ : Matrix d d ℂ) (hS : S.conjTranspose = S)
    (hleft : S * ρ = ρ) (hright : ρ * S = ρ) (b : Bool) :
    extractCheck S ρ b = if b then 0 else ρ := by
  rw [extractCheck_eq S ρ hS]
  simp only [projHalf_norm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hleft, hright]
  cases b <;> simp only [sgn_false, sgn_true, Bool.false_eq_true, ite_false, ite_true] <;>
    module

/-- A centralizing Pauli measurement preserves membership in the parent code space. -/
theorem source_branch_stabilized (P S ρ : Matrix d d ℂ) (b : Bool)
    (hleft : S * ρ = ρ) (hright : ρ * S = ρ) (hcomm : S * P = P * S) :
    S * (projHalf P b * ρ * projHalf P b) = projHalf P b * ρ * projHalf P b ∧
    (projHalf P b * ρ * projHalf P b) * S = projHalf P b * ρ * projHalf P b := by
  constructor
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, comm_projHalf hcomm b,
      Matrix.mul_assoc (projHalf P b) S ρ, hleft]
  · calc
      _ = projHalf P b * (ρ * (projHalf P b * S)) := by simp only [Matrix.mul_assoc]
      _ = projHalf P b * (ρ * (S * projHalf P b)) := by rw [← comm_projHalf hcomm b]
      _ = projHalf P b * (ρ * S) * projHalf P b := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hright]

/-- One original-code check, extended by identity on the surgery ancilla, is deterministic
after the merge. Only the two new checks can contribute nontrivial ideal syndrome bits. -/
theorem parentCheck_after_merge (P S ρ : Matrix d d ℂ) (connection bare outcome : Bool)
    (hS : S.conjTranspose = S) (hleft : S * ρ = ρ) (hright : ρ * S = ρ)
    (hcomm : S * P = P * S) :
    extractCheck (S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (mergeBranch P ρ connection bare) outcome =
        if outcome then 0 else mergeBranch P ρ connection bare := by
  have hh : (S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose = S ⊗ₖ 1 := by
    simp only [Matrix.conjTranspose_kronecker, hS, Matrix.conjTranspose_one]
  have hfixed := source_branch_stabilized P S ρ connection hleft hright hcomm
  apply extractCheck_fixed _ _ hh
  · rw [mergeBranch_eq]
    cases bare <;> simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.mul_zero,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hfixed.1]
  · rw [mergeBranch_eq]
    cases bare <;> simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.zero_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hfixed.2]

/-- A finite sequence of parent stabilizer checks, using fresh check ancillas and forgetting
only their internal syndrome bits. The list may repeat checks and need not be independent. -/
noncomputable def extractParents : List (Matrix d d ℂ) →
    Matrix (d × Fin 2) (d × Fin 2) ℂ → Matrix (d × Fin 2) (d × Fin 2) ℂ
  | [], σ => σ
  | S :: rest, σ => extractParents rest
      (extractCheck (S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) σ false +
        extractCheck (S ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) σ true)

/-- Parent syndrome extraction, for any finite schedule, acts trivially on each merged branch. -/
theorem extractParents_merge (parents : List (Matrix d d ℂ)) (P ρ : Matrix d d ℂ)
    (connection bare : Bool)
    (hparents : ∀ S ∈ parents, S.conjTranspose = S ∧ S * ρ = ρ ∧
      ρ * S = ρ ∧ S * P = P * S) :
    extractParents parents (mergeBranch P ρ connection bare) = mergeBranch P ρ connection bare := by
  induction parents with
  | nil => rfl
  | cons S rest ih =>
    have hs := hparents S List.mem_cons_self
    simp only [extractParents,
      parentCheck_after_merge P S ρ connection bare false hs.1 hs.2.1 hs.2.2.1 hs.2.2.2,
      parentCheck_after_merge P S ρ connection bare true hs.1 hs.2.1 hs.2.2.1 hs.2.2.2,
      Bool.false_eq_true, ite_false, ite_true, add_zero]
    exact ih (fun T hT ↦ hparents T (List.mem_cons_of_mem S hT))

/-- The local compiler circuit with all parent-code syndrome checks between merge and split. -/
noncomputable def runExtractedWithParents (parents : List (Matrix d d ℂ))
    (P ρ : Matrix d d ℂ) (b : Bool) : Matrix d d ℂ :=
  ∑ bare : Bool, ∑ z : Bool,
    splitBranch z (extractParents parents (extractedMergeBranch P ρ (xor b bare) bare))

/-- The full local surgery circuit, including arbitrary parent-code extraction rounds,
implements the source branch on codespace inputs, retaining entangled spectators. -/
theorem runExtractedWithParents_eq_source (parents : List (Matrix d d ℂ))
    (P ρ : Matrix d d ℂ) (hP : P.conjTranspose = P) (b : Bool)
    (hparents : ∀ S ∈ parents, S.conjTranspose = S ∧ S * ρ = ρ ∧
      ρ * S = ρ ∧ S * P = P * S) :
    runExtractedWithParents parents P ρ b = projHalf P b * ρ * projHalf P b := by
  simpa only [runExtractedWithParents, extractedMergeBranch_eq P ρ hP,
    extractParents_merge parents P ρ _ _ hparents] using! run_eq_source P ρ b

/-- In particular the emitted `rounds × checks` schedule is covered, including zero rounds. -/
theorem runExtractedWithParentRounds_eq_source (parents : List (Matrix d d ℂ))
    (rounds : Nat) (P ρ : Matrix d d ℂ) (hP : P.conjTranspose = P) (b : Bool)
    (hparents : ∀ S ∈ parents, S.conjTranspose = S ∧ S * ρ = ρ ∧
      ρ * S = ρ ∧ S * P = P * S) :
    runExtractedWithParents (List.replicate rounds parents).flatten P ρ b =
      projHalf P b * ρ * projHalf P b := by
  apply runExtractedWithParents_eq_source _ P ρ hP b
  intro S hS
  obtain ⟨checks, hc, hS⟩ := List.mem_flatten.mp hS
  have heq : checks = parents := (List.mem_replicate.mp hc).2
  exact hparents S (heq ▸ hS)

/-- The data-only source branch, used to state the repeated-round invariant. -/
noncomputable def sourceBranch (P ρ : Matrix d d ℂ) (b : Bool) : Matrix d d ℂ :=
  projHalf P b * ρ * projHalf P b

/-- Forgetting one source measurement's outcome. -/
noncomputable def forgetSource (P ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  sourceBranch P ρ false + sourceBranch P ρ true

private theorem projector_mul (P : Matrix d d ℂ) (hP : P * P = 1) (b c : Bool) :
    projHalf P b * projHalf P c = if b == c then projHalf P b else 0 := by
  have hrev : projHalf P false * projHalf P true = 0 := by
    have hc := comm_projHalf ((comm_projHalf (M := P) (N := P) rfl false).symm) true
    rw [hc, projHalf_orth hP]
  cases b <;> cases c <;> simp [projHalf_idem hP, projHalf_orth hP, hrev]

/-- Two consecutive ideal measurements agree or have zero joint branch weight. -/
theorem sourceBranch_sourceBranch (P ρ : Matrix d d ℂ) (hP : P * P = 1) (b c : Bool) :
    sourceBranch P (sourceBranch P ρ c) b =
      if b == c then sourceBranch P ρ b else 0 := by
  unfold sourceBranch
  rw [show projHalf P b * (projHalf P c * ρ * projHalf P c) * projHalf P b =
    (projHalf P b * projHalf P c) * ρ * (projHalf P c * projHalf P b) by
      simp only [Matrix.mul_assoc]]
  rw [projector_mul P hP, projector_mul P hP]
  cases b <;> cases c <;> simp

theorem sourceBranch_forgetSource (P ρ : Matrix d d ℂ) (hP : P * P = 1) (b : Bool) :
    sourceBranch P (forgetSource P ρ) b = sourceBranch P ρ b := by
  have hadd (A B : Matrix d d ℂ) :
      sourceBranch P (A + B) b = sourceBranch P A b + sourceBranch P B b := by
    simp only [sourceBranch, Matrix.mul_add, Matrix.add_mul]
  rw [forgetSource, hadd, sourceBranch_sourceBranch P ρ hP,
    sourceBranch_sourceBranch P ρ hP]
  cases b <;> simp

/-- Unobserved data measurements in the rounds preceding the retained final outcome. -/
noncomputable def dataRounds (P : Matrix d d ℂ) : Nat → Matrix d d ℂ → Matrix d d ℂ
  | 0, ρ => ρ
  | k + 1, ρ => forgetSource P (dataRounds P k ρ)

theorem sourceBranch_dataRounds (P ρ : Matrix d d ℂ) (hP : P * P = 1) (b : Bool) (k : Nat) :
    sourceBranch P (dataRounds P k ρ) b = sourceBranch P ρ b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dataRounds, sourceBranch_forgetSource P _ hP, ih]

theorem dataRounds_stabilized (P S ρ : Matrix d d ℂ) (k : Nat)
    (hleft : S * ρ = ρ) (hright : ρ * S = ρ) (hcomm : S * P = P * S) :
    S * dataRounds P k ρ = dataRounds P k ρ ∧
    dataRounds P k ρ * S = dataRounds P k ρ := by
  induction k with
  | zero => exact ⟨hleft, hright⟩
  | succ k ih =>
    have hfalse := source_branch_stabilized P S (dataRounds P k ρ) false ih.1 ih.2 hcomm
    have htrue := source_branch_stabilized P S (dataRounds P k ρ) true ih.1 ih.2 hcomm
    simp only [dataRounds, forgetSource, sourceBranch, Matrix.mul_add, Matrix.add_mul,
      hfalse.1, hfalse.2, htrue.1, htrue.2, and_self]

/-- Measure both new checks on the existing surgery ancilla, without reinitializing it. -/
noncomputable def extractMergedChecks (P : Matrix d d ℂ)
    (σ : Matrix (d × Fin 2) (d × Fin 2) ℂ) (connection bare : Bool) :
    Matrix (d × Fin 2) (d × Fin 2) ℂ :=
  extractCheck (1 ⊗ₖ X1) (extractCheck (P ⊗ₖ X1) σ connection) bare

theorem extractMergedChecks_tensor (P ρ : Matrix d d ℂ) (hP : P.conjTranspose = P)
    (connection bare : Bool) :
    extractMergedChecks P (ρ ⊗ₖ plusState) connection bare = mergeBranch P ρ connection bare :=
  extractedMergeBranch_eq P ρ hP connection bare

/-- A full intermediate round; all syndrome outcomes are internal and summed. The surgery
ancilla is retained for the next round, while each extraction check uses a fresh check ancilla. -/
noncomputable def forgetMergedRound (parents : List (Matrix d d ℂ)) (P : Matrix d d ℂ)
    (σ : Matrix (d × Fin 2) (d × Fin 2) ℂ) : Matrix (d × Fin 2) (d × Fin 2) ℂ :=
  ∑ connection : Bool, ∑ bare : Bool,
    extractParents parents (extractMergedChecks P σ connection bare)

theorem forgetMergedRound_tensor (parents : List (Matrix d d ℂ)) (P ρ : Matrix d d ℂ)
    (hP : P.conjTranspose = P)
    (hparents : ∀ S ∈ parents, S.conjTranspose = S ∧ S * ρ = ρ ∧
      ρ * S = ρ ∧ S * P = P * S) :
    forgetMergedRound parents P (ρ ⊗ₖ plusState) = forgetSource P ρ ⊗ₖ plusState := by
  have hclean (connection bare : Bool) :=
    extractParents_merge parents P ρ connection bare hparents
  simp only [forgetMergedRound, extractMergedChecks_tensor P ρ hP, hclean]
  simp only [Fintype.sum_bool, mergeBranch_eq,
    Bool.false_eq_true, ite_false, ite_true, zero_add, forgetSource, sourceBranch,
    Matrix.add_kronecker]
  exact add_comm _ _

/-- Repeated intermediate rounds on one retained surgery ancilla. -/
noncomputable def forgottenMergedRounds (parents : List (Matrix d d ℂ)) (P : Matrix d d ℂ) :
    Nat → Matrix (d × Fin 2) (d × Fin 2) ℂ → Matrix (d × Fin 2) (d × Fin 2) ℂ
  | 0, σ => σ
  | k + 1, σ => forgetMergedRound parents P (forgottenMergedRounds parents P k σ)

theorem forgottenMergedRounds_tensor (parents : List (Matrix d d ℂ)) (P ρ : Matrix d d ℂ)
    (hP : P.conjTranspose = P) (k : Nat)
    (hparents : ∀ S ∈ parents, S.conjTranspose = S ∧ S * ρ = ρ ∧
      ρ * S = ρ ∧ S * P = P * S) :
    forgottenMergedRounds parents P k (ρ ⊗ₖ plusState) = dataRounds P k ρ ⊗ₖ plusState := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [forgottenMergedRounds, ih, forgetMergedRound_tensor parents P _ hP]
    · rfl
    · intro S hS
      have hs := hparents S hS
      have hfixed := dataRounds_stabilized P S ρ k hs.2.1 hs.2.2.1 hs.2.2.2
      exact ⟨hs.1, hfixed.1, hfixed.2, hs.2.2.2⟩

/-- `preceding + 1` rounds, retaining the final connection/bare pair for XOR decoding.
Parent syndrome extraction occurs in every round; the surgery ancilla is split only at the end. -/
noncomputable def runRepeatedExtractedWithParents (parents : List (Matrix d d ℂ))
    (preceding : Nat) (P ρ : Matrix d d ℂ) (b : Bool) : Matrix d d ℂ :=
  ∑ bare : Bool, ∑ z : Bool, splitBranch z (extractParents parents
    (extractMergedChecks P (forgottenMergedRounds parents P preceding (ρ ⊗ₖ plusState))
      (xor b bare) bare))

/-- Every positive number of ideal rounds implements the source measurement, with only the
last new-check pair retained. This covers the local abstract extraction protocol and arbitrary
entangled spectators; it does not identify an OCaml printer or a particular CNOT decomposition. -/
theorem runRepeatedExtractedWithParents_eq_source (parents : List (Matrix d d ℂ))
    (preceding : Nat) (P ρ : Matrix d d ℂ) (hP : P.conjTranspose = P) (hInv : P * P = 1)
    (b : Bool) (hparents : ∀ S ∈ parents, S.conjTranspose = S ∧ S * ρ = ρ ∧
      ρ * S = ρ ∧ S * P = P * S) :
    runRepeatedExtractedWithParents parents preceding P ρ b = projHalf P b * ρ * projHalf P b := by
  have hpast : ∀ S ∈ parents, S.conjTranspose = S ∧ S * dataRounds P preceding ρ =
      dataRounds P preceding ρ ∧ dataRounds P preceding ρ * S = dataRounds P preceding ρ ∧
      S * P = P * S := by
    intro S hS
    have hs := hparents S hS
    have hfixed := dataRounds_stabilized P S ρ preceding hs.2.1 hs.2.2.1 hs.2.2.2
    exact ⟨hs.1, hfixed.1, hfixed.2, hs.2.2.2⟩
  have hfinal : runRepeatedExtractedWithParents parents preceding P ρ b =
      runExtractedWithParents parents P (dataRounds P preceding ρ) b := by
    simp only [runRepeatedExtractedWithParents,
      forgottenMergedRounds_tensor parents P ρ hP preceding hparents,
      runExtractedWithParents, extractedMergeBranch, extractMergedChecks]
  rw [hfinal, runExtractedWithParents_eq_source parents P _ hP b hpast]
  exact sourceBranch_dataRounds P ρ hInv b preceding

/-- The order of the compiler's schedule: repeat the new checks first, then perform the parent-check
schedule, then split. The earlier new-check outcomes are internal; the last pair is retained. -/
noncomputable def runRepeatedThenParents (parents : List (Matrix d d ℂ))
    (preceding : Nat) (P ρ : Matrix d d ℂ) (b : Bool) : Matrix d d ℂ :=
  ∑ bare : Bool, ∑ z : Bool, splitBranch z (extractParents parents
    (extractMergedChecks P (forgottenMergedRounds [] P preceding (ρ ⊗ₖ plusState))
      (xor b bare) bare))

/-- The emitted order also gives exactly the source instrument, for every positive number
of new-check rounds and any finite parent extraction schedule. Parent extraction is abstract. -/
theorem runRepeatedThenParents_eq_source (parents : List (Matrix d d ℂ))
    (preceding : Nat) (P ρ : Matrix d d ℂ) (hP : P.conjTranspose = P) (hInv : P * P = 1)
    (b : Bool) (hparents : ∀ S ∈ parents, S.conjTranspose = S ∧ S * ρ = ρ ∧
      ρ * S = ρ ∧ S * P = P * S) :
    runRepeatedThenParents parents preceding P ρ b = projHalf P b * ρ * projHalf P b := by
  have hpast : ∀ S ∈ parents, S.conjTranspose = S ∧ S * dataRounds P preceding ρ =
      dataRounds P preceding ρ ∧ dataRounds P preceding ρ * S = dataRounds P preceding ρ ∧
      S * P = P * S := by
    intro S hS
    have hs := hparents S hS
    have hfixed := dataRounds_stabilized P S ρ preceding hs.2.1 hs.2.2.1 hs.2.2.2
    exact ⟨hs.1, hfixed.1, hfixed.2, hs.2.2.2⟩
  have hfinal : runRepeatedThenParents parents preceding P ρ b =
      runExtractedWithParents parents P (dataRounds P preceding ρ) b := by
    simp only [runRepeatedThenParents,
      forgottenMergedRounds_tensor [] P ρ hP preceding (by simp),
      runExtractedWithParents, extractedMergeBranch, extractMergedChecks]
  rw [hfinal, runExtractedWithParents_eq_source parents P _ hP b hpast]
  exact sourceBranch_dataRounds P ρ hInv b preceding

/-- In particular, the parent schedule may contain any number of complete syndrome rounds. -/
theorem runRepeatedThenParentRounds_eq_source (parents : List (Matrix d d ℂ))
    (parentRounds preceding : Nat) (P ρ : Matrix d d ℂ)
    (hP : P.conjTranspose = P) (hInv : P * P = 1) (b : Bool)
    (hparents : ∀ S ∈ parents, S.conjTranspose = S ∧ S * ρ = ρ ∧
      ρ * S = ρ ∧ S * P = P * S) :
    runRepeatedThenParents (List.replicate parentRounds parents).flatten preceding P ρ b =
      projHalf P b * ρ * projHalf P b := by
  apply runRepeatedThenParents_eq_source _ preceding P ρ hP hInv b
  intro S hS
  obtain ⟨checks, hc, hS⟩ := List.mem_flatten.mp hS
  have heq : checks = parents := (List.mem_replicate.mp hc).2
  exact hparents S (heq ▸ hS)

#verify_clean mergeBranch_eq
#verify_clean splitBranch_tensor
#verify_clean run_eq_source
#verify_clean extractCheck_eq
#verify_clean controlledCheck_involution
#verify_clean zeroPreparedCheck_does_nothing
#verify_clean extractedMergeBranch_eq
#verify_clean runExtracted_eq_source
#verify_clean extractCheck_fixed
#verify_clean source_branch_stabilized
#verify_clean parentCheck_after_merge
#verify_clean extractParents_merge
#verify_clean runExtractedWithParents_eq_source
#verify_clean runExtractedWithParentRounds_eq_source
#verify_clean sourceBranch_sourceBranch
#verify_clean sourceBranch_dataRounds
#verify_clean dataRounds_stabilized
#verify_clean forgottenMergedRounds_tensor
#verify_clean runRepeatedExtractedWithParents_eq_source
#verify_clean runRepeatedThenParents_eq_source
#verify_clean runRepeatedThenParentRounds_eq_source

end FormalRV.QEC.Semantics.CanonicalSurgery
