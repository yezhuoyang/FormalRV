import FormalRV.Compile.Code.CodeInterpretation
import FormalRV.PauliRotation.Semantics.CommBridge
import FormalRV.QParamPPM.Instrument
import FormalRV.PPM.Semantics.PPMDenote

/-!
# Matrix semantics of the signed stabilizer representation

This module gives the signed stabilizer representation a concrete quantum interpretation `signedMatrix`.
Its real-phase and commutation checks imply Hermiticity, involution and matrix commutation
(`signedMatrix_hermitian`, `signedMatrix_involution`, `signedMatrix_commutes`), so these are not separate
matrix assumptions. The proof reuses the existing tensor Pauli interpreter and its commutation-sign theorem,
retaining the signed representation's complete global phase. `checked_code_measurement` is the concrete
code-to-instrument endpoint: it covers every positive number of new-check rounds, parent extraction,
final-pair decoding, split, and arbitrary entangled inputs in the declared code space, with no independent
matrix or operator correctness hypotheses.

The bridge applies at the declared width. A state being in the code space remains a necessary input-state
premise. Rank, distance, and the correctness of arbitrary external wire layouts are not asserted here.
-/

namespace FormalRV.Compile.SignedPauliMatrix

open FormalRV.Framework.PauliSem
open FormalRV.Compile.CodeInterpretation
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC (StabilizerCode)
open FormalRV.PauliRotation

def pauliBQ : Pauli → FormalRV.BQCode.Pauli
  | .I => .I
  | .X => .X
  | .Y => .Y
  | .Z => .Z

def phaseScalar : Phase → ℂ
  | .plus => 1
  | .minus => -1
  | .plus_i => Complex.I
  | .minus_i => -Complex.I

def pauliAt (p : PauliString) (i : Nat) : Pauli := (p.ops[i]?).getD .I

/-- Interpret a complete signed dense Pauli at an explicitly supplied width. Theorems that
connect its Boolean commutation test to matrices require the operator lists to have that width. -/
noncomputable def signedMatrix (n : Nat) (p : PauliString) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  phaseScalar p.phase • opsMat n (fun i ↦ pauliBQ (pauliAt p i))

/-- `PPMDenote.pauli_conjTranspose`, under the name the generated `CompilerExport` controls cite. -/
theorem pauliBQ_hermitian (p : FormalRV.BQCode.Pauli) : p.toMatrix.conjTranspose = p.toMatrix :=
  FormalRV.PPM.Semantics.PPMDenote.pauli_conjTranspose p

theorem opsMat_hermitian (n : Nat) (f : Nat → FormalRV.BQCode.Pauli) :
    (opsMat n f).conjTranspose = opsMat n f := by
  induction n generalizing f with
  | zero => simp [opsMat]
  | succ n ih =>
      have h := Matrix.conjTranspose_reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
          (opsMat n (fun i ↦ f (i + 1))) (f 0).toMatrix)
      rw [Matrix.conjTranspose_kronecker, ih, pauliBQ_hermitian] at h
      exact h

theorem signedMatrix_hermitian (n : Nat) (p : PauliString)
    (hreal : p.phase = .plus ∨ p.phase = .minus) :
    (signedMatrix n p).conjTranspose = signedMatrix n p := by
  rcases hreal with h | h <;>
    simp [signedMatrix, h, phaseScalar, opsMat_hermitian]

theorem signedMatrix_involution (n : Nat) (p : PauliString)
    (hreal : p.phase = .plus ∨ p.phase = .minus) :
    signedMatrix n p * signedMatrix n p = 1 := by
  rcases hreal with h | h
  · simp [signedMatrix, h, phaseScalar, opsMat_mul_self]
  · simp only [signedMatrix, h, phaseScalar, neg_smul, one_smul, Matrix.neg_mul,
      Matrix.mul_neg, opsMat_mul_self]
    exact neg_neg _

theorem pauliBQ_anticommutes (p q : Pauli) :
    pauliAC (pauliBQ p) (pauliBQ q) = !p.commutes q := by
  cases p <;> cases q <;> rfl

/-- The declared-width condition identifies the dense list's zip with the tensor index range. -/
theorem zip_eq_range (n : Nat) (p q : PauliString)
    (hp : p.ops.length = n) (hq : q.ops.length = n) :
    p.ops.zip q.ops = (List.range n).map (fun i ↦ (pauliAt p i, pauliAt q i)) := by
  apply List.ext_getElem
  · simp [hp, hq]
  · intro i hi hj
    have hip : i < p.ops.length := by simpa [List.length_zip, hp, hq] using hi
    have hiq : i < q.ops.length := by simpa [List.length_zip, hp, hq] using hi
    simp [pauliAt, hip, hiq]

/-- The signed representation's Boolean commutation checker implies actual matrix commutation.
Arbitrary global phases are retained; commutation itself does not need the phases to be real. -/
theorem signedMatrix_commutes (n : Nat) (p q : PauliString)
    (hp : p.ops.length = n) (hq : q.ops.length = n) (h : p.commutes q = true) :
    signedMatrix n p * signedMatrix n q = signedMatrix n q * signedMatrix n p := by
  have hcount : (List.range n).countP (fun i ↦
      pauliAC (pauliBQ (pauliAt p i)) (pauliBQ (pauliAt q i))) =
      (p.ops.zip q.ops).countP (fun ab ↦ !ab.1.commutes ab.2) := by
    rw [zip_eq_range n p q hp hq]
    simp only [List.countP_map, pauliBQ_anticommutes, Function.comp_def]
  have heven : Even ((p.ops.zip q.ops).countP (fun ab ↦ !ab.1.commutes ab.2)) := by
    apply Nat.even_iff.mpr
    simpa [PauliString.commutes] using h
  have hmat := opsMat_mul_sign n (fun i ↦ pauliBQ (pauliAt p i)) (fun i ↦ pauliBQ (pauliAt q i))
  rw [hcount, Even.neg_one_pow heven, one_smul] at hmat
  simp only [signedMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmat]
  rw [mul_comm (phaseScalar p.phase) (phaseScalar q.phase)]

/-- Actual code-declaration acceptance discharges the selected logical's operator hypotheses.
The centralizer conclusion covers every interpreted stabilizer, including mixed/signed Paulis. -/
theorem checked_logical_quantum (code : CodeBlock) (h : checkCode code = true)
    (c : StabilizerCode) (hc : interpretCode code = some c)
    (kind : FormalRV.PPM.Prog.PKind) (i : Nat) (hi : i < code.k)
    (p : PauliString) (hp : selectedLogical code kind i = some p) :
    (signedMatrix code.n p).conjTranspose = signedMatrix code.n p ∧
      signedMatrix code.n p * signedMatrix code.n p = 1 ∧
      ∀ g ∈ c.checks, signedMatrix code.n p * signedMatrix code.n g =
        signedMatrix code.n g * signedMatrix code.n p := by
  obtain ⟨hv, hwidth, hcentral⟩ := checked_logical code h c hc kind i hi p hp
  have hreal := checked_logical_real code h kind i hi p hp
  refine ⟨signedMatrix_hermitian code.n p hreal, signedMatrix_involution code.n p hreal, ?_⟩
  intro g hg
  have hlength : g.ops.length = c.n := by
    simp only [StabilizerCode.valid, FormalRV.Framework.PPMOp.StabilizerState.valid,
      Bool.and_eq_true] at hv
    simpa [FormalRV.Framework.PPMOp.StabilizerState.valid_length, List.all_eq_true] using
      List.all_eq_true.mp hv.1 g hg
  apply signedMatrix_commutes code.n p g hwidth _ (hcentral g hg)
  exact hlength.trans (interpretCode_width code c hc)

private theorem signedCodeOper_eq_dense (n : Nat) (op : CodeOper) (p : PauliString)
    (h : signedCodeOper n op = some p) : p = denseOper n op := by
  unfold signedCodeOper at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

private theorem mapM_signed_eq (n : Nat) (ops : List CodeOper) (ps : List PauliString)
    (h : ops.mapM (signedCodeOper n) = some ps) : ps = ops.map (denseOper n) := by
  induction ops generalizing ps with
  | nil => simpa using h.symm
  | cons op ops ih =>
      simp only [List.mapM_cons] at h
      cases hh : signedCodeOper n op with
      | none => simp [hh] at h
      | some p =>
          cases ht : ops.mapM (signedCodeOper n) with
          | none => simp [hh, ht] at h
          | some rest =>
              have hc : p :: rest = ps := by simpa [hh, ht] using h
              rw [← hc, List.map_cons, ih rest ht, signedCodeOper_eq_dense n op p hh]

/-- Successful code interpretation retains exactly the declared stabilizer supports, each
with its explicitly declared sign as its phase. No target-code representative is guessed. -/
theorem interpreted_checks (code : CodeBlock) (c : StabilizerCode)
    (h : interpretCode code = some c) : c.checks = code.stabs.map (denseOper code.n) := by
  simp only [interpretCode, Option.map_eq_some_iff] at h
  obtain ⟨checks, hchecks, rfl⟩ := h
  exact mapM_signed_eq code.n code.stabs checks hchecks

/-- Every interpreted check is real: its phase is the declared row's sign, `+` or `-`. -/
theorem interpreted_check_real (code : CodeBlock) (c : StabilizerCode)
    (h : interpretCode code = some c) (g : PauliString) (hg : g ∈ c.checks) :
    g.phase = .plus ∨ g.phase = .minus := by
  rw [interpreted_checks code c h] at hg
  obtain ⟨op, _, rfl⟩ := List.mem_map.mp hg
  cases op.negative <;> simp [denseOper]

/-- The code checker also supplies all parent-check operator prerequisites. The structural
commutation test is converted to actual matrix commutation, including nontrivial overlaps. -/
theorem checked_parents_quantum (code : CodeBlock) (h : checkCode code = true)
    (c : StabilizerCode) (hc : interpretCode code = some c) :
    ∀ g ∈ c.checks, (signedMatrix code.n g).conjTranspose = signedMatrix code.n g ∧
      signedMatrix code.n g * signedMatrix code.n g = 1 ∧
      ∀ f ∈ c.checks, signedMatrix code.n g * signedMatrix code.n f =
        signedMatrix code.n f * signedMatrix code.n g := by
  obtain ⟨c', hc', hv, _⟩ := checkCode_sound code h
  have heq : c' = c := Option.some.inj (hc'.symm.trans hc)
  subst c'
  simp only [StabilizerCode.valid, FormalRV.Framework.PPMOp.StabilizerState.valid,
    FormalRV.Framework.PPMOp.StabilizerState.valid_length,
    FormalRV.Framework.PPMOp.StabilizerState.valid_commuting,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  intro g hg
  have hgReal : g.phase = .plus ∨ g.phase = .minus := interpreted_check_real code c hc g hg
  refine ⟨signedMatrix_hermitian code.n g hgReal, signedMatrix_involution code.n g hgReal, ?_⟩
  intro f hf
  apply signedMatrix_commutes code.n g f
    ((hv.1 g hg).trans (interpretCode_width code c hc))
    ((hv.1 f hf).trans (interpretCode_width code c hc)) (hv.2 g hg f hf)

/-- A concrete single-block surgery plan from an interpreted code and selected signed logical. -/
noncomputable def singleBlockPlan (code : CodeBlock) (c : StabilizerCode) (p : PauliString) :
    FormalRV.QParamPPM.Instrument.SurgeryPlan (Fin (2 ^ code.n)) :=
  { observable := signedMatrix code.n p
    parents := c.checks.map (signedMatrix code.n)
    parentRounds := code.d
    precedingRounds := code.d - 1 }

/-- All operator premises of surgery follow from the actual code declaration's acceptance.
Only the physically necessary input-state codespace premise remains explicit. -/
theorem checked_plan_valid (code : CodeBlock) (h : checkCode code = true)
    (c : StabilizerCode) (hc : interpretCode code = some c)
    (kind : FormalRV.PPM.Prog.PKind) (i : Nat) (hi : i < code.k)
    (p : PauliString) (hp : selectedLogical code kind i = some p)
    (ρ : Matrix (Fin (2 ^ code.n)) (Fin (2 ^ code.n)) ℂ)
    (hstate : ∀ g ∈ c.checks, signedMatrix code.n g * ρ = ρ ∧ ρ * signedMatrix code.n g = ρ) :
    (singleBlockPlan code c p).ValidFor ρ := by
  obtain ⟨hherm, hinv, hcentral⟩ := checked_logical_quantum code h c hc kind i hi p hp
  refine ⟨hherm, hinv, ?_⟩
  intro S hS
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hS
  exact ⟨(checked_parents_quantum code h c hc g hg).1,
    (hstate g hg).1, (hstate g hg).2, (hcentral g hg).symm⟩

/-- Concrete code-to-instrument endpoint. This includes every positive number of new-check
rounds, parent extraction, final-pair decoding, split, and arbitrary entangled inputs in the
declared code space. There are no independent matrix/operator correctness hypotheses. -/
theorem checked_code_measurement (code : CodeBlock) (h : checkCode code = true)
    (c : StabilizerCode) (hc : interpretCode code = some c)
    (kind : FormalRV.PPM.Prog.PKind) (i : Nat) (hi : i < code.k)
    (p : PauliString) (hp : selectedLogical code kind i = some p)
    (ρ : Matrix (Fin (2 ^ code.n)) (Fin (2 ^ code.n)) ℂ) (b : Bool) (preceding : Nat)
    (hstate : ∀ g ∈ c.checks, signedMatrix code.n g * ρ = ρ ∧ ρ * signedMatrix code.n g = ρ) :
    FormalRV.QEC.Semantics.CanonicalSurgery.runRepeatedThenParents
      (List.replicate code.d (c.checks.map (signedMatrix code.n))).flatten
      preceding (signedMatrix code.n p) ρ b =
        projHalf (signedMatrix code.n p) b * ρ * projHalf (signedMatrix code.n p) b := by
  have hv := checked_plan_valid code h c hc kind i hi p hp ρ hstate
  exact FormalRV.QEC.Semantics.CanonicalSurgery.runRepeatedThenParentRounds_eq_source
    _ code.d preceding _ ρ hv.1 hv.2.1 b hv.2.2

#verify_clean opsMat_hermitian
#verify_clean signedMatrix_hermitian
#verify_clean signedMatrix_involution
#verify_clean signedMatrix_commutes
#verify_clean checked_logical_quantum
#verify_clean interpreted_checks
#verify_clean checked_parents_quantum
#verify_clean checked_plan_valid
#verify_clean checked_code_measurement

end FormalRV.Compile.SignedPauliMatrix
