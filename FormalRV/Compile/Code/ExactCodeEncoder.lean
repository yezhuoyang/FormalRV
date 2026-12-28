import FormalRV.Compile.Code.EncodingIsometry
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Exact arithmetic certificates for code encoders

This module gives an exact arithmetic certificate for a concrete code encoder. Gaussian-integer
tensor matrices (`exactPauli`, `exactSigned`) read the same signed Pauli supports as the quantum
semantics (`exactPauli_correct`, `exactSigned_correct`). A finite orbit table (`Witness`) is checked
for injectivity, stabilizer action and every logical X/Y/Z action (`Witness.check`). An accepted
table yields a `Certificate`, which constructs an isometry and proves these actions over complex
matrices (`Certificate.isometry`, `Certificate.stabilizer`, `Certificate.logical`); no matrix law is
a trusted input.
-/

namespace FormalRV.Compile.ExactCodeEncoder

open FormalRV.Framework.PauliSem
open FormalRV.Compile.CodeInterpretation
open FormalRV.Compile.SignedPauliMatrix
open FormalRV.Compile.EncodingIsometry
open FormalRV.QParamQEC.Syntax
open scoped BigOperators

local notation "GI" => GaussianInt

def exactPauli : FormalRV.BQCode.Pauli → Matrix (Fin 2) (Fin 2) GI
  | .I => 1
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -⟨0, 1⟩; ⟨0, 1⟩, 0]
  | .Z => !![1, 0; 0, -1]

theorem exactPauli_correct (p : FormalRV.BQCode.Pauli) :
    (exactPauli p).map GaussianInt.toComplex = p.toMatrix := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [exactPauli, FormalRV.BQCode.Pauli.toMatrix, Matrix.map_apply,
      GaussianInt.toComplex, Zsqrtd.lift]

def exactOps : (n : Nat) → (Nat → FormalRV.BQCode.Pauli) →
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) GI
  | 0, _ => 1
  | n + 1, f =>
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·) (exactOps n (fun i ↦ f (i + 1))) (exactPauli (f 0)))

set_option backward.isDefEq.respectTransparency false in
theorem exactOps_correct (n : Nat) (f : Nat → FormalRV.BQCode.Pauli) :
    (exactOps n f).map GaussianInt.toComplex = FormalRV.PauliRotation.opsMat n f := by
  induction n generalizing f with
  | zero => simp [exactOps, FormalRV.PauliRotation.opsMat]
  | succ n ih =>
      ext i j
      simp only [exactOps, FormalRV.PauliRotation.opsMat, Matrix.map_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, map_mul]
      exact congrArg₂ (· * ·) (congrFun (congrFun (ih _) _) _)
        (congrFun (congrFun (exactPauli_correct _) _) _)

def exactPhase : Phase → GI
  | .plus => 1
  | .minus => -1
  | .plus_i => ⟨0, 1⟩
  | .minus_i => -⟨0, 1⟩

theorem exactPhase_correct (phase : Phase) :
    GaussianInt.toComplex (exactPhase phase) = phaseScalar phase := by
  cases phase <;> simp [exactPhase, phaseScalar, GaussianInt.toComplex, Zsqrtd.lift]

def exactSigned (n : Nat) (p : PauliString) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) GI :=
  fun i j ↦ exactPhase p.phase * exactOps n (fun q ↦ pauliBQ (pauliAt p q)) i j

theorem exactSigned_correct (n : Nat) (p : PauliString) :
    (exactSigned n p).map GaussianInt.toComplex = signedMatrix n p := by
  ext i j
  simp only [exactSigned, Matrix.map_apply, map_mul, exactPhase_correct,
    signedMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [← exactOps_correct]
  rfl

variable {S L P : Type*} [Fintype S] [Fintype L] [Fintype P]
  [DecidableEq S] [DecidableEq L] [DecidableEq P]

def exactOrbit (address : S × L → P) : Matrix P L GI :=
  ∑ s, fun p l ↦ if p = address (s, l) then 1 else 0

set_option backward.isDefEq.respectTransparency false in
omit [Fintype L] [Fintype P] [DecidableEq S] [DecidableEq L] in
theorem exactOrbit_correct (address : S × L → P) :
    (exactOrbit address).map GaussianInt.toComplex = orbitSum address := by
  ext p l
  simp [exactOrbit, orbitSum, slice, Matrix.map_apply, Matrix.sum_apply]

/-- Apply a physical matrix to orbit columns without iterating over the whole input Hilbert
basis. -/
def physicalOrbit (physical : Matrix P P GI) (address : S × L → P) : Matrix P L GI :=
  fun p l ↦ ∑ s, physical p (address (s, l))

/-- Apply a logical matrix to orbit columns by enumerating only orbit and logical indices. -/
def orbitLogical (address : S × L → P) (logical : Matrix L L GI) : Matrix P L GI :=
  fun p l ↦ ∑ s, ∑ j, if p = address (s, j) then logical j l else 0

set_option backward.isDefEq.respectTransparency false in
omit [Fintype L] [DecidableEq S] [DecidableEq L] in
theorem physicalOrbit_correct (physical : Matrix P P GI) (address : S × L → P) :
    physicalOrbit physical address = physical * exactOrbit address := by
  funext p l
  simp only [physicalOrbit, Matrix.mul_apply, exactOrbit, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [mul_ite]

set_option backward.isDefEq.respectTransparency false in
omit [Fintype P] [DecidableEq S] [DecidableEq L] in
theorem orbitLogical_correct (address : S × L → P) (logical : Matrix L L GI) :
    orbitLogical address logical = exactOrbit address * logical := by
  funext p l
  simp only [orbitLogical, Matrix.mul_apply, exactOrbit, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

omit [DecidableEq S] [DecidableEq L] in
/-- A decidable exact-arithmetic equality implies the complex encoder intertwiner. -/
theorem exact_intertwines (address : S × L → P) (physical : Matrix P P GI)
    (logical : Matrix L L GI)
    (h : physical * exactOrbit address = exactOrbit address * logical) :
    physical.map GaussianInt.toComplex * encoder address =
      encoder address * logical.map GaussianInt.toComplex := by
  have hc := congrArg (Matrix.map · GaussianInt.toComplex) h
  simp only [Matrix.map_mul, exactOrbit_correct] at hc
  simpa only [encoder, Matrix.mul_smul, Matrix.smul_mul] using
    congrArg (fun M ↦ normalization S • M) hc

/-- The unencoded logical Pauli at its declared logical index. -/
def logicalWord (k : Nat) (kind : FormalRV.PPM.Prog.PKind) (index : Nat) : PauliString :=
  ⟨.plus, (List.range k).map fun q ↦ if q = index then kindPauli kind else .I⟩

/-- A producer supplies a finite classical address table, never a quantum matrix proof. -/
structure Witness (code : CodeBlock) where
  orbitCount : Nat
  address : Fin orbitCount × Fin (2 ^ code.k) → Fin (2 ^ code.n)

variable {code : CodeBlock}

def Witness.Valid (w : Witness code) : Prop :=
  0 < w.orbitCount ∧ Function.Injective w.address ∧
  (∀ op ∈ code.stabs,
    exactSigned code.n (denseOper code.n op) * exactOrbit w.address = exactOrbit w.address) ∧
  (∀ i : Fin code.k, ∀ kind : FormalRV.PPM.Prog.PKind,
    ∃ p, selectedLogical code kind i = some p ∧
      exactSigned code.n p * exactOrbit w.address =
        exactOrbit w.address * exactSigned code.k (logicalWord code.k kind i))

def Witness.check (w : Witness code) : Bool :=
  checkCode code && decide (0 < w.orbitCount ∧ Function.Injective w.address) &&
    code.stabs.all (fun op ↦ decide
      (physicalOrbit (exactSigned code.n (denseOper code.n op)) w.address =
      exactOrbit w.address)) &&
    (List.range code.k).all (fun i ↦ [.x, .y, .z].all fun kind ↦
      match selectedLogical code kind i with
      | none => false
      | some p => decide (physicalOrbit (exactSigned code.n p) w.address =
          orbitLogical w.address (exactSigned code.k (logicalWord code.k kind i))))

structure Certificate (code : CodeBlock) where
  witness : Witness code
  accepted : witness.check = true

theorem Certificate.valid (c : Certificate code) : c.witness.Valid := by
  have h := c.accepted
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1.2.1, h.1.1.2.2, ?_, ?_⟩
  · intro op hop
    simpa only [physicalOrbit_correct] using h.1.2 op hop
  · intro i kind
    have hk := h.2 i (List.mem_range.mpr i.isLt) kind (by cases kind <;> simp)
    cases hp : selectedLogical code kind i with
    | none => simp [hp] at hk
    | some p => exact ⟨p, rfl, by
        simpa [hp, physicalOrbit_correct, orbitLogical_correct] using hk⟩

noncomputable def Certificate.matrix (c : Certificate code) := encoder c.witness.address

theorem Certificate.isometry (c : Certificate code) : c.matrix.conjTranspose * c.matrix = 1 := by
  have : Nonempty (Fin c.witness.orbitCount) := ⟨⟨0, c.valid.1⟩⟩
  exact encoder_isometry c.witness.address c.valid.2.1

theorem Certificate.stabilizer (c : Certificate code) (op : CodeOper) (hop : op ∈ code.stabs) :
    signedMatrix code.n (denseOper code.n op) * c.matrix = c.matrix := by
  have h := c.valid.2.2.1 op hop
  have h' : exactSigned code.n (denseOper code.n op) * exactOrbit c.witness.address =
      exactOrbit c.witness.address * (1 : Matrix (Fin (2 ^ code.k)) (Fin (2 ^ code.k)) GI) := by
        simpa using h
  simpa [Certificate.matrix, exactSigned_correct] using
    exact_intertwines c.witness.address _ _ h'

theorem Certificate.logical (c : Certificate code) (kind : FormalRV.PPM.Prog.PKind)
    (i : Fin code.k) (p : PauliString) (hp : selectedLogical code kind i = some p) :
    signedMatrix code.n p * c.matrix =
      c.matrix * signedMatrix code.k (logicalWord code.k kind i) := by
  obtain ⟨p', hp', h⟩ := c.valid.2.2.2 i kind
  have heq : p' = p := Option.some.inj (hp'.symm.trans hp)
  subst p'
  simpa [Certificate.matrix, exactSigned_correct] using
    exact_intertwines c.witness.address _ _ h

#verify_clean exactPauli_correct
#verify_clean exactOps_correct
#verify_clean exactPhase_correct
#verify_clean exactSigned_correct
#verify_clean exactOrbit_correct
#verify_clean physicalOrbit_correct
#verify_clean orbitLogical_correct
#verify_clean exact_intertwines
#verify_clean Certificate.valid
#verify_clean Certificate.isometry
#verify_clean Certificate.stabilizer
#verify_clean Certificate.logical

end FormalRV.Compile.ExactCodeEncoder
