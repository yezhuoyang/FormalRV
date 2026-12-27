import FormalRV.QParamQEC.Syntax
import FormalRV.Compile.Code.CanonicalStabilizer
import FormalRV.PauliRotation.Semantics.Core

/-!
# Signed Pauli interpretation of a QEC code declaration

This module interprets the actual QEC code declaration's signed rows as signed Pauli operators
(`signedCodeOper`, `interpretCode`): the row's sign becomes the operator's phase and each written letter its
site. Duplicate and out-of-range supports are rejected. Selected logical indices are not replaced by
logical zero (`selectedLogical`). Logical Y is `i X̄ Z̄` (`logicalY`), with multiplication phases retained at
overlaps. A declared `logX`/`logZ` row is read as written, since a general code's representative need not be
a uniform X or Z word, and only the symplectic table decides whether it is a basis.

The checker `checkCode` certifies widths, commuting stabilizers, centralizing logical representatives and
their complete logical X/Z symplectic commutation table (`checkCode_sound`, `checkCode_basis`,
`checked_symplectic`, `checked_logical`, `checked_merged_valid`). It does not certify stabilizer rank,
distance, completeness of the logical basis, or a nonzero codespace. Examples check the Steane, LP2,
five-qubit and `yyCode` declarations and refuse malformed ones. The matrix adapter at the end
(`matrixCodeOper`, `logicalMatrix`, `resolvedParents`) reads the same integer supports and accepts an
explicit virtual-wire placement, without geometric assumptions.
-/

namespace FormalRV.Compile.CodeInterpretation

open FormalRV.QParamQEC.Syntax
open FormalRV.Framework.PauliSem
open FormalRV.Framework.PPMUpdate
open FormalRV.QEC (StabilizerCode)
open FormalRV.PPM.Prog (PKind)

def kindPauli : PKind → Pauli
  | .x => .X
  | .y => .Y
  | .z => .Z

def supportValid (n : Nat) (op : CodeOper) : Bool :=
  decide op.support.Nodup && op.support.all (fun i ↦ decide (i < n))

/-- The written row as a dense signed word: its sign is the phase and each site carries its
own letter. Global phases from products enter later through the existing signed Pauli
multiplication, rather than an overlap-blind union of supports. -/
def denseOper (n : Nat) (op : CodeOper) : PauliString :=
  ⟨if op.negative then .minus else .plus,
    (List.range n).map fun i ↦ match op.letter i with | some k => kindPauli k | none => .I⟩

def signedCodeOper (n : Nat) (op : CodeOper) : Option PauliString :=
  if supportValid n op then some (denseOper n op) else none

/-- A written row is real: its phase is its sign. -/
theorem denseOper_real (n : Nat) (op : CodeOper) :
    (denseOper n op).phase = .plus ∨ (denseOper n op).phase = .minus := by
  cases op.negative <;> simp [denseOper]

theorem signedCodeOper_width (n : Nat) (op : CodeOper) (p : PauliString)
    (h : signedCodeOper n op = some p) : p.ops.length = n := by
  unfold signedCodeOper at h
  split at h
  · cases Option.some.inj h
    simp [denseOper]
  · cases h

theorem signedCodeOper_support (n : Nat) (op : CodeOper) (p : PauliString)
    (h : signedCodeOper n op = some p) : op.support.Nodup ∧ ∀ i ∈ op.support, i < n := by
  unfold signedCodeOper at h
  split at h
  next hv => simpa [supportValid, Bool.and_eq_true, List.all_eq_true] using! hv
  · cases h

def interpretCode (code : CodeBlock) : Option StabilizerCode :=
  (code.stabs.mapM (signedCodeOper code.n)).map fun checks ↦ ⟨code.n, checks⟩

theorem interpretCode_width (code : CodeBlock) (c : StabilizerCode)
    (h : interpretCode code = some c) : c.n = code.n := by
  simp only [interpretCode, Option.map_eq_some_iff] at h
  obtain ⟨checks, _, rfl⟩ := h
  rfl

/-- Select a declared basis representative as written, refusing missing indices. The axis
of a representative is its position in the `logX`/`logZ` table, not its physical letters:
a general code's logical Z can be `X[0]Z[1]`. -/
def basisOper (code : CodeBlock) (kind : PKind) (i : Nat) : Option PauliString :=
  let table := if kind = .x then code.logX else code.logZ
  table[i]?.bind fun op ↦ signedCodeOper code.n op

/-- Multiplication by the full scalar `i`, after the existing signed product X̄Z̄. -/
def logicalY (x z : PauliString) : PauliString :=
  let product := x.mul z
  { product with phase := Phase.plus_i.mul product.phase }

def selectedLogical (code : CodeBlock) (kind : PKind) (i : Nat) : Option PauliString :=
  if i < code.k then
    match kind with
    | .x => basisOper code .x i
    | .z => basisOper code .z i
    | .y => (basisOper code .x i).bind fun x ↦
        (basisOper code .z i).map (logicalY x)
  else none

theorem selectedLogical_y (code : CodeBlock) (i : Nat) (hi : i < code.k)
    (x z : PauliString) (hx : basisOper code .x i = some x)
    (hz : basisOper code .z i = some z) :
    selectedLogical code .y i = some (logicalY x z) := by
  simp [selectedLogical, hi, hx, hz]

def logicalValid (code : CodeBlock) (checks : List PauliString) (kind : PKind) (i : Nat) : Bool :=
  match selectedLogical code kind i with
  | none => false
  | some p => decide (p.ops.length = code.n ∧ (p.phase = .plus ∨ p.phase = .minus)) &&
      checks.all (fun s ↦ p.commutes s)

/-- Check the actual signed representatives of two logical addresses. Equal-address X/Z
pairs anticommute; distinct addresses commute in every X/Z combination. Checking only each
address against the stabilizers would accept duplicated logical pairs when `k > 1`. -/
def logicalPairValid (code : CodeBlock) (i j : Nat) : Bool :=
  match selectedLogical code .x i, selectedLogical code .z i,
      selectedLogical code .x j, selectedLogical code .z j with
  | some xi, some zi, some xj, some zj =>
      xi.commutes xj && zi.commutes zj &&
        (xi.commutes zj == decide (i ≠ j)) && (zi.commutes xj == decide (i ≠ j))
  | _, _, _, _ => false

def logicalBasisValid (code : CodeBlock) : Bool :=
  (List.range code.k).all fun i ↦ (List.range code.k).all fun j ↦ logicalPairValid code i j

/-- A structural/code-centralizer check over the interpreted operators. Its limitations are
stated in the module header; in particular it is not a rank or distance certificate. -/
def checkCode (code : CodeBlock) : Bool :=
  match interpretCode code with
  | none => false
  | some c => c.valid && decide (code.logX.length = code.k ∧ code.logZ.length = code.k) &&
      (List.range code.k).all (fun i ↦ [.x, .y, .z].all (fun kind ↦ logicalValid code c.checks kind i)) &&
      logicalBasisValid code

theorem checkCode_sound (code : CodeBlock) (h : checkCode code = true) :
    ∃ c, interpretCode code = some c ∧ c.valid = true ∧
      ∀ i, i < code.k → ∀ kind, logicalValid code c.checks kind i = true := by
  cases hc : interpretCode code with
  | none => simp [checkCode, hc] at h
  | some c =>
      simp only [checkCode, hc, Bool.and_eq_true] at h
      refine ⟨c, rfl, h.1.1.1, ?_⟩
      intro i hi kind
      have hall := List.all_eq_true.mp h.1.2 i (List.mem_range.mpr hi)
      apply List.all_eq_true.mp hall kind
      cases kind <;> simp

theorem checkCode_basis (code : CodeBlock) (h : checkCode code = true) :
    code.logX.length = code.k ∧ code.logZ.length = code.k ∧
      ∀ i, i < code.k → ∀ j, j < code.k → logicalPairValid code i j = true := by
  cases hc : interpretCode code with
  | none => simp [checkCode, hc] at h
  | some c =>
      simp only [checkCode, hc, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨h.1.1.2.1, h.1.1.2.2, ?_⟩
      intro i hi j hj
      exact List.all_eq_true.mp
        (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)

/-- Acceptance yields the complete symplectic table for the actual selected representatives,
including anticommutation at the same index. No independent logical-basis premise is used. -/
theorem checked_symplectic (code : CodeBlock) (h : checkCode code = true)
    (i j : Nat) (hi : i < code.k) (hj : j < code.k)
    (xi zi xj zj : PauliString)
    (hxi : selectedLogical code .x i = some xi) (hzi : selectedLogical code .z i = some zi)
    (hxj : selectedLogical code .x j = some xj) (hzj : selectedLogical code .z j = some zj) :
    xi.commutes xj = true ∧ zi.commutes zj = true ∧
      xi.commutes zj = decide (i ≠ j) ∧ zi.commutes xj = decide (i ≠ j) := by
  have hp := (checkCode_basis code h).2.2 i hi j hj
  simpa [logicalPairValid, hxi, hzi, hxj, hzj, Bool.and_eq_true, and_assoc] using! hp

theorem checked_logical (code : CodeBlock) (h : checkCode code = true)
    (c : StabilizerCode) (hc : interpretCode code = some c) (kind : PKind) (i : Nat)
    (hi : i < code.k) (p : PauliString) (hp : selectedLogical code kind i = some p) :
    c.valid = true ∧ p.ops.length = code.n ∧ ∀ s ∈ c.checks, p.commutes s = true := by
  obtain ⟨c', hc', hv, hl⟩ := checkCode_sound code h
  have heq : c' = c := Option.some.inj (hc'.symm.trans hc)
  subst c'
  have hlogical := hl i hi kind
  have hl' : (p.ops.length = code.n ∧ (p.phase = .plus ∨ p.phase = .minus)) ∧
      ∀ s ∈ c.checks, p.commutes s = true := by
    simpa [logicalValid, hp, Bool.and_eq_true, List.all_eq_true] using! hlogical
  exact ⟨hv, hl'.1.1, hl'.2⟩

theorem checked_logical_real (code : CodeBlock) (h : checkCode code = true)
    (kind : PKind) (i : Nat) (hi : i < code.k) (p : PauliString)
    (hp : selectedLogical code kind i = some p) : p.phase = .plus ∨ p.phase = .minus := by
  obtain ⟨c, _, _, hl⟩ := checkCode_sound code h
  have hlogical := hl i hi kind
  simp only [logicalValid, hp, Bool.and_eq_true, decide_eq_true_eq] at hlogical
  exact hlogical.1.2

/-- The generic signed merged-code validity theorem now starts from actual integer supports
and a checked selected logical address, including Y. Decoded signs are retained explicitly. -/
theorem checked_merged_valid (code : CodeBlock) (h : checkCode code = true)
    (c : StabilizerCode) (hc : interpretCode code = some c) (kind : PKind) (i : Nat)
    (hi : i < code.k) (p : PauliString) (hp : selectedLogical code kind i = some p)
    (connection bare : Bool) :
    (CanonicalStabilizer.mergedOutcome c p connection bare).valid = true := by
  obtain ⟨hv, hw, hcentral⟩ := checked_logical code h c hc kind i hi p hp
  apply CanonicalStabilizer.mergedOutcome_valid c p connection bare hv _ hcentral
  rw [interpretCode_width code c hc]
  exact hw

/-- The actual compiler Steane declaration, including its three-overlap logical pair. -/
def steane : CodeBlock :=
  { name := "Steane", n := 7, k := 1, d := 3
    stabs := [(.uniform .x [3, 4, 5, 6]), (.uniform .x [1, 2, 5, 6]), (.uniform .x [0, 2, 4, 6]),
      (.uniform .z [3, 4, 5, 6]), (.uniform .z [1, 2, 5, 6]), (.uniform .z [0, 2, 4, 6])]
    logX := [(.uniform .x [0, 1, 2])], logZ := [(.uniform .z [0, 1, 2])] }

/-- The actual repaired LP2 declaration, with two distinct selected logicals. -/
def lp2 : CodeBlock :=
  { name := "LP2", n := 6, k := 2, d := 2
    stabs := [(.uniform .x [0, 1, 2, 3]), (.uniform .x [2, 3, 4, 5]),
      (.uniform .z [0, 1, 2, 3]), (.uniform .z [2, 3, 4, 5])]
    logX := [(.uniform .x [0, 1]), (.uniform .x [1, 2, 4])]
    logZ := [(.uniform .z [0, 2, 4]), (.uniform .z [0, 1])] }

theorem steane_checked : checkCode steane = true := by decide
theorem lp2_checked : checkCode lp2 = true := by decide

/-- Three local XZ overlaps contribute `(-i)^3`; the leading `i` makes the result -YYY. -/
theorem steane_logicalY_signed : selectedLogical steane .y 0 =
    some ⟨.minus, [.Y, .Y, .Y, .I, .I, .I, .I]⟩ := by decide

theorem lp2_logical1_selected : selectedLogical lp2 .x 1 =
    some ⟨.plus, [.I, .X, .X, .I, .X, .I]⟩ ∧
    selectedLogical lp2 .x 1 ≠ selectedLogical lp2 .x 0 := by decide

theorem duplicate_support_refused : signedCodeOper 3 (.uniform .x [0, 0]) = none := by decide
theorem out_of_range_refused : signedCodeOper 3 (.uniform .z [3]) = none := by decide
theorem missing_logical_refused : selectedLogical lp2 .z 2 = none := by decide

/-- The previous even-overlap LP2 logical pairs would make `i X̄Z̄` imaginary, and are rejected. -/
theorem old_lp2_pairs_refused : checkCode { lp2 with
    logX := [(.uniform .x [0, 1]), (.uniform .x [4, 5])]
    logZ := [(.uniform .z [0, 1]), (.uniform .z [4, 5])] } = false := by decide

/-- Both individual pairs remain real, centralizing logical operators, but the duplicated
second pair has the wrong cross-logical commutation table. -/
def duplicatedLP2 : CodeBlock := { lp2 with
  logX := [(.uniform .x [0, 1]), (.uniform .x [0, 1])]
  logZ := [(.uniform .z [0, 2, 4]), (.uniform .z [0, 2, 4])] }

theorem duplicated_lp2_individual_checks_pass :
    (List.range duplicatedLP2.k).all (fun i ↦ [.x, .y, .z].all (fun kind ↦
      logicalValid duplicatedLP2 (lp2.stabs.map (denseOper lp2.n)) kind i)) = true := by decide

theorem duplicated_lp2_refused : checkCode duplicatedLP2 = false := by decide

theorem commuting_lp2_same_index_refused : checkCode { lp2 with
    logZ := [(.uniform .z [0, 1]), (.uniform .z [0, 1])] } = false := by decide

theorem missing_lp2_vectors_refused :
    checkCode { lp2 with logX := [(.uniform .x [0, 1])] } = false ∧
    checkCode { lp2 with logZ := [(.uniform .z [0, 2, 4])] } = false := by decide

/-- The decoded negative connection outcome flips the already-negative logical Y check.
Both branches remain signed stabilizer codes; neither is coerced into a CSS declaration. -/
theorem steane_signed_merged_noncss :
    ∃ c p, interpretCode steane = some c ∧ selectedLogical steane .y 0 = some p ∧
      (CanonicalStabilizer.mergedOutcome c p false false).valid = true ∧
      (CanonicalStabilizer.mergedOutcome c p false false).isCSSShaped = false ∧
      (CanonicalStabilizer.mergedOutcome c p false false).checks[6]?.map PauliString.phase =
        some Phase.minus ∧
      (CanonicalStabilizer.mergedOutcome c p true false).checks[6]?.map PauliString.phase =
        some Phase.plus := by
  exact ⟨⟨7, steane.stabs.map (denseOper 7)⟩,
    ⟨.minus, [.Y, .Y, .Y, .I, .I, .I, .I]⟩, by decide⟩

/-- The [[5,1,3]] code: every generator carries both letters, so no `Hx`/`Hz` pair exists. -/
def fiveQubit : CodeBlock :=
  { name := "FiveQubit", n := 5, k := 1, d := 3
    stabs := [⟨false, [(0, .x), (1, .z), (2, .z), (3, .x)]⟩,
      ⟨false, [(1, .x), (2, .z), (3, .z), (4, .x)]⟩,
      ⟨false, [(0, .x), (2, .x), (3, .z), (4, .z)]⟩,
      ⟨false, [(0, .z), (1, .x), (3, .x), (4, .z)]⟩]
    logX := [.uniform .x [0, 1, 2, 3, 4]], logZ := [.uniform .z [0, 1, 2, 3, 4]] }

theorem five_qubit_checked : checkCode fiveQubit = true := by decide

/-- A code whose only check is `YY` and whose logical Z is the mixed row `X[0]Z[1]`. -/
def yyCode : CodeBlock :=
  { name := "YY", n := 2, k := 1, d := 1
    stabs := [⟨false, [(0, .y), (1, .y)]⟩]
    logX := [.uniform .x [0, 1]], logZ := [⟨false, [(0, .x), (1, .z)]⟩] }

theorem yy_checked : checkCode yyCode = true := by decide

/-- A negative row interprets to the negative operator: the sign is not dropped. -/
theorem negative_row_signed :
    signedCodeOper 2 ⟨true, [(0, .y), (1, .y)]⟩ = some ⟨.minus, [.Y, .Y]⟩ := by decide

/-- Signs do not change well-formedness; a mixed anticommuting pair is refused. -/
theorem negative_five_qubit_checked :
    checkCode { fiveQubit with stabs :=
      ⟨true, [(0, .x), (1, .z), (2, .z), (3, .x)]⟩ :: fiveQubit.stabs.tail } = true := by decide

theorem anticommuting_mixed_refused :
    checkCode { fiveQubit with stabs :=
      [⟨false, [(0, .x), (1, .z), (2, .z), (3, .x)]⟩, .uniform .z [0]] } = false := by decide

/-- A representative on the wrong axis is refused by the symplectic table, not by its letters. -/
theorem wrong_axis_logical_refused :
    checkCode { steane with logX := [.uniform .z [0, 1, 2]] } = false := by decide

/-- Every physical qubit of the block has a distinct in-range virtual address. This includes
qubits absent from a particular logical support, so checks share one consistent block embedding. -/
def placementValid (width n : Nat) (place : Nat → Nat) : Bool :=
  decide ((List.range n).map place).Nodup &&
    (List.range n).all (fun i ↦ decide (place i < width))

/-- The actual sites, placed on virtual wires, each with its own written letter, in the
existing matrix interpreter's sparse Pauli representation. No representative is inferred
from the code-family name. -/
def physicalAxis (place : Nat → Nat) (op : CodeOper) : FormalRV.PPM.Prog.PauliProduct :=
  op.sites.map fun site ↦ ⟨place site.1, site.2⟩

/-- The signed row as a matrix: a negative row is the negated Pauli product. -/
noncomputable def matrixCodeOper (width n : Nat) (place : Nat → Nat) (op : CodeOper) :
    Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :=
  if supportValid n op && placementValid width n place then
    some (if op.negative then -FormalRV.PauliRotation.axisMat width (physicalAxis place op)
      else FormalRV.PauliRotation.axisMat width (physicalAxis place op))
  else none

theorem matrixCodeOper_involution (width n : Nat) (place : Nat → Nat) (op : CodeOper)
    (P : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (h : matrixCodeOper width n place op = some P) : P * P = 1 := by
  unfold matrixCodeOper at h
  split at h
  · cases Option.some.inj h
    split
    · rw [neg_mul_neg]
      exact FormalRV.PauliRotation.axisMat_mul_self width (physicalAxis place op)
    · exact FormalRV.PauliRotation.axisMat_mul_self width (physicalAxis place op)
  · cases h

noncomputable def basisMatrix (width : Nat) (place : Nat → Nat) (code : CodeBlock)
    (kind : PKind) (i : Nat) : Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :=
  let table := if kind = .x then code.logX else code.logZ
  table[i]?.bind fun op ↦ matrixCodeOper width code.n place op

/-- A concrete matrix interpretation of the actual selected code logical. For Y, multiplying
the two complete matrices as `i X̄ Z̄` automatically includes every overlap phase. -/
noncomputable def logicalMatrix (width : Nat) (place : Nat → Nat) (code : CodeBlock)
    (kind : PKind) (i : Nat) : Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :=
  if i < code.k then
    match kind with
    | .x => basisMatrix width place code .x i
    | .z => basisMatrix width place code .z i
    | .y => (basisMatrix width place code .x i).bind fun X ↦
        (basisMatrix width place code .z i).map fun Z ↦ Complex.I • (X * Z)
  else none

theorem logicalMatrix_y (width : Nat) (place : Nat → Nat) (code : CodeBlock)
    (i : Nat) (hi : i < code.k)
    (X Z : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)
    (hx : basisMatrix width place code .x i = some X)
    (hz : basisMatrix width place code .z i = some Z) :
    logicalMatrix width place code .y i = some (Complex.I • (X * Z)) := by
  simp [logicalMatrix, hi, hx, hz]

/-- Partial concrete counterpart of `OperatorModel.factor`. The tuple is exactly the checked
ground address `(family, block, selectedLogical, kind)`; invalid declarations or placements
return `none`, rather than an invented identity or zero operator. -/
noncomputable def factorMatrix (width : Nat) (place : (String × Nat) → Nat → Nat)
    (code : CodeBlock) (factor : String × Nat × Nat × PKind) :
    Option (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) :=
  logicalMatrix width (place (factor.1, factor.2.1)) code factor.2.2.2 factor.2.2.1

/-- Partial concrete counterpart of `OperatorModel.parentChecks`, reading every declared
stabilizer support under the very same virtual placement as the logical factors. -/
noncomputable def parentMatrices (width : Nat) (place : (String × Nat) → Nat → Nat)
    (code : CodeBlock) (address : String × Nat) :
    Option (List (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ)) :=
  code.stabs.mapM (matrixCodeOper width code.n (place address))

/-- Recover a concrete factor only with evidence that its support/address interpretation
succeeded. There is no arbitrary fallback on unsupported or malformed input. -/
noncomputable def resolvedFactor (width : Nat) (place : (String × Nat) → Nat → Nat)
    (code : CodeBlock) (factor : String × Nat × Nat × PKind)
    (h : ∃ P, factorMatrix width place code factor = some P) :
    Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ := Classical.choose h

theorem resolvedFactor_spec (width : Nat) (place : (String × Nat) → Nat → Nat)
    (code : CodeBlock) (factor : String × Nat × Nat × PKind)
    (h : ∃ P, factorMatrix width place code factor = some P) :
    factorMatrix width place code factor = some (resolvedFactor width place code factor h) :=
  Classical.choose_spec h

noncomputable def resolvedParents (width : Nat) (place : (String × Nat) → Nat → Nat)
    (code : CodeBlock) (address : String × Nat)
    (h : ∃ ps, parentMatrices width place code address = some ps) :
    List (Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ) := Classical.choose h

theorem resolvedParents_spec (width : Nat) (place : (String × Nat) → Nat → Nat)
    (code : CodeBlock) (address : String × Nat)
    (h : ∃ ps, parentMatrices width place code address = some ps) :
    parentMatrices width place code address = some (resolvedParents width place code address h) :=
  Classical.choose_spec h

#verify_clean signedCodeOper_width
#verify_clean signedCodeOper_support
#verify_clean checkCode_sound
#verify_clean checkCode_basis
#verify_clean checked_symplectic
#verify_clean duplicated_lp2_individual_checks_pass
#verify_clean duplicated_lp2_refused
#verify_clean commuting_lp2_same_index_refused
#verify_clean missing_lp2_vectors_refused
#verify_clean checked_logical
#verify_clean checked_logical_real
#verify_clean checked_merged_valid
#verify_clean steane_logicalY_signed
#verify_clean lp2_logical1_selected
#verify_clean steane_signed_merged_noncss
#verify_clean matrixCodeOper_involution
#verify_clean logicalMatrix_y
#verify_clean resolvedFactor_spec
#verify_clean resolvedParents_spec

end FormalRV.Compile.CodeInterpretation
