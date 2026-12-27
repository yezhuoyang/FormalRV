import FormalRV.Compile.Code.CodeInterpretation
import FormalRV.Compile.Code.MergedRank
import Mathlib.Data.ZMod.Basic

/-!
# Checked rank and dependency signs of declared stabilizers

The rows below are the actual fixed-width binary X/Z supports of a `CodeBlock`.
An untrusted witness selects a basis from those rows, supplies reconstruction coefficients,
and supplies a dual family. The finite equations imply a Mathlib span-finrank theorem;
neither the claimed rank nor linear independence is an assumption of the certificate.
Signed dependency checking uses full signed Pauli multiplication, including Y phases.
-/

namespace FormalRV.Compile.CodeRankCertificate

open FormalRV.QParamQEC.Syntax
open FormalRV.Framework.PauliSem
open CodeInterpretation
open scoped BigOperators

abbrev BinaryVector (n : Nat) := Fin (2 * n) → ZMod 2

/-- X coordinates precede Z coordinates; Y contributes to both halves. Each site is read
with its own letter, so a mixed row has the right symplectic vector. Signs do not enter a
binary rank. -/
def supportVector (n : Nat) (op : CodeOper) : BinaryVector n := fun j ↦
  match op.letter (j.val % n) with
  | some k => if (if j.val < n then k != .z else k != .x) then 1 else 0
  | none => 0

/-- Every declared generator contributes a row, including redundant generators. -/
def row (code : CodeBlock) (i : Fin code.stabs.length) : BinaryVector code.n :=
  supportVector code.n code.stabs[i]

def stabilizerSpan (code : CodeBlock) : Submodule (ZMod 2) (BinaryVector code.n) :=
  Submodule.span (ZMod 2) (Set.range (row code))

/-- Evaluation against a proposed dual row is an actual linear functional. -/
def dot (d : BinaryVector n) : BinaryVector n →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ j, d j * v j
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Data only: no semantic proof is trusted from the producer. -/
structure Witness (code : CodeBlock) where
  rank : Nat
  basisIndex : Fin rank → Fin code.stabs.length
  dual : Fin rank → BinaryVector code.n
  coefficients : Fin code.stabs.length → Fin rank → ZMod 2

variable {code : CodeBlock}

def Witness.basis (w : Witness code) (i : Fin w.rank) : BinaryVector code.n :=
  row code (w.basisIndex i)

def Witness.Valid (w : Witness code) : Prop :=
  (∀ i j, dot (w.dual i) (w.basis j) = if i = j then 1 else 0) ∧
  (∀ i, ∑ j, w.coefficients i j • w.basis j = row code i)

instance (w : Witness code) : Decidable w.Valid := by
  unfold Witness.Valid
  infer_instance

/-- The checked dual equations rule out every nontrivial linear dependency. -/
theorem Witness.independent (w : Witness code) (h : w.Valid) :
    LinearIndependent (ZMod 2) w.basis := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have hd := congrArg (dot (w.dual i)) ha
  simp only [map_sum, map_smul, map_zero, h.1] at hd
  simpa [smul_eq_mul] using! hd

/-- Reconstruction and basis selection prove equality with the actual declared row span. -/
theorem Witness.span_eq (w : Witness code) (h : w.Valid) :
    stabilizerSpan code = Submodule.span (ZMod 2) (Set.range w.basis) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← h.2 i]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (w.basisIndex i))

/-- A certificate rank is the finrank of the actual CodeBlock stabilizer supports. -/
theorem Witness.finrank (w : Witness code) (h : w.Valid) :
    Module.finrank (ZMod 2) (stabilizerSpan code) = w.rank := by
  rw [w.span_eq h]
  simpa using! finrank_span_eq_card (w.independent h)

/-- Full signed product of exactly the selected declared checks, in declaration order. -/
def selectedProduct (code : CodeBlock) (selected : Fin code.stabs.length → Bool) : PauliString :=
  ((List.finRange code.stabs.length).filter selected).foldl
    (fun acc i ↦ acc.mul (denseOper code.n code.stabs[i])) (PauliString.identity code.n)

/-- No stabilizer dependency produces -I or an imaginary scalar identity. -/
def SignedConsistent (code : CodeBlock) : Prop :=
  ∀ selected, (selectedProduct code selected).ops = List.replicate code.n Pauli.I →
    (selectedProduct code selected).phase = Phase.plus

instance (code : CodeBlock) : Decidable (SignedConsistent code) := by
  unfold SignedConsistent
  infer_instance

/-- All premises are finite checks on the input and the untrusted algebraic witness. -/
def check (code : CodeBlock) (w : Witness code) : Bool :=
  checkCode code && decide w.Valid && decide (w.rank + code.k = code.n) &&
    decide (SignedConsistent code)

/-- A dependent receipt produced only after the actual finite checks succeed. -/
structure Certificate (code : CodeBlock) where
  witness : Witness code
  accepted : check code witness = true

def certify (code : CodeBlock) (w : Witness code) : Option (Certificate code) :=
  if h : check code w = true then some ⟨w, h⟩ else none

/-- Proven premises avoid evaluating an exponential sign check when an encoder supplies its proof. -/
def Certificate.ofProof (w : Witness code) (hc : checkCode code = true) (hw : w.Valid)
    (hr : w.rank + code.k = code.n) (hs : SignedConsistent code) : Certificate code :=
  ⟨w, by simp [check, hc, hw, hr, hs]⟩

theorem Certificate.valid (c : Certificate code) : c.witness.Valid := by
  have h := c.accepted
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- The declared logical count agrees with the actual binary stabilizer rank. -/
theorem Certificate.rank_correct (c : Certificate code) :
    Module.finrank (ZMod 2) (stabilizerSpan code) + code.k = code.n := by
  rw [c.witness.finrank c.valid]
  have h := c.accepted
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem Certificate.logical_count (c : Certificate code) :
    code.n - Module.finrank (ZMod 2) (stabilizerSpan code) = code.k := by
  have h := c.rank_correct
  omega

/-- Dependent signs are checked against signed multiplication, not just commutation. -/
theorem Certificate.signed_consistent (c : Certificate code) : SignedConsistent code := by
  have h := c.accepted
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- A dual separator can certify that a concrete logical target is outside the row span. -/
def separates (w : Witness code) (target dual : BinaryVector code.n) : Bool :=
  decide ((∀ i, dot dual (w.basis i) = 0) ∧ dot dual target ≠ 0)

theorem Witness.not_mem_of_separates (w : Witness code) (hw : w.Valid)
    (target dual : BinaryVector code.n) (h : separates w target dual = true) :
    target ∉ stabilizerSpan code := by
  have hd : (∀ i, dot dual (w.basis i) = 0) ∧ dot dual target ≠ 0 := by
    simpa [separates] using! h
  rw [w.span_eq hw]
  have hle : Submodule.span (ZMod 2) (Set.range w.basis) ≤ (dot dual).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hd.1 i
  exact fun hm ↦ hd.2 (hle hm)

/-- Canonical merge rank, obtained from a checked parent basis and checked logical separator. -/
theorem Certificate.merged_rank (c : Certificate code) (target dual : BinaryVector code.n)
    (h : separates c.witness target dual = true) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (MergedRank.merged (K := ZMod 2) c.witness.basis target))) =
        c.witness.rank + 2 := by
  have hp : target ∉ Submodule.span (ZMod 2) (Set.range c.witness.basis) := by
    rw [← c.witness.span_eq c.valid]
    exact c.witness.not_mem_of_separates c.valid target dual h
  simpa using! MergedRank.merged_rank _ _ (c.witness.independent c.valid) hp

/-- Keeping every declared row in the merge gives the same span as keeping its checked basis. -/
theorem Witness.merged_span_eq (w : Witness code) (hw : w.Valid) (target : BinaryVector code.n) :
    Submodule.span (ZMod 2) (Set.range (MergedRank.merged (K := ZMod 2) (row code) target)) =
      Submodule.span (ZMod 2) (Set.range (MergedRank.merged (K := ZMod 2) w.basis target)) := by
  let mergedBasis := Submodule.span (ZMod 2)
    (Set.range (MergedRank.merged (K := ZMod 2) w.basis target))
  have hle : stabilizerSpan code ≤
      mergedBasis.comap (LinearMap.inl (ZMod 2) (BinaryVector code.n) (ZMod 2)) := by
    rw [w.span_eq hw]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨some (some i), rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | none => exact Submodule.subset_span ⟨none, rfl⟩
    | some i =>
        cases i with
        | none => exact Submodule.subset_span ⟨some none, rfl⟩
        | some i => exact hle (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | none => exact Submodule.subset_span ⟨none, rfl⟩
    | some i =>
        cases i with
        | none => exact Submodule.subset_span ⟨some none, rfl⟩
        | some i => exact Submodule.subset_span ⟨some (some (w.basisIndex i)), rfl⟩

/-- Rank of all actual declared rows, plus connection and bare-ancilla rows. -/
theorem Certificate.merged_declared_rank (c : Certificate code)
    (target dual : BinaryVector code.n) (h : separates c.witness target dual = true) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (MergedRank.merged (K := ZMod 2) (row code) target))) =
        Module.finrank (ZMod 2) (stabilizerSpan code) + 2 := by
  rw [c.witness.merged_span_eq c.valid, c.witness.finrank c.valid]
  exact c.merged_rank target dual h

/-- The exact declared logical count decreases by one when a genuine logical is measured. -/
theorem Certificate.merged_logical_count (c : Certificate code)
    (target dual : BinaryVector code.n) (h : separates c.witness target dual = true) :
    code.n + 1 - Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (MergedRank.merged (K := ZMod 2) (row code) target))) = code.k - 1 := by
  rw [c.merged_declared_rank target dual h]
  have hr := c.rank_correct
  omega

/-- A concrete reconstruction handles identity or stabilizer-product measurement targets. -/
def represents (w : Witness code) (target : BinaryVector code.n)
    (coefficients : Fin w.rank → ZMod 2) : Bool :=
  decide (∑ i, coefficients i • w.basis i = target)

theorem Witness.mem_of_represents (w : Witness code) (hw : w.Valid)
    (target : BinaryVector code.n) (coefficients : Fin w.rank → ZMod 2)
    (h : represents w target coefficients = true) : target ∈ stabilizerSpan code := by
  have heq : ∑ i, coefficients i • w.basis i = target := by simpa [represents] using! h
  rw [w.span_eq hw, ← heq]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- A target already fixed by the parent stabilizers adds only the new ancilla rank. -/
theorem Certificate.merged_stabilizer_rank (c : Certificate code)
    (target : BinaryVector code.n) (coefficients : Fin c.witness.rank → ZMod 2)
    (h : represents c.witness target coefficients = true) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (MergedRank.merged (K := ZMod 2) (row code) target))) =
        Module.finrank (ZMod 2) (stabilizerSpan code) + 1 := by
  rw [c.witness.merged_span_eq c.valid, c.witness.finrank c.valid]
  have hp : target ∈ Submodule.span (ZMod 2) (Set.range c.witness.basis) := by
    rw [← c.witness.span_eq c.valid]
    exact c.witness.mem_of_represents c.valid target coefficients h
  simpa using! MergedRank.merged_rank_of_mem _ _ (c.witness.independent c.valid) hp

/-- Measuring identity or a stabilizer does not consume a logical degree of freedom. -/
theorem Certificate.merged_stabilizer_logical_count (c : Certificate code)
    (target : BinaryVector code.n) (coefficients : Fin c.witness.rank → ZMod 2)
    (h : represents c.witness target coefficients = true) :
    code.n + 1 - Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (MergedRank.merged (K := ZMod 2) (row code) target))) = code.k := by
  rw [c.merged_stabilizer_rank target coefficients h]
  have hr := c.rank_correct
  omega

#verify_clean Witness.independent
#verify_clean Witness.span_eq
#verify_clean Witness.finrank
#verify_clean Certificate.ofProof
#verify_clean Certificate.rank_correct
#verify_clean Certificate.logical_count
#verify_clean Certificate.signed_consistent
#verify_clean Witness.not_mem_of_separates
#verify_clean Certificate.merged_rank
#verify_clean Witness.merged_span_eq
#verify_clean Certificate.merged_declared_rank
#verify_clean Certificate.merged_logical_count
#verify_clean Witness.mem_of_represents
#verify_clean Certificate.merged_stabilizer_rank
#verify_clean Certificate.merged_stabilizer_logical_count

end FormalRV.Compile.CodeRankCertificate
