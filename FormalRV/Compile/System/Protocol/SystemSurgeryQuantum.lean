import FormalRV.Compile.System.Protocol.SystemSurgery

/-!
# Ideal check-ancilla instrument of a retained surgery word

This module shows that the exact ordered signed word read from a system check determines its ideal
check-ancilla instrument. `wordUnitary` interprets each primitive word matrix with the existing
`controlledCheck` or `targetParity` matrix, in execution order (`wordUnitary_eq`), and `wordBranch`
retains reset, the actual H `preparation`, the measurement basis (`readout`) and discarding the fresh
check ancilla. `wordBranch_eq_extractCheck`, `checkBranch_eq_extractCheck` and `checkBranch_eq`
identify the branch of a recognized check with the canonical measurement instrument, and
`checksBranch` with `checksBranch_eq` composes a sequence of checks.

## Scope

This is a matrix interpretation of the recognizer's retained word. It does not establish an
address-permutation correspondence with an independent Boolean `SysOp` gate semantics, or a physical
reset/routing/decoder implementation. Adjoining a surgery carrier to a signed Pauli list is not
silently identified with the canonical surgery tensor coordinate. The resource and source-spine
certificates remain separate premises on the same actual trace.
-/

namespace FormalRV.Compile.SystemSurgeryQuantum

open Matrix FormalRV.PauliRotation
open FormalRV.Framework.PauliSem
open FormalRV.QEC.Circuit (MeasBasis)
open FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.SystemSurgery FormalRV.Compile.SystemControlled
open FormalRV.Compile.SignedPauliMatrix FormalRV.Compile.PauliWordMatrix
open scoped Kronecker

abbrev Density (width : Nat) := Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ

/-- Apply every recognized primitive, retaining chronological order and signed phase atoms. -/
noncomputable def wordUnitary (width : Nat) (basis : MeasBasis) (word : List PauliString) :
    Matrix (Fin (2 ^ width) × Fin 2) (Fin (2 ^ width) × Fin 2) ℂ :=
  chronologicalProduct ((word.map (signedMatrix width)).map
    (match basis with | .x => controlledCheck | .z => targetParity))

/-- A fresh zero reset followed by the actual H only in the X-check pattern. -/
noncomputable def preparation : MeasBasis → Matrix (Fin 2) (Fin 2) ℂ
  | .x => hMat * projHalf Z1 false * hMat.conjTranspose
  | .z => projHalf Z1 false

noncomputable def readout : MeasBasis → Bool → Matrix (Fin 2) (Fin 2) ℂ
  | .x, b => projHalf X1 b
  | .z, b => projHalf Z1 b

/-- The ideal branch of the actual primitive word, before any word-product simplification. -/
noncomputable def wordBranch (width : Nat) (basis : MeasBasis) (word : List PauliString)
    (ρ : Density width) (b : Bool) : Density width :=
  discardAncilla ((1 ⊗ₖ readout basis b) *
    (wordUnitary width basis word * (ρ ⊗ₖ preparation basis) *
      (wordUnitary width basis word).conjTranspose) * (1 ⊗ₖ readout basis b))

/-- The signed multiplication and matrix multiplication agree in exact execution order. -/
theorem wordUnitary_eq (width : Nat) (basis : MeasBasis) (word : List PauliString)
    (hwidth : ∀ p ∈ word, p.ops.length = width) :
    wordUnitary width basis word =
      (match basis with | .x => controlledCheck | .z => targetParity)
        (signedMatrix width (word.foldl (fun (acc next : PauliString) => next.mul acc)
          (PauliString.identity width))) := by
  have hword := signedMatrix_chronological_word width word hwidth
  cases basis with
  | x =>
      change chronologicalProduct ((word.map (signedMatrix width)).map controlledCheck) = _
      rw [controlled_chronologicalProduct]
      exact congrArg controlledCheck hword.symm
  | z =>
      change chronologicalProduct ((word.map (signedMatrix width)).map targetParity) = _
      rw [targetParity_chronologicalProduct]
      exact congrArg targetParity hword.symm

/-- Both actual CSS check orientations have the same full canonical measurement branch. -/
theorem wordBranch_eq_extractCheck (width : Nat) (basis : MeasBasis)
    (word : List PauliString) (p : PauliString)
    (hwidth : ∀ q ∈ word, q.ops.length = width)
    (hword : word.foldl (fun acc next => next.mul acc) (PauliString.identity width) = p)
    (hreal : p.phase = .plus ∨ p.phase = .minus) (ρ : Density width) (b : Bool) :
    wordBranch width basis word ρ b = extractCheck (signedMatrix width p) ρ b := by
  have hunit := wordUnitary_eq width basis word hwidth
  rw [hword] at hunit
  cases basis with
  | x =>
      simp only [wordBranch, hunit, preparation, readout, reset_hadamard_plus, extractCheck]
  | z =>
      simp only [wordBranch, hunit, preparation, readout]
      change extractParity (signedMatrix width p) ρ b = _
      exact extractParity_eq_extractCheck _ _ (signedMatrix_hermitian width p hreal) b

/-- Successful target decoding cannot silently place a primitive outside its Pauli word. -/
theorem targetIndex_bound (n : Nat) (layout : Layout) (withSurgery : Bool)
    (site : Key) (index : Nat) (accepted : targetIndex n layout withSurgery site = some index) :
    index < n + if withSurgery then 1 else 0 := by
  rcases site with ⟨reg, i⟩
  cases withSurgery <;> cases reg <;> simp only [targetIndex, Bool.false_eq_true,
    false_and, true_and, ite_false, ite_true] at accepted ⊢
  all_goals first
    | contradiction
    | (split at accepted <;> simp_all <;> omega)

/-- Successful atom decoding always produces the complete declared target width. -/
theorem atomPauli_width (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check)
    (atom : Atom) (p : PauliString)
    (accepted : atomPauli n layout withSurgery check atom = some p) :
    p.ops.length = n + if withSurgery then 1 else 0 := by
  cases atom with
  | phase control =>
      simp only [atomPauli] at accepted
      split at accepted
      · cases Option.some.inj accepted
        simp
      · contradiction
  | controlled gate control target =>
      cases hb : check.basis with
      | x =>
          simp only [atomPauli, hb] at accepted
          split at accepted
          · contradiction
          · obtain ⟨index, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
            split at accepted <;> simp_all [singlePauli] <;> (rw [← accepted]; simp)
      | z =>
          simp only [atomPauli, hb] at accepted
          split at accepted
          · contradiction
          · obtain ⟨index, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
            cases Option.some.inj accepted
            simp [singlePauli]

private theorem mapM_width {α : Type*} (f : α → Option PauliString)
    (width : Nat) (hf : ∀ a p, f a = some p → p.ops.length = width)
    (atoms : List α) (word : List PauliString) (accepted : atoms.mapM f = some word) :
    ∀ p ∈ word, p.ops.length = width := by
  induction atoms generalizing word with
  | nil =>
      simp only [List.mapM_nil, pure] at accepted
      cases Option.some.inj accepted
      simp
  | cons atom atoms ih =>
      simp only [List.mapM_cons] at accepted
      obtain ⟨head, hh, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨tail, ht, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj accepted
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hf atom _ hh
      · exact ih tail ht p hp

/-- No missing width hypothesis is delegated to concrete fixtures. -/
theorem check_word_width (check : Check) (n : Nat) (layout : Layout) (withSurgery : Bool)
    (word : List PauliString) (accepted : check.word n layout withSurgery = some word) :
    ∀ p ∈ word, p.ops.length = n + if withSurgery then 1 else 0 :=
  mapM_width _ _ (atomPauli_width n layout withSurgery check) check.atoms word accepted

/-- Failure to read any actual atom remains failure of the ideal matrix branch. Freshness
comes from the enclosing recognized reset spine and the resource certificate. -/
noncomputable def checkBranch (check : Check) (n : Nat) (layout : Layout)
    (withSurgery : Bool) (ρ : Density (n + if withSurgery then 1 else 0)) (b : Bool) :
    Option (Density (n + if withSurgery then 1 else 0)) :=
  (check.word n layout withSurgery).map fun word =>
    wordBranch (n + if withSurgery then 1 else 0) check.basis word ρ b

/-- A recognized source observable identifies the full branch of the actual retained word. -/
theorem checkBranch_eq_extractCheck (check : Check) (n : Nat) (layout : Layout)
    (withSurgery : Bool) (p : PauliString)
    (accepted : check.observable n layout withSurgery = some p)
    (hreal : p.phase = .plus ∨ p.phase = .minus)
    (ρ : Density (n + if withSurgery then 1 else 0)) (b : Bool) :
    checkBranch check n layout withSurgery ρ b =
      some (extractCheck (signedMatrix (n + if withSurgery then 1 else 0) p) ρ b) := by
  unfold Check.observable at accepted
  cases hw : check.word n layout withSurgery with
  | none => simp [hw] at accepted
  | some word =>
      have hword := Option.some.inj (by simpa only [hw, Option.map_some] using! accepted)
      simp only [checkBranch, hw, Option.map_some]
      refine congrArg some ?_
      exact wordBranch_eq_extractCheck _ _ word p
        (check_word_width check n layout withSurgery word hw) hword hreal ρ b

/-- This is the density-matrix projector instrument, including disturbance and branch weight,
not only a statement about the measured observable. -/
theorem checkBranch_eq (check : Check) (n : Nat) (layout : Layout) (withSurgery : Bool)
    (p : PauliString) (accepted : check.observable n layout withSurgery = some p)
    (hreal : p.phase = .plus ∨ p.phase = .minus)
    (ρ : Density (n + if withSurgery then 1 else 0)) (b : Bool) :
    checkBranch check n layout withSurgery ρ b =
      some (projHalf (signedMatrix (n + if withSurgery then 1 else 0) p) b * ρ *
        projHalf (signedMatrix (n + if withSurgery then 1 else 0) p) b) := by
  rw [checkBranch_eq_extractCheck check n layout withSurgery p accepted hreal]
  rw [extractCheck_eq _ _ (signedMatrix_hermitian _ p hreal)]

/-- A sequence retains exactly one outcome per actual check; mismatched lists fail closed. -/
noncomputable def checksBranch (n : Nat) (layout : Layout) (withSurgery : Bool) :
    List Check → List Bool → Density (n + if withSurgery then 1 else 0) →
      Option (Density (n + if withSurgery then 1 else 0))
  | [], [], ρ => some ρ
  | check :: checks, b :: outcomes, ρ => do
      let next ← checkBranch check n layout withSurgery ρ b
      checksBranch n layout withSurgery checks outcomes next
  | _, _, _ => none

/-- Exact list alignment composes the existing canonical instruments in execution order. -/
theorem checksBranch_eq (n : Nat) (layout : Layout) (withSurgery : Bool)
    (checks : List Check) (observables : List PauliString) (outcomes : List Bool)
    (accepted : List.Forall₂ (fun check p =>
      check.observable n layout withSurgery = some p ∧
        (p.phase = .plus ∨ p.phase = .minus)) checks observables)
    (hlength : outcomes.length = checks.length)
    (ρ : Density (n + if withSurgery then 1 else 0)) :
    checksBranch n layout withSurgery checks outcomes ρ =
      some ((observables.zip outcomes).foldl (fun state pb =>
        extractCheck (signedMatrix (n + if withSurgery then 1 else 0) pb.1) state pb.2) ρ) := by
  induction accepted generalizing outcomes ρ with
  | nil =>
      have hout : outcomes = [] := List.length_eq_zero_iff.mp hlength
      subst outcomes
      rfl
  | @cons check p checks ps head tail ih =>
      cases outcomes with
      | nil => simp at hlength
      | cons b outcomes =>
          simp only [checksBranch, checkBranch_eq_extractCheck check n layout withSurgery p
            head.1 head.2, List.zip_cons_cons, List.foldl_cons]
          exact ih outcomes (by simpa using! hlength) _

#verify_clean wordUnitary_eq
#verify_clean wordBranch_eq_extractCheck
#verify_clean targetIndex_bound
#verify_clean atomPauli_width
#verify_clean check_word_width
#verify_clean checkBranch_eq_extractCheck
#verify_clean checkBranch_eq
#verify_clean checksBranch_eq

end FormalRV.Compile.SystemSurgeryQuantum
