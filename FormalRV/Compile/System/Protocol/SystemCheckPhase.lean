import FormalRV.Compile.System.Protocol.SystemCheckPrimitive
import FormalRV.Compile.System.Protocol.SystemPhasePrimitive

/-!
Read both actual operands of retained controlled-X/Y/Z atoms, and the actual wire of each
phase-Z atom, into the existing normalized rotation dictionary. The independent `Check.word`
reader still verifies basis and orientation. Their agreement identifies the entire ordered
primitive matrix product and the existing full check branch, with no new channel interpreter.

The dictionary is an explicit virtual primitive refinement contract. Reset/H preparation,
readout, routing and decoder implementations remain separate contracts on the same trace.
These mathematical rotation expressions do not add resource charges to emitted system calls.
-/

namespace FormalRV.Compile.SystemCheckPhase

open Matrix FormalRV.PauliRotation
open FormalRV.Framework.PauliSem
open FormalRV.PPM.Prog (PKind)
open FormalRV.Compile.SystemSurgery FormalRV.Compile.SystemSurgeryQuantum
open FormalRV.Compile.SystemSurgeryTensor FormalRV.Compile.SystemPhasePrimitive
open FormalRV.Compile.SystemCheckPrimitive (AddressValid localWire target_ne_check)
open FormalRV.Compile.SystemControlled FormalRV.Compile.SignedPauliMatrix
open FormalRV.Compile.CodeInterpretation
open FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker

inductive Resolved where
  | controlled (control target : Nat) (kind : PKind)
  | phase (control : Nat)
  deriving DecidableEq

def gateKind : Nat → Option PKind
  | 0 => some .x
  | 1 => some .z
  | 2 => some .y
  | _ => none

/-- Local coordinates are computed independently for both actual operands. -/
def resolveAtom (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check) :
    Atom → Option Resolved
  | .controlled gate control target => do
      let kind ← gateKind gate
      let c ← localWire n layout withSurgery check control
      let t ← localWire n layout withSurgery check target
      if c ≠ t ∧ c < (n + if withSurgery then 1 else 0) + 1 ∧
          t < (n + if withSurgery then 1 else 0) + 1 then some (.controlled c t kind) else none
  | .phase control => do
      let c ← localWire n layout withSurgery check control
      if c < (n + if withSurgery then 1 else 0) + 1 then some (.phase c) else none

def resolveWord (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check) :
    Option (List Resolved) :=
  if AddressValid layout withSurgery check then
    check.atoms.mapM (resolveAtom n layout withSurgery check)
  else none

/-- Select only the existing normalized rotation matrices at the decoded actual indices. -/
noncomputable def Resolved.matrix (width : Nat) : Resolved → Density width
  | .controlled c t kind => controlledMatrix width c t kind
  | .phase c => phaseMatrix width c

theorem gateKind_pauli (gate : Nat) :
    (gateKind gate).map kindPauli =
      (match gate with | 0 => some Pauli.X | 1 => some .Z | 2 => some .Y | _ => none) := by
  cases gate with
  | zero => rfl
  | succ gate =>
      cases gate with
      | zero => rfl
      | succ gate => cases gate <;> rfl

theorem resolve_control_high (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check)
    (valid : AddressValid layout withSurgery check) (key : Key) (index gate : Nat)
    (kind : PKind) (accepted : targetIndex n layout withSurgery key = some index)
    (hk : gateKind gate = some kind) :
    resolveAtom n layout withSurgery check (.controlled gate check.ancilla key) =
      some (.controlled (n + if withSurgery then 1 else 0) index kind) := by
  have hne := target_ne_check n layout withSurgery check valid key index accepted
  have hbound := targetIndex_bound n layout withSurgery key index accepted
  simp [resolveAtom, hk, localWire, hne, accepted, show
    (n + if withSurgery then 1 else 0) ≠ index by omega, show
    index ≤ (n + if withSurgery then 1 else 0) by omega]

theorem resolve_target_high (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check)
    (valid : AddressValid layout withSurgery check) (key : Key) (index : Nat)
    (accepted : targetIndex n layout withSurgery key = some index) :
    resolveAtom n layout withSurgery check (.controlled 0 key check.ancilla) =
      some (.controlled index (n + if withSurgery then 1 else 0) .x) := by
  have hne := target_ne_check n layout withSurgery check valid key index accepted
  have hbound := targetIndex_bound n layout withSurgery key index accepted
  simp [resolveAtom, gateKind, localWire, hne, accepted, show
    index ≠ (n + if withSurgery then 1 else 0) by omega, show
    index ≤ (n + if withSurgery then 1 else 0) by omega]

/-- The actual addressed normalized primitive equals the independently recognized atom. -/
theorem atom_matrix (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check)
    (valid : AddressValid layout withSurgery check) (atom : Atom) (actualAtom : Resolved)
    (p : PauliString) (actual : resolveAtom n layout withSurgery check atom = some actualAtom)
    (recognized : atomPauli n layout withSurgery check atom = some p) :
    Matrix.reindex (surgeryIndex (n + if withSurgery then 1 else 0)).symm
        (surgeryIndex (n + if withSurgery then 1 else 0)).symm
        (actualAtom.matrix ((n + if withSurgery then 1 else 0) + 1)) =
      (match check.basis with | .x => controlledCheck | .z => targetParity)
        (signedMatrix (n + if withSurgery then 1 else 0) p) := by
  cases atom with
  | phase control =>
      simp only [atomPauli] at recognized
      split at recognized
      · rename_i h
        obtain ⟨hb, hc⟩ := h
        subst control
        cases Option.some.inj recognized
        have ha : resolveAtom n layout withSurgery check (.phase check.ancilla) =
            some (.phase (n + if withSurgery then 1 else 0)) := by
          simp [resolveAtom, localWire]
        rw [ha] at actual
        cases Option.some.inj actual
        rw [hb]
        exact phaseMatrix_high_negative _
      · contradiction
  | controlled gate control target =>
      cases hb : check.basis with
      | x =>
          simp only [atomPauli, hb] at recognized
          split at recognized
          · contradiction
          · rename_i hc
            have hcontrol : control = check.ancilla := by simpa using hc
            subst control
            obtain ⟨index, hi, recognized⟩ := Option.bind_eq_some_iff.mp recognized
            have recognized' : (gateKind gate).map (fun kind ↦
                singlePauli (n + if withSurgery then 1 else 0) index (kindPauli kind)) =
                  some p := by
              cases gate with
              | zero => simpa [gateKind, kindPauli] using recognized
              | succ gate =>
                  cases gate with
                  | zero => simpa [gateKind, kindPauli] using recognized
                  | succ gate =>
                      cases gate with
                      | zero => simpa [gateKind, kindPauli] using recognized
                      | succ gate => simp at recognized
            cases hk : gateKind gate with
            | none => simp [hk] at recognized'
            | some kind =>
                have hp : singlePauli (n + if withSurgery then 1 else 0)
                    index (kindPauli kind) = p := by simpa [hk] using recognized'
                rw [resolve_control_high n layout withSurgery check valid target index
                  gate kind hi hk] at actual
                cases Option.some.inj actual
                rw [← hp]
                exact controlledMatrix_high _ index kind (targetIndex_bound _ _ _ _ _ hi)
      | z =>
          simp only [atomPauli, hb] at recognized
          split at recognized
          · contradiction
          · rename_i h
            have hgt : gate = 0 ∧ target = check.ancilla := by simpa using h
            obtain ⟨rfl, ht⟩ := hgt
            subst target
            obtain ⟨index, hi, recognized⟩ := Option.bind_eq_some_iff.mp recognized
            have hp : singlePauli (n + if withSurgery then 1 else 0) index .Z = p :=
              Option.some.inj recognized
            rw [resolve_target_high n layout withSurgery check valid control index hi] at actual
            cases Option.some.inj actual
            rw [← hp]
            change Matrix.reindex _ _ (controlledMatrix _ _ _ .x) = _
            have bound := targetIndex_bound _ _ _ _ _ hi
            rw [controlledMatrix_x_eq_applyMat _ _ _ (by omega) (by omega) (by omega)]
            exact SystemPrimitive.cnot_target_high _ index bound

/-- The existing matrix product retains exact chronological order of resolved actual atoms. -/
noncomputable def wordMatrix (width : Nat) (atoms : List Resolved) :
    Matrix (Fin (2 ^ width) × Fin 2) (Fin (2 ^ width) × Fin 2) ℂ :=
  Matrix.reindex (surgeryIndex width).symm (surgeryIndex width).symm
    (chronologicalProduct (atoms.map (Resolved.matrix (width + 1))))

theorem word_matrix (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check)
    (atoms : List Resolved) (word : List PauliString)
    (actual : resolveWord n layout withSurgery check = some atoms)
    (recognized : check.word n layout withSurgery = some word) :
    wordMatrix (n + if withSurgery then 1 else 0) atoms =
      wordUnitary (n + if withSurgery then 1 else 0) check.basis word := by
  unfold resolveWord at actual
  split at actual
  · rename_i valid
    have equality := SystemCheckPrimitive.mapM_matrix _ _ _ _
      (atom_matrix n layout withSurgery check valid) check.atoms atoms word actual recognized
    unfold wordMatrix wordUnitary
    rw [SystemCheckPrimitive.reindex_chronological]
    simpa only [List.map_map, Function.comp_def] using congrArg chronologicalProduct equality
  · contradiction

/-- Reuse the existing full check branch under its explicit preparation/readout contracts. -/
theorem word_branch (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check)
    (atoms : List Resolved) (word : List PauliString)
    (actual : resolveWord n layout withSurgery check = some atoms)
    (recognized : check.word n layout withSurgery = some word)
    (ρ : Density (n + if withSurgery then 1 else 0)) (b : Bool) :
    some (discardAncilla ((1 ⊗ₖ readout check.basis b) *
      (wordMatrix (n + if withSurgery then 1 else 0) atoms * (ρ ⊗ₖ preparation check.basis) *
        (wordMatrix (n + if withSurgery then 1 else 0) atoms).conjTranspose) *
      (1 ⊗ₖ readout check.basis b))) = checkBranch check n layout withSurgery ρ b := by
  rw [word_matrix n layout withSurgery check atoms word actual recognized]
  simp only [checkBranch, recognized, Option.map_some, wordBranch]

#verify_clean gateKind_pauli
#verify_clean resolve_control_high
#verify_clean resolve_target_high
#verify_clean atom_matrix
#verify_clean word_matrix
#verify_clean word_branch

end FormalRV.Compile.SystemCheckPhase
