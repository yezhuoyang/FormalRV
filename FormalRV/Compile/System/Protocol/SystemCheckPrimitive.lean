import FormalRV.Compile.System.Protocol.SystemPrimitive
import FormalRV.Compile.System.Protocol.SystemSurgeryQuantum

/-!
An independent address reader maps both operands of each retained CNOT to the existing
`Framework.Gate` constructor. The fresh check has the high local wire; accepted data and the
optional retained surgery carrier use `targetIndex`. An explicit placement condition excludes
aliasing between the fresh check and those targets. Unsupported atoms fail this reader.

Successful reading by both this adapter and `Check.word` proves equality of the chronological
existing `applyMat` gate matrices and the retained-word unitary. Preparation and readout still
use the explicit reset/H and ideal measurement contracts of `SystemSurgeryQuantum`; no new
physical gate or channel semantics is introduced.
-/

namespace FormalRV.Compile.SystemCheckPrimitive

open Matrix FormalRV.PauliRotation
open FormalRV.Framework.PauliSem
open FormalRV.Compile.SystemSurgery FormalRV.Compile.SystemSurgeryQuantum
open FormalRV.Compile.SystemSurgeryTensor FormalRV.Compile.SystemPrimitive
open FormalRV.Compile.SystemControlled FormalRV.Compile.SignedPauliMatrix
open FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker

abbrev Gate := FormalRV.Framework.Gate

/-- The high local wire denotes a distinct fresh ancilla, never a data or carrier alias. -/
def AddressValid (layout : Layout) (withSurgery : Bool) (check : Check) : Prop :=
  check.ancilla.1 = .anc ∧
    (withSurgery = true → check.ancilla.2 ≠ layout.surgeryAncilla)

instance (layout : Layout) (withSurgery : Bool) (check : Check) :
    Decidable (AddressValid layout withSurgery check) := inferInstanceAs (Decidable (_ ∧ _))

/-- Read an actual key; this function does not infer its role from the check basis. -/
def localWire (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check)
    (key : Key) : Option Nat :=
  if key = check.ancilla then some (n + if withSurgery then 1 else 0)
  else targetIndex n layout withSurgery key

/-- Both actual operands are read independently, with explicit distinctness and bounds. -/
def gateOf (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check) :
    Atom → Option Gate
  | .controlled 0 control target => do
      let c ← localWire n layout withSurgery check control
      let t ← localWire n layout withSurgery check target
      if c ≠ t ∧ c < (n + if withSurgery then 1 else 0) + 1 ∧
          t < (n + if withSurgery then 1 else 0) + 1 then some (.CX c t) else none
  | _ => none

def gateWord (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check) :
    Option (List Gate) :=
  if AddressValid layout withSurgery check then check.atoms.mapM (gateOf n layout withSurgery check)
  else none

/-- The address condition rules out identifying a successfully decoded target with the check. -/
theorem target_ne_check (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check)
    (valid : AddressValid layout withSurgery check) (key : Key) (index : Nat)
    (accepted : targetIndex n layout withSurgery key = some index) : key ≠ check.ancilla := by
  intro heq
  subst key
  have hkey : check.ancilla = (.anc, check.ancilla.2) := Prod.ext valid.1 rfl
  rw [hkey] at accepted
  cases withSurgery <;> simp [targetIndex, valid.2] at accepted

theorem gateOf_control_high (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check)
    (valid : AddressValid layout withSurgery check) (key : Key) (index : Nat)
    (accepted : targetIndex n layout withSurgery key = some index) :
    gateOf n layout withSurgery check (.controlled 0 check.ancilla key) =
      some (.CX (n + if withSurgery then 1 else 0) index) := by
  have hne := target_ne_check n layout withSurgery check valid key index accepted
  have hbound := targetIndex_bound n layout withSurgery key index accepted
  simp [gateOf, localWire, hne, accepted, show
    (n + if withSurgery then 1 else 0) ≠ index by omega, show
    index ≤ (n + if withSurgery then 1 else 0) by omega]

theorem gateOf_target_high (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check)
    (valid : AddressValid layout withSurgery check) (key : Key) (index : Nat)
    (accepted : targetIndex n layout withSurgery key = some index) :
    gateOf n layout withSurgery check (.controlled 0 key check.ancilla) =
      some (.CX index (n + if withSurgery then 1 else 0)) := by
  have hne := target_ne_check n layout withSurgery check valid key index accepted
  have hbound := targetIndex_bound n layout withSurgery key index accepted
  simp [gateOf, localWire, hne, accepted, show
    index ≠ (n + if withSurgery then 1 else 0) by omega, show
    index ≤ (n + if withSurgery then 1 else 0) by omega]

/-- Equality with the independent addressed Boolean action, for each accepted actual atom. -/
theorem atom_matrix (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check)
    (valid : AddressValid layout withSurgery check) (atom : Atom) (g : Gate) (p : PauliString)
    (actual : gateOf n layout withSurgery check atom = some g)
    (recognized : atomPauli n layout withSurgery check atom = some p) :
    Matrix.reindex (surgeryIndex (n + if withSurgery then 1 else 0)).symm
        (surgeryIndex (n + if withSurgery then 1 else 0)).symm
        (applyMat ((n + if withSurgery then 1 else 0) + 1) g) =
      (match check.basis with | .x => controlledCheck | .z => targetParity)
        (signedMatrix (n + if withSurgery then 1 else 0) p) := by
  cases atom with
  | phase control => simp [gateOf] at actual
  | controlled gate control target =>
      cases gate with
      | succ gate => simp [gateOf] at actual
      | zero =>
          cases hb : check.basis with
          | x =>
              simp only [atomPauli, hb] at recognized
              split at recognized
              · contradiction
              · rename_i hcontrol
                have hc : control = check.ancilla := by simpa using hcontrol
                subst control
                obtain ⟨index, hi, recognized⟩ := Option.bind_eq_some_iff.mp recognized
                have hp : singlePauli (n + if withSurgery then 1 else 0) index .X = p :=
                  Option.some.inj recognized
                rw [gateOf_control_high n layout withSurgery check valid target index hi] at actual
                cases Option.some.inj actual
                rw [← hp]
                exact cnot_control_high _ index (targetIndex_bound _ _ _ _ _ hi)
          | z =>
              simp only [atomPauli, hb] at recognized
              split at recognized
              · contradiction
              · rename_i htarget
                have ht : target = check.ancilla := by simpa using htarget
                subst target
                obtain ⟨index, hi, recognized⟩ := Option.bind_eq_some_iff.mp recognized
                have hp : singlePauli (n + if withSurgery then 1 else 0) index .Z = p :=
                  Option.some.inj recognized
                rw [gateOf_target_high n layout withSurgery check valid control index hi] at actual
                cases Option.some.inj actual
                rw [← hp]
                exact cnot_target_high _ index (targetIndex_bound _ _ _ _ _ hi)

theorem mapM_matrix {α β γ δ : Type*} (f : α → Option β) (g : α → Option γ)
    (left : β → δ) (right : γ → δ)
    (agree : ∀ a b c, f a = some b → g a = some c → left b = right c)
    (atoms : List α) (bs : List β) (cs : List γ)
    (hb : atoms.mapM f = some bs) (hc : atoms.mapM g = some cs) :
    bs.map left = cs.map right := by
  induction atoms generalizing bs cs with
  | nil =>
      simp only [List.mapM_nil, pure] at hb hc
      cases Option.some.inj hb
      cases Option.some.inj hc
      rfl
  | cons atom atoms ih =>
      simp only [List.mapM_cons] at hb hc
      obtain ⟨b, hab, hb⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨bs, hbs, hb⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨c, hac, hc⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨cs, hcs, hc⟩ := Option.bind_eq_some_iff.mp hc
      cases Option.some.inj hb
      cases Option.some.inj hc
      simp only [List.map_cons, agree atom b c hab hac, ih bs cs hbs hcs]

private theorem reindex_foldl (width : Nat) (operators : List (Density (width + 1)))
    (initial : Density (width + 1)) :
    Matrix.reindexAlgEquiv ℂ ℂ (surgeryIndex width).symm
        (operators.foldl (fun accumulated next ↦ next * accumulated) initial) =
      (operators.map (Matrix.reindexAlgEquiv ℂ ℂ (surgeryIndex width).symm)).foldl
        (fun accumulated next ↦ next * accumulated)
        (Matrix.reindexAlgEquiv ℂ ℂ (surgeryIndex width).symm initial) := by
  induction operators generalizing initial with
  | nil => rfl
  | cons operator operators ih =>
      simp only [List.foldl_cons, List.map_cons, ih, map_mul]

/-- Reindexing is an algebra equivalence, so it preserves the exact execution order. -/
theorem reindex_chronological (width : Nat) (operators : List (Density (width + 1))) :
    Matrix.reindex (surgeryIndex width).symm (surgeryIndex width).symm
        (chronologicalProduct operators) =
      chronologicalProduct
        (operators.map (Matrix.reindex (surgeryIndex width).symm (surgeryIndex width).symm)) := by
  simpa only [chronologicalProduct, map_one, Matrix.reindexAlgEquiv_apply] using
    reindex_foldl width operators 1

/-- This matrix uses the existing independent Boolean `applyMat` for every decoded gate. -/
noncomputable def gateMatrix (width : Nat) (gates : List Gate) :
    Matrix (Fin (2 ^ width) × Fin 2) (Fin (2 ^ width) × Fin 2) ℂ :=
  Matrix.reindex (surgeryIndex width).symm (surgeryIndex width).symm
    (chronologicalProduct (gates.map (applyMat (width + 1))))

/-- Both successful readers preserve every atom and its order; no matrix is tested by decision. -/
theorem gateWord_matrix (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check)
    (gates : List Gate) (word : List PauliString)
    (actual : gateWord n layout withSurgery check = some gates)
    (recognized : check.word n layout withSurgery = some word) :
    gateMatrix (n + if withSurgery then 1 else 0) gates =
      wordUnitary (n + if withSurgery then 1 else 0) check.basis word := by
  unfold gateWord at actual
  split at actual
  · rename_i valid
    have equality := mapM_matrix _ _ _ _ (atom_matrix n layout withSurgery check valid)
      check.atoms gates word actual recognized
    unfold gateMatrix wordUnitary
    rw [reindex_chronological]
    simpa only [List.map_map, Function.comp_def] using congrArg chronologicalProduct equality
  · contradiction

/-- Under the explicit preparation and ideal readout contracts, the addressed CNOT word has
the existing full check branch, including its probability weight and state disturbance. -/
theorem gateWord_branch (n : Nat) (layout : Layout) (withSurgery : Bool) (check : Check)
    (gates : List Gate) (word : List PauliString)
    (actual : gateWord n layout withSurgery check = some gates)
    (recognized : check.word n layout withSurgery = some word)
    (ρ : Density (n + if withSurgery then 1 else 0)) (b : Bool) :
    some (discardAncilla ((1 ⊗ₖ readout check.basis b) *
      (gateMatrix (n + if withSurgery then 1 else 0) gates * (ρ ⊗ₖ preparation check.basis) *
        (gateMatrix (n + if withSurgery then 1 else 0) gates).conjTranspose) *
      (1 ⊗ₖ readout check.basis b))) = checkBranch check n layout withSurgery ρ b := by
  rw [gateWord_matrix n layout withSurgery check gates word actual recognized]
  simp only [checkBranch, recognized, Option.map_some, wordBranch]

#verify_clean target_ne_check
#verify_clean gateOf_control_high
#verify_clean gateOf_target_high
#verify_clean atom_matrix
#verify_clean mapM_matrix
#verify_clean reindex_chronological
#verify_clean gateWord_matrix
#verify_clean gateWord_branch

end FormalRV.Compile.SystemCheckPrimitive
