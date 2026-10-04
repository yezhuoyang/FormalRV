import FormalRV.Compile.System.Protocol.SystemKeyLayout
import FormalRV.Compile.System.Protocol.SystemKeyCoordinates
import FormalRV.Compile.System.Protocol.SystemCheckPhase

/-!
Normalize only the quantum-check address representation, using a checked, finite physical
layout. Both operands of every controlled atom must resolve; gates, phases, order, reset,
basis, measurement destinations, and decoder records are preserved. Unknown physical keys
cannot masquerade as already-normalized data indices.

This adapter neither changes the emitted resource trace nor supplies source provenance or a
physical backend. Its output is consumed by the existing check-word and primitive readers.
-/

namespace FormalRV.Compile.SystemCheckAddressing

open SystemSurgery

abbrev CheckedLayout := {layout : SystemKeyLayout.Layout // SystemKeyLayout.Valid layout}

def normalizeAtom (layout : CheckedLayout) : Atom → Option Atom
  | .controlled gate control target => do
      return .controlled gate (← SystemKeyLayout.rename layout.val control)
        (← SystemKeyLayout.rename layout.val target)
  | .phase control => do return .phase (← SystemKeyLayout.rename layout.val control)

def normalizeCheck (layout : CheckedLayout) (check : Check) : Option Check := do
  if check.ancilla ∈ layout.val.checks then
    let atoms ← check.atoms.mapM (normalizeAtom layout)
    return {check with atoms := atoms}
  else none

/-- Every check is retained in its original list position; only its atom keys can change. -/
def normalizeView (layout : CheckedLayout) (view : View) : Option View := do
  if view.surgery = layout.val.carrier ∧
      (∀ key ∈ view.allocatedChecks, key ∈ layout.val.checks) then
    let merge ← view.mergeChecks.mapM (normalizeCheck layout)
    let parents ← view.parentChecks.mapM (normalizeCheck layout)
    return {view with mergeChecks := merge, parentChecks := parents}
  else none

/-- Exact position-wise correspondence for a successful partial list traversal. -/
theorem mapM_exact {α β : Type*} (f : α → Option β) (xs : List α) (ys : List β)
    (accepted : xs.mapM f = some ys) :
    List.Forall₂ (fun x y ↦ f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.mapM_nil, pure] at accepted
      cases Option.some.inj accepted
      exact .nil
  | cons x xs ih =>
      simp only [List.mapM_cons] at accepted
      obtain ⟨y, hy, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨tail, ht, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj accepted
      exact .cons hy (ih tail ht)

theorem normalize_controlled (layout : CheckedLayout) (gate : Nat) (control target : Key)
    (normalized : Atom)
    (accepted : normalizeAtom layout (.controlled gate control target) = some normalized) :
    ∃ c t, SystemKeyLayout.rename layout.val control = some c ∧
      SystemKeyLayout.rename layout.val target = some t ∧ normalized = .controlled gate c t := by
  obtain ⟨c, hc, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨t, ht, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  exact ⟨c, t, hc, ht, (Option.some.inj accepted).symm⟩

theorem normalize_phase (layout : CheckedLayout) (control : Key) (normalized : Atom)
    (accepted : normalizeAtom layout (.phase control) = some normalized) :
    ∃ c, SystemKeyLayout.rename layout.val control = some c ∧ normalized = .phase c := by
  obtain ⟨c, hc, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  exact ⟨c, hc, (Option.some.inj accepted).symm⟩

/-- Normalization cannot conceal aliasing between the actual controlled operands. -/
theorem controlled_alias_iff (layout : CheckedLayout) (control target c t : Key)
    (hc : SystemKeyLayout.rename layout.val control = some c)
    (ht : SystemKeyLayout.rename layout.val target = some t) : control = target ↔ c = t := by
  constructor
  · intro same
    subst target
    exact Option.some.inj (hc.symm.trans ht)
  · intro same
    subst t
    exact SystemKeyLayout.rename_injective layout.property hc ht

theorem normalize_check_exact (layout : CheckedLayout) (check normalized : Check)
    (accepted : normalizeCheck layout check = some normalized) :
    check.ancilla ∈ layout.val.checks ∧ normalized.reset = check.reset ∧
      normalized.basis = check.basis ∧ normalized.ancilla = check.ancilla ∧
      normalized.result = check.result ∧
      check.atoms.mapM (normalizeAtom layout) = some normalized.atoms := by
  unfold normalizeCheck at accepted
  split at accepted
  next member =>
    obtain ⟨atoms, ha, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    cases Option.some.inj accepted
    exact ⟨member, rfl, rfl, rfl, rfl, ha⟩
  next => contradiction

theorem normalize_check_atoms (layout : CheckedLayout) (check normalized : Check)
    (accepted : normalizeCheck layout check = some normalized) :
    List.Forall₂ (fun a b ↦ normalizeAtom layout a = some b) check.atoms normalized.atoms :=
  mapM_exact _ _ _ (normalize_check_exact layout check normalized accepted).2.2.2.2.2

theorem normalize_check_length (layout : CheckedLayout) (check normalized : Check)
    (accepted : normalizeCheck layout check = some normalized) :
    normalized.atoms.length = check.atoms.length :=
  (normalize_check_atoms layout check normalized accepted).length_eq.symm

/-- All non-atom fields of the original decoded view are retained, including both decoders. -/
theorem normalize_view_exact (layout : CheckedLayout) (view normalized : View)
    (accepted : normalizeView layout view = some normalized) :
    view.surgery = layout.val.carrier ∧
      (∀ key ∈ view.allocatedChecks, key ∈ layout.val.checks) ∧
      normalized.surgery = view.surgery ∧ normalized.allocatedChecks = view.allocatedChecks ∧
      normalized.parentDecodeRounds = view.parentDecodeRounds ∧
      normalized.parentDecodeRecords = view.parentDecodeRecords ∧
      normalized.outcomeDecodeRounds = view.outcomeDecodeRounds ∧
      normalized.outcomeDecodeRecords = view.outcomeDecodeRecords ∧
      normalized.splitResult = view.splitResult ∧
      view.mergeChecks.mapM (normalizeCheck layout) = some normalized.mergeChecks ∧
      view.parentChecks.mapM (normalizeCheck layout) = some normalized.parentChecks := by
  unfold normalizeView at accepted
  split at accepted
  next valid =>
    obtain ⟨merge, hm, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨parents, hp, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    cases Option.some.inj accepted
    exact ⟨valid.1, valid.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm, hp⟩
  next => contradiction

theorem normalize_view_checks (layout : CheckedLayout) (view normalized : View)
    (accepted : normalizeView layout view = some normalized) :
    List.Forall₂ (fun a b ↦ normalizeCheck layout a = some b)
        view.mergeChecks normalized.mergeChecks ∧
      List.Forall₂ (fun a b ↦ normalizeCheck layout a = some b)
        view.parentChecks normalized.parentChecks := by
  have h := (normalize_view_exact layout view normalized accepted).2.2.2.2.2.2.2.2.2
  exact ⟨mapM_exact _ _ _ h.1, mapM_exact _ _ _ h.2⟩

theorem normalize_view_lengths (layout : CheckedLayout) (view normalized : View)
    (accepted : normalizeView layout view = some normalized) :
    normalized.mergeChecks.length = view.mergeChecks.length ∧
      normalized.parentChecks.length = view.parentChecks.length := by
  have h := normalize_view_checks layout view normalized accepted
  exact ⟨h.1.length_eq.symm, h.2.length_eq.symm⟩

theorem normalized_address_valid (layout : CheckedLayout) (withSurgery : Bool)
    (check normalized : Check) (accepted : normalizeCheck layout check = some normalized) :
    SystemCheckPrimitive.AddressValid (SystemKeyCoordinates.canonical layout.val)
      withSurgery normalized := by
  have h := normalize_check_exact layout check normalized accepted
  apply SystemKeyCoordinates.check_address_valid layout.property
  simpa only [h.2.2.2.1] using h.1

/-- Feed the normalized check to the same independent addressed primitive reader. -/
def resolveWord (layout : CheckedLayout) (withSurgery : Bool) (check : Check) :
    Option (List SystemCheckPhase.Resolved) := do
  let normalized ← normalizeCheck layout check
  SystemCheckPhase.resolveWord layout.val.targets.length
    (SystemKeyCoordinates.canonical layout.val) withSurgery normalized

theorem resolve_word_exact (layout : CheckedLayout) (withSurgery : Bool) (check : Check)
    (atoms : List SystemCheckPhase.Resolved)
    (accepted : resolveWord layout withSurgery check = some atoms) :
    ∃ normalized, normalizeCheck layout check = some normalized ∧
      SystemCheckPhase.resolveWord layout.val.targets.length
        (SystemKeyCoordinates.canonical layout.val) withSurgery normalized = some atoms :=
  Option.bind_eq_some_iff.mp accepted

open Matrix FormalRV.PauliRotation FormalRV.Framework.PauliSem
open SystemSurgeryQuantum SystemSurgeryTensor SystemControlled
open FormalRV.QEC.Semantics.Instr FormalRV.QEC.Semantics.CanonicalSurgery
open scoped Kronecker

/-- The exact ordered primitive matrix uses the original check basis and recognized word. -/
theorem primitive_matrix (layout : CheckedLayout) (withSurgery : Bool)
    (check normalized : Check) (atoms : List SystemCheckPhase.Resolved)
    (word : List PauliString) (hn : normalizeCheck layout check = some normalized)
    (actual : resolveWord layout withSurgery check = some atoms)
    (recognized : normalized.word layout.val.targets.length
      (SystemKeyCoordinates.canonical layout.val) withSurgery = some word) :
    SystemCheckPhase.wordMatrix (layout.val.targets.length + if withSurgery then 1 else 0)
        atoms = wordUnitary (layout.val.targets.length + if withSurgery then 1 else 0)
          check.basis word := by
  have ha : SystemCheckPhase.resolveWord layout.val.targets.length
      (SystemKeyCoordinates.canonical layout.val) withSurgery normalized = some atoms := by
    simpa only [resolveWord, hn, Option.bind_some] using actual
  rw [← (normalize_check_exact layout check normalized hn).2.2.1]
  exact SystemCheckPhase.word_matrix _ _ _ _ _ _ ha recognized

/-- Reuse the existing full check branch, with unchanged preparation and readout basis. -/
theorem primitive_branch (layout : CheckedLayout) (withSurgery : Bool)
    (check normalized : Check) (atoms : List SystemCheckPhase.Resolved)
    (word : List PauliString) (hn : normalizeCheck layout check = some normalized)
    (actual : resolveWord layout withSurgery check = some atoms)
    (recognized : normalized.word layout.val.targets.length
      (SystemKeyCoordinates.canonical layout.val) withSurgery = some word)
    (ρ : Density (layout.val.targets.length + if withSurgery then 1 else 0)) (b : Bool) :
    some (discardAncilla ((1 ⊗ₖ readout check.basis b) *
      (SystemCheckPhase.wordMatrix (layout.val.targets.length + if withSurgery then 1 else 0)
        atoms * (ρ ⊗ₖ preparation check.basis) *
        (SystemCheckPhase.wordMatrix
          (layout.val.targets.length + if withSurgery then 1 else 0) atoms).conjTranspose) *
      (1 ⊗ₖ readout check.basis b))) = checkBranch normalized layout.val.targets.length
        (SystemKeyCoordinates.canonical layout.val) withSurgery ρ b := by
  have ha : SystemCheckPhase.resolveWord layout.val.targets.length
      (SystemKeyCoordinates.canonical layout.val) withSurgery normalized = some atoms := by
    simpa only [resolveWord, hn, Option.bind_some] using actual
  rw [← (normalize_check_exact layout check normalized hn).2.2.1]
  exact SystemCheckPhase.word_branch _ _ _ _ _ _ ha recognized ρ b

#verify_clean mapM_exact
#verify_clean normalize_controlled
#verify_clean normalize_phase
#verify_clean controlled_alias_iff
#verify_clean normalize_check_exact
#verify_clean normalize_check_atoms
#verify_clean normalize_check_length
#verify_clean normalize_view_exact
#verify_clean normalize_view_checks
#verify_clean normalize_view_lengths
#verify_clean normalized_address_valid
#verify_clean resolve_word_exact
#verify_clean primitive_matrix
#verify_clean primitive_branch

end FormalRV.Compile.SystemCheckAddressing
