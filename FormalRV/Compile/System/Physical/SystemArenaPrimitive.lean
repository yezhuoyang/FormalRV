import FormalRV.Compile.System.Physical.SystemPhysicalArena

/-!
Read actual primitive operands into the common physical-key arena. Successful existing local
reads transport to exactly these operands, with gate kinds and phase atoms unchanged. The
output uses the existing Resolved primitive dictionary; this file adds no matrix interpreter.
Unknown physical keys and aliased controlled operands are refused. A common address says
nothing about whether its physical lease is live; the existing resource protocol checks that.
-/

namespace FormalRV.Compile.SystemArenaPrimitive

open SystemSurgery SystemCheckPhase
open SystemCheckAddressing (CheckedLayout normalizeAtom)

def relocate (place : Nat → Nat) : Resolved → Resolved
  | .controlled control target kind => .controlled (place control) (place target) kind
  | .phase control => .phase (place control)

/-- Independently resolve both actual physical keys, using the same existing primitive kinds. -/
def resolveAtom (layout : SystemKeyLayout.Layout) : Atom → Option Resolved
  | .controlled gate control target => do
      let kind ← gateKind gate
      let c ← SystemPhysicalArena.resolve layout control
      let t ← SystemPhysicalArena.resolve layout target
      if c ≠ t then some (.controlled c t kind) else none
  | .phase control => do
      return .phase (← SystemPhysicalArena.resolve layout control)

theorem normalized_wire (layout : CheckedLayout) (check : Check)
    (member : check.ancilla ∈ layout.val.checks) (raw key : Key) (index : Nat)
    (renamed : SystemKeyLayout.rename layout.val raw = some key)
    (accepted : SystemCheckPrimitive.localWire layout.val.targets.length
      (SystemKeyCoordinates.canonical layout.val) true check key = some index) :
    SystemPhysicalArena.resolve layout.val raw =
      some (SystemPhysicalArena.localPlace layout.val check.ancilla index) := by
  apply SystemPhysicalArena.normalized_localWire_ambient layout.property check member raw index
  simp only [renamed, Option.bind_some, accepted]

/-- Every accepted local primitive names the same actual operands in the shared arena. -/
theorem normalized_atom (layout : CheckedLayout) (check : Check)
    (member : check.ancilla ∈ layout.val.checks) (raw normalized : Atom) (actual : Resolved)
    (renamed : normalizeAtom layout raw = some normalized)
    (accepted : SystemCheckPhase.resolveAtom layout.val.targets.length
      (SystemKeyCoordinates.canonical layout.val) true check normalized = some actual) :
    resolveAtom layout.val raw =
      some (relocate (SystemPhysicalArena.localPlace layout.val check.ancilla) actual) := by
  cases raw with
  | controlled gate control target =>
      obtain ⟨c, t, hc, ht, rfl⟩ :=
        SystemCheckAddressing.normalize_controlled layout gate control target normalized renamed
      obtain ⟨kind, hk, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨ci, hci, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨ti, hti, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      change (if ci ≠ ti ∧ ci < layout.val.targets.length + 2 ∧
        ti < layout.val.targets.length + 2 then some (.controlled ci ti kind) else none) =
          some actual at accepted
      split at accepted
      next valid =>
        cases Option.some.inj accepted
        have hca := normalized_wire layout check member control c ci hc hci
        have hta := normalized_wire layout check member target t ti ht hti
        have different : SystemPhysicalArena.localPlace layout.val check.ancilla ci ≠
            SystemPhysicalArena.localPlace layout.val check.ancilla ti := by
          intro same
          apply valid.1
          exact SystemPhysicalArena.localPlace_injective layout.val check.ancilla
            (by simpa using valid.2.1) (by simpa using valid.2.2) same
        simp [resolveAtom, hk, hca, hta, different, relocate]
      next => contradiction
  | phase control =>
      obtain ⟨c, hc, rfl⟩ := SystemCheckAddressing.normalize_phase layout control normalized renamed
      obtain ⟨ci, hci, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      change (if ci < layout.val.targets.length + 2 then some (.phase ci) else none) =
        some actual at accepted
      split at accepted
      next =>
        cases Option.some.inj accepted
        have hca := normalized_wire layout check member control c ci hc hci
        simp [resolveAtom, hca, relocate]
      next => contradiction

/-- Every returned operand is bounded by the common arena, with controlled operands distinct. -/
theorem resolved_bounds (layout : SystemKeyLayout.Layout) (raw : Atom) (actual : Resolved)
    (accepted : resolveAtom layout raw = some actual) :
    match actual with
    | .controlled c t _ => c ≠ t ∧ c < (SystemPhysicalArena.keys layout).length ∧
        t < (SystemPhysicalArena.keys layout).length
    | .phase c => c < (SystemPhysicalArena.keys layout).length := by
  cases raw with
  | controlled gate control target =>
      obtain ⟨kind, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨c, hc, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      obtain ⟨t, ht, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      split at accepted
      next different =>
        cases Option.some.inj accepted
        exact ⟨different, (SystemPhysicalArena.resolve_sound layout hc).2.1,
          (SystemPhysicalArena.resolve_sound layout ht).2.1⟩
      next => contradiction
  | phase control =>
      obtain ⟨c, hc, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      cases Option.some.inj accepted
      exact (SystemPhysicalArena.resolve_sound layout hc).2.1

theorem rejects_alias (layout : SystemKeyLayout.Layout) (gate : Nat) (key : Key) :
    resolveAtom layout (.controlled gate key key) = none := by
  simp only [resolveAtom]
  cases gateKind gate <;> cases SystemPhysicalArena.resolve layout key <;> simp

#verify_clean normalized_wire
#verify_clean normalized_atom
#verify_clean resolved_bounds
#verify_clean rejects_alias

end FormalRV.Compile.SystemArenaPrimitive
