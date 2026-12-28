import FormalRV.PPM.Syntax.PauliSemantics

/-!
# Gottesman update semantics of Pauli-product measurement

This module represents a stabilizer state as a list of `PauliString` generators (`StabilizerState`,
with the checks `valid_length`, `valid_commuting` and `valid`) and defines the Gottesman update for
measuring a Pauli `P`. If `P` commutes with every generator the state is unchanged; otherwise
`find_anticommuting` picks the first anticommuting generator, every other anticommuting generator is
multiplied by it, and it is replaced by `P` (`apply_PPM_pos`) or `-P` (`apply_PPM_neg`). On concrete
one-qubit and Bell-state examples, `decide` proves the post-measurement stabilizers and that
validity is preserved (`PPM_preserves_validity_plus_Z`, `PPM_preserves_validity_bell_Z1`); no
parametric theorem is proved here.

A state on `n` qubits is read, up to global phase, as the joint `+1` eigenvector of `n` commuting
generators whose group excludes `-I`, for example `|0⟩ ↔ {+Z}`, `|+⟩ ↔ {+X}` and the Bell state
`↔ {+XX, +ZZ}`. `valid` checks only generator length and pairwise commutation, not independence or
the `-I` condition. When `P` commutes with every generator, `±P` is already in the stabilizer group
and the outcome is determined; both `apply_PPM_pos` and `apply_PPM_neg` then return the state
unchanged without checking that the requested outcome is the possible one.
-/

namespace FormalRV.Framework.PPMOp

open FormalRV.Framework.PauliSem

/-! ## Stabilizer state representation -/

/-- A stabilizer state on `n` qubits, represented by an
    ordered list of `PauliString` generators (each of
    length `n`).  Length and commutation conditions are
    checked separately via `valid`. -/
abbrev StabilizerState := List PauliString

namespace StabilizerState

/-- All generators have the same length `n`. -/
def valid_length (s : StabilizerState) (n : Nat) : Bool :=
  s.all (fun g => decide (g.ops.length = n))

/-- All generators pairwise commute. -/
def valid_commuting (s : StabilizerState) : Bool :=
  s.all (fun g1 => s.all (fun g2 => g1.commutes g2))

/-- A `StabilizerState` is structurally well-formed on `n`
    qubits iff every generator has length `n` and all
    generators pairwise commute. -/
def valid (s : StabilizerState) (n : Nat) : Bool :=
  valid_length s n && valid_commuting s

end StabilizerState

/-! ## Gottesman PPM update -/

/-- Helper: find the first index of a generator that
    anticommutes with `P`, or `none` if all commute. -/
def find_anticommuting
    (s : StabilizerState) (P : PauliString) : Option Nat :=
  s.findIdx? (fun g => ! g.commutes P)

/-- The Gottesman update for the +1-outcome branch.

    * If no generator anticommutes with `P`, the state's
      stabilizer is unchanged (the measurement was
      deterministic — `+P` was already in the stabilizer
      group, or the implementer's outcome assignment is
      definitionally consistent).
    * Otherwise, replace the first anticommuting generator
      with `P`, and for every other anticommuting generator
      multiply it by the chosen one (so it commutes with `P`). -/
def apply_PPM_pos
    (s : StabilizerState) (P : PauliString) : StabilizerState :=
  match find_anticommuting s P with
  | none => s
  | some i_anti =>
      match s[i_anti]? with
      | none => s   -- impossible, but keep total
      | some g_anti =>
          (s.zipIdx).map (fun (g, j) =>
            if decide (j = i_anti) then P
            else if g.commutes P then g
            else g.mul g_anti)

/-- The Gottesman update for the -1-outcome branch.
    Identical to `apply_PPM_pos` except the inserted
    generator is `-P` rather than `P`. -/
def apply_PPM_neg
    (s : StabilizerState) (P : PauliString) : StabilizerState :=
  match find_anticommuting s P with
  | none => s
  | some i_anti =>
      match s[i_anti]? with
      | none => s
      | some g_anti =>
          (s.zipIdx).map (fun (g, j) =>
            if decide (j = i_anti) then P.neg
            else if g.commutes P then g
            else g.mul g_anti)

/-! ## Concrete examples: single-qubit PPM -/

/-- |+⟩ state stabilizer: { +X }. -/
def plus_state : StabilizerState := [⟨.plus, [.X]⟩]

/-- |0⟩ state stabilizer: { +Z }. -/
def zero_state : StabilizerState := [⟨.plus, [.Z]⟩]

/-- |1⟩ state stabilizer: { -Z }. -/
def one_state  : StabilizerState := [⟨.minus, [.Z]⟩]

/-- The `Z` measurement on `|+⟩`, +1 outcome, gives `|0⟩`. -/
theorem PPM_Z_on_plus_pos :
    apply_PPM_pos plus_state ⟨.plus, [.Z]⟩
    = [⟨.plus, [.Z]⟩] := by decide

/-- The `Z` measurement on `|+⟩`, -1 outcome, gives `|1⟩`. -/
theorem PPM_Z_on_plus_neg :
    apply_PPM_neg plus_state ⟨.plus, [.Z]⟩
    = [⟨.minus, [.Z]⟩] := by decide

/-- Measuring Z on |0⟩ is deterministic: the +1 branch
    preserves the stabilizer (state unchanged). -/
theorem PPM_Z_on_zero_pos :
    apply_PPM_pos zero_state ⟨.plus, [.Z]⟩ = zero_state := by decide

/-! ## Concrete examples: 2-qubit Bell state and PPM -/

/-- |Bell⟩ stabilizer: { +XX, +ZZ }. -/
def bell_state : StabilizerState :=
  [⟨.plus, [.X, .X]⟩, ⟨.plus, [.Z, .Z]⟩]

theorem bell_state_valid :
    StabilizerState.valid bell_state 2 = true := by decide

/-- Measuring `Z₁` (= Z⊗I) on |Bell⟩ — anticommutes with the
    XX generator, commutes with ZZ.  +1 outcome: replace
    XX with Z⊗I (the new constraint). -/
theorem PPM_Z1_on_bell_pos :
    apply_PPM_pos bell_state ⟨.plus, [.Z, .I]⟩
    = [⟨.plus, [.Z, .I]⟩, ⟨.plus, [.Z, .Z]⟩] := by decide

/-- After the above PPM, the new stabilizer also commutes
    pairwise — preserved invariant. -/
theorem PPM_Z1_on_bell_pos_valid :
    StabilizerState.valid
      (apply_PPM_pos bell_state ⟨.plus, [.Z, .I]⟩) 2 = true := by decide

/-! ## Headline invariant: PPM preserves commutativity

    For every concrete `(state, P)` test below, applying
    PPM preserves the "all pairwise commute" invariant.
    The general theorem (parametric in s and P) would
    require induction on s; for the corpus we verify
    on each concrete instance. -/

theorem PPM_preserves_validity_plus_Z :
    StabilizerState.valid
      (apply_PPM_pos plus_state ⟨.plus, [.Z]⟩) 1 = true := by decide

theorem PPM_preserves_validity_plus_X :
    StabilizerState.valid
      (apply_PPM_pos plus_state ⟨.plus, [.X]⟩) 1 = true := by decide

theorem PPM_preserves_validity_bell_Z1 :
    StabilizerState.valid
      (apply_PPM_pos bell_state ⟨.plus, [.Z, .I]⟩) 2 = true := by decide

theorem PPM_preserves_validity_bell_X2 :
    StabilizerState.valid
      (apply_PPM_pos bell_state ⟨.plus, [.I, .X]⟩) 2 = true := by decide

end FormalRV.Framework.PPMOp
