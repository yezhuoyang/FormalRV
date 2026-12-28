import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Simp sets of the admission proofs

An audit that proves its program admitted tags its contract table and the preconditions the table
names with `admission`, and its gadget library with `admission_library`. The tactics of
`AdmitTactics` unfold through these sets, so they are stated once for every program.
-/

/-- The contract table of a program and the preconditions it names. -/
register_simp_attr admission

/-- Equations unfolded at a call site only, on top of `admission`. -/
register_simp_attr admission_call

/-- The gadget library of a program. -/
register_simp_attr admission_library
