/-!
# Ideal accumulator word of the masked period finding

This module defines the ideal accumulator word of the masked period finding
(`docs/design/GIDNEY2025_S2_REPAIR.md` §4b), stated on the instance's values only; no program object
appears here. `fExact u y` is the exact two-base modular exponentiation of the exponent word `y`,
`tModN u` the truncated modulus `N >> t`, and `eI u (y, s)` the word the paper's ideal state `ψ₁`
(main.tex l.486-494) holds for exponent `y` and mask value `s`, in the program's units
(`T = N >> t`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.TopFramed

/-- The exact two-base modular exponentiation of the exponent word `y`: the low `mx` bits are the
exponent of `baseG`, the bits above them that of `baseH`. -/
def fExact (u : String → Nat) (y : Nat) : Nat :=
  u "baseG" ^ (y % 2 ^ u "mx") * u "baseH" ^ (y / 2 ^ u "mx") % u "modN"

/-- The truncated modulus `N >> t` of the instance. -/
def tModN (u : String → Nat) : Nat := u "modN" / 2 ^ u "shT"

/-- The ideal accumulator word of a member `(y, s)`: the mask value plus the truncated exact
value, modulo `N >> t`. -/
def eI (u : String → Nat) (x : Nat × Nat) : Nat := (x.2 + fExact u x.1 / 2 ^ u "shT") % tModN u

end FormalRV.Audit.Gidney2025.TopFramed
