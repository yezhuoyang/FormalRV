import FormalRV.QEC.CSSCode

/-!
# Declared logical operators of a CSS code

This module defines `LogicalBasis c k`, a user-declared basis of logical operators for a CSS code
`c` giving the supports `lx i` and `lz i` of X̄_i and Z̄_i for each logical-qubit index `i : Fin k`,
their lowerings `xbar` and `zbar` to Pauli strings, and the decidable predicate `valid`: every
declared operator commutes with every stabilizer (`x_in_ker_hz`, `z_in_ker_hx`) and X̄_i
anticommutes with Z̄_j exactly when `i = j` (`pairs_delta`). `valid` does not check independence
modulo stabilizers. The connectors `toSurgeryTargetZ` and `toSurgeryTargetX` give the bit vector a
`SurgeryGadget.target_pauli` must equal to measure a logical, and `steaneLogical_valid` checks a
basis for the Steane [[7,1,3]] code `steaneCSS` by `decide`.

The check matrices `(hx, hz)` of a `CSSCode` fix the stabilizer group but not which Pauli operators
play the encoded X̄_i and Z̄_i, so the user declares them, and the declaration also fixes which
index `i` names which logical qubit of the block. `valid` leaves out the GF(2) rank check (rank and
row reduction live in `GF2Rank`). The δ_ij pairing together with the kernel conditions already
rules out a declared logical that is a stabilizer product (it would pair to zero with its partner)
and makes the declared operators independent, so `valid` suffices for the small instances here.
The module uses no Mathlib.
-/

namespace FormalRV.QEC

open FormalRV.Framework.LDPC       -- BoolVec, BoolMat, dotBit, zero_vec
open FormalRV.Framework.PauliSem   -- Pauli, PauliString

/-! ## The logical basis -/

/-- A user-declared logical basis for a CSS code `c` with `k` logical qubits.
    `lx i` / `lz i` are the GF(2) supports (length `c.n`) of the logical
    X̄_i / Z̄_i operators — the i-th logical qubit's operators.  This is how a
    user "defines the logical Z operation" and fixes the logical-qubit INDEX
    within the code block. -/
structure LogicalBasis (c : CSSCode) (k : Nat) where
  lx : Fin k → BoolVec
  lz : Fin k → BoolVec

namespace LogicalBasis

/-! ## Lowerings to Pauli strings (the operators themselves) -/

/-- The logical X̄_i operator as an X/I `PauliString`, via the canonical
    check-matrix→Pauli lowering `CSSCode.xStab`. -/
def xbar {c k} (L : LogicalBasis c k) (i : Fin k) : PauliString := CSSCode.xStab (L.lx i)

/-- The logical Z̄_i operator as a Z/I `PauliString`, via the canonical
    check-matrix→Pauli lowering `CSSCode.zStab`. -/
def zbar {c k} (L : LogicalBasis c k) (i : Fin k) : PauliString := CSSCode.zStab (L.lz i)

/-! ## Decidable validity predicates -/

/-- X̄_i commutes with every Z-check: `lx i` ⟂ every row of `hz`
    (even overlap, `dotBit = false`). -/
def x_in_ker_hz {c k} (L : LogicalBasis c k) : Bool :=
  (List.finRange k).all (fun i => c.hz.all (fun row => ! dotBit (L.lx i) row))

/-- Z̄_j commutes with every X-check: `lz j` ⟂ every row of `hx`
    (even overlap, `dotBit = false`). -/
def z_in_ker_hx {c k} (L : LogicalBasis c k) : Bool :=
  (List.finRange k).all (fun j => c.hx.all (fun row => ! dotBit (L.lz j) row))

/-- Symplectic pairing δ_ij: X̄_i anticommutes Z̄_j iff `i = j`.
    `dotBit (lx i) (lz j)` is the GF(2) overlap bit = the symplectic
    anticommutation indicator (see `CSSCode.xStab_zStab_commutes`). -/
def pairs_delta {c k} (L : LogicalBasis c k) : Bool :=
  (List.finRange k).all (fun i => (List.finRange k).all (fun j =>
    dotBit (L.lx i) (L.lz j) == decide (i = j)))

/-- Headline decidable validity.  Independence-mod-stabilizers (GF(2) rank)
    is deferred to a later module; this captures commute-with-stabilizers
    (`x_in_ker_hz` ∧ `z_in_ker_hx`) plus the δ_ij pairing (`pairs_delta`),
    which already pins the declared `lx`/`lz` as genuine independent logical
    operators when `k` matches the code's true logical dimension. -/
def valid {c k} (L : LogicalBasis c k) : Bool :=
  L.x_in_ker_hz && L.z_in_ker_hx && L.pairs_delta

/-! ## Connection to lattice surgery -/

/-- The surgery `target_pauli` for measuring logical Z̄_i: the i-th Z-logical
    support, zero-extended onto an `ancilla_n`-qubit ancilla block.  This is
    exactly the vector a `SurgeryGadget.target_pauli` must equal (its
    `targets_logical_correctly` row-span identity is qianxu's kernel
    condition ⟨ℒ⟩ = f_X'ᵀ ker(H_X'ᵀ) with this target). -/
def toSurgeryTargetZ {c k} (L : LogicalBasis c k) (i : Fin k) (ancilla_n : Nat) : BoolVec :=
  L.lz i ++ zero_vec ancilla_n

/-- The surgery `target_pauli` for measuring logical X̄_i: the i-th X-logical
    support, zero-extended onto an `ancilla_n`-qubit ancilla block. -/
def toSurgeryTargetX {c k} (L : LogicalBasis c k) (i : Fin k) (ancilla_n : Nat) : BoolVec :=
  L.lx i ++ zero_vec ancilla_n

end LogicalBasis

/-! ## Worked instance: the Steane [[7,1,3]] code -/

/-- The Steane [[7,1,3]] CSS code.  Both `hx` and `hz` are the three
    weight-4 rows of the `[7,4]` Hamming parity-check matrix. -/
def steaneCSS : CSSCode :=
  { n := 7
    hx := [ [false, false, false, true,  true,  true,  true ],
            [false, true,  true,  false, false, true,  true ],
            [true,  false, true,  false, true,  false, true ] ]
    hz := [ [false, false, false, true,  true,  true,  true ],
            [false, true,  true,  false, false, true,  true ],
            [true,  false, true,  false, true,  false, true ] ] }

/-- The Steane code is well-shaped (all rows length 7). -/
example : steaneCSS.well_shaped = true := by decide

/-- The Steane code satisfies the CSS commutation condition `H_X H_Z^T = 0`
    (every pair of weight-4 Hamming rows overlaps in an even number of
    positions). -/
example : steaneCSS.css_condition = true := by decide

/-- A logical basis for Steane, `k = 1`.  The single logical qubit uses the
    all-ones weight-7 vector for BOTH X̄ and Z̄:
      * overlap with each weight-4 Hamming row = 4 (even) ⇒ commutes with
        every X- and Z-check;
      * overlap of X̄ with Z̄ = 7 (odd) ⇒ they anticommute, giving δ_00. -/
def steaneLogical : LogicalBasis steaneCSS 1 :=
  { lx := fun _ => List.replicate 7 true
    lz := fun _ => List.replicate 7 true }

/-- **Worked-instance validity**: the declared Steane logical basis is valid
    (commutes with all stabilizers and realises the δ_ij pairing). -/
theorem steaneLogical_valid : steaneLogical.valid = true := by decide

/-- Smoke: the Z̄_0 surgery target, zero-extended onto a 2-qubit ancilla
    block, has length 7 + 2 = 9. -/
example : (steaneLogical.toSurgeryTargetZ 0 2).length = 9 := by decide

/-- Smoke: the X̄_0 surgery target on the same ancilla block also has
    length 9. -/
example : (steaneLogical.toSurgeryTargetX 0 2).length = 9 := by decide

end FormalRV.QEC
