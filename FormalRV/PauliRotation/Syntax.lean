import FormalRV.PPM.Syntax.Program

/-!
# Syntax of the Pauli-rotation IR

This module defines the Pauli-rotation IR, the Litinski layer between the logical circuit IRs and
the PPM program IR: rotations `Rot` (`e^{−iθP}` with a sign `neg` and an angle `RAngle` in
`{π, π/2, π/4, π/8}`), layers `RotLayer` of pairwise commuting rotations executable in parallel,
and programs `RotProg` as lists of layers, so program length is the parallel logical depth. The
angle levels are the global phase `−1` (`π`), the Pauli itself up to phase (`π/2`), the Clifford
level (`π/4`) and the T level (`π/8`), the only non-Clifford one; rotations act on logical data
qubits only. It defines the decidable commutation test `commF` (from `acCount`), well-formedness
(`Rot.wf`, `RotLayer.wf`, `RotProg.wf`), widths, and the structural laws `layerComm_append`,
`RotProg.wf_append` and `RotProg.width_append`. The module imports only the sparse Pauli-product
syntax `PPM/Syntax/Program.lean`, so the `Resource` counters can walk this tree.

## Conventions

The pipeline is: compile a circuit to rotations, group commuting rotations into parallel layers,
then lower to PPM programs. Angles are full-angle Litinski `P_θ = e^{−iθP}`: `S = Z_{π/4}`, and `H`
and `CNOT` are products of `±π/4` rotations; `T = Z_{π/8}`, so the `π/8` count (`countPi8`) is the
T-count. Signs are needed because `T†`/`S†` rotations occur in the seven-rotation CCZ phase
polynomial and in the CNOT/H decompositions. Ancilla qubits appear only when `π/8` rotations are
lowered to PPM measurements, not at this layer.
-/

namespace FormalRV.PauliRotation

open FormalRV.PPM.Prog

/-! ## §1. Rotation angles. -/

/-- A discrete rotation angle `θ ∈ {π, π/2, π/4, π/8}` (full-angle Litinski
convention `e^{-iθP}`): `pi` = global phase, `piHalf` = Pauli level,
`piQuarter` = Clifford level, `piEighth` = T level (non-Clifford). -/
inductive RAngle where
  | pi | piHalf | piQuarter | piEighth
  deriving Repr, DecidableEq

/-- The angle in units of π/8 (for merge arithmetic: `pi` = 8, …, `piEighth`
= 1). -/
def RAngle.eighths : RAngle → Nat
  | .pi => 8 | .piHalf => 4 | .piQuarter => 2 | .piEighth => 1

/-! ## §2. Rotations, layers, programs. -/

/-- One Pauli-product rotation `e^{∓iθ·axis}` (`neg = true` is the `+i`
direction, i.e. angle `−θ`: `T† = Z_{−π/8}`).  The axis is a sparse
canonical Pauli product on the logical data qubits — no ancillas at this
layer. -/
structure Rot where
  neg   : Bool
  angle : RAngle
  axis  : PauliProduct
  deriving Repr, DecidableEq

/-- A parallel layer: rotations whose axes pairwise commute (enforced by
`RotLayer.wf`), hence simultaneously executable.  One layer = one unit of
parallel logical depth. -/
abbrev RotLayer := List Rot

/-- A Pauli-rotation program: a sequence of parallel layers. -/
abbrev RotProg := List RotLayer

/-! ## §3. Commutation of sparse Pauli products (decidable, structural).

Two Pauli products commute iff the number of qubits where both act with
different kinds is even.  The check is a structural `countP`, so it kernel-
evaluates (`decide` works on concrete layers). -/

/-- Does `f`'s qubit appear in `Q` with a different (anticommuting) kind? -/
def overlapMismatch (Q : PauliProduct) (f : PFactor) : Bool :=
  match Q.find? (fun g => g.qubit == f.qubit) with
  | some g => g.kind != f.kind
  | none   => false

/-- The number of anticommuting overlap positions between two products. -/
def acCount (P Q : PauliProduct) : Nat := P.countP (overlapMismatch Q)

/-- **Commutation test**: `P` and `Q` commute iff the anticommuting overlap
count is even. -/
def commF (P Q : PauliProduct) : Bool := acCount P Q % 2 == 0

/-! ## §4. Well-formedness (decidable). -/

/-- A rotation is well-formed when its axis is canonical and nonempty.
(`pi` rotations are also well-formed — they are global phases, removable by
the optimizer, but the compiler is allowed to emit them.) -/
def Rot.wf (r : Rot) : Bool := sortedStrict r.axis && !r.axis.isEmpty

/-- All ordered pairs in the layer commute (suffices: commutation of the
underlying products is symmetric). -/
def layerComm : RotLayer → Bool
  | []     => true
  | r :: t => t.all (fun s => commF r.axis s.axis) && layerComm t

/-- **Layer well-formedness**: every rotation well-formed, all axes pairwise
commuting — the layer is executable in parallel. -/
def RotLayer.wf (L : RotLayer) : Bool := L.all Rot.wf && layerComm L

/-- **Program well-formedness**: every layer well-formed. -/
def RotProg.wf (p : RotProg) : Bool := p.all RotLayer.wf

/-! ## §5. Space dimensions (the honest space readouts). -/

/-- Quantum width of a rotation: the qubits its axis touches. -/
def Rot.width (r : Rot) : Nat := r.axis.width

/-- Quantum width of a layer. -/
def RotLayer.width : RotLayer → Nat
  | []     => 0
  | r :: t => max r.width (RotLayer.width t)

/-- **Quantum width** of a program: the number of logical qubits it touches.
There are no ancillas at this layer, so this is the data width. -/
def RotProg.width : RotProg → Nat
  | []     => 0
  | L :: p => max L.width (RotProg.width p)

/-! ## §6. Structural laws. -/

/-- Appending parallel layers: the result is pairwise-commuting iff both
parts are and every cross pair commutes. -/
theorem layerComm_append (L M : RotLayer) :
    layerComm (L ++ M) = true ↔
      (layerComm L = true ∧ layerComm M = true ∧
        ∀ r ∈ L, ∀ s ∈ M, commF r.axis s.axis = true) := by
  induction L with
  | nil => simp [layerComm]
  | cons r t ih =>
      simp only [List.cons_append, layerComm, Bool.and_eq_true,
        List.all_append, List.all_eq_true, ih, List.mem_cons]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
        refine ⟨⟨h1, h3⟩, h4, ?_⟩
        rintro r' (rfl | hr) s hs
        · exact h2 s hs
        · exact h5 r' hr s hs
      · rintro ⟨⟨h1, h3⟩, h4, h5⟩
        exact ⟨⟨h1, fun s hs => h5 r (.inl rfl) s hs⟩, h3, h4,
          fun r' hr s hs => h5 r' (.inr hr) s hs⟩

theorem RotProg.wf_append (p q : RotProg) :
    RotProg.wf (p ++ q) = (RotProg.wf p && RotProg.wf q) := by
  simp [RotProg.wf, List.all_append]

theorem RotProg.width_append (p q : RotProg) :
    RotProg.width (p ++ q) = max (RotProg.width p) (RotProg.width q) := by
  induction p with
  | nil => simp [RotProg.width]
  | cons L t ih =>
      show max L.width (RotProg.width (t ++ q)) = _
      rw [ih]
      show max L.width (max (RotProg.width t) (RotProg.width q))
          = max (max L.width (RotProg.width t)) (RotProg.width q)
      omega

/-! ## §7. Smoke checks (kernel-decidable). -/

-- X[0]X[1] vs Z[1]Z[2]: one anticommuting overlap (qubit 1) — anticommute.
example : commF [⟨0, .x⟩, ⟨1, .x⟩] [⟨1, .z⟩, ⟨2, .z⟩] = false := by decide
-- X[0]X[1] vs Z[0]Z[1]: two anticommuting overlaps — commute.
example : commF [⟨0, .x⟩, ⟨1, .x⟩] [⟨0, .z⟩, ⟨1, .z⟩] = true := by decide
-- Disjoint supports always commute.
example : commF [⟨0, .x⟩] [⟨5, .z⟩] = true := by decide
-- Same axis commutes with itself.
example : commF [⟨0, .x⟩, ⟨3, .z⟩] [⟨0, .x⟩, ⟨3, .z⟩] = true := by decide

-- A parallel layer of two disjoint T-level rotations is well-formed …
example : RotLayer.wf
    [⟨false, .piEighth, [⟨0, .z⟩]⟩, ⟨false, .piEighth, [⟨1, .z⟩]⟩] = true := by
  decide
-- … and so is the XX‖ZZ overlapping-but-commuting pair.
example : RotLayer.wf
    [⟨false, .piQuarter, [⟨0, .x⟩, ⟨1, .x⟩]⟩,
     ⟨true,  .piQuarter, [⟨0, .z⟩, ⟨1, .z⟩]⟩] = true := by decide
-- An anticommuting pair is not a parallel layer.
example : RotLayer.wf
    [⟨false, .piEighth, [⟨0, .x⟩]⟩, ⟨false, .piEighth, [⟨0, .z⟩]⟩] = false := by
  decide

example : RotProg.width
    [[⟨false, .piEighth, [⟨0, .z⟩, ⟨4, .x⟩]⟩], [⟨true, .pi, [⟨2, .y⟩]⟩]] = 5 := by
  decide

end FormalRV.PauliRotation
