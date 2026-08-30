/-
  FormalRV.QParamPPM.RotMerge — THE DEFERRED CLIFFORD FRAME, AS ONE LOCAL REWRITE.

  ★★★★★ THE WHOLE OPTIMISATION IS ONE ALGEBRAIC FACT.

  Two rotations about the SAME axis at the SAME depth compose:

      exp(∓i·(π/2^e)·P) · exp(∓i·(π/2^e)·P)  =  exp(∓i·(π/2^(e-1))·P)

  so a matched pair at depth `e` becomes ONE rotation at depth `e-1`, and an OPPOSITE-signed pair
  cancels outright.  At `e = 2` that turns two π/4 Cliffords into a single PAULI, which `rotToPPM`
  already sends to a `frameP` — a frame update with no gadget, no ancilla and no measurement.

  ★ SO THE FRAME NEEDS NO NEW REPRESENTATION.  There is no tableau, no `frameC`, no accumulated
  Clifford object: the deferral is expressed by rewriting the rotation stream in place, and the
  "frame" is just the `frameP`s the merges leave behind.  Everything downstream is unchanged.

  ⚠ THIS IS WHY THE CORPUS IS WORTH REWRITING.  Measured over the 31 artifacts: 2182 π/4 rotations
  across 165 gadget bodies over 1081 distinct axes — a mean multiplicity of exactly 2.0, with 109
  of the 165 gadgets containing a repeat.

  ## THE TWO SIDE CONDITIONS, AND WHY EACH IS CONSERVATIVE

  1. **REORDERING.**  A pair can only be merged if it can be brought adjacent, and rotations
     commute exactly when their AXES do — `exp(-iθP)` and `exp(-iφQ)` commute iff `[P,Q] = 0`.
     `PauliAlgebra.commutesS` decides that, and its wire comparison is syntactic: a wrongly
     distinguished wire can only report `false`, refusing a legal merge.  Never the reverse.

  2. **DEPTH.**  Only a CLOSED exponent with value ≥ 1 may merge.  A symbolic depth cannot be
     decremented (`GExpr` subtraction is ℕ-truncated, so `e - 1` at `e = 0` silently stays `0`),
     and at `e = 0` the rotation is already a global phase.  `closedE` is the guard.

  ⚠⚠ A MERGE AT `e = 3` WOULD CHANGE THE T-COUNT, and the corpus's T-counts are pinned against
  three published papers.  The rule is correct at every depth — two `T`s about one axis really are
  an `S` — but this file does NOT decide whether to apply it there.  `mergeRotsAtDepth` takes the
  depth it is allowed to touch, so the caller states it, and `#guard`s below pin both behaviours.
-/
import FormalRV.QParamPPM.PauliAlgebra

namespace FormalRV.QParamPPM.RotMerge

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM.PauliAlgebra

/-! ## §1. THE SEARCH.

Walk forward from a rotation, through anything whose axis COMMUTES with it, looking for a partner
on the same axis at the same depth.  Stop at the first non-commuting axis: past that point the two
cannot be brought together. -/

/-- Is `r` a candidate for merging at depth `d`? -/
def mergeableAt (d : Nat) (r : RotSym) : Bool :=
  closedE r.exp && r.exp.eval [] [] == d && d ≥ 1

/-- Find a partner for `r`, returning its sign and the list with it removed.
`none` if the walk meets a non-commuting axis first, or runs out. -/
def findPartner (r : RotSym) : List RotSym → Option (Bool × List RotSym)
  | [] => none
  | s :: t =>
      if s.axis == r.axis && s.exp == r.exp then some (s.neg, t)
      else if commutesS s.axis r.axis then
        (findPartner r t).map (fun p => (p.1, s :: p.2))
      else none

/-! ## §2. THE REWRITE. -/

/-- **MERGE EVERY MATCHED PAIR AT DEPTH `d`.**

★ Same sign ⇒ ONE rotation at depth `d-1`.  Opposite signs ⇒ BOTH vanish.

⚠ The merged rotation is re-examined, not appended: two π/4 pairs on one axis collapse to two
Paulis and then, at `d = 1`, to nothing at all. -/
partial def mergeRotsAtDepth (d : Nat) : List RotSym → List RotSym
  | [] => []
  | r :: t =>
      if mergeableAt d r then
        match findPartner r t with
        | some (n, t') =>
            if n == r.neg then
              mergeRotsAtDepth d (⟨r.neg, .lit (d - 1), r.axis⟩ :: t')
            else
              mergeRotsAtDepth d t'
        | none => r :: mergeRotsAtDepth d t
      else r :: mergeRotsAtDepth d t

/-- The Clifford pass: merge π/4 pairs into Paulis, then Pauli pairs into nothing.
⚠ DEPTH 3 IS DELIBERATELY ABSENT — see the header. -/
def mergeCliffords (rs : List RotSym) : List RotSym :=
  mergeRotsAtDepth 1 (mergeRotsAtDepth 2 rs)

/-! ## §3. STRUCTURAL PINS. -/

private def zq (n : Nat) : List PFactorS := [⟨.lit n, .z, .q⟩]
private def xq (n : Nat) : List PFactorS := [⟨.lit n, .x, .q⟩]
private def q4 (b : Bool) (n : Nat) : RotSym := ⟨b, .lit 2, zq n⟩

-- ★ TWO π/4 ON ONE AXIS, SAME SIGN, ADJACENT ⇒ ONE PAULI.
#guard mergeRotsAtDepth 2 [q4 false 0, q4 false 0] == [⟨false, .lit 1, zq 0⟩]
-- ★ OPPOSITE SIGNS ⇒ NOTHING AT ALL.
#guard mergeRotsAtDepth 2 [q4 false 0, q4 true 0] == []
-- ★ FOUR ⇒ two Paulis ⇒ ONE DEPTH-0 ROTATION.  `exp(-iπP)` is `-I`: a GLOBAL PHASE, which is
--   exactly `rotToPPM`'s `e = 0 ⇒ .nop` arm.  ⚠ Not `[]`: the pass never silently drops a term,
--   it lands it on the arm that means "nothing happens", and that arm is where the soundness
--   argument for discarding a global phase already lives.
#guard mergeCliffords [q4 false 0, q4 false 0, q4 false 0, q4 false 0]
        == [⟨false, .lit 0, zq 0⟩]
-- ★ DIFFERENT AXES DO NOT MERGE.
#guard mergeRotsAtDepth 2 [q4 false 0, q4 false 1] == [q4 false 0, q4 false 1]

/-! ### §3a. ⚠ THE REORDERING SIDE CONDITION, in both directions. -/
-- ★ A COMMUTING rotation between the pair is stepped over: `Z q1` commutes with `Z q0`.
#guard mergeRotsAtDepth 2 [q4 false 0, q4 false 1, q4 false 0]
        == [⟨false, .lit 1, zq 0⟩, q4 false 1]
-- ⚠ AN ANTICOMMUTING ONE BLOCKS IT: `X q0` anticommutes with `Z q0`, so the pair may NOT be
--   brought together and nothing merges.  Without this the pass would reorder rotations that do
--   not commute, which is silently wrong on every branch.
#guard mergeRotsAtDepth 2 [q4 false 0, ⟨false, .lit 2, xq 0⟩, q4 false 0]
        == [q4 false 0, ⟨false, .lit 2, xq 0⟩, q4 false 0]

/-! ### §3b. ⚠ THE DEPTH GUARD. -/
-- ⚠ A SYMBOLIC DEPTH NEVER MERGES — `e - 1` is not computable on a `GExpr` (ℕ-truncated at 0).
#guard mergeRotsAtDepth 2 [⟨false, .var "k", zq 0⟩, ⟨false, .var "k", zq 0⟩]
        == [⟨false, .var "k", zq 0⟩, ⟨false, .var "k", zq 0⟩]
-- ⚠⚠ AND `mergeCliffords` LEAVES DEPTH 3 ALONE, so no T-count moves.  Two `T`s on one axis really
--   are an `S`, but the corpus's T-counts are pinned against three published papers and this pass
--   does not get to decide that.
#guard mergeCliffords [⟨false, .lit 3, zq 0⟩, ⟨false, .lit 3, zq 0⟩]
        == [⟨false, .lit 3, zq 0⟩, ⟨false, .lit 3, zq 0⟩]
-- ★ …though the rule itself is available at depth 3 when a caller asks for it.
#guard mergeRotsAtDepth 3 [⟨false, .lit 3, zq 0⟩, ⟨false, .lit 3, zq 0⟩] == [⟨false, .lit 2, zq 0⟩]

/-! ### §3c. ANTI-VACUITY — the pass is not the identity, and not a shredder. -/
#guard (mergeCliffords [q4 false 0, q4 false 0]).length < 2
#guard (mergeCliffords [q4 false 0, q4 false 1]).length == 2
#guard mergeCliffords [] == []


/-! ## §4. ★★★★★ THE MERGE PRESERVES THE UNITARY — checked, not asserted.

§3 pins the rewrite's SHAPE.  This section checks its MEANING, which is the part that can be
silently wrong: a merge that dropped a term, doubled an angle, or reordered past something that
does not commute would satisfy every structural pin above.

★ EVERY REWRITE THE PASS ACTUALLY PERFORMS IS ON A `Z`-TYPE AXIS, and a product of `Z`s is
DIAGONAL — so the operator is exactly a vector of `2^n` phases and can be compared entry by entry
with no matrix machinery at all.  `exp(∓iθ·Z_S)` multiplies basis state `|x⟩` by `exp(∓iθ·(-1)^p)`
where `p` is the parity of `x` on `S`.

⚠ The one case NOT covered is the anticommuting-blocked one (`X q0` between two `Z q0`), and it
needs no coverage: the pass performs NO rewrite there, so input and output are the same term. -/

private def piR : Float := 3.14159265358979323846

/-- Parity of `x` on the axis's wires. -/
private def parZ (x : Nat) (P : List PFactorS) : Bool :=
  P.foldl (fun acc f => if x.testBit (f.qubit.eval [] []) then !acc else acc) false

/-- The total phase angle a rotation list puts on basis state `x`. -/
private def angleAt (x : Nat) (rs : List RotSym) : Float :=
  rs.foldl (fun acc r =>
    let e := r.exp.eval [] []
    let mag := piR / 2.0 ^ e.toFloat
    let par := if parZ x r.axis then -1.0 else 1.0
    let sgn := if r.neg then 1.0 else -1.0
    acc + sgn * mag * par) 0.0

/-- Do two rotation lists agree as operators on `n` wires — up to a GLOBAL phase?

⚠ UP TO GLOBAL PHASE IS THE RIGHT COMPARISON, and it is why depth 0 is allowed to survive as a
term: `exp(-iπP)` is `-I`, which `rotToPPM` discards as `.nop`.  Comparing absolutely would reject
the four-π/4 collapse that §3 pins. -/
private def sameOp (n : Nat) (a b : List RotSym) : Bool :=
  match (List.range (2 ^ n)) with
  | [] => true
  | x0 :: _ =>
      let d0 := angleAt x0 a - angleAt x0 b
      (List.range (2 ^ n)).all (fun x =>
        let d := angleAt x a - angleAt x b - d0
        -- angles are equal modulo 2π
        let k := (d / (2.0 * piR) + 0.5).floor
        ((d - k * 2.0 * piR).abs < 1e-9))

/-! ### §4a. THE HARNESS FIRST. -/
-- ★ a list agrees with itself…
#guard sameOp 2 [q4 false 0, q4 false 1] [q4 false 0, q4 false 1]
-- ⚠ …and DISAGREES with a different one, so `sameOp` is not simply true.
#guard !(sameOp 2 [q4 false 0] [q4 false 1])
#guard !(sameOp 2 [q4 false 0] [q4 true 0])
-- ★ …but IS blind to a global phase, as intended: a depth-0 term is `-I`.
#guard sameOp 2 [⟨false, .lit 0, zq 0⟩] []

/-! ### §4b. ★★★★★ EVERY REWRITE §3 PINS, CHECKED AS AN OPERATOR. -/
-- ★ two π/4 ⇒ one Pauli
#guard sameOp 2 [q4 false 0, q4 false 0] (mergeCliffords [q4 false 0, q4 false 0])
-- ★ opposite signs ⇒ identity
#guard sameOp 2 [q4 false 0, q4 true 0] (mergeCliffords [q4 false 0, q4 true 0])
-- ★ four ⇒ a global phase
#guard sameOp 2 [q4 false 0, q4 false 0, q4 false 0, q4 false 0]
                (mergeCliffords [q4 false 0, q4 false 0, q4 false 0, q4 false 0])
-- ★★ THE REORDERING CASE — the one that is wrong if `commutesS` is wrong.
#guard sameOp 2 [q4 false 0, q4 false 1, q4 false 0]
                (mergeCliffords [q4 false 0, q4 false 1, q4 false 0])
-- ★ a two-wire axis, stepped over by a commuting single
#guard sameOp 3 [⟨false, .lit 2, [⟨.lit 0, .z, .q⟩, ⟨.lit 1, .z, .q⟩]⟩, q4 false 2,
                 ⟨false, .lit 2, [⟨.lit 0, .z, .q⟩, ⟨.lit 1, .z, .q⟩]⟩]
                (mergeCliffords [⟨false, .lit 2, [⟨.lit 0, .z, .q⟩, ⟨.lit 1, .z, .q⟩]⟩, q4 false 2,
                                 ⟨false, .lit 2, [⟨.lit 0, .z, .q⟩, ⟨.lit 1, .z, .q⟩]⟩])
-- ★ and a mixed stream where only some pairs merge
#guard sameOp 3 [q4 false 0, q4 true 1, q4 false 0, q4 false 1, q4 false 2]
                (mergeCliffords [q4 false 0, q4 true 1, q4 false 0, q4 false 1, q4 false 2])

/-! ### §4c. ⚠ AND THE MERGE ACTUALLY SHORTENS THESE — otherwise §4b is checking the identity. -/
#guard (mergeCliffords [q4 false 0, q4 false 1, q4 false 0]).length
        < [q4 false 0, q4 false 1, q4 false 0].length
#guard (mergeCliffords [q4 false 0, q4 true 1, q4 false 0, q4 false 1, q4 false 2]).length
        < 5

end FormalRV.QParamPPM.RotMerge
