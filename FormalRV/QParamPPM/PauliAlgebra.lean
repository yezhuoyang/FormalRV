/-
  FormalRV.QParamPPM.PauliAlgebra — COMMUTATION OF *SYMBOLIC* PAULI PRODUCTS.

  ★★★★★ WHY THIS EXISTS, AND WHY IT IS SOUND TO COMPARE WIRES SYNTACTICALLY.

  The Clifford frame is deferred WITHIN A GADGET and flushed at that gadget's own end — every
  gadget satisfies its own specification and hands no obligation to its caller.  Deferral needs one
  decision, over and over: does the accumulated frame COMMUTE with the next rotation's axis?
  For Pauli products that is a parity — the number of wires where both are non-identity and the
  kinds differ.

  ⚠⚠ **THE WIRE COMPARISON IS SYNTACTIC, AND THAT IS A DELIBERATE, BOUNDED ASSUMPTION.**
  A `PFactorS.qubit` is a `GExpr`, so `base + i` and `base + j` are not decidably equal — in
  general that question needs the program's parameter constraints, and `QppmFile.requires?` is an
  unevaluated `String` (`QParamSpecPPM/Spec.lean` says so outright).  What makes it tractable is
  SCOPE: measured over the 31 shipped artifacts, a gadget body names a MEDIAN OF TWO distinct data
  wires and at most six.  So this file does not decide wire distinctness in general — it treats
  syntactically distinct expressions as distinct wires, which is exactly the gadget's OWN
  `requires`, and which the correctness theorem discharges once per gadget as a hypothesis.

  ★ THE DIRECTION OF THE ERROR IS THE SAFE ONE.  Two expressions that denote the same wire but are
  written differently are read as two wires.  That can only make `commutesS` report `false`
  (an extra anticommuting position) where the truth is `true` — i.e. it can only REFUSE a merge
  that was legal.  It can never authorise an illegal one.  A missed merge costs a gadget; a wrong
  merge would cost correctness.

  ⚠ AND AXES ARE COMPARED AS LISTS, not as sets: `[Z q0, Z q1]` and `[Z q1, Z q0]` are the same
  product but compare unequal.  Also conservative, and unavoidable here — `RotSym.eval`'s docstring
  records why a symbolic axis cannot be sorted (`GExpr` indices are not comparable without an
  environment).

  ⚠⚠⚠ **AND THE SAFE-DIRECTION ARGUMENT ABOVE *INVERTS* FOR AN INDEXED PRODUCT.  READ THIS
  BEFORE ADDING ONE.**  If axes ever gain a `∏_{j ∈ [lo,hi)}` form — the shape a Clifford frame
  deferred across a symbolic-bound loop would need — then

      ∏_{j<n} Z_{a+j}   versus   ∏_{j<n} X_{a+j}

  anticommute at `n` positions, so they commute IFF `n` IS EVEN.  A `prod`-vs-`prod` arm written in
  `factorAnti`'s shape — "different syntax ⇒ different wires ⇒ no anticommuting position ⇒ false"
  — returns **`true`**, i.e. AUTHORISES A MERGE THAT IS ILLEGAL FOR ODD `n`.  That is exactly the
  correctness-costing direction this docstring says can never be taken, and it is a `false` on a
  `Bool`: no arity check and no type error would see it.

  ★ THE FIX, IF THAT DAY COMES, IS A THREE-VALUED DECISION — `Option Bool`, where `none` means NOT
  DECIDABLE HERE — so "I cannot tell" is representable and every caller must handle it by type.
  A `Bool` cannot say it, and the parity of a symbolic overlap is arithmetic, not syntax.  Same
  ruling as the sign field on `.ppmRot`: the type must force the producer to state what it knows.

  ★ VALIDATED EXHAUSTIVELY against the repo's own ground `PauliString.commutes`
  (`PPM/Syntax/Core.lean:271`), which is defined through phase-carrying Pauli multiplication —
  every pair of products on two wires (256) and on three (4096).
-/
import FormalRV.QParamPPM.Ast
import FormalRV.PPM.Syntax.Core

namespace FormalRV.QParamPPM.PauliAlgebra

open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang
-- ⚠ THREE inductives are called `Pauli` in this tree (`PPM/Syntax/Core.lean:34`,
--   `PPM/Syntax/PauliSemantics.lean:55`, `QEC/LatticeSurgery/LaSre.lean:224`).  The ground
--   truth validated against below is BQCode's, and it is named explicitly for that reason.
open FormalRV.BQCode (Pauli PauliString)

/-! ## §1. THE DECISION. -/

/-- Do these two factors act on the SAME wire with DIFFERENT kinds — i.e. anticommute?

⚠ Same REGISTER as well as same index: `q[0]` and `anc[0]` are different wires. Forgetting the
register would fuse the data band with the magic-state sites. -/
def factorAnti (a b : PFactorS) : Bool :=
  a.reg == b.reg && a.qubit == b.qubit && a.kind != b.kind

/-- **DO TWO SYMBOLIC PAULI PRODUCTS COMMUTE?**  The parity of anticommuting positions.

★ A sparse product lists only its non-identity factors, so every pair that meets on a wire with
differing kinds contributes one anticommutation and nothing else does. -/
def commutesS (P Q : List PFactorS) : Bool :=
  P.foldl (fun acc p => Q.foldl (fun a q => if factorAnti p q then !a else a) acc) true

/-- ⚠ A product must name each wire at most once, or the parity argument above is wrong.
Every producer in this repo builds axes that way; this is the guard that says so. -/
def wellFormedAxis (P : List PFactorS) : Bool :=
  P.all (fun p => (P.filter (fun q => q.reg == p.reg && q.qubit == p.qubit)).length == 1)

/-! ## §2. THE ALGEBRA. -/

theorem commutesS_nil_left (Q : List PFactorS) : commutesS [] Q = true := rfl

/-! ## §3. EXHAUSTIVE VALIDATION AGAINST THE GROUND DEFINITION.

`PauliString.commutes A B := (PauliString.mul A B).1 = (PauliString.mul B A).1`
(`PPM/Syntax/Core.lean:271`) — phase-carrying multiplication, not a reimplementation of the parity
rule, so agreeing with it is real evidence and not a restatement. -/

private def pauliOfNat : Nat → Pauli
  | 0 => .I | 1 => .X | 2 => .Y | _ => .Z

private def kindOfNat : Nat → Option PKind
  | 0 => none | 1 => some .x | 2 => some .y | _ => some .z

/-- Wire `j` of assignment `i` carries the Pauli coded by base-4 digit `j`. -/
private def denseOfNat (n i : Nat) : PauliString :=
  (List.range n).map (fun j => pauliOfNat ((i / 4 ^ j) % 4))

/-- The SAME assignment as a sparse symbolic axis — identity wires simply absent. -/
private def sparseOfNat (n i : Nat) : List PFactorS :=
  (List.range n).filterMap (fun j =>
    (kindOfNat ((i / 4 ^ j) % 4)).map (fun k => (⟨.lit j, k, .q⟩ : PFactorS)))

/-! ★★★★★ **EVERY PAIR OF PAULI PRODUCTS ON TWO WIRES** — 256 pairs. -/
#guard (List.range (4 ^ 2)).all (fun a => (List.range (4 ^ 2)).all (fun b =>
  commutesS (sparseOfNat 2 a) (sparseOfNat 2 b)
    == PauliString.commutes (denseOfNat 2 a) (denseOfNat 2 b)))

/-! ★★★★★ **AND ON THREE WIRES** — 4096 pairs.  Three is where a product can anticommute in two
places and commute overall; two wires cannot exhibit that, so the smaller sweep alone would not
distinguish a parity rule from an "any anticommuting position" rule. -/
#guard (List.range (4 ^ 3)).all (fun a => (List.range (4 ^ 3)).all (fun b =>
  commutesS (sparseOfNat 3 a) (sparseOfNat 3 b)
    == PauliString.commutes (denseOfNat 3 a) (denseOfNat 3 b)))

/-! ### §3a. The sweep is not vacuous — both answers occur, and the two-place case is present. -/
#guard (List.range (4 ^ 2)).any (fun a => (List.range (4 ^ 2)).any (fun b =>
  commutesS (sparseOfNat 2 a) (sparseOfNat 2 b) == false))
#guard (List.range (4 ^ 2)).any (fun a => (List.range (4 ^ 2)).any (fun b =>
  commutesS (sparseOfNat 2 a) (sparseOfNat 2 b) == true))
-- ★ `X⊗X` vs `Z⊗Z`: anticommutes at BOTH positions, therefore COMMUTES.  This is the case a
--   non-parity rule gets wrong, and `PPM/Syntax/Core.lean:280` pins the same fact downstream.
#guard commutesS [⟨.lit 0, .x, .q⟩, ⟨.lit 1, .x, .q⟩] [⟨.lit 0, .z, .q⟩, ⟨.lit 1, .z, .q⟩] = true
#guard commutesS [⟨.lit 0, .x, .q⟩] [⟨.lit 0, .z, .q⟩] = false

/-! ### §3b. ⚠ THE REGISTER IS PART OF THE WIRE. -/
#guard commutesS [⟨.lit 0, .x, .q⟩] [⟨.lit 0, .z, .anc⟩] = true
#guard commutesS [⟨.lit 0, .x, .anc⟩] [⟨.lit 0, .z, .anc⟩] = false

/-! ### §3c. ⚠ SYMBOLIC WIRES: the conservative direction, exhibited.

`base+i` and `base+j` are read as DISTINCT, so they are reported to commute.  If `i = j` they are
in truth the same wire and anticommute — so the answer here can be wrong in the direction that
REFUSES a merge, never one that authorises a wrong one. -/
#guard commutesS [⟨.add (.var "base") (.var "i"), .x, .q⟩]
                 [⟨.add (.var "base") (.var "j"), .z, .q⟩] = true
-- ★ …and when they ARE syntactically equal, the anticommutation is seen.
#guard commutesS [⟨.add (.var "base") (.var "i"), .x, .q⟩]
                 [⟨.add (.var "base") (.var "i"), .z, .q⟩] = false

end FormalRV.QParamPPM.PauliAlgebra
