import FormalRV.QParamPPM.Ast
import FormalRV.PPM.Syntax.Core

/-!
# Commutation of symbolic Pauli products

This module decides whether two symbolic Pauli products commute, the decision that deferring the
Clifford frame within a gadget needs at every rotation. `commutesS` compares wires syntactically and
is validated exhaustively against the ground definition, and its unsoundness on symbolic wires is
exhibited. The three-valued decision `commutesS?` (with `commutesD?` under a `DistinctWires`
witness) answers only when it knows and agrees with the ground answer wherever it commits.

The Clifford frame is deferred within a gadget and flushed at that gadget's end, so every gadget
meets its own specification and hands no obligation to its caller. Deferral asks, at each rotation,
whether the frame commutes with the next axis; for Pauli products that is the parity of the wires
where both are non-identity and the kinds differ. The ground truth is `PauliString.commutes`
(`PPM/Syntax/Core.lean`), defined through phase-carrying multiplication, and §3 checks `commutesS`
against it on every pair of products on two wires (256) and on three (4096).

## Symbolic wires

A `PFactorS.qubit` is a `GExpr`, so `base + i` and `base + j` are not decidably equal; that needs
the program's parameter constraints, and `QppmFile.requires?` is an unevaluated string. Treating
syntactically distinct expressions as distinct wires is sound only under the gadget's own
`requires`, as a hypothesis discharged per gadget. It is not conservative: `factorAnti` needs
`a.qubit == b.qubit` to count a position, so reading one wire as two removes an anticommuting
position, and `commutesS` can answer `true` where the truth is `false` (§3c), the direction in which
`RotMerge.findPartner` authorises a reorder. A reordering caller must use `commutesS?` (§4).

An indexed product `∏_{j ∈ [lo,hi)}`, the shape a frame deferred across a symbolic-bound loop would
need, makes this sharper: `∏_{j<n} Z_{a+j}` and `∏_{j<n} X_{a+j}` anticommute at `n` positions and
so commute iff `n` is even, a parity of a symbolic overlap that syntax cannot decide. Such an arm
needs the three-valued `Option Bool` decision, never a `Bool`.
-/

namespace FormalRV.QParamPPM.PauliAlgebra

open FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang
-- Three inductives are called `Pauli` in this tree (`FormalRV/PPM/Syntax/Core.lean`,
--   `Pauli` in `FormalRV/PPM/Syntax/PauliSemantics.lean`, `FormalRV/PPM/Syntax/Core.lean`).  The
--   ground truth validated against below is BQCode's, and it is named explicitly for that reason.
open FormalRV.BQCode (Pauli PauliString)

/-! ## §1. The decision. -/

/-- Do these two factors act on the same wire with different kinds — i.e. anticommute?

Same register as well as same index: `q[0]` and `anc[0]` are different wires. Forgetting the
register would fuse the data band with the magic-state sites. -/
def factorAnti (a b : PFactorS) : Bool :=
  a.reg == b.reg && a.qubit == b.qubit && a.kind != b.kind

/-- **Do two symbolic Pauli products commute?**  The parity of anticommuting positions.

A sparse product lists only its non-identity factors, so every pair that meets on a wire with
differing kinds contributes one anticommutation and nothing else does. -/
def commutesS (P Q : List PFactorS) : Bool :=
  P.foldl (fun acc p => Q.foldl (fun a q => if factorAnti p q then !a else a) acc) true

/-- A product must name each wire at most once, or the parity argument above is wrong.
Every producer in this repo builds axes that way; this is the guard that says so. -/
def wellFormedAxis (P : List PFactorS) : Bool :=
  P.all (fun p => (P.filter (fun q => q.reg == p.reg && q.qubit == p.qubit)).length == 1)

/-! ## §2. The algebra. -/

theorem commutesS_nil_left (Q : List PFactorS) : commutesS [] Q = true := rfl

/-! ## §3. Exhaustive validation against the ground definition.

`PauliString.commutes A B := (PauliString.mul A B).1 = (PauliString.mul B A).1`
(`PauliString.commutes` in `FormalRV/PPM/Syntax/Core.lean`) — phase-carrying multiplication, not a
reimplementation of the parity rule, so agreeing with it is real evidence and not a restatement. -/

private def pauliOfNat : Nat → Pauli
  | 0 => .I | 1 => .X | 2 => .Y | _ => .Z

private def kindOfNat : Nat → Option PKind
  | 0 => none | 1 => some .x | 2 => some .y | _ => some .z

/-- Wire `j` of assignment `i` carries the Pauli coded by base-4 digit `j`. -/
private def denseOfNat (n i : Nat) : PauliString :=
  (List.range n).map (fun j => pauliOfNat ((i / 4 ^ j) % 4))

/-- The same assignment as a sparse symbolic axis — identity wires simply absent. -/
private def sparseOfNat (n i : Nat) : List PFactorS :=
  (List.range n).filterMap (fun j =>
    (kindOfNat ((i / 4 ^ j) % 4)).map (fun k => (⟨.lit j, k, .q⟩ : PFactorS)))

/-! **Every pair of Pauli products on two wires** — 256 pairs. -/
#guard (List.range (4 ^ 2)).all (fun a => (List.range (4 ^ 2)).all (fun b =>
  commutesS (sparseOfNat 2 a) (sparseOfNat 2 b)
    == PauliString.commutes (denseOfNat 2 a) (denseOfNat 2 b)))

/-! **And on three wires** — 4096 pairs.  Three is where a product can anticommute in two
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
-- `X⊗X` vs `Z⊗Z`: anticommutes at both positions, therefore commutes.  This is the case a
--   non-parity rule gets wrong, and `FormalRV/PPM/Syntax/Core.lean` pins the same fact downstream.
#guard commutesS [⟨.lit 0, .x, .q⟩, ⟨.lit 1, .x, .q⟩] [⟨.lit 0, .z, .q⟩, ⟨.lit 1, .z, .q⟩] = true
#guard commutesS [⟨.lit 0, .x, .q⟩] [⟨.lit 0, .z, .q⟩] = false

/-! ### §3b. The register is part of the wire. -/
#guard commutesS [⟨.lit 0, .x, .q⟩] [⟨.lit 0, .z, .anc⟩] = true
#guard commutesS [⟨.lit 0, .x, .anc⟩] [⟨.lit 0, .z, .anc⟩] = false

/-! ### §3c. Symbolic wires: the unsound direction, exhibited.

`base+i` and `base+j` are read as distinct, so they are reported to commute.  If `i = j` they are in
truth the same wire and anticommute — so the answer below is wrong in the direction that authorises
a reorder, never one that refuses a legal merge.  §4 carries the three-valued decision that
fixes it. -/
#guard commutesS [⟨.add (.var "base") (.var "i"), .x, .q⟩]
                 [⟨.add (.var "base") (.var "j"), .z, .q⟩] = true
-- …and when they are syntactically equal, the anticommutation is seen.
#guard commutesS [⟨.add (.var "base") (.var "i"), .x, .q⟩]
                 [⟨.add (.var "base") (.var "i"), .z, .q⟩] = false

/-! ## §4. The three-valued decision — because §1's is unsound on symbolic wires.

The "safe direction" argument (syntactic wire comparison can only refuse a legal merge, never
authorise an illegal one) is inverted, and §3c exhibits it.

`factorAnti` requires `a.qubit == b.qubit` to report an anticommuting position.  So the set of
positions `commutesS` counts is a **subset** of the true set: reading one wire as two *removes* a
position from the parity and can never add one.  That argument's rationale — *"an extra
anticommuting position"* — names the one thing this code provably cannot do.

And the withdrawn claim is an **exclusivity** claim, which is the part that is false.  Be precise
about the two levels, because they behave differently:

* **At a position** the error is one-directional — positions are only ever missed.
* **At the `Bool`** the missed positions enter a parity, so an odd number of them flips the answer
  and it can land either way.  One missed position on an otherwise-commuting pair gives
  `commutesS = true` where the truth is `false`; two true positions with one missed gives
  `commutesS = false` where the truth is `true`.

So the rule is not conservative in either direction, and in particular the correctness-costing one —
`true` where the truth is `false` — is exactly what §3c pins.  `RotMerge.findPartner` spends `true`
on **authorising a reorder**, so that is the direction that costs a wrong program.  §3c's own
`#guard` is the witness: `commutesS [X (base+i)] [Z (base+j)] = true`, and at `i = j` those two
operators anticommute.

`commutesS?` is sound under either parity, which is why it does not have to know which.  It
refuses on any undecidable position rather than reasoning about how many there are — see the
poisoning guard in §4a.

So the indexed-product warning is not a future hazard.  It says the safe-direction argument
*inverts* for an indexed product.  It is already inverted for a plain symbolic index, and the fix it
prescribes — *"a three-valued decision, `Option Bool`, where `none` means not decidable here, so 'I
cannot tell' is representable and every caller must handle it by type"* — is needed **now**.

What survives of the original argument, and it is the useful half.  A merge is still sound under
the gadget's own `requires` — syntactically distinct wire expressions really are distinct wires in
every program that declares them so.  But that is an **assumption discharged per gadget**, not a
free lunch, and §1 claimed it was not needed at all.  A caller that cannot discharge it must be able
to see the question; `commutesS?` is how it sees it.

And the decision is far from always `none`, which is why refusing on `none` is affordable.
Two factors of the same kind commute on any wire — `X` with `X`, `Z` with `Z` — so no wire question
arises at all.  That single observation decides most of the corpus's comparisons outright: every
axis `rzRotSym` and `cpRungSym` build is `Z`-type, so a stream of phase rotations is fully decidable
however symbolic its indices are.  The wire question is reached only by a mixed `Z`/`X` pair, which
is what `cxRotsSym` and `hRotsSym` produce. -/

/-- **Wire expressions the caller already knows to be distinct.**

This is the obligation made visible, and it is one the compiler already owes.  A pair `(c, t)`
here asserts `c.eval env aenv ≠ t.eval env aenv` — which is exactly the hypothesis `DictBridge`'s
`bridge_CX` already carries, inherited in turn from the ground `gateRots_denote_applyNat`'s `opsOK`.
`DictBridge.bridge_CX_needs_distinct` proves the gate bridge is false without it.

So a caller who cannot discharge a pair it lists here has no gate theorem either.  Supplying the
witness adds no assumption to the compiler; it moves an assumption that was being made silently into
a value that a proof can quantify over. Passing `[]` is always sound and always weaker. -/
abbrev DistinctWires := List (GExpr × GExpr)

/-- Is this pair on the caller's distinctness list, in either order? -/
def knownDistinct (distinct : DistinctWires) (a b : GExpr) : Bool :=
  distinct.any (fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a))

/-- **Are two symbolic factors on the same wire?**  `none` = not decidable here.

Four cases are decidable and the fifth is not:

| case | answer | why |
|---|---|---|
| different register | `some false` | `PReg` is a closed enum and the bands are allocated apart |
| syntactically equal indices | `some true` | one expression, one wire — no environment needed |
| both indices closed | `some (m == n)` | a closed `GExpr` evaluates, so this is arithmetic |
| on the caller's `distinct` list | `some false` | the caller states it and owes the proof |
| otherwise | **`none`** | needs the program's parameter constraints, which live in an unevaluated `requires` string |

The closed-vs-closed arm is not decoration.  `.lit 0` and `.add (.lit 0) (.lit 0)` are distinct
syntax for one wire, and the corpus's rotation builders emit `.add`-shaped indices throughout, so
"syntactically equal" alone would report `none` on pairs that are plain arithmetic.

The `distinct` arm is consulted **last**, so a caller cannot use it to contradict arithmetic: a
listed pair of closed expressions that evaluate equal is still reported as the same wire. -/
def sameWireD? (distinct : DistinctWires) (a b : PFactorS) : Option Bool :=
  if a.reg != b.reg then some false
  else if a.qubit == b.qubit then some true
  else if closedE a.qubit && closedE b.qubit then
    some (a.qubit.eval [] [] == b.qubit.eval [] [])
  else if knownDistinct distinct a.qubit b.qubit then some false
  else none

/-- **Do two symbolic factors anticommute?**  `none` = not decidable.

The kind test comes first AND it is the one that pays.  Equal kinds commute on every wire, so the
wire question is never asked; only a mixed pair reaches `sameWireD?`. -/
def factorAntiD? (distinct : DistinctWires) (a b : PFactorS) : Option Bool :=
  if a.kind == b.kind then some false else sameWireD? distinct a b

/-- **Do two symbolic Pauli products commute — or is the question undecidable here?**

The parity of anticommuting positions, in `Option Bool`.  One undecidable position poisons the
whole answer: a parity is not monotone, so an unknown position cannot be defaulted either way. -/
def commutesD? (distinct : DistinctWires) (P Q : List PFactorS) : Option Bool :=
  P.foldl (fun acc p => Q.foldl (fun a q =>
    match a, factorAntiD? distinct p q with
    | some acc', some true  => some (!acc')
    | some acc', some false => some acc'
    | _, _ => none) acc) (some true)

/-- **The only answer a reordering may act on.**  `true` exactly when the products are known to
commute; an undecidable pair is refused, not guessed. -/
def commutesDExact (distinct : DistinctWires) (P Q : List PFactorS) : Bool :=
  commutesD? distinct P Q == some true

/-! ### The witness-free specialisations — the same decision with nothing assumed. -/

@[inline] def sameWire? (a b : PFactorS) : Option Bool := sameWireD? [] a b
@[inline] def factorAnti? (a b : PFactorS) : Option Bool := factorAntiD? [] a b
@[inline] def commutesS? (P Q : List PFactorS) : Option Bool := commutesD? [] P Q
@[inline] def commutesSExact (P Q : List PFactorS) : Bool := commutesDExact [] P Q

/-! ### §4a. The defect itself, pinned — with the mutants that must fail. -/
-- The unsound case.  §1 says these two commute.  At `i = j` they are `X q[w]` and `Z q[w]`,
--    which anticommute.  §1 authorises a reorder that is wrong on that parameter point.
#guard commutesS [⟨.add (.var "base") (.var "i"), .x, .q⟩]
                 [⟨.add (.var "base") (.var "j"), .z, .q⟩] = true
-- …and §4 refuses to answer, which is the whole point.
#guard commutesS? [⟨.add (.var "base") (.var "i"), .x, .q⟩]
                  [⟨.add (.var "base") (.var "j"), .z, .q⟩] = none
-- The mutant: the same two symbolic wires, same kind.  §4 must still decide this one, or the
--   three-valued rule is just "refuse whenever anything is symbolic" and deletes every merge.
#guard commutesS? [⟨.add (.var "base") (.var "i"), .z, .q⟩]
                  [⟨.add (.var "base") (.var "j"), .z, .q⟩] = some true
-- And a syntactically equal symbolic pair is still decided — both ways.
#guard commutesS? [⟨.var "w", .x, .q⟩] [⟨.var "w", .z, .q⟩] = some false
#guard commutesS? [⟨.var "w", .x, .q⟩] [⟨.var "w", .x, .q⟩] = some true
-- Closed-but-differently-written indices are arithmetic, not syntax.
#guard commutesS? [⟨.lit 0, .x, .q⟩] [⟨.add (.lit 0) (.lit 0), .z, .q⟩] = some false
#guard commutesS? [⟨.lit 0, .x, .q⟩] [⟨.add (.lit 0) (.lit 1), .z, .q⟩] = some true
-- One unknown position poisons a product even when every other position is decided.
#guard commutesS? [⟨.var "a", .x, .q⟩, ⟨.var "b", .z, .q⟩]
                  [⟨.var "a", .z, .q⟩, ⟨.var "c", .x, .q⟩] = none
-- **And the `Bool` rule errs in *both* directions — the exclusivity claim, refuted at both
--    ends.**  Above: `true` where the truth at `i = j` is `false` (the authorising error).  Here:
--    Two true anticommuting positions of which one is missed, so §1 reports `false` where the truth
--    at `b = c` is `true` (the refusing error the withdrawn claim called the only possible one).
--    §4 refuses both, which is why it never has to count them.
#guard commutesS [⟨.var "a", .x, .q⟩, ⟨.var "b", .z, .q⟩]
                 [⟨.var "a", .z, .q⟩, ⟨.var "c", .x, .q⟩] = false

/-! ### §4b. `commutesS?` agrees with §1's ground-validated answer wherever it commits.

§3 validated `commutesS` exhaustively against `PauliString.commutes` on literal wires.  Every index
in that sweep is a `.lit`, so §4 decides every pair — `none` never occurs — and the two must agree
everywhere.  That makes §4 a strict refinement rather than a different function. -/
#guard (List.range (4 ^ 3)).all (fun a => (List.range (4 ^ 3)).all (fun b =>
  commutesS? (sparseOfNat 3 a) (sparseOfNat 3 b)
    == some (commutesS (sparseOfNat 3 a) (sparseOfNat 3 b))))
-- And the sweep is not vacuously `none`: on literal wires it never is.
#guard (List.range (4 ^ 3)).all (fun a => (List.range (4 ^ 3)).all (fun b =>
  (commutesS? (sparseOfNat 3 a) (sparseOfNat 3 b)).isSome))
-- so `commutesSExact` reproduces the ground definition exactly on the validated fragment.
#guard (List.range (4 ^ 3)).all (fun a => (List.range (4 ^ 3)).all (fun b =>
  commutesSExact (sparseOfNat 3 a) (sparseOfNat 3 b)
    == PauliString.commutes (denseOfNat 3 a) (denseOfNat 3 b)))

/-! ### §4b′. The witness, and what it may and may not buy.

This is the arm that could re-introduce the defect, so it is pinned in both directions. -/
-- The case it exists for: a gate's own two operands.  `bridge_CX` already assumes them distinct.
#guard commutesD? [(.var "c", .var "t")]
                  [⟨.var "c", .z, .q⟩] [⟨.var "c", .z, .q⟩, ⟨.var "t", .x, .q⟩] = some true
-- And without the witness the same question is refused — so the witness is load-bearing, and
--   these two lines together are what make it a stated assumption rather than a silent one.
#guard commutesS? [⟨.var "c", .z, .q⟩] [⟨.var "c", .z, .q⟩, ⟨.var "t", .x, .q⟩] = none
-- A witness may not overrule arithmetic.  Listing two closed expressions that evaluate equal
--   does not make them distinct — the closed arm is consulted first and wins.
#guard commutesD? [(.lit 3, .add (.lit 1) (.lit 2))]
                  [⟨.lit 3, .x, .q⟩] [⟨.add (.lit 1) (.lit 2), .z, .q⟩] = some false
-- Nor syntactic identity: a pair listed against itself is still one wire.
#guard commutesD? [(.var "w", .var "w")] [⟨.var "w", .x, .q⟩] [⟨.var "w", .z, .q⟩] = some false
-- The list is order-blind, as a distinctness relation must be.
#guard commutesD? [(.var "t", .var "c")]
                  [⟨.var "c", .x, .q⟩] [⟨.var "t", .z, .q⟩] = some true
-- An unrelated witness buys nothing — it must name this pair.
#guard commutesD? [(.var "a", .var "b")]
                  [⟨.var "c", .x, .q⟩] [⟨.var "t", .z, .q⟩] = none
-- And the empty witness is exactly §4's decision, so `[]` never strengthens anything.
#guard (List.range (4 ^ 3)).all (fun a => (List.range (4 ^ 3)).all (fun b =>
  commutesD? [] (sparseOfNat 3 a) (sparseOfNat 3 b)
    == commutesS? (sparseOfNat 3 a) (sparseOfNat 3 b)))

/-! ### §4c. The indexed-product hazard the module doc warns about is handled by type, not by care.

The module doc's `∏Z` vs `∏X` example returns `true` from a `Bool` rule and is illegal for odd `n`.
There is no `prod` constructor yet — but when one arrives, `sameWire?`'s fall-through is already
`none`, so an unwritten arm cannot silently authorise anything.  `Bool` had no such floor. -/
#guard commutesS? [⟨.idx "w" (.var "j"), .x, .q⟩] [⟨.idx "w" (.var "k"), .z, .q⟩] = none

end FormalRV.QParamPPM.PauliAlgebra
