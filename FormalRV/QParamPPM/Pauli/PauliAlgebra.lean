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

  ⚠⚠⚠⚠⚠ **THIS FILE ONCE CLAIMED THE DIRECTION OF THAT ERROR IS THE SAFE ONE.  IT IS THE UNSAFE
  ONE.  §4 CARRIES THE FIX AND THE WITNESS — READ IT BEFORE USING `commutesS`.**  The withdrawn
  claim was: *"Two expressions that denote the same wire but are written differently are read as two
  wires.  That can only make `commutesS` report `false` (an extra anticommuting position) where the
  truth is `true` — i.e. it can only REFUSE a merge that was legal.  It can never authorise an
  illegal one."*

  It is backwards, and §3c below is its own counterexample.  `factorAnti` REQUIRES `a.qubit ==
  b.qubit` before it reports an anticommuting position, so reading one wire as two **removes** a
  position from the parity rather than adding one.  `commutesS` therefore answers `true` (commute)
  where the truth is `false` (anticommute) — and `RotMerge.findPartner` spends `true` on
  AUTHORISING a reorder.  A wrong merge is exactly what the withdrawn sentence promised could not
  happen.

  ★ THE FIRST PARAGRAPH ABOVE SURVIVES INTACT AND IS THE REAL ARGUMENT: the merge is sound under the
  gadget's OWN `requires`, as a hypothesis discharged per gadget.  What does not survive is the idea
  that no hypothesis is needed.  `commutesS?` (§4) is the three-valued decision this docstring's own
  `⚠⚠⚠` prescribes, and every REORDERING caller must route through it.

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

/-! ### §3c. ⚠⚠⚠ SYMBOLIC WIRES: **THE UNSOUND DIRECTION, EXHIBITED.**

`base+i` and `base+j` are read as DISTINCT, so they are reported to COMMUTE.  If `i = j` they are in
truth the same wire and ANTICOMMUTE — so the answer below is wrong in the direction that AUTHORISES
a reorder, never one that refuses a legal merge.  ⚠ This comment used to assert the opposite while
the `#guard` under it showed this; §4 carries the three-valued decision that fixes it. -/
#guard commutesS [⟨.add (.var "base") (.var "i"), .x, .q⟩]
                 [⟨.add (.var "base") (.var "j"), .z, .q⟩] = true
-- ★ …and when they ARE syntactically equal, the anticommutation is seen.
#guard commutesS [⟨.add (.var "base") (.var "i"), .x, .q⟩]
                 [⟨.add (.var "base") (.var "i"), .z, .q⟩] = false

/-! ## §4. ⚠⚠⚠ **THE THREE-VALUED DECISION — BECAUSE §1's IS UNSOUND ON SYMBOLIC WIRES.**

★★★★★ THE HEADER'S "SAFE DIRECTION" ARGUMENT IS INVERTED, AND §3c EXHIBITS IT.

`factorAnti` requires `a.qubit == b.qubit` to report an anticommuting position.  So the set of
positions `commutesS` counts is a **SUBSET** of the true set: reading ONE wire as TWO *removes* a
position from the parity and can never add one.  The header's parenthetical rationale — *"an extra
anticommuting position"* — names the one thing this code provably cannot do.

⚠ AND THE WITHDRAWN CLAIM IS AN **EXCLUSIVITY** CLAIM, WHICH IS THE PART THAT IS FALSE.  Be precise
about the two levels, because they behave differently:

* **AT A POSITION** the error is one-directional — positions are only ever MISSED.
* **AT THE `Bool`** the missed positions enter a PARITY, so an odd number of them flips the answer
  and it can land either way.  One missed position on an otherwise-commuting pair gives
  `commutesS = true` where the truth is `false`; two true positions with one missed gives
  `commutesS = false` where the truth is `true`.

So the rule is not conservative in EITHER direction, and in particular the correctness-costing one —
`true` where the truth is `false` — is exactly what §3c pins.  `RotMerge.findPartner` spends `true`
on **AUTHORISING A REORDER**, so that is the direction that costs a wrong program.  §3c's own
`#guard` is the witness: `commutesS [X (base+i)] [Z (base+j)] = true`, and at `i = j` those two
operators anticommute.

★ `commutesS?` IS SOUND UNDER EITHER PARITY, WHICH IS WHY IT DOES NOT HAVE TO KNOW WHICH.  It
refuses on ANY undecidable position rather than reasoning about how many there are — see the
poisoning guard in §4a.

⚠ SO THE `⚠⚠⚠` IN THE HEADER IS NOT A FUTURE HAZARD.  It says the safe-direction argument *inverts*
for an indexed product.  It is already inverted for a plain symbolic index, and the fix it prescribes
— *"a THREE-VALUED DECISION, `Option Bool`, where `none` means NOT DECIDABLE HERE, so 'I cannot
tell' is representable and every caller must handle it by type"* — is needed **now**.

★★ WHAT SURVIVES OF THE ORIGINAL ARGUMENT, AND IT IS THE USEFUL HALF.  A merge is still sound under
the gadget's OWN `requires` — syntactically distinct wire expressions really are distinct wires in
every program that declares them so.  But that is an **ASSUMPTION DISCHARGED PER GADGET**, not a
free lunch, and §1 claimed it was not needed at all.  A caller that cannot discharge it must be able
to see the question; `commutesS?` is how it sees it.

★★★ AND THE DECISION IS FAR FROM ALWAYS `none`, WHICH IS WHY REFUSING ON `none` IS AFFORDABLE.
Two factors of the SAME KIND commute on ANY wire — `X` with `X`, `Z` with `Z` — so no wire question
arises at all.  That single observation decides most of the corpus's comparisons outright: every
axis `rzRotSym` and `cpRungSym` build is `Z`-type, so a stream of phase rotations is fully decidable
however symbolic its indices are.  The wire question is reached ONLY by a mixed `Z`/`X` pair, which
is what `cxRotsSym` and `hRotsSym` produce. -/

/-- **WIRE EXPRESSIONS THE CALLER ALREADY KNOWS TO BE DISTINCT.**

★★★★★ THIS IS THE OBLIGATION MADE VISIBLE, AND IT IS ONE THE COMPILER ALREADY OWES.  A pair `(c, t)`
here asserts `c.eval env aenv ≠ t.eval env aenv` — which is EXACTLY the hypothesis `DictBridge`'s
`bridge_CX` already carries, inherited in turn from the ground `gateRots_denote_applyNat`'s `opsOK`.
`DictBridge.bridge_CX_needs_distinct` proves the gate bridge is FALSE without it.

⚠ SO A CALLER WHO CANNOT DISCHARGE A PAIR IT LISTS HERE HAS NO GATE THEOREM EITHER.  Supplying the
witness adds no assumption to the compiler; it moves an assumption that was being made SILENTLY into
a value that a proof can quantify over. Passing `[]` is always sound and always weaker. -/
abbrev DistinctWires := List (GExpr × GExpr)

/-- Is this pair on the caller's distinctness list, in either order? -/
def knownDistinct (distinct : DistinctWires) (a b : GExpr) : Bool :=
  distinct.any (fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a))

/-- **ARE TWO SYMBOLIC FACTORS ON THE SAME WIRE?**  `none` = NOT DECIDABLE HERE.

Four cases are decidable and the fifth is not:

| case | answer | why |
|---|---|---|
| different REGISTER | `some false` | `PReg` is a closed enum and the bands are allocated apart |
| syntactically EQUAL indices | `some true` | one expression, one wire — no environment needed |
| both indices CLOSED | `some (m == n)` | a closed `GExpr` evaluates, so this is arithmetic |
| on the caller's `distinct` list | `some false` | the caller states it and owes the proof |
| otherwise | **`none`** | needs the program's parameter constraints, which live in an unevaluated `requires` string |

⚠ THE CLOSED-vs-CLOSED ARM IS NOT DECORATION.  `.lit 0` and `.add (.lit 0) (.lit 0)` are distinct
syntax for one wire, and the corpus's rotation builders emit `.add`-shaped indices throughout, so
"syntactically equal" alone would report `none` on pairs that are plain arithmetic.

⚠ THE `distinct` ARM IS CONSULTED **LAST**, so a caller cannot use it to contradict arithmetic: a
listed pair of closed expressions that evaluate equal is still reported as the SAME wire. -/
def sameWireD? (distinct : DistinctWires) (a b : PFactorS) : Option Bool :=
  if a.reg != b.reg then some false
  else if a.qubit == b.qubit then some true
  else if closedE a.qubit && closedE b.qubit then
    some (a.qubit.eval [] [] == b.qubit.eval [] [])
  else if knownDistinct distinct a.qubit b.qubit then some false
  else none

/-- **DO TWO SYMBOLIC FACTORS ANTICOMMUTE?**  `none` = not decidable.

★ THE KIND TEST COMES FIRST AND IT IS THE ONE THAT PAYS.  Equal kinds commute on every wire, so the
wire question is never asked; only a mixed pair reaches `sameWireD?`. -/
def factorAntiD? (distinct : DistinctWires) (a b : PFactorS) : Option Bool :=
  if a.kind == b.kind then some false else sameWireD? distinct a b

/-- **DO TWO SYMBOLIC PAULI PRODUCTS COMMUTE — OR IS THE QUESTION UNDECIDABLE HERE?**

The parity of anticommuting positions, in `Option Bool`.  ⚠ ONE undecidable position poisons the
whole answer: a parity is not monotone, so an unknown position cannot be defaulted either way. -/
def commutesD? (distinct : DistinctWires) (P Q : List PFactorS) : Option Bool :=
  P.foldl (fun acc p => Q.foldl (fun a q =>
    match a, factorAntiD? distinct p q with
    | some acc', some true  => some (!acc')
    | some acc', some false => some acc'
    | _, _ => none) acc) (some true)

/-- ★ **THE ONLY ANSWER A REORDERING MAY ACT ON.**  `true` exactly when the products are KNOWN to
commute; an undecidable pair is refused, not guessed. -/
def commutesDExact (distinct : DistinctWires) (P Q : List PFactorS) : Bool :=
  commutesD? distinct P Q == some true

/-! ### The witness-free specialisations — the same decision with nothing assumed. -/

@[inline] def sameWire? (a b : PFactorS) : Option Bool := sameWireD? [] a b
@[inline] def factorAnti? (a b : PFactorS) : Option Bool := factorAntiD? [] a b
@[inline] def commutesS? (P Q : List PFactorS) : Option Bool := commutesD? [] P Q
@[inline] def commutesSExact (P Q : List PFactorS) : Bool := commutesDExact [] P Q

/-! ### §4a. ⚠ THE DEFECT ITSELF, PINNED — with the mutants that must fail. -/
-- ⚠⚠ THE UNSOUND CASE.  §1 says these two COMMUTE.  At `i = j` they are `X q[w]` and `Z q[w]`,
--    which ANTICOMMUTE.  §1 authorises a reorder that is wrong on that parameter point.
#guard commutesS [⟨.add (.var "base") (.var "i"), .x, .q⟩]
                 [⟨.add (.var "base") (.var "j"), .z, .q⟩] = true
-- ★ …and §4 REFUSES to answer, which is the whole point.
#guard commutesS? [⟨.add (.var "base") (.var "i"), .x, .q⟩]
                  [⟨.add (.var "base") (.var "j"), .z, .q⟩] = none
-- ★ THE MUTANT: the same two symbolic wires, SAME KIND.  §4 must still DECIDE this one, or the
--   three-valued rule is just "refuse whenever anything is symbolic" and deletes every merge.
#guard commutesS? [⟨.add (.var "base") (.var "i"), .z, .q⟩]
                  [⟨.add (.var "base") (.var "j"), .z, .q⟩] = some true
-- ★ AND A SYNTACTICALLY EQUAL SYMBOLIC PAIR IS STILL DECIDED — both ways.
#guard commutesS? [⟨.var "w", .x, .q⟩] [⟨.var "w", .z, .q⟩] = some false
#guard commutesS? [⟨.var "w", .x, .q⟩] [⟨.var "w", .x, .q⟩] = some true
-- ★ CLOSED-but-differently-written indices are ARITHMETIC, not syntax.
#guard commutesS? [⟨.lit 0, .x, .q⟩] [⟨.add (.lit 0) (.lit 0), .z, .q⟩] = some false
#guard commutesS? [⟨.lit 0, .x, .q⟩] [⟨.add (.lit 0) (.lit 1), .z, .q⟩] = some true
-- ⚠ ONE UNKNOWN POSITION POISONS A PRODUCT even when every other position is decided.
#guard commutesS? [⟨.var "a", .x, .q⟩, ⟨.var "b", .z, .q⟩]
                  [⟨.var "a", .z, .q⟩, ⟨.var "c", .x, .q⟩] = none
-- ⚠⚠ **AND THE `Bool` RULE ERRS IN *BOTH* DIRECTIONS — the exclusivity claim, refuted at both
--    ends.**  Above: `true` where the truth at `i = j` is `false` (the authorising error).  Here:
--    TWO true anticommuting positions of which one is missed, so §1 reports `false` where the truth
--    at `b = c` is `true` (the refusing error the header described as the only possible one).
--    §4 refuses both, which is why it never has to count them.
#guard commutesS [⟨.var "a", .x, .q⟩, ⟨.var "b", .z, .q⟩]
                 [⟨.var "a", .z, .q⟩, ⟨.var "c", .x, .q⟩] = false

/-! ### §4b. ★★★★★ `commutesS?` AGREES WITH §1's GROUND-VALIDATED ANSWER WHEREVER IT COMMITS.

§3 validated `commutesS` exhaustively against `PauliString.commutes` on LITERAL wires.  Every index
in that sweep is a `.lit`, so §4 decides every pair — `none` never occurs — and the two must agree
everywhere.  That makes §4 a strict REFINEMENT rather than a different function. -/
#guard (List.range (4 ^ 3)).all (fun a => (List.range (4 ^ 3)).all (fun b =>
  commutesS? (sparseOfNat 3 a) (sparseOfNat 3 b)
    == some (commutesS (sparseOfNat 3 a) (sparseOfNat 3 b))))
-- ⚠ AND THE SWEEP IS NOT VACUOUSLY `none`: on literal wires it never is.
#guard (List.range (4 ^ 3)).all (fun a => (List.range (4 ^ 3)).all (fun b =>
  (commutesS? (sparseOfNat 3 a) (sparseOfNat 3 b)).isSome))
-- ★ so `commutesSExact` reproduces the GROUND definition exactly on the validated fragment.
#guard (List.range (4 ^ 3)).all (fun a => (List.range (4 ^ 3)).all (fun b =>
  commutesSExact (sparseOfNat 3 a) (sparseOfNat 3 b)
    == PauliString.commutes (denseOfNat 3 a) (denseOfNat 3 b)))

/-! ### §4b′. ★★★★★ THE WITNESS, AND WHAT IT MAY AND MAY NOT BUY.

⚠ THIS IS THE ARM THAT COULD RE-INTRODUCE THE DEFECT, so it is pinned in both directions. -/
-- ★ THE CASE IT EXISTS FOR: a gate's OWN two operands.  `bridge_CX` already assumes them distinct.
#guard commutesD? [(.var "c", .var "t")]
                  [⟨.var "c", .z, .q⟩] [⟨.var "c", .z, .q⟩, ⟨.var "t", .x, .q⟩] = some true
-- ⚠ AND WITHOUT THE WITNESS THE SAME QUESTION IS REFUSED — so the witness is load-bearing, and
--   these two lines together are what make it a STATED assumption rather than a silent one.
#guard commutesS? [⟨.var "c", .z, .q⟩] [⟨.var "c", .z, .q⟩, ⟨.var "t", .x, .q⟩] = none
-- ⚠⚠ A WITNESS MAY NOT OVERRULE ARITHMETIC.  Listing two CLOSED expressions that evaluate equal
--   does NOT make them distinct — the closed arm is consulted first and wins.
#guard commutesD? [(.lit 3, .add (.lit 1) (.lit 2))]
                  [⟨.lit 3, .x, .q⟩] [⟨.add (.lit 1) (.lit 2), .z, .q⟩] = some false
-- ⚠ NOR SYNTACTIC IDENTITY: a pair listed against itself is still ONE wire.
#guard commutesD? [(.var "w", .var "w")] [⟨.var "w", .x, .q⟩] [⟨.var "w", .z, .q⟩] = some false
-- ★ THE LIST IS ORDER-BLIND, as a distinctness relation must be.
#guard commutesD? [(.var "t", .var "c")]
                  [⟨.var "c", .x, .q⟩] [⟨.var "t", .z, .q⟩] = some true
-- ⚠ AN UNRELATED WITNESS BUYS NOTHING — it must name THIS pair.
#guard commutesD? [(.var "a", .var "b")]
                  [⟨.var "c", .x, .q⟩] [⟨.var "t", .z, .q⟩] = none
-- ★ AND THE EMPTY WITNESS IS EXACTLY §4's decision, so `[]` never strengthens anything.
#guard (List.range (4 ^ 3)).all (fun a => (List.range (4 ^ 3)).all (fun b =>
  commutesD? [] (sparseOfNat 3 a) (sparseOfNat 3 b)
    == commutesS? (sparseOfNat 3 a) (sparseOfNat 3 b)))

/-! ### §4c. ⚠ THE INDEXED-PRODUCT HAZARD THE HEADER WARNS ABOUT IS HANDLED BY TYPE, NOT BY CARE.

The header's `∏Z` vs `∏X` example returns `true` from a `Bool` rule and is illegal for odd `n`.
There is no `prod` constructor yet — but when one arrives, `sameWire?`'s fall-through is already
`none`, so an unwritten arm cannot silently authorise anything.  `Bool` had no such floor. -/
#guard commutesS? [⟨.idx "w" (.var "j"), .x, .q⟩] [⟨.idx "w" (.var "k"), .z, .q⟩] = none

end FormalRV.QParamPPM.PauliAlgebra
