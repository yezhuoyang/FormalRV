import FormalRV.QParamSpec.Parser.StatementsAndFile

/-!
# The declaration checks and the record base

The checks that make `q:`, `c:` and call names binding: every call resolves at the declared arity,
no body has more measurement sites than its `c:` declares, and every wire expression is compared
with the enclosing `q:` (`WireObligation`, `CheckReport`), decided by the affine discharge when the
obligation is affine in one binder and returned as an obligation otherwise. Then the record base
across calls (`RecOrigin`, `recOriginsX`), where a call is a record origin.
-/

namespace Exercise.Parser

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Core (normE)
open FormalRV.QParamSpec.Core (CmpOp SProp SpecDecl DefBody DefineDecl dimVar)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §7 THE DECLARATION CHECKS — what makes `q:` / `c:` / call names more than decoration -/

/-- Placed-BLOCK sites (`Circ.embed`, written `@ shift(e):`). -/
partial def embedSites : Circ → Nat
  | .embed _ b            => 1 + embedSites b
  | .seq a b | .ite _ a b => embedSites a + embedSites b
  | .cif _ b | .ctrl _ b | .cifPar _ _ _ _ b => embedSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => embedSites b
  | _                     => 0

/-- **EVERY SLOT EXPRESSION, UNDER THE BINDERS IN SCOPE** — the classical counterpart of
    `wireExprsB`, and the thing whose absence let `c: 1` stand on a gadget that writes `n` slots.

    `c: K` MEANS THE SAME AS `q: W`: the TOP of the index range, not a count.  `checkFile`
    compares every slot against it exactly as it compares every wire against `q:` — closed cases
    DECIDED, symbolic ones returned as OBLIGATIONS.  Counting measurement SITES (which is all the
    old `Err.tooManyRecords` did) cannot catch this: a loop is one site and `n` slots. -/
partial def slotExprsB (bs : List (String × GExpr)) : Circ → List (List (String × GExpr) × GExpr)
  | .measure _ c => [(bs, c)]
  | .cif c b     => (bs, c) :: slotExprsB bs b
  | .cifPar v n c _ b => ((v, n) :: bs, c) :: slotExprsB bs b
  | .ctrl _ b | .embed _ b => slotExprsB bs b
  | .ite _ a b | .seq a b => slotExprsB bs a ++ slotExprsB bs b
  | .forRange v lo hi b | .forRangeH v lo hi b => slotExprsB ((v, hi) :: bs) b
  | .forRangeDown v hi b => slotExprsB ((v, hi) :: bs) b
  | _ => []

/-- **RECORD SLOTS WRITTEN**, as the expressions they are written as.  A `measure q -> c[k]`
    writes `k`.  A slot inside a LOOP is counted ONCE here — the loop body is one site — which
    is why a slot written inside a loop is one write, not one per trip.

    Not `partial`: every arm recurses on a direct subterm, so structural recursion accepts it and
    the equation lemmas exist.  The invariant "no placement, anywhere, changes the slots a circuit
    writes" is stated by induction on it. -/
def recWrites : Circ → List GExpr
  | .measure _ c => [c]
  | .seq a b | .ite _ a b => recWrites a ++ recWrites b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => recWrites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => recWrites b
  | _ => []

/-- **RECORD SLOTS READ** — every `when c[k]:`.  Not `partial`, for the same reason as
    `recWrites` above: the invariant is stated by induction, so the equations must exist. -/
def recReads : Circ → List GExpr
  | .cif c b => c :: recReads b
  | .cifPar _ _ c _ b => c :: recReads b
  | .seq a b | .ite _ a b => recReads a ++ recReads b
  | .ctrl _ b | .embed _ b => recReads b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => recReads b
  | _ => []

/-- **SLOTS ARE ASSIGNED FIRST-COME-FIRST-SERVE, AND THE CHECKER SAYS SO.**

    The owner's rule: a classical bit is used ONCE, and the indices grow `0, 1, 2, …` in TIME
    ORDER.  So the slot a `measure` writes is not a free choice — it is DETERMINED by how many
    measurements precede it, and writing anything else is an error rather than a different layout.

    This returns the slot expressions in EXECUTION ORDER.  `checkFile` then requires consecutive
    slots to differ by exactly one, which is the whole rule: contiguous, ascending, no reuse, no
    gaps.  A unit may start at any base (`cb` in MeasAdder) because a gadget cannot know how many
    measurements ran before it was called — the base is what the caller threads.

    A LOOP CONTRIBUTES ITS BODY ONCE, symbolically.  `for 0 <= i < n: measure q -> c[i]` is the
    rule satisfied exactly: trip `i` is the `i`-th measurement and writes slot `i`. -/
partial def slotsInOrder : Circ → List GExpr
  | .measure _ c => [c]
  | .seq a b | .ite _ a b => slotsInOrder a ++ slotsInOrder b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => slotsInOrder b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => slotsInOrder b
  | _ => []

/-- **IS EVERY READ PRECEDED BY ITS WRITE?**  Walks the term in EXECUTION ORDER carrying the
    set of slots written so far, and reports the first `when c[k]:` whose slot was never written.

    This is what makes `when` mean what it says.  Before the classical register was written down,
    `when q:` RE-MEASURED a qubit, so a `when` with no preceding `measure` was not an error — it
    just measured whatever was on the wire.  A read of an unwritten record is now a genuine defect:
    records start at |0>, so it is a branch that can never be taken. -/
partial def firstUnwrittenRead (wr : List GExpr) : Circ → Option GExpr
  | .measure _ _ => none
  | .cif c b => if wr.contains c then firstUnwrittenRead wr b else some c
  | .cifPar _ _ c _ b => if wr.contains c then firstUnwrittenRead wr b else some c
  | .seq a b =>
      match firstUnwrittenRead wr a with
      | some e => some e
      | none   => firstUnwrittenRead (wr ++ recWrites a) b
  | .ite _ a b =>
      match firstUnwrittenRead wr a with | some e => some e | none => firstUnwrittenRead wr b
  | .ctrl _ b | .embed _ b => firstUnwrittenRead wr b
  -- a loop's body may read what an EARLIER TRIP wrote, so its own writes are in scope
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b =>
      firstUnwrittenRead (wr ++ recWrites b) b
  | _ => none

/-- A measurement SITE count.  Loops count once: this is a property of the TEXT, not of a trip. -/
def measSites : Circ → Nat
  | .measure _ _ => 1
  | .seq a b | .ite _ a b => measSites a + measSites b
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => measSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measSites b
  | _ => 0

/-- Every wire-position expression of a term, **with the loop binders in scope at that position**
    and their upper bounds.  The binders are what makes the `q:` check more than a syntactic
    comparison: `base+i < base+n` is not a fact about `i`, it is a fact about `i` UNDER `i < n`,
    and a walk that drops the binder can never discharge it.

    `forRangeDown v hi` binds `v` with the same upper bound `hi` (it runs `hi-1 … 0`), so it is
    treated identically here. -/
partial def wireExprsB (rb : String → Option Nat) (bs : List (String × GExpr)) :
    Circ → List (List (String × GExpr) × GExpr)
  | .X q | .H q => [(bs, q)]
  | .Rz q _ => [(bs, q)]
  | .CX a b => [(bs, a), (bs, b)]
  | .CCX a b c => [(bs, a), (bs, b), (bs, c)]
  -- **A RECORD INDEX IS NOT A WIRE POSITION**, and treating it as one MANUFACTURED
  -- OBLIGATIONS NOBODY COULD EVER DISCHARGE.  `Circ.wires` does merge the two index spaces, but the
  -- declared `q:` is the top of the QUBIT band and records sit AT OR ABOVE it by construction — so
  -- `slot < q:` is false the moment the convention holds.  Measured before this fix: 22 such
  -- obligations across the five `.prog` files, including the hard-false `rec+m < rec+m` on Shor
  -- (no binders, so not even a parameter point could rescue it).  `Exercise/Core/WireCensus.lean:87`
  -- has always made this exclusion (`| .measure q _ => [q]`); `wireExprsB` never got it.
  | .measure q _ => [(bs, q)]
  | .cif _ b => wireExprsB rb bs b
  | .cifPar v n _ _ b => wireExprsB rb (bs ++ [(v, n)]) b
  | .ctrl c b => (bs, c) :: wireExprsB rb bs b
  | .embed _ b => wireExprsB rb bs b
  | .seq a b | .ite _ a b => wireExprsB rb bs a ++ wireExprsB rb bs b
  | .forRange v _ hi b | .forRangeH v _ hi b => wireExprsB rb (bs ++ [(v, hi)]) b
  | .forRangeDown v hi b => wireExprsB rb (bs ++ [(v, hi)]) b
  -- …and the same exclusion at a CALL: the argument sitting at the callee's record-base
  -- position is a SLOT base, not a wire.  This is the one that made Shor's `rec+m < rec+m`.
  | .call n args _ =>
      let bad := rb (if isRev n then dropRev n else n)
      (args.zipIdx).filterMap (fun (a, i) =>
        if bad == some i then none else some (bs, a))
  | _ => []

/-- Every wire-position expression, binders discarded. -/
def wireExprs (c : Circ) : List GExpr := (wireExprsB (fun _ => none) [] c).map Prod.snd

/-- Gadget names a term calls. -/
partial def callsOf : Circ → List String
  | .call n _ _ => [n]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callsOf b
  | .seq a b | .ite _ a b => callsOf a ++ callsOf b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callsOf b
  | _ => []

/-- Calls, with the argument count and the PLACEMENT at each site. -/
partial def callSites : Circ → List (String × Nat × MapExpr)
  | .call n args m => [(n, args.length, m)]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callSites b
  | .seq a b | .ite _ a b => callSites a ++ callSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callSites b
  | _ => []

/-- **IS THIS GADGET REVERSIBLE, TRANSITIVELY?**  `Circ.reverseOk` answers it for one body;
    a body that CALLS is only as reversible as everything it reaches, so this closes over the
    call graph.  `fuel` bounds the walk — a cyclic gadget set returns `false` rather than
    diverging, which is the safe direction (it refuses an `uncompute`, it does not admit one).

    THIS IS THE OBLIGATION `Circ.inv` COULD NOT DISCHARGE.  As a node it sat over an arbitrary
    term; deciding `reverseOk` for it meant deciding what that term would BECOME after
    instantiation at a symbolic `n`, which no traversal can do.  As a modifier on a CALL the
    question is finite and local: name the callee, close over the graph, decide. -/
partial def reverseClosureOk (gs : List GadgetDecl) : Nat → String → Bool
  | 0, _ => false
  | fuel + 1, nm =>
      match gs.find? (fun d => d.name == nm) with
      | none   => false
      | some d =>
          d.body.reverseDOk
            && (callsOf d.body).all (fun c =>
                 reverseClosureOk gs fuel (if isRev c then dropRev c else c))

/-- A residual well-formedness obligation the checker could NOT decide.  Returned as DATA, never
    assumed: `holds` is the `Prop` it stands for, so a later lane can discharge it. -/
structure WireObligation where
  gadget  : String
  wire    : GExpr
  width   : GExpr
  /-- The loop binders in scope, OUTERMOST FIRST, with their upper bounds.  An obligation whose
      statement drops them is not the obligation the program actually owes. -/
  binders : List (String × GExpr) := []
  deriving Repr, DecidableEq

/-- `∀ x₀ < n₀, ∀ x₁ < n₁, …, wire < W` — the meaning of a residual obligation UNDER its binders.
    Written out rather than hand-waved: an obligation whose statement is not a `Prop` cannot be
    discharged by anyone later. -/
def underBinders (aenv : ArrEnv) : VarEnv → List (String × GExpr) → GExpr → GExpr → Prop
  | env, [],           wire, w => wire.eval env aenv < w.eval env aenv
  | env, (v, n) :: bs, wire, w =>
      ∀ x, x < n.eval env aenv → underBinders aenv ((v, x) :: env) bs wire w

/-- What a residual obligation means. -/
def WireObligation.holds (o : WireObligation) : Prop :=
  ∀ env aenv, underBinders aenv env o.binders o.wire o.width

/-- What the checker found. -/
structure CheckReport where
  /-- Wire bounds DECIDED (both sides closed, and the wire really is below the width). -/
  decided    : Nat
  /-- Wire bounds left as obligations, because a side is symbolic. -/
  obligations : List WireObligation
  /-- THE PLACEMENT LEDGER.  Call sites whose map is NOT the identity — i.e. where the wiring
      is genuinely carried by the map — against sites at `@ id()`, where the callee's local wires
      land where they lie and the placement (if any) rides in a wire-valued PARAMETER instead.
      Reported as a number so the debt is visible and pinnable, not as a silence. -/
  placed     : Nat
  atIdentity : Nat
  /-- Placed BLOCKS (`@ shift(e):`, i.e. `Circ.embed`).  A block placement is carried by a map by
      construction — there is no parameter to smuggle it through — so this column is the one that
      is currently non-zero, and it is non-zero only in Shor. -/
  blocks     : Nat
  deriving Repr, Inhabited

/-- Is this expression closed (no variables, no array reads)? -/
def closedE (e : GExpr) : Bool := (e.freeVars []).isEmpty && e.arrSyms.isEmpty

/-! ### The AFFINE DISCHARGE — what makes `q:` decide rather than defer

A wire obligation is `wire < W` under the loop binders in scope.  The overwhelmingly common shape
in real programs is *affine in one binder*: `base + i` under `i < n` against `q: base + n`, or
`3·i + 1` under `i < n` against `q: 3·n`.  Both are decidable, and deciding them is the whole point
of writing the width down. -/

/-- Split `e` as `c·v + k` with `k` free of `v`.  `none` if `e` is not affine in `v` (a `sub`,
    `div`, `mod`, `pow` or `idx` mentioning `v`, or a non-literal coefficient).
    `sub` is REFUSED even when it looks harmless: ℕ truncation makes `a - b + b = a` false, the
    same trap `Core/PlacementLimit.lean` §3 turns on. -/
partial def affineIn (v : String) (e : GExpr) : Option (Nat × GExpr) :=
  if !(e.freeVars []).contains v then some (0, e) else
  match e with
  | .var s   => if s == v then some (1, .lit 0) else none
  | .lit _   => some (0, e)
  | .add a b => do
      let (c₁, k₁) ← affineIn v a
      let (c₂, k₂) ← affineIn v b
      return (c₁ + c₂, normE (.add k₁ k₂))
  | .mul a b =>
      match affineIn v a, affineIn v b with
      -- one side must be v-free AND a literal, or the product is not affine
      | some (0, ka), some (cb, kb) =>
          match ka with
          | .lit m => some (m * cb, normE (.mul ka kb))
          | _      => none
      | some (ca, ka), some (0, kb) =>
          match kb with
          | .lit m => some (ca * m, normE (.mul ka kb))
          | _      => none
      | _, _ => none
  | _ => none

/-- **THE ARITHMETIC OF THE AFFINE DISCHARGE, PROVED.**  `c·v + k < c·b + j` whenever `v < b`,
    `1 ≤ c` and `k < c + j`.  Every case `dischargeAffine` accepts is an instance: `j := k` (then
    `k < c + k` is `0 < c`) covers `base + i < base + n`; `k` literal below `c` covers
    `3·i + 1 < 3·n`.

    **WHAT THIS DOES *NOT* PROVE, STATED SO IT IS NOT READ AS MORE THAN IT IS.**  The residual
    trust is `affineIn`: that when it returns `(c, k)` the expression really denotes `c·v + k` at
    every environment.  That is a statement about the EXTRACTION, and it is unproved here.  So the
    discharge is "sound arithmetic over an unverified reading of the syntax" — strictly better than
    an unexamined `decide`, strictly weaker than a discharged obligation, and the honest place to
    put the next lane's effort (`affineIn_eval : (affineIn v e = some (c,k)) → ∀ env aenv,
    e.eval env aenv = c * (env-lookup v) + k.eval env aenv`). -/
theorem affine_lt {c v k b j : Nat} (hv : v < b) (hc : 1 ≤ c) (hk : k < c + j) :
    c * v + k < c * b + j := by
  have h1 : c * v + c ≤ c * b := by
    have : c * (v + 1) ≤ c * b := Nat.mul_le_mul_left c hv
    simpa [Nat.mul_add] using this
  omega

/-- Read `W` as `c·b + j` and return `j`.  Structural: `W` must literally be `c·b`, or a sum with
    `c·b` on one side.  Anything cleverer would need symbolic ℕ subtraction, which is exactly the
    unsound direction (`a - b + b = a` is FALSE in ℕ). -/
private def slackOver (cb W : GExpr) : Option GExpr :=
  let W' := normE W
  if W' == cb then some (.lit 0)
  else match W' with
    | .add x y => if normE x == cb then some (normE y)
                  else if normE y == cb then some (normE x)
                  else none
    | _ => none

/-- Try to discharge `wire < W` from ONE binder.  An instance of `affine_lt`: read `wire` as
    `c·v + k`, read `W` as `c·b + j`, and check `k < c + j`.  The three cases below are the ones
    decidable without an arithmetic decision procedure — `k = j`, both literal, or `k` literal
    below `c` — and each is `affine_lt` at that `j`. -/
def dischargeAffine (wire W : GExpr) (v : String) (b : GExpr) : Option String := do
  let (c, k) ← affineIn v wire
  if c == 0 then none else
  let cb := normE (.mul (.lit c) b)
  let j ← slackOver cb W
  let ok :=
    if normE k == j then true                                    -- k < c + k  ⇔  1 ≤ c
    else match normE k, j with
      | .lit m, .lit n => m < c + n                              -- both literal: decide
      | .lit m, _      => m < c                                  -- k < c ≤ c + j
      | _,      _      => false
  if ok then
    some s!"affine: {c}·{v}+{k.pretty} < {c}·{b.pretty}+{j.pretty}, from {v} < {b.pretty}"
  else none

/-- SOUNDNESS OF THE BINDER-FREE RULE: a wire strictly below the width by a positive literal
    slack needs no binder at all.  `n < n+1` is the shape (`djOracle`'s target wire against
    `q: n+1`). -/
theorem slack_lt {w j : Nat} (hj : 0 < j) : w < w + j := by omega

/-- Try to discharge `wire < W` with no binder: `W` is `wire + j` for a positive literal `j`. -/
def dischargeSlack (wire W : GExpr) : Option String :=
  match slackOver (normE wire) W with
  | some (.lit j) => if 0 < j then some s!"slack: {wire.pretty} + {j} = {W.pretty}" else none
  | _             => none

/-- Try the binder-free rule, then every binder in scope. -/
def dischargeWire (bs : List (String × GExpr)) (wire W : GExpr) : Option String :=
  match dischargeSlack wire W with
  | some r => some r
  | none   => bs.findSome? (fun (v, b) => dischargeAffine wire W v b)

/-! ## §7b. The record base, across calls

`slotsInOrder` has NO `.call` arm, so a unit that measures nothing and delegates everything showed
an EMPTY slot list and the whole classical block was a no-op on it.  That is exactly the shape of
`MeasAdderLegacy.prog`'s and `LookupLegacy.prog`'s top-level program, and it is why a free `cb` survived every
check.  **A CALL IS A RECORD ORIGIN**, and its origin is the argument sitting at the callee's
record-base parameter.

What (1d) decides, and what it does not.  Every record origin lies on the `+`/`-` spine of the
unit's base, and four further cases are refused, each with a fixture in `ParserCheck` §11–§12:

  (1d-0) a unit that owns records and declares no `c:`, including a unit that only delegates
         (`measSites` has no `.call` arm);
  (1d-i) a record origin under a loop that does not mention the loop's binder — the same slot on
         every trip, invisible to `slotWrittenTwice` because `recWrites` counts a loop body once;
  (1d-ii) two origins that can both run and open at the same slot;
  (1d-iii) a compile-time `if` whose else arm opens the register somewhere else (`.ite` is not
         flattened into `.seq`).

Not decided: (1d) anchors and de-duplicates the band; it does not partition it.  `g(cb)` followed
by `g2(cb+500)` is accepted, with 499 dead slots, because deciding it needs a symbolic slot count
per callee: `c: K` is a base-relative top of range, `normE` has no ℕ-subtraction rules, and the
partition identity `MeasAdder` satisfies (`cb+1+(n-2) = cb+n-1`) is false without an `n ≥ 2` side
condition the header grammar has no production for. -/

/-- The variable an offset expression is based at -- the LEFT SPINE of `+`/`-`.
    `sub` is on the spine because the OFFSET may itself be a subtraction: `LookupLegacy.prog` really
    writes `c[cb+2^d-2]`, whose head node is a `.sub`.  In ℕ every offset is ≥ 0, so there is no
    non-negativity left to test; what needs testing is the BASE. -/
partial def baseVarOf : GExpr → Option String
  | .var v   => some v
  | .add a _ => baseVarOf a
  | .sub a _ => baseVarOf a
  | _        => none

/-- Is `e` based at the already-normalised `b`? -/
partial def basedAt (b : GExpr) (e : GExpr) : Bool :=
  if normE e == b then true
  else match e with
       | .add a _ => basedAt b a
       | .sub a _ => basedAt b a
       | _        => false

/-- Calls WITH THEIR ARGUMENTS.  `callSites` keeps only the arity, which is all the arity check
    needed; a record base lives in an ARGUMENT, so this needs the arguments. -/
partial def callArgSites : Circ → List (String × List GExpr)
  | .call n args _ => [(n, args)]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callArgSites b
  | .seq a b | .ite _ a b => callArgSites a ++ callArgSites b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callArgSites b
  | _ => []

/-- A RECORD ORIGIN, with everything clause (1d) needs in order to judge it.

    * `bs`    — the enclosing loop binders at their FIRST-TRIP value (`lo` ascending, `hi-1`
                descending).  NOT the upper bound as in `slotExprsB`/`wireExprsB`: the question
                here is where the FIRST write lands, which is about TIME, not about range.
    * `loops` — the same binders as NAMES.  An origin that does not mention them writes the SAME
                slot on every trip; see `Err.recOriginLoopInvariant`.
    * `path`  — the `.ite` branch trail, outermost first.  A compile-time `if` picks ONE arm, so
                two origins whose paths DISAGREE are ALTERNATIVES and must not be compared with
                each other; flattening `.ite` like `.seq` would lose this. -/
structure RecOrigin where
  bs    : List (String × GExpr)
  loops : List String
  path  : List Bool
  e     : GExpr
  deriving Repr, DecidableEq

-- `GExpr` has no `Inhabited`, so the `deriving` above cannot produce one and `partial def`
-- needs it.  Written out rather than dropped: the traversals below are `partial`.
instance : Inhabited RecOrigin := ⟨⟨[], [], [], .lit 0⟩⟩

/-- Can two origins BOTH run?  Only if their `.ite` trails agree wherever both are defined. -/
def sameBranch : List Bool → List Bool → Bool
  | [], _ => true
  | _, [] => true
  | a :: p, b :: q => a == b && sameBranch p q

/-- EVERY RECORD ORIGIN OF A UNIT, IN EXECUTION ORDER, WITH ITS LOOP AND BRANCH CONTEXT. -/
partial def recOriginsX (rb : String → Option Nat) (bs : List (String × GExpr))
    (loops : List String) (path : List Bool) : Circ → List RecOrigin
  | .measure _ c => [⟨bs, loops, path, c⟩]
  | .call n args _ =>
      (match rb (if isRev n then dropRev n else n) with
       | some p => (match args[p]? with | some a => [⟨bs, loops, path, a⟩] | none => [])
       | none   => [])
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => recOriginsX rb bs loops path b
  | .seq a b => recOriginsX rb bs loops path a ++ recOriginsX rb bs loops path b
  | .ite _ a b =>
      recOriginsX rb bs loops (path ++ [true]) a ++ recOriginsX rb bs loops (path ++ [false]) b
  | .forRange v lo _ b | .forRangeH v lo _ b => recOriginsX rb ((v, lo) :: bs) (v :: loops) path b
  | .forRangeDown v hi b => recOriginsX rb ((v, .sub hi (.lit 1)) :: bs) (v :: loops) path b
  | _ => []

/-- Does this term produce a record origin on EVERY path through it?  Conservative: `.cif` and
    `.ctrl` are runtime-conditional and a loop may run zero trips, so none of them counts.  Used
    only to decide whether `firstOriginsX` must keep looking past a `.seq`'s left half — being
    too pessimistic here makes the head check STRICTER, never weaker. -/
partial def surelyOrigin (rb : String → Option Nat) : Circ → Bool
  | .measure _ _ => true
  | .call n args _ =>
      (match rb (if isRev n then dropRev n else n) with
       | some p => (args[p]?).isSome
       | none   => false)
  | .seq a b => surelyOrigin rb a || surelyOrigin rb b
  | .ite _ a b => surelyOrigin rb a && surelyOrigin rb b
  | .embed _ b => surelyOrigin rb b
  | _ => false

/-- THE ORIGINS THAT COULD BE **FIRST IN TIME** — one per executable branch.

    **THIS IS HOLE (c), CLOSED.**  Clause (1d) used to test `recOriginsB`'s HEAD, and the head
    of a flattened `.ite` is always the THEN arm's.  A compile-time `if` whose ELSE arm opened the
    register at a different offset was therefore never checked against the unit's base — the
    `basedAt` sweep passed it, because `basedAt` walks the left spine of `+`/`-` and cannot see an
    offset.  Here the two arms are ALTERNATIVES: both contribute a possible first origin and
    (1d) tests every one of them.

    `.seq` keeps first-wins, so a straight-line body yields the same singleton it always did; it
    only looks past `a` when `a` might produce no origin at all. -/
partial def firstOriginsX (rb : String → Option Nat) (bs : List (String × GExpr))
    (loops : List String) : Circ → List RecOrigin
  | .measure _ c => [⟨bs, loops, [], c⟩]
  | .call n args _ =>
      (match rb (if isRev n then dropRev n else n) with
       | some p => (match args[p]? with | some a => [⟨bs, loops, [], a⟩] | none => [])
       | none   => [])
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => firstOriginsX rb bs loops b
  | .seq a b =>
      let fa := firstOriginsX rb bs loops a
      if surelyOrigin rb a then fa else fa ++ firstOriginsX rb bs loops b
  | .ite _ a b => firstOriginsX rb bs loops a ++ firstOriginsX rb bs loops b
  | .forRange v lo _ b | .forRangeH v lo _ b => firstOriginsX rb ((v, lo) :: bs) (v :: loops) b
  | .forRangeDown v hi b => firstOriginsX rb ((v, .sub hi (.lit 1)) :: bs) (v :: loops) b
  | _ => []

/-- The origins alone, for the base-variable inference below, which has no use for the context. -/
def recOriginsB (rb : String → Option Nat) (bs : List (String × GExpr)) (c : Circ) :
    List (List (String × GExpr) × GExpr) :=
  (recOriginsX rb bs [] [] c).map (fun o => (o.bs, o.e))

/-- The base variable of every origin of a gadget, READS INCLUDED: a `when c[k]:` at a foreign
    base is the same defect as a write at one. -/
def recBaseVarsOf (rb : String → Option Nat) (d : GadgetDecl) : List (Option String) :=
  let es := (recWrites d.body ++ recReads d.body)
            ++ (callArgSites d.body).filterMap (fun q =>
                 match rb (if isRev q.1 then dropRev q.1 else q.1) with
                 | some p => q.2[p]?
                 | none   => none)
  es.map (fun e => (baseVarOf (normE e)).filter (fun v => d.params.contains v))

/-- **THE FIXPOINT IS ITERATED OVER A TABLE OF DATA, NOT A CHAIN OF CLOSURES — AND THAT IS
THE WHOLE POINT.**

It used to build `gs.length + 1` NESTED CLOSURES, each round being `fun nm => … recBaseVarsOf rb d`
with `rb` the round below.  Nothing was memoised, so evaluating the top layer at ONE name called
the layer beneath it ONCE PER CALL SITE in that gadget's body — making the cost
`(call sites) ^ (gadgets + 1)`.

The five live files have 11 gadgets and thin bodies, so it merely looked slow-free.
`GE2021.prog` has 35 gadgets, i.e. 36 layers over bodies with several calls each, and
`checkFile` **did not terminate on it** — measured: no result in 10 minutes, localised to the
first `rb` lookup that actually RESOLVES (`wireExprsB` forces one per call site).

A `List (String × Nat)` threaded through the same number of rounds computes the identical fixpoint
in O(rounds × gadgets × call sites): each round reads the PREVIOUS table instead of re-deriving it.
The iteration count and the meaning are unchanged — only the sharing. -/
def recBaseRoundL (gs : List GadgetDecl) (tbl : List (String × Nat)) : List (String × Nat) :=
  let look : String → Option Nat := fun nm => (tbl.find? (fun q => q.1 == nm)).map Prod.snd
  gs.filterMap (fun d =>
    match recBaseVarsOf look d with
    | []       => none
    | v0 :: vs =>
        if vs.all (fun x => x == v0) then
          (v0.bind (fun v => d.params.findIdx? (fun y => y == v))).map (fun i => (d.name, i))
        else none)

/-- A FIXPOINT, NOT A PASS.  `unaryQROMSegCoh` calls ITSELF, and `gidneyAddMeasured` inherits
    its base from a gadget declared eight blocks LATER -- so neither declaration order nor a
    single pass is enough.  Fuel is `gs.length + 1`; running out leaves `none`, which REFUSES the
    caller rather than admitting it. -/
def recBaseIterL (gs : List GadgetDecl) : Nat → List (String × Nat) → List (String × Nat)
  | 0,     t => t
  | k + 1, t => recBaseIterL gs k (recBaseRoundL gs t)

def recBaseTable (gs : List GadgetDecl) : String → Option Nat :=
  let tbl := recBaseIterL gs (gs.length + 1) []
  fun nm => (tbl.find? (fun q => q.1 == nm)).map Prod.snd

/-- **RESOLVE A PROGRAM-LEVEL RECORD-BASE ARGUMENT FROM SURFACE TO PHYSICAL.**

`GRAMMAR.md` §9.6 rules that a record's PHYSICAL base "is resolved by the elaborator, **never
written here**", and that the surface index is 0-based and private.  A gadget taking a record-base
parameter is therefore handed a SURFACE offset by its caller, and the elaborator adds the caller's
own base.  This is that addition, for calls made from the PROGRAM - whose base is its declared `q:`
width.  Gadget bodies are NOT touched: a gadget's base is its own `cb` parameter, already
relative, and adding a program width to it would be meaningless.

**THE TWO CORPORA DISAGREED, AND THIS SETTLES IT.**  `Exercise/programs/` wrote the PHYSICAL
base at the call site (`gidneyAddMeasured(n, 3·n)`, `unaryQROMCoh(..., ctrl+1)`,
`measurePhase(m, 0, rec, rec+m)`), which §9.6 forbids; `FormalRV/QParamSpec/QParam/` writes the
SURFACE base, which it requires.  The checker implemented the legacy reading, so `MeasAdder` and
`Lookup` were refused with *"record origin c[0] is not in this unit's own record band"*.  All
three live call sites are migrated to `0` in the same change.

`.lit 0` IS SPECIAL-CASED so a surface base of `0` yields the program's width EXACTLY, not
`w + 0`.  That is what keeps the elaborated `Circ` character-identical to what the legacy spelling
produced - measured against a full pre-migration snapshot of all five live files, not argued. -/
partial def Circ.rebaseRecArgs (rb : String → Option Nat) (base : GExpr) : Circ → Circ
  | .call n args m =>
      let key := if isRev n then dropRev n else n
      match rb key with
      | none   => .call n args m
      | some p =>
          .call n (args.zipIdx.map (fun (a, i) =>
            if i == p then (match a with | .lit 0 => base | _ => .add base a) else a)) m
  | .seq a b             => .seq (Circ.rebaseRecArgs rb base a) (Circ.rebaseRecArgs rb base b)
  | .cif c b             => .cif c (Circ.rebaseRecArgs rb base b)
  | .cifPar v n c q b    => .cifPar v n c q (Circ.rebaseRecArgs rb base b)
  | .ctrl q b            => .ctrl q (Circ.rebaseRecArgs rb base b)
  | .embed o b           => .embed o (Circ.rebaseRecArgs rb base b)
  | .ite p a b           => .ite p (Circ.rebaseRecArgs rb base a) (Circ.rebaseRecArgs rb base b)
  | .forRange v lo hi b  => .forRange v lo hi (Circ.rebaseRecArgs rb base b)
  | .forRangeH v lo hi b => .forRangeH v lo hi (Circ.rebaseRecArgs rb base b)
  | .forRangeDown v hi b => .forRangeDown v hi (Circ.rebaseRecArgs rb base b)
  | c                    => c

/-- **THE RESOLUTION STEP, SHARED.**  Surface record-base arguments ⟶ physical, for EVERY
program (§9.6).  `parseChecked` applies it — and so must any consumer that runs `checkFile` on a
raw `parseFile`, or the checker sees an unresolved surface index and refuses a conforming file.

THAT IS NOT HYPOTHETICAL: `ParserCheck.lean`'s acceptance gate calls `parseFile` then
`checkFile` directly, and reported `MeasAdder`/`Lookup`/`Shor` as *"record origin c[0] is not in
this unit's own record band"* — three false refusals of files that `parseChecked` accepts.  It is
NOT idempotent (a second application would add the base twice), so it belongs in exactly one place
per pipeline. -/
def resolveRecArgs (f : ProgFile) : ProgFile :=
  let rb := recBaseTable f.gadgets
  let ps := f.programs.map (fun (d : ProgramDecl) =>
              { d with body := Circ.rebaseRecArgs rb d.qubits d.body })
  match ps.head? with
  | none   => { f with programs := ps }
  | some d => { f with programs := ps, prog := d.body }



/-- A unit's own record base as the checker sees it.  The program and a gadget genuinely differ
    (`#rec` is SUBSTITUTED for one and STRIPPED for the other, `parseFile` above), so the union is
    written down rather than papered over. -/
inductive RecBase where
  | at (b : GExpr)
  | literal
  | ambiguous
  deriving Repr, DecidableEq

def recBaseOf (rb : String → Option Nat) (d : GadgetDecl) : RecBase :=
  match rb d.name with
  | some p => (match d.params[p]? with | some v => .at (.var v) | none => .ambiguous)
  | none   => (match recBaseVarsOf rb d with
               | []       => .literal
               | v0 :: vs => if vs.all (fun x => x == v0) then .literal else .ambiguous)

end Exercise.Parser
