import FormalRV.QParamSpecSys.Core.Spec.Cost

/-!
# The `.sysprog` spec language: system invariants and peaks over time

The system invariants, each a decidable check over the parsed listing reported beside its exercise
count: time runs forward (`startsMonotone`, `serialFits`), instructions sharing a named site do not
hold it at the same time (`siteExclusive`), magic supply (`magicSupplyOK`), reaction
(`reactionOK`) and gadget spans (`gadgetSpanOK`, `spanFitsEverywhere`). The spec layer: the system
parameters as peaks over time, by an insertion sort that keeps a spec provable (`insertDesc`,
`peakOf`), the six window weights, peak live qubits (`peakLive`), total running time
(`makespanTime`), the six columns over a program (`SysSpec`, `specOf`), idle extraction of every
live logical qubit (`idleExtractOK`), and the witnesses (`SysWitness`, `witnessOf`).
-/

namespace FormalRV.QParamSpecSys

open FormalRV.System.SysProg FormalRV.QParamSys FormalRV.QParamSys.Parser
open FormalRV.QEC.Parametric

/-! ## §4. THE SYSTEM INVARIANTS.

Each is a decidable check over the parsed listing, and each is reported beside the count of
instructions that could have violated it. -/

/-- Time runs forward: starts are non-decreasing down the listing.
NOT refusal-satisfiable in an interesting way — every instruction is a chance to violate it. -/
def startsMonotone (P : SysParams) (env : String → Nat) (p : SysProg) : Bool :=
  let ss := (windows P env p).map (fun w => w.1)
  (ss.zip (ss.drop 1)).all (fun q => q.1 ≤ q.2)

/-- **NO TWO CONSECUTIVE INSTRUCTIONS OVERLAP.**  This is a SERIAL-schedule property, not a
soundness requirement: a genuinely parallel listing SHOULD violate it, and the parallel-PPM work
exists to produce exactly that.  It is stated because every shipped listing IS serial, and a
regression that started overlapping windows would otherwise be invisible. -/
def serialFits (P : SysParams) (env : String → Nat) (p : SysProg) : Bool :=
  let ws := windows P env p
  (ws.zip (ws.drop 1)).all (fun q => q.1.2.1 ≤ q.2.1)

/-! ### Instructions sharing a named site must not hold it at the same time.

O(n²) in the worst case — it compares each instruction against LATER ones sharing a site.  Use
it on listings of a few thousand instructions; `Pins.lean` records which corpora it was run on. -/

/-- A window reduced to what exclusivity needs: `(start, end, the sites it holds)`.
A site is `(register, index)` — `a[0]` and `d[0]` are DIFFERENT QUBITS, and exclusivity must not
confuse them. -/
abbrev Occ := Nat × Nat × List (Reg × Nat)

/-- Expand an inclusive site range at one parameter point. A site without `hi` uses the
instruction's fallback width (one for ordinary operands). Reversed ranges are empty.
This finite checking view allocates one key per range element; it does not alter the program AST. -/
def siteKeysAt (env : String → Nat) (fallback : Nat) (q : Site) : List (Reg × Nat) :=
  let lo := q.idx.eval env
  let width := match q.hi with
    | none => fallback
    | some hi => hi.eval env + 1 - lo
  (List.range width).map fun i ↦ (q.reg, lo + i)

/-- Actual operand keys, including an allocation/release's implicit contiguous count. -/
def operandKeysAt (env : String → Nat) (o : SysOp) : List (Reg × Nat) :=
  let count := match o.kind with
    | .requestAncilla n | .releaseAncilla n => n.eval env
    | _ => 1
  o.qubits.flatMap (siteKeysAt env count)

/-- **THE PAIRWISE CHECK, AS A TOP-LEVEL FUNCTION.**

EXTRACTED FROM INSIDE `siteExclusive`, WHERE IT WAS A `let rec` AND THEREFORE UNNAMEABLE.  A
property of it could not be stated at all, so the SPACE dimension had a decidable check and no
theorem while the TIME dimension had `loadAt_le_peakSpec`.  `Laws.exclusive_sound` is what this
extraction is for. -/
def occDisjoint : List Occ → Bool
  | [] => true
  | (s, e, qs) :: rest =>
    rest.all (fun w => w.1 ≥ e || w.2.1 ≤ s || (w.2.2.all (fun q => !qs.contains q)))
      && occDisjoint rest

/-- The occupancy view of a program.

**`idleExtract` IS NOT AN EXCLUSIVE OCCUPANCY AND IS EXCLUDED HERE.**  Idle extraction is
what a patch does when nothing else claims it — it is the BACKGROUND SERVICE, not a claim on the
site.  Were it an occupancy, a listing that protects `q[0]` for its whole makespan would collide
with every operation on `q[0]`, and the only way to pass `siteExclusive` would be to leave logical
qubits unprotected — the exact opposite of the obligation `idleExtractOK` states.

IT STILL COSTS: `opHoldNs` gives it a real hold, `wDecodeAt` gives it `patches` decoders, and
`kindCost` gives it a syndrome round.  It is excluded from EXCLUSION only. -/
def occsOf (P : SysParams) (env : String → Nat) (p : SysProg) : List Occ :=
  ((windows P env p).filter (fun w => match w.2.2.kind with
      | .idleExtract _ _ => false
      | _ => true)).map (fun w =>
    (w.1, w.2.1, operandKeysAt env w.2.2))

def siteExclusive (P : SysParams) (env : String → Nat) (p : SysProg) : Bool :=
  occDisjoint (occsOf P env p)

/-- **MAGIC SUPPLY.**  `F` factories each yield one state every `distillPeriod` cycles, so a
schedule of makespan `M` may draw at most `F · ⌊M / distillPeriod⌋`.

`135` is `System/Compile.lean`'s own distillation period — the constant in `strideF`'s
`(135 + F - 1) / F`.  Quoted from there rather than re-chosen, so the two cannot drift.
REFUSAL-SATISFIABLE: trivially true when `magic = 0`, which is every shipped listing.  Always
quote `SysWitness.magicDraws` beside it. -/
def distillPeriod : Nat := 135

/-- **THE SUPPLY CHECK AT A DECLARED PERIOD.**

`distillPeriod := 135` IS A LEAN CONSTANT AND WAS THE ONLY PERIOD ANY LISTING COULD BE CHECKED
AT.  It is quoted from `Compile.strideF`, which is right for the GE2021 surface presets and wrong for
any machine with a different factory latency — and a listing had no way to say otherwise.  The
period is a `machine { distill_period: … }` key now, and this is the arm that reads it. -/
def magicSupplyOKAt (P : SysParams) (F period : Nat) (env : String → Nat) (p : SysProg) : Bool :=
  (costOf p).magic ≤ F * (makespan P env p / period)

/-- THE LEGACY ARM, at the built-in period.  Kept so existing controls keep their meaning; every
file-level path goes through `magicSupplyOKAt` with the listing's own `distill_period`. -/
def magicSupplyOK (P : SysParams) (F : Nat) (env : String → Nat) (p : SysProg) : Bool :=
  -- **`P.magicLatencyNs`, NOT `distillPeriod`.**  `distillPeriod := 135` is a count of
  --   CYCLES and `makespan` is in NANOSECONDS, so this divided a nanosecond makespan by 135 and
  --   credited a 1 ms schedule with 7 444 distillation slots against 30 draws.  The check had
  --   STOPPED REFUSING — silently, at the ns migration, on a listing that had not changed.
  -- `magicLatencyNs` is the machine's own factory latency, read from its `machine` block, so
  --   the period and the makespan are now the same kind of number by construction.
  magicSupplyOKAt P F P.magicLatencyNs env p

/-- **DECODER BACKLOG.**  A decode must finish within the reaction budget before anything may
condition on it, so an ADAPTIVE instruction must start at least `react` cycles after the end of the
decode that precedes it.

REFUSAL-SATISFIABLE, and severely: no shipped listing marks a single instruction `adaptive`, so
this is true of all of them by having nothing to check.  `SysWitness.adaptiveOps` is the companion.
This is the check that distinguishes GE2021's "reaction limited" from "distillation limited", and
on the current corpus it distinguishes nothing. -/
def reactionOK (P : SysParams) (env : String → Nat) (p : SysProg) : Bool :=
  let ws := windows P env p
  let decodeEnds := ws.filterMap (fun w =>
    match w.2.2.kind with
    | .decodeSyndrome _ | .decodeSyndromeInput _ _ => some w.2.1 | _ => none)
  ws.all (fun w =>
    if w.2.2.adaptive then
      (decodeEnds.filter (fun e => e ≤ w.1)).all (fun e => e + P.decoderLatencyNs ≤ w.1)
    else true)

/-- **A GADGET'S DECLARED SPAN MUST COVER ITS BODY.**

**THIS IS THE ONE NUMBER IN A `.sysprog` THAT A HUMAN SUPPLIES AND NOTHING ELSE DERIVES**, which
makes it the free-lunch shape this repo keeps finding: an author who writes `spans 1 µs` over a
300 µs body gets a listing whose every call is priced at a three-hundredth of its cost, and every
downstream figure — makespan, serial fit, reaction budget — inherits it.  Nothing else in the file
can catch that, because the caller cannot see the body and the body cannot see the caller.

So the span is CHECKED against the body's own makespan, at the file's parameter point, with the same
`opHoldOf` model every other timing figure uses.  `≤`, not `=`: a gadget may declare slack (a
caller wanting round numbers, a body whose last op is a `pauli_frame_update`), and slack is safe in
the direction that over-charges.  An UNDER-declared span is what this refuses.

A GADGET WHOSE BODY CONTAINS A CALL IS RESOLVED FIRST — otherwise its span would be checked against
a body priced at zero, which is the vacuity that would let the check pass on exactly the nested
gadgets it matters most for. -/
def gadgetSpanOK (P : SysParams) (env : String → Nat) (G : List SysGadget) (g : SysGadget) : Bool :=
  -- `Time.toNs`, NOT `.value.eval` — the SAME defect `windows` carried.  Harmless only while
  --   every listing happens to write `ns`; a gadget declaring `spans 4 µs` was compared against a
  --   nanosecond makespan and refused for being 1000× too short.
  -- `G` IS PASSED TO `makespan`, so a RECURSIVE gadget's body is charged for its own self-calls
  --   at the declared span.  Without it the check would compare a recursive gadget's declaration
  --   against a body whose recursion costs nothing — and pass, on exactly the gadget whose whole
  --   cost IS the recursion.
  makespan P env (resolve G (resolveFuel G) g.body) G ≤ Time.toNs env g.span

def gadgetSpansOK (P : SysParams) (env : String → Nat) (G : List SysGadget) : Bool :=
  G.all (gadgetSpanOK P env G)

/-! ### **`gadgetSpanOK` IS VACUOUS ON EVERY PARAMETRIC GADGET, AND THE CLOCK FIX MADE THAT
THE COMMON CASE.**

`gadgetSpanOK` evaluates a gadget's declared span and its body's makespan at `env` — the FILE's
parameter point — in which a gadget's own FORMALS are unbound, and an unbound name is `0`.  A leaf
whose span is a literal is therefore checked for real (`surfaceRound`: 15700 both sides).  A gadget
whose span depends on a formal is not: `Gidney2025`'s `mxDescending` declares

    spans W*294200 ns

where `W` is its FIRST FORMAL — a name no `witness` can ever bind, because it is not a file
parameter.  At the check `W → 0`, the declared span evaluates to 0, every loop in the body runs zero
trips so its makespan is 0, and the gate compares `0 ≤ 0` and passes.

THIS GOT WORSE WITH THE CLOCK REPAIR, NOT BETTER.  Before it, a gadget wrapping an n-trip loop
declared a CONSTANT span and the comparison was at least between two numbers.  Making the span
honest — `W*294200` rather than `294200` — is what moved it into the vacuous class.  A repair that
makes a quantity correct and its CHECK vacuous has to say so.

**THE FIX IS TO CHECK AT THE CALL SITES, WHICH IS WHERE THE ANSWER IS NEEDED ANYWAY.**  A span is
a promise to a CALLER, and every caller supplies the arguments that make it a number.  The file
records them.  So bind the callee's formals to the call's own arguments and compare there.

AND IT IS CHEAP, WHICH `gadgetSpanOK` IS NOT.  `gadgetSpanOK` calls `resolve` on the body, and on
a deep call graph that inlines exponentially — `badSpans` does not terminate on `Gidney2025`.
This walks the body ONCE and prices its calls from their declarations, so it is O(body) per site.

IT IS AN INDUCTION, AND THE BASE CASE IS THE LEAVES.  "The body fits, with its own calls priced
by their declared spans" is sound exactly when those declarations are themselves sound — which is
what the same check establishes for them, bottoming out at gadgets that call nothing.  The parser's
declared-earlier rule is what makes that induction well-founded, and a SELF-recursive gadget is the
one shape it does not cover: its own span appears on both sides.  `recursiveNames` names them. -/

/-- `env`, extended by binding a callee's formals to the call's evaluated arguments.
THE ARGUMENTS ARE EVALUATED IN THE **CALLER'S** `env`, which is the file point — a formal of an
enclosing gadget is 0 there, exactly as it is everywhere else, and this does not pretend otherwise. -/
def bindFormals (env : String → Nat) (formals : List String) (args : List IdxExpr) :
    String → Nat :=
  fun s =>
    match (formals.zip args).find? (fun p => p.1 == s) with
    | some p => p.2.eval env
    | none   => env s

/-- **DOES THIS CALLEE'S BODY FIT ITS DECLARED SPAN, AT THESE ARGUMENTS?** -/
def spanFitsAt (P : SysParams) (env : String → Nat) (G : List SysGadget)
    (g : SysGadget) (args : List IdxExpr) : Bool :=
  let env' := bindFormals env g.formals args
  decide (makespan P env' g.body G ≤ Time.toNs env' g.span)

/-- Every call site in the file — the program body's and every gadget body's. -/
def callSitesOf (f : SysFile) : List (String × List IdxExpr) :=
  ((Parser.callsOf f.body) ++ f.gadgets.flatMap (fun g => Parser.callsOf g.body)).map
    (fun c => (c.1, c.2.1))

/-- THE SITES THAT DO NOT FIT — `(callee, declared, needed)`, at that site's own arguments. -/
def badSpanSites (P : SysParams) (env : String → Nat) (f : SysFile) :
    List (String × Nat × Nat) :=
  (callSitesOf f).filterMap (fun q =>
    match f.gadgets.find? (fun g => g.name == q.1) with
    | none => none
    | some g =>
      let env' := bindFormals env g.formals q.2
      let need := makespan P env' g.body f.gadgets
      let decl := Time.toNs env' g.span
      if need ≤ decl then none else some (g.name, decl, need))

def spanFitsEverywhere (P : SysParams) (env : String → Nat) (f : SysFile) : Bool :=
  (badSpanSites P env f).isEmpty

/-- **THE ANTI-VACUITY COMPANION: how many of the comparisons were `0 ≤ 0`.**
A site whose callee declares a span of `0` at its own arguments compared nothing.  Quoting
`spanFitsEverywhere` without this is quoting a `true` that may be about no site at all. -/
def vacuousSpanSites (P : SysParams) (env : String → Nat) (f : SysFile) : Nat :=
  ((callSitesOf f).filter (fun q =>
    match f.gadgets.find? (fun g => g.name == q.1) with
    | none => false
    | some g => Time.toNs (bindFormals env g.formals q.2) g.span == 0)).length

/-- The gadgets whose declared span is SHORT, with the two numbers — so a refusal names the gadget
and the gap rather than reporting a bare `false`. -/
def badSpans (P : SysParams) (env : String → Nat) (G : List SysGadget) : List (String × Nat × Nat) :=
  (G.filter (fun g => !gadgetSpanOK P env G g)).map (fun g =>
    (g.name, Time.toNs env g.span, makespan P env (resolve G (resolveFuel G) g.body) G))

/-! ## §4b. THE SPEC LAYER — THE SYSTEM PARAMETERS, AS PEAKS OVER TIME.

Everything above this point is an EXTENSIVE TOTAL: how many operations, how many bits, how long
altogether.  The quantities a machine is actually sized by are not totals — they are **maxima over
time**, and they are what a listing must be held to if "will this run on that machine" is to be a
question with an answer:

| the spec | what it is | the supply it is checked against |
|---|---|---|
| syndrome data bandwidth | peak bits/µs into the decoder | `Machine.syndromeBandwidth` |
| total running time | the makespan, WITH ITS UNIT | — (it is the answer) |
| max qubits in parallel | peak simultaneously-LIVE sites | `Machine.maxPatches` |
| max decoder service | peak concurrent `decode_syndrome` | `Machine.decoderService` |
| max T-factory service | peak concurrent `request_magic` | `Machine.factoryCount` |
| max routing service | peak concurrent `route` groups | `Machine.routingBandwidth` |

## READ THIS BEFORE QUOTING ANY NUMBER BELOW

**ON A SERIAL LISTING EVERY PEAK IS THE LARGEST SINGLE INSTRUCTION'S WEIGHT.**  `serialFits` passes
on every listing in the corpus, which means no two windows overlap, which means every column here
degenerates to a maximum over ONE instruction at a time.  That is not a defect in these walks — it
is a true statement about a serial schedule — but a `peak_decoders: 1` obtained that way says
nothing about a decoder farm.  `overlapWitness` is the companion that makes it visible, and it must
be quoted beside every figure here exactly as `bands_declared` must be quoted beside `decode_bits`.

## ONE WALK, SIX COLUMNS

All six are the peak of a step function over the same `windows`, differing only in the WEIGHT each
instruction contributes.  A separate walk per column is how six numbers come to disagree about what
"at the same time" means. -/

/-- One instruction's occupancy interval `[start, end)` and the instruction itself. -/
abbrev Window := Nat × Nat × SysOp

/-! ### THE SORT IS INSERTION, NOT `List.mergeSort`, AND THAT IS WHAT MAKES A SPEC PROVABLE.

`List.mergeSort` **DOES NOT REDUCE IN THE KERNEL** — measured, and not at scale: `decide +kernel`
fails on `[3,1,2].mergeSort (· ≤ ·) = [1,2,3]`.  Every column built on it was therefore opaque to
`rfl`, to `decide` and to `decide +kernel`, so not one fact about a listing's SPEC could be a
theorem; only a `#guard`.  `windows` and `costOf` reduce fine, so the sort was the whole remainder.

INSERTION SORT IS STRUCTURAL ON THE LIST and reduces.

**AND IT IS O(n²) IN THE WORST CASE, WHICH IS ACCEPTABLE HERE FOR A REASON THAT IS ABOUT THE DATA,
NOT ABOUT THE ALGORITHM.**  `windows` yields events in PROGRAM ORDER, and a listing's start times are
non-decreasing down the text — `startsMonotone` is checked, and every serial listing satisfies it —
so the input is already sorted and `sortBy` is O(n) on it: `sortBy (x :: xs)` sorts the tail and
inserts `x`, and on ascending input `x` belongs at the front.  The listings that are NOT sorted are
the deliberately-parallel ones, and they are tiny (212 and 8 instructions).  A future listing that is
both large AND badly out of order would degrade, and this is the note that says so. -/

/-- Insert into a DESCENDING list.  `le` is a `Bool`, so no `Decidable` instance has to reduce. -/
def insertDesc {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le y x then x :: y :: ys else y :: insertDesc le x ys

/-! ### **AND `insertDesc`'s DEPTH IS THE INSERTION POSITION, WHICH IS *NOT* 1 ON REAL DATA.**

The docstring above argues the depth is `1` because `windows` yields events in program order and
`startsMonotone` holds.  **That argument is about `windows`, and `peakOf` does not sort `windows`.**
It sorts the START/END event stream — `ws.flatMap (fun x => [(x.1, true, …), (x.2.1, false, …)])` —
and the ENDS are interleaved out of order the moment two instructions have different holds.  This
corpus spans `pauli_frame_update = 25 ns` to `request_magic = 135 000 ns`, a factor of 5 400, so a
decode's END sinks thousands of positions below the starts that follow it.

MEASURED: `Gidney2025.sysprog` at a real parameter point died with *"deep recursion was detected
at 'interpreter'"* inside `insertDesc._redArg`, on a listing that had just been made parseable.

**THE FIX IS A `@[csimp]` TWIN, NOT AN EDIT TO `insertDesc`.**  `Laws.insertDesc_perm`,
`Laws.insertDesc_sorted` and `Laws.sortBy_perm` induct on the shape above, and `BoundsProofs`
cites `sortBy_perm`; rewriting the definition would put four verified theorems at risk to fix a
stack.  `csimp` replaces the COMPILED code — which is what `#sys_resource` runs — and leaves the
kernel, `decide`, and every proof looking at exactly the definition they were written against. -/

/-- The accumulator loop.  `acc` holds the skipped prefix REVERSED; `reverseAux` puts it back and
is itself tail-recursive, so nothing is reintroduced at the join. -/
private def insertDescGo {α : Type} (le : α → α → Bool) (x : α) : List α → List α → List α
  | [],      acc => acc.reverseAux [x]
  | y :: ys, acc => if le y x then acc.reverseAux (x :: y :: ys) else insertDescGo le x ys (y :: acc)

/-- Every arm is a tail call, so the native stack depth is 1 whatever the insertion position. -/
def insertDescTR {α : Type} (le : α → α → Bool) (x : α) (l : List α) : List α :=
  insertDescGo le x l []

private theorem insertDescGo_eq {α : Type} (le : α → α → Bool) (x : α) :
    ∀ (l acc : List α), insertDescGo le x l acc = acc.reverseAux (insertDesc le x l)
  | [],      acc => rfl
  | y :: ys, acc => by
      simp only [insertDescGo, insertDesc]
      by_cases h : le y x
      · simp [h]
      · simp only [h]
        -- `(y :: acc).reverseAux t = acc.reverseAux (y :: t)` is `reverseAux`'s own equation,
        --   so the accumulator step needs no rewriting — it is the SAME term.
        exact insertDescGo_eq le x ys (y :: acc)

/-- **THE COMPILER-LEVEL REPLACEMENT.**  `@[csimp]` changes the code that RUNS and not the term
the kernel sees, which is exactly the split this fix needs. -/
@[csimp] theorem insertDesc_eq_insertDescTR :
    @insertDesc = @insertDescTR := by
  funext α le x l
  -- `insertDescTR le x l` is `insertDescGo le x l []` by delta and `List.reverseAux [] t = t`
  --   is `reverseAux`'s first equation, so both sides are DEFEQ to the lemma's.
  exact (insertDescGo_eq le x l []).symm

/-- **INSERTION SORT, DESCENDING-ACCUMULATOR THEN REVERSED.**

**THE SHAPE IS FORCED BY A STACK OVERFLOW, NOT CHOSEN.**  The obvious
`sortBy le (x :: xs) = insertBy le x (sortBy le xs)` recurses once per element, and `Grover`
resolves to 38 879 instructions = 77 758 sweep events: Lean died with `0xC0000409` — the very
failure this rail already documents for `prettyAt`, `costOf` and `parseBlock`.

SO THE OUTER LOOP IS A `foldl` (tail-recursive, no stack growth) OVER A **DESCENDING**
ACCUMULATOR, REVERSED AT THE END.  `List.reverse` is tail-recursive too, so the only recursion left
is `insertDesc`, whose depth is the INSERTION POSITION.

AND THAT DEPTH IS `1` ON THE DATA THIS ACTUALLY RUNS ON, which is why descending-then-reverse
rather than ascending.  `windows` yields events in PROGRAM ORDER and `startsMonotone` — checked on
every serial listing — says start times are non-decreasing down the text.  So each new event is the
new maximum, `le y x` holds at the head, and it is placed in O(1) without recursing.  An ascending
accumulator would put every element at the END and recurse the full length: the same overflow, moved.

A listing that is BOTH large AND badly out of time order would still recurse deeply.  That listing
would already have failed `startsMonotone`, and this note is the record that the bound is a property
of the DATA, not of the algorithm. -/
def sortBy {α : Type} (le : α → α → Bool) (l : List α) : List α :=
  (l.foldl (fun acc x => insertDesc le x acc) []).reverse

/-- **THE SWEEP LINE.**  The maximum, over all instants, of the total weight of the windows covering
that instant.

**AT EQUAL TIME, ENDS ARE PROCESSED BEFORE STARTS, AND THAT IS LOAD-BEARING.**  A window is
HALF-OPEN `[s, e)`, so an instruction ending at `t` does NOT overlap one starting at `t`.  Ordering
starts first would report an overlap of one on every back-to-back pair — which is to say it would
make every SERIAL listing in this corpus look parallel, and every column below would be off by one
in the direction that flatters.

`O(n log n)`, not the obvious `O(n²)` "for each start, sum the covering windows".  `Grover`
resolves to 38 879 instructions; the quadratic form is 1.5 × 10⁹ steps and does not elaborate. -/
def peakOf (w : SysOp → Nat) (ws : List Window) : Nat :=
  -- (time, isStart, weight)
  let evs : List (Nat × Bool × Nat) :=
    ws.flatMap (fun x => [(x.1, true, w x.2.2), (x.2.1, false, w x.2.2)])
  let key : (Nat × Bool × Nat) → Nat × Nat := fun e => (e.1, if e.2.1 then 1 else 0)
  let sorted := sortBy (fun a b =>
    decide ((key a).1 < (key b).1)
      || ((key a).1 == (key b).1 && decide ((key a).2 ≤ (key b).2))) evs
  (sorted.foldl (fun (acc : Nat × Nat) e =>
    let cur := if e.2.1 then acc.1 + e.2.2 else acc.1 - e.2.2
    (cur, max acc.2 cur)) (0, 0)).2

/-- **THE ANTI-VACUITY COMPANION — how many windows overlap ANY other.**

`0` means the schedule is serial and every peak above is a maximum over one instruction at a time.
A `peak_decoders: 1` beside an `overlap: 0` is a statement about a single decode, not about a
decoder farm.

**A SWEEP, NOT THE OBVIOUS `ws.filter (ws.any …)`.**  I wrote the quadratic form first, two lines
under the comment on `peakOf` explaining why the quadratic form does not elaborate.  At 38 879
windows it is 1.5 × 10⁹ interval tests and it hangs.

SORTED BY START, one pass.  A window overlaps something EARLIER iff its start precedes the
greatest end seen so far; it overlaps something LATER iff the NEXT window's start precedes its own
end — and because the starts are sorted, the next start is the earliest of all later starts, so that
single comparison covers every later window. -/
def overlapWitness (ws : List Window) : Nat :=
  let sorted := sortBy (fun a b => decide (a.1 ≤ b.1)) ws
  -- `decide`, not `<`: `Nat`'s `<` is a `Prop`, and a `List Prop` is not a `List Bool`.
  -- **CONSED AND REVERSED, NOT `acc ++ [x]`.**  A list append inside a fold is O(n²) — the SAME
  --    quadratic this function was rewritten to avoid, reintroduced two lines below the comment
  --    explaining it.  At 38 879 windows the append form does not terminate in any useful time.
  let earlier : List Bool :=
    (sorted.foldl (fun (acc : Nat × List Bool) x =>
      (max acc.1 x.2.1, decide (x.1 < acc.1) :: acc.2)) (0, [])).2.reverse
  let later : List Bool :=
    (sorted.zip (sorted.drop 1)).map (fun q => decide (q.2.1 < q.1.2.1)) ++ [false]
  ((earlier.zip later).filter (fun q => q.1 || q.2)).length

/-! ### The six weights. -/

/-- **AN `idle_extract` OCCUPIES ONE DECODER LANE PER PATCH, CONCURRENTLY.**  That is the whole
reason the instruction exists: `Grover` holds ~76 patches live, so its real decoder demand is ~76
continuous lanes, and the corpus reported `peak_decoders: 1` because only EXPLICIT decodes counted.
Needs the parameter point to evaluate `patches`, which is why this weight takes `env`. -/
def wDecodeAt (env : String → Nat) (o : SysOp) : Nat :=
  match o.kind with
  | .decodeSyndrome _ | .decodeSyndromeInput _ _ => 1
  | .idleExtract p _  => p.eval env
  | _ => 0

/-- **THE CONTROL-PLANE WEIGHT: one gate occupies one control channel.**

`Machine.maxParallelGates` bounds this and nothing else.  A device with ten thousand patches may
still drive only `k` gates in one instant — the waveform generators / AOD channels / control lines are
finite — and until this column existed a schedule firing 900 CNOTs at once passed every check.

Measurement and reset are not counted by this gate-control axis. Measurement's explicit record
traffic is charged separately, but that does not prove a detector or readout-channel bound.
Reset normally emits no classical traffic and assumes enough parallel reset hardware for its
entire requested range. Independent readout and reset-controller limits need implementation
contracts or additional machine axes; the current bandwidth check does not establish them. -/
def wGate (o : SysOp) : Nat :=
  match o.kind with
  | .gate1q _ => 1
  | .gate2q _ => 1
  | _ => 0

def wDecode (o : SysOp) : Nat := match o.kind with
  | .decodeSyndrome _ | .decodeSyndromeInput _ _ => 1 | _ => 0
def wMagic (o : SysOp) : Nat := match o.kind with | .requestMagic _ => 1 | _ => 0

/-- Reserve the declared magic demand of either rotation sign at the current parameters.
`wMagic` remains the single-request counter; resource audits use this parameter-aware weight. -/
def wMagicAt (env : String → Nat) (o : SysOp) : Nat :=
  match o.kind with
  | .ppmRotate _ magic _ _ | .ppmRotateNeg _ magic _ _ => magic.eval env
  | _ => wMagic o
def wRoute (o : SysOp) : Nat := match o.kind with | .route => 1 | _ => 0

/-- **THE SYNDROME RATE OF ONE DECODE**, in bits per µs — the bits it ingests, spread over the
window it holds.

CEILING, not truncation: a decode carrying 24 bits in a 3 µs window needs 8 bits/µs, and one
carrying 25 needs 9, not 8.  Rounding down is the direction that under-sizes the link.

**THE UNIT RECONCILIATION IS STATED, NOT ASSUMED.**  `Machine.syndromeBandwidth` is documented as
*"stabilizer checks per cycle the readout link can carry"* — CHECKS per CYCLE.  This is BITS per µs.
The two coincide only because one check contributes one bit per round and this corpus runs at
1 cycle = 1 µs.  Both halves of that are true here and neither is true in general; a listing at a
different cycle duration must convert. -/
def opSyndromeRate (P : SysParams) (env : String → Nat) (o : SysOp) : Nat :=
  let bits := bandBits env o.reads
  -- **BITS PER µs, AND THE DIVISOR IS IN ns.**  The key is `bandwidth_bits_us` and the
  --   supply it is compared against (`syndromeBandwidth`) is in bits/µs, but `opHoldNs` returns
  --   NANOSECONDS — so this divided bits by a thousand times too large a number and the column
  --   collapsed to 1 on every listing, roughly 1000× permissive.  It read 24 and 32 under the old
  --   cycle model and 1 after the ns migration, which is the shape of a unit defect, not of a
  --   quieter schedule.
  -- CEILING, not truncation: a decode carrying 24 bits in a 3 µs window needs 8 bits/µs, and
  --   one carrying 25 needs 9.  Rounding down is the direction that under-sizes the link.
  let holdNs := opHoldNs P o.kind
  if holdNs == 0 then bits else (bits * 1000 + holdNs - 1) / holdNs

/-! ### PEAK LIVE QUBITS — the one column that is not a plain window weight.

**"HOW MANY QUBITS DOES THIS TOUCH AT ONCE" AND "HOW BIG A MACHINE DOES IT NEED" ARE DIFFERENT
QUESTIONS, AND ONLY THE SECOND IS A SPEC.**  An instruction's `qubits` list is its instantaneous
WIDTH; a qubit's LIFETIME runs from the `alloc_ancilla` that resets it to the `consumes` that
retires it, and a listing may hold a hundred ancillas live while touching two.  Sizing a board by
the first under-counts by the whole idle population.

THE PROGRAM SAYS BOTH, which is why both are computable here: `allocAncilla` names what it opens
and `SysOp.consumes` names what it closes.  `SysOp.consumes`' own docstring is the argument for why
the second exists — *"WHICH OPERAND DIES IS A PROPERTY OF THE PROGRAM, NOT OF THE OPCODE"*. -/

/-! ### **`count=` AND THE RUN BOUND `hi` WERE BOTH IGNORED, AND `peak_qubits` WAS 41.7x TOO
SMALL.**

`request_ancilla count=9 ancilla[b]` claims NINE qubits, `b..b+8`.  The previous sweep bound `count`
as `_` and mapped `o.qubits` — ONE site — so it opened ONE qubit.  `SysOpKind.requestAncilla`'s own
docstring says why that cannot be right: *"THE COUNT IS PART OF THE INSTRUCTION.  A patch is a RANGE
of the one `ancilla` register, so `count` is what says how much of it this request takes; without it
two allocations cannot be told apart from one."*  The field was written on every line and read by
nothing — the same shape as `cycle_ns` and `idle_extract`'s `rounds` before them.

The same sweep also dropped `Site.hi`, so a RUN `data[a:b]` counted as one qubit rather than
`b-a+1`.  `GE2021` carries 2,810 run sites against 6,230 single ones.

MEASURED on `GE2021` at its witness:

    peak_qubits as computed before   =    1191
    peak_qubits honouring count/runs =   49696        41.7x

AND ANCILLAS ARE QUBITS.  They are counted toward the `qubits` supply, not tracked separately —
the owner's ruling, and the only reading under which a board that runs out of ancilla space can be
refused.  Across the three papers `request_ancilla` asks for 49,422 qubits in 3,588 instructions;
the old walk saw 3,588.

**THE DEDUP IS GONE AND THAT IS SOUND, NOT A SHORTCUT.**  The previous form kept a live LIST and
filtered `!acc.1.contains s` on every open — O(n²), and at 49,696 live sites it does not return.  It
was also a NO-OP: ancillas at this layer are SSA (`SysProg.lean`: *"every ancilla the listing
touches gets a FRESH index and none is ever reallocated"*), enforced upstream by
`compiler/lib/ssa_check.ml`, so no index is ever opened twice and the filter never removed anything.
Counting intervals instead is exact under that invariant and linear.
IF SSA IS EVER VIOLATED this over-counts rather than under-counts — the safe direction for a
demand figure, and the violation is a defect the SSA checker exists to catch upstream. -/

/-- Liveness windows retain whether an operation is under a runtime guard. The time and
operation are unchanged; this provenance is used only to prevent conditional closes from
retiring an allocation on branches where the guard does not fire. -/
def livenessWindows (P : SysParams) (env : String → Nat) (p : SysProg) : List (Window × Bool) :=
  go [(false, 0, p)] []
where
  go (stack : List (Bool × Nat × SysProg)) (acc : List (Window × Bool)) : List (Window × Bool) :=
    match stack with
    | [] => acc.reverse
    | (_, _, .skip) :: rest => go rest acc
    | (guarded, off, .op o) :: rest =>
      let s := off + Time.toNs env o.startAt
      go rest (((s, s + opHoldNsAt P env o.kind, o), guarded) :: acc)
    | (guarded, off, .seq a b) :: rest =>
      go ((guarded, off, a) :: (guarded, off, b) :: rest) acc
    | (_, off, .guard _ body) :: rest => go ((true, off, body) :: rest) acc
    | (guarded, off, .forRange _ lo hi period body) :: rest =>
      let n := hi.eval env - lo.eval env
      if n == 0 then go rest acc
      else go ((guarded, off + (n - 1) * Time.toNs env period, body) :: rest) acc
    | (_, _, .call _ _ _) :: rest => go rest acc
  termination_by (stack.map (fun q => SysProg.nodes q.2.2)).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- Peak for annotated liveness events. Opens reserve space even in guarded blocks; conditional
measurements, releases, and explicit `consumes` never close an outer live allocation. This is a
conservative guard projection, not a claim that all guarded instructions execute. -/
def peakLiveTagged (env : String → Nat) (ws : List (Window × Bool)) : Nat :=
  let evs := sortBy (fun a b => decide (a.1.1 ≤ b.1.1)) ws
  -- HOW MANY QUBITS ONE SITE NAMES: the run `[idx .. hi]` when the printer collapsed one,
  --   otherwise the instruction's own `count` (and 1 for a site that is not an allocation).
  let width : Site → Nat → Nat := fun q fallback =>
    match q.hi with
    | some h => (h.eval env + 1) - q.idx.eval env
    | none   => fallback
  (evs.foldl (fun (acc : Nat × Nat) x =>
    let o := x.1.2.2
    -- A FACTORY'S WORKSPACE IS LIVE FOR THE WHOLE DISTILLATION, and until the owner's
    --   2026-09-04 ruling it was not counted at all: a `request_magic` named only its 9-qubit
    --   OUTPUT patch, so an 819-qubit distillery cost the listing NOTHING.  `SysOp.work` is where
    --   that space is stated, and this is where it enters the qubit count.
    let opened : Nat :=
      (match o.kind with
       | .requestAncilla n => (o.qubits.map (fun q => width q (n.eval env))).foldl (· + ·) 0
       | _ => 0)
      + (o.work.map (fun q => width q 1)).foldl (· + ·) 0
    -- **A `measure` IS WHAT RETIRES A QUBIT, AND `consumes` IS ALWAYS EMPTY.**
    --   This term used to read `o.consumes`, and `consumes` LEFT THE GRAMMAR by the owner's
    --   ruling — *"There is no need to add `consumes data[0]` … anywhere for any resource"* —
    --   so `Parser.lean` hard-codes `consumes := []` on every parsed op.  The closing term was
    --   therefore IDENTICALLY ZERO, `peakLive` never decremented, and what it returned was not a
    --   peak at all: it was the TOTAL EVER ALLOCATED.  On `GE2021` that is 49,696 against a
    --   true peak that is far smaller, because an ancilla is live only between its request and
    --   its measurement.
    -- THE CLOSING EVENT IS DERIVABLE AND NEEDS NO ANNOTATION, which is exactly why the owner
    --   removed the annotation.  `compiler/lib/sys_ast.ml` states the rule: *"`measure` consumes
    --   what it measures, and every virtual resource is single-assignment, so nothing is ever
    --   handed back."*  So a `measure` retires the sites it names, and the sweep closes there.
    -- `o.consumes` IS STILL ADDED, not dropped: it is empty on every parsed listing, but a
    --   hand-built `SysOp` may carry one and silently ignoring it would be the same class of bug.
    let closed : Nat := if x.2 then 0 else
      (match o.kind with
       | .measure _ => (o.qubits.map (fun q => width q 1)).foldl (· + ·) 0
       -- THE DECLARED RELEASE.  The only event that can retire an ancilla the program never
       --   measures — and 71% of `GE2021`'s allocations are in that class.
       | .releaseAncilla n => (o.qubits.map (fun q => width q (n.eval env))).foldl (· + ·) 0
       | _ => 0)
      + (o.consumes.map (fun q => width q 1)).foldl (· + ·) 0
    let live := acc.1 + opened - closed
    (live, max acc.2 live)) (0, 0)).2

/-- Peak simultaneously-live qubits.  A site is `(register, index)`: `a[0]` and `d[0]` are
DIFFERENT QUBITS, and collapsing them is the defect `Reg` exists to prevent. -/
def peakLive (env : String → Nat) (ws : List Window) : Nat :=
  peakLiveTagged env (ws.map fun w => (w, false))

/-- Peak instantaneous WIDTH — sites named at once.  Kept beside `peakLive` because the two answer
different questions and quoting one as the other is the mis-sizing above. -/
def peakWidth (ws : List Window) : Nat := peakOf (fun o => o.qubits.length) ws

/-! ### TOTAL RUNNING TIME, WITH ITS UNIT.

`makespan` is a bare `Nat` of cycles, and `SysProg.lean` §1b spends a page arguing that a bare
number is not a time — *"Two definitions of the GE2021 magic bank coexisted, one quoting 12000 and
the other 135, both bare `Nat`s.  They were not in disagreement by 89× — they were in DIFFERENT
UNITS."*  A SPEC that a machine is sized by must not repeat that. -/

/-- The makespan as a `Time`.  `.us` because `opHold` counts surface-code cycles and this corpus
declares `# cycle = 1000 ns`; a listing at another cycle duration must convert at its own header. -/
def makespanTime (P : SysParams) (env : String → Nat) (p : SysProg) : Time :=
  -- `.ns`, NOT `.us`.  `makespan` is a fold over `windows`, whose ends are `opHoldNs` —
  --   NANOSECONDS.  Stamping `.us` on it multiplied every downstream `Time.toNs` of this value by
  --   1000.  It was invisible while `windows` discarded units; wiring `Time.toNs` in made it live.
  ⟨.lit (makespan P env p), .ns⟩

/-! ### THE SIX COLUMNS, over a program. -/

structure SysSpec where
  /-- Peak bits/µs into the decoder. -/
  bandwidth   : Nat
  /-- Makespan, in **NANOSECONDS**.
IT WAS CALLED `runtimeUs` AND REPORTED UNDER THE KEY `runtime_us`, AND IT WAS NEVER µs —
`makespan` folds `opHoldNs`.  The name was the only thing saying otherwise, and a name is exactly
what a reader trusts instead of checking.  Renamed rather than divided: dividing would lose the
resolution the ns model exists to provide. -/
  runtimeNs   : Nat
  /-- Peak simultaneously-live qubits. -/
  peakQubits  : Nat
  /-- Peak instantaneous width — sites named at once. -/
  peakWidth   : Nat
  /-- Peak concurrent decoder lanes. -/
  peakDecode  : Nat
  /-- Peak concurrent factory draws. -/
  peakMagic   : Nat
  /-- Peak concurrent routing corridors. -/
  peakRoute   : Nat
  /-- Peak concurrent GATES — the control-plane demand.  Bounded by `max_parallel_gates`. -/
  peakGates   : Nat
  /-- THE COMPANION.  `0` ⇒ the schedule is serial and every peak above is a maximum over ONE
  instruction; the columns are true and they are about nothing interesting. -/
  overlap     : Nat
  deriving DecidableEq, Repr

def specOf (P : SysParams) (env : String → Nat) (p : SysProg)
    (G : List SysGadget := []) : SysSpec :=
  let ws := windows P env p
  { bandwidth  := peakOf (opSyndromeRate P env) ws
    runtimeNs  := makespan P env p G
    peakQubits := peakLiveTagged env (livenessWindows P env p)
    peakWidth  := peakWidth ws
    peakDecode := peakOf (wDecodeAt env) ws
    peakMagic  := peakOf (wMagicAt env) ws
    peakRoute  := peakOf wRoute ws
    peakGates  := peakOf wGate ws
    overlap    := overlapWitness ws }

/-! ### **EVERY LIVE LOGICAL QUBIT MUST BE UNDER IDLE EXTRACTION — ENFORCED.**

A LOGICAL QUBIT IS NOT PROTECTED BY BEING ALLOCATED; IT IS PROTECTED BY BEING MEASURED.  A patch
holding data between operations is extracted and decoded every round, and a listing that names a
patch without covering it is describing a qubit that is decohering.  This is the check that says so.

IT IS A COVERAGE CONDITION, NOT A CONVENTION: the patch count an `idle_extract` declares must
reach every patch the program names.  `idle_extract` being merely PRESENT is not enough. -/

/-- Distinct logical patches the program names — `q[..]` sites only.
`d[..]`/`a[..]` are PHYSICAL and are not logical qubits; counting them here would inflate the
obligation and make it unsatisfiable. -/
def patchesNamed (env : String → Nat) (p : SysProg) : Nat :=
  (((opsOf p).flatMap (fun o => o.qubits.filterMap (fun q =>
      if q.reg == .patch then some (q.idx.eval env) else none))).eraseDups).length

/-- The widest idle-extraction coverage the listing declares. -/
def idleCover (env : String → Nat) (p : SysProg) : Nat :=
  (opsOf p).foldl (fun acc o =>
    match o.kind with
    | .idleExtract pc _ => max acc (pc.eval env)
    | _ => acc) 0

/-- **THE OBLIGATION.**  Every named patch is covered by an `idle_extract`.

REFUSAL-SATISFIABLE WHEN THE PROGRAM NAMES NO PATCH — a purely physical listing has nothing to
protect and passes trivially.  `patchesNamed` is the companion and must be quoted beside it. -/
def idleExtractOK (env : String → Nat) (p : SysProg) : Bool :=
  patchesNamed env p ≤ idleCover env p

/-- **THE NEGATIVE CONTROL'S INSTRUMENT.**  The same program with its idle extraction DELETED.

A gate that no listing can fail is not a gate.  `idleExtractOK` is checked on nine shipped listings
and passes on all nine — which is exactly the shape of a check that cannot fail.  `dropIdle` produces
the counterexample from the artifact ITSELF rather than from a hand-built term, so the control is
about the real corpus and not about a fiction.

IT IS NOT A REPAIR.  Nothing calls it outside the controls; a listing is fixed by WRITING the
instruction, never by relaxing the obligation. -/
def dropIdle : SysProg → SysProg
  | .skip => .skip
  | .op o => match o.kind with
             | .idleExtract _ _ => .skip
             | _ => .op o
  | .seq a b => .seq (dropIdle a) (dropIdle b)
  | .guard records body => .guard records (dropIdle body)
  | .call n args t => .call n args t
  | .forRange v lo hi pd b => .forRange v lo hi pd (dropIdle b)

/-- THE PATCHES LEFT UNPROTECTED — named, minus covered. -/
def uncoveredPatches (env : String → Nat) (p : SysProg) : Nat :=
  patchesNamed env p - idleCover env p

/-- THE EXERCISE COUNTS.  Every invariant above is returned with the number of instructions that
could have falsified it; a `true` beside a `0` is a claim about nothing. -/
structure SysWitness where
  instructions : Nat
  magicDraws   : Nat
  adaptiveOps  : Nat
  bandDecls    : Nat
  loops        : Nat
  /-- CALL SITES IN THE UNRESOLVED PROGRAM, and gadgets declared.  These are the companions for
  the blindness `opsOf` has by construction: `instructions` is counted on the RESOLVED program, and
  these two say how much of it came from gadgets rather than from the program body. -/
  callSites    : Nat
  gadgets      : Nat
  deriving DecidableEq, Repr

def countAdaptive (p : SysProg) : Nat :=
  ((opsOf p).filter (fun o => o.adaptive)).length

/-- Loops need their own walk: `opsOf` deliberately forgets that a body was a loop body. -/
def countLoops (p : SysProg) : Nat := Parser.countLoopsOf p

/-- `p` IS THE RESOLVED PROGRAM and `raw` the listing as written — the two are different objects
and the witness quotes both.  `callSites` read off the resolved program would always be `0`. -/
def witnessOf (env : String → Nat) (G : List SysGadget) (raw p : SysProg) : SysWitness :=
  ⟨(costOf p).ops, (costOf p).magic, countAdaptive p, (volumeOf env p).declaring, countLoops p,
   Parser.countCallsOf raw, G.length⟩

end FormalRV.QParamSpecSys
