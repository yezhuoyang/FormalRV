/-
  FormalRV.QParamSys.RoundTrip
  ────────────────────────────
  **THE TEST `System/SysProg.lean` ASKED FOR, RUN INSIDE LEAN.**

  > ⚠ That the listing genuinely ROUND-TRIPS is checked OUTSIDE Lean, by the VM's parser …  A Lean
  > theorem about indentation would only restate this definition; parsing it is the real test.
  >                                                          — `SysProg.prettyAt`, before this file

  The objection is right and it is the reason `Parser.lean` is written against the GRAMMAR rather
  than case-by-case against `SysOp.pretty`.  Two independent programs now agree on the text:

      p  ──pretty──▶  listing  ──parseProg──▶  seqNorm p

  ## What is checked, and what each check would catch

  §1  EVERY CONSTRUCTOR, one per line.  ⚠ The shipped corpus uses TWO of the ten opcodes
      (`measure`, `decode_syndrome`); a reader tested only on it would refuse the other eight and
      report success.  `pAllOps` is the control for that.
  §2  The clause grammar — `adaptive`, `-> `, `<- `, `consumes` — which NO shipped listing exercises.
  §3  `IdxExpr` precedence, including the cases where `fmt` must emit parentheses.  If the climber
      got associativity wrong, `a - (b + 1)` and `a^b^c` are where it shows.
  §4  Loops, nested, since indentation is the block delimiter.
  §5  ⚠⚠ THE NEGATIVE CONTROLS.  A parser never seen to REFUSE is not known to parse anything: if
      `parseProg` returned `.ok .skip` on garbage, every check above would still pass.
  §6  ⚠ THE FUEL, exercised rather than asserted to be generous.

  ⚠ `seqNorm`, not `p`, on the right — and that is not a weakening of convenience.  `pretty` writes
  `seq` as a line break, so `seq (seq a b) c` and `seq a (seq b c)` are THE SAME TEXT and no reader
  can tell them apart.  §7 pins that this is invisible: both associations print identically.
-/
import FormalRV.QParamSys.FromSys

namespace FormalRV.QParamSys.RoundTrip

open FormalRV.System.SysProg FormalRV.QParamSys.Parser FormalRV.QEC.Parametric
-- ⚠ `parseIdx` LIVES IN `QParamQEC` NOW, NOT HERE.  `Parser.lean` §1 records the move ("MOVED, NOT
--   COPIED … the reader belongs to the LANGUAGE, not to the IR"), and this file's §3 — the pins
--   holding `IdxExpr.fmt` and its reader to being inverse — was left naming an identifier that had
--   gone.  It went unnoticed because NOTHING IN THE TREE IMPORTS THIS FILE, so the one place the
--   printer/reader pair is checked at all was silently not compiling.
open FormalRV.QParamQEC

/-! ## §0. The two directions. -/

/-- **THE ROUND-TRIP.**  Print, read back, compare as TREES. -/
def rt (p : SysProg) : Bool :=
  match Parser.parseProg p.pretty with
  | .ok q => q == seqNorm p
  | .error _ => false

/-- The weaker string-level check, kept because it needs no normal form: whatever the reader
returns must PRINT the same listing it was given. -/
def rtText (p : SysProg) : Bool :=
  match Parser.parseProg p.pretty with
  | .ok q => q.pretty == p.pretty
  | .error _ => false

/-- Did the reader refuse? -/
def refuses (src : String) : Bool :=
  match Parser.parseProg src with
  | .ok _ => false
  | .error _ => true

private def cy (n : Nat) : Time := ⟨.lit n, .us⟩
private def op (k : SysOpKind) (qs : List IdxExpr) (n : Nat) : SysProg :=
  .op { kind := k, qubits := qs.map Site.patchAt, startAt := cy n }

/-! ## §1. ★ ALL TEN OPCODES. -/

def pAllOps : SysProg :=
  Parser.spine [
    op (.gate1q 3) [.lit 0] 0,
    op (.gate2q 7) [.lit 0, .lit 1] 1,
    op (.measure 0) [.lit 2] 2,
    op (.transit 5) [.lit 3] 3,
    op .requestAncilla [.lit 4] 4,
    op .allocAncilla [.lit 5] 5,
    op .route [.lit 6, .lit 7] 6,
    op (.requestMagic 2) [.lit 8] 7,
    op (.decodeSyndrome (.lit 27)) [.lit 9] 8,
    op .pauliFrameUpdate [.lit 10] 9 ]

#guard rt pAllOps
#guard rtText pAllOps

/-! ## §2. ★ THE CLAUSES NO SHIPPED LISTING USES.

⚠ `writes`/`reads` are the fields that make decode volume DATA rather than a reconstruction from
machine parameters — `SysProg.lean` records that the VM's syndrome figure was invariant to an 8×
swing in decode volume precisely because the listing did not state it.  A reader that dropped these
would restore that defect silently. -/

def pClauses : SysProg :=
  Parser.spine [
    .op { kind := .measure 1, qubits := ([.lit 0, .lit 1] : List IdxExpr).map Site.patchAt, startAt := cy 12, adaptive := true,
          writes := [⟨.lit 0, .lit 2⟩, ⟨.var "b", .var "n"⟩],
          reads  := [⟨.lit 4, .lit 1⟩],
          consumes := [Site.patchAt (.lit 1)] },
    .op { kind := .decodeSyndrome (.var "d"), qubits := ([.lit 0] : List IdxExpr).map Site.patchAt, startAt := cy 39,
          reads := [⟨.lit 0, .mul (.var "d") (.var "checks")⟩] },
    -- ⚠ a NON-adaptive op with only `consumes`, so the clause reader is not merely following the
    --   printer's fixed order.
    .op { kind := .gate2q 1, qubits := ([.lit 2, .lit 3] : List IdxExpr).map Site.patchAt, startAt := cy 66, consumes := [Site.patchAt (.lit 3)] } ]

#guard rt pClauses
#guard rtText pClauses

/-! ## §3. ★ `IdxExpr` PRECEDENCE — the cases that need parentheses. -/

private def e1 : IdxExpr := .mul (.add (.var "a") (.var "b")) (.var "c")      -- (a + b)*c
private def e2 : IdxExpr := .sub (.var "a") (.add (.var "b") (.lit 1))        -- a - (b + 1)
private def e3 : IdxExpr := .add (.sub (.var "a") (.var "b")) (.lit 1)        -- a - b + 1
private def e4 : IdxExpr := .pow (.var "a") (.pow (.var "b") (.var "c"))      -- a^b^c
private def e5 : IdxExpr := .pow (.pow (.var "a") (.var "b")) (.var "c")      -- (a^b)^c
private def e6 : IdxExpr := .add (.mul (.var "a") (.var "b")) (.var "c")      -- a*b + c

/-! ⚠ The printed forms are pinned too — if `fmt` ever stopped parenthesising, the round-trip would
still pass (both sides would change together) while the listing became ambiguous. -/
#guard e1.pretty == "(a + b)*c"
#guard e2.pretty == "a - (b + 1)"
#guard e3.pretty == "a - b + 1"
#guard e4.pretty == "a^b^c"
#guard e5.pretty == "(a^b)^c"
#guard e6.pretty == "a*b + c"

#guard parseIdx e1.pretty == some e1
#guard parseIdx e2.pretty == some e2
#guard parseIdx e3.pretty == some e3
#guard parseIdx e4.pretty == some e4
#guard parseIdx e5.pretty == some e5
#guard parseIdx e6.pretty == some e6

/-! ⚠⚠ AND THE TWO ASSOCIATIONS ARE DIFFERENT TREES, so the checks above are not comparing a term
with itself: `a^b^c` and `(a^b)^c` print differently AND parse apart. -/
#guard e4 != e5
#guard e2 != e3

/-- An operation whose every symbolic slot is a compound expression. -/
def pExprs : SysProg :=
  Parser.spine [
    .op { kind := .decodeSyndrome e1, qubits := ([e2, e3, e4] : List IdxExpr).map Site.patchAt, startAt := ⟨e5, .ns⟩,
          writes := [⟨e6, e1⟩] } ]

#guard rt pExprs
#guard rtText pExprs

/-! ## §4. ★ LOOPS, NESTED — indentation is the delimiter. -/

def pLoops : SysProg :=
  Parser.spine [
    op (.measure 0) [.lit 0] 0,
    .forRange "i" (.lit 0) (.var "R") (cy 27) (Parser.spine [
      op (.measure 0) [.var "i"] 1,
      .forRange "j" (.lit 0) (.var "n") (cy 3) (Parser.spine [
        op (.gate2q 0) [.var "i", .var "j"] 2,
        op .pauliFrameUpdate [.var "j"] 3 ]),
      op (.decodeSyndrome (.lit 27)) [.var "i"] 4 ]),
    .skip,
    op .route [.lit 1] 5 ]

#guard rt pLoops
#guard rtText pLoops

/-! ⚠ The loop really is printed ONCE — the property `SysProg.pretty` exists for.  A reader that
silently unrolled would blow this up. -/
#guard (pLoops.pretty.splitOn "\n").length == 9

/-! ## §4b. ★★ THE SECOND PRINTER IS THE SAME PRINTER.

`Parser.prettySafe` exists because `SysProg.pretty` overflows the stack on the largest listing.  A
second printer is a second rail, so it is pinned equal to the first on every program here -- all ten
opcodes, the clause grammar, compound index expressions, and nested loops. -/

#guard prettySafe pAllOps  == pAllOps.pretty
#guard prettySafe pClauses == pClauses.pretty
#guard prettySafe pExprs   == pExprs.pretty
#guard prettySafe pLoops   == pLoops.pretty
#guard prettySafe .skip == (SysProg.skip).pretty

/-! ## §5. ⚠⚠ THE NEGATIVE CONTROLS — the reader is SEEN to refuse.

Without these, a `parseProg` that answered `.ok .skip` to everything would satisfy every check
above except the tree comparisons, and a `parseProg` returning its input unexamined would satisfy
those too. -/

#guard refuses "@0 µs  frobnicate  [q[0]]"            -- unknown opcode
#guard refuses "0 µs  measure  basis=0  [q[0]]"       -- no `@`
#guard refuses "@0  measure  basis=0  [q[0]]"        -- ⚠ a bare number is NOT a time
#guard refuses "@0 µs  measure  basis=0"              -- names no sites
#guard refuses "@0 µs  measure  [q[0]]"               -- `basis=` missing
#guard refuses "@0 µs  measure  basis=0  [r[0]]"      -- sites are `q[…]`
#guard refuses "@0 µs  measure  basis=0  [q[0]]  -> [s[0]]"      -- band needs `base:len`
#guard refuses "@0 µs  measure  basis=0  [q[0]]  ~> [s[0:1]]"    -- unknown clause
#guard refuses "@0 µs  measure  basis=0  [q[(0]]"     -- unbalanced parenthesis
#guard refuses "@0 µs  measure  basis=0  [q[0]]  -> [s[0:1]]  -> [s[2:1]]"  -- clause repeated
#guard refuses "skip\n  skip"                        -- ⚠ indentation is structure, not decoration
#guard refuses "for 0 ≤ i < 4 every 27 µs:"           -- empty loop body
#guard refuses "for 0 ≤ i < 4 27cy:\n  skip"         -- no `every` period
#guard refuses "for 0 ≤ i < 4 every 27cy\n  skip"    -- no trailing colon

/-! ⚠ AND IT ACCEPTS THE MINIMAL WELL-FORMED CASES — a reader that refused everything would pass
every line above. -/
#guard !refuses "skip"
#guard !refuses "@0 µs  measure  basis=0  [q[0]]"
#guard !refuses "for 0 ≤ i < 4 every 27 µs:\n  skip"
#guard !refuses ""

/-! ★ THE `<=` SPELLING IS ACCEPTED TOO, because this reader normalises `≤` to `<=` before
splitting — exactly as the `.prog` reader does.  ⚠ That reader records what happens without the
normalisation: splitting on `"<"` made the Unicode form yield THREE parts and refused every corpus
file. -/
#guard !refuses "for 0 <= i < 4 every 27 µs:\n  skip"

/-! ⚠⚠ AND THE RETIRED `..<` SPELLING IS REFUSED.  `QParamSpec/Parser.lean`'s grammar table dropped
it at the `.prog` layer — "`..<` is gone; BOTH bounds are always written" — so a listing written in
the abandoned form fails here rather than being accepted by a SECOND grammar for one concept. -/
#guard refuses "for i in 0 ..< 4 every 27 µs:\n  skip"

/-! ## §5b. ★★ THE NEW PRODUCTIONS — `params`, `witness`, `gadget` AND `call`.

⚠⚠ A PRODUCTION ADDED WITHOUT A CONTROL IS A PRODUCTION NOBODY HAS SEEN REFUSE ANYTHING, and at this
layer the failure mode is not a parse error but a SILENT ZERO: every cost column charges an
unresolved call nothing, so a call the reader mis-read would cost exactly as much as a call it read
correctly — which is to say nothing at all. -/

/-- A minimal well-formed listing with one gadget and one call. -/
private def oneGadget : String :=
  "gadget g(a, b) spans 6 µs:\n" ++
  "  @0 µs  measure  basis=0  [q[a]]\n" ++
  "  @3 µs  measure  basis=0  [q[b]]\n" ++
  "@0 µs  call g(1, 2)"

/-- ⚠ `refuses` runs `parseProg`, which returns only the BODY — a listing whose gadget block was
silently dropped would still parse.  This asks the FILE reader, which carries the table. -/
private def refusesFile (src : String) : Bool :=
  match Parser.parseFile src with
  | .ok _ => false
  | .error _ => true

#guard !refusesFile oneGadget

/-! ★ AND THE GADGET REALLY ARRIVED — a reader that skipped the block entirely would satisfy the
line above. -/
#guard (Parser.parseFile oneGadget).toOption.map (fun f => f.gadgets.length) == some 1
#guard (Parser.parseFile oneGadget).toOption.map (fun f => Parser.countCallsOf f.body) == some 1

/-! ⚠⚠ **A CALL TO AN UNDECLARED GADGET IS REFUSED**, not costed as zero.  This is the control for
the sharpest silent-zero on this rail: a typo'd callee would otherwise produce a listing that parses,
prices at nothing, and states a `resource` line agreeing with its own mistake. -/
#guard refusesFile "@0 µs  call nosuch(1)"
/-! ★ AND A CALL MAY NOT NAME A GADGET DECLARED **LATER** — which is what makes expansion terminate
structurally rather than by fuel.  Same text, blocks in the other order. -/
#guard refusesFile ("@0 µs  call g(1, 2)\n" ++
                    "gadget g(a, b) spans 6 µs:\n  @0 µs  measure  basis=0  [q[a]]")
/-! ⚠ ARITY IS CHECKED.  A call with the wrong number of arguments would bind formals to the wrong
expressions — the mis-binding a COUNT cannot see, since the instruction total is the same either
way. -/
#guard refusesFile "gadget g(a, b) spans 6 µs:\n  @0 µs  measure  basis=0  [q[a]]\n@0 µs  call g(1)"
#guard refusesFile "gadget g(a) spans 6 µs:\n  @0 µs  measure  basis=0  [q[a]]\n@0 µs  call g(1, 2)"

/-! ⚠ AND THE HEADER ITSELF IS CHECKED: a duplicate gadget, a repeated formal, an empty body, and a
missing `spans` are all refusals. -/
#guard refusesFile ("gadget g(a) spans 6 µs:\n  @0 µs  measure  basis=0  [q[a]]\n" ++
                    "gadget g(b) spans 6 µs:\n  @0 µs  measure  basis=0  [q[b]]")
#guard refusesFile "gadget g(a, a) spans 6 µs:\n  @0 µs  measure  basis=0  [q[a]]"
#guard refusesFile "gadget g(a) spans 6 µs:"
#guard refusesFile "gadget g(a):\n  @0 µs  measure  basis=0  [q[a]]"

/-! ★★★ **AN ARGUMENT MAY CONTAIN PARENTHESES**, and this is a REGRESSION CONTROL rather than a
hypothetical.  `IdxExpr.fmt` emits them whenever precedence demands — `9*(Qbase + 1)` — and a reader
that split on EVERY `(` refused every such call as an *unknown opcode*.  `QParamQEC/File.lean`
records the identical defect one layer up ("`.qppm`'s `parseCall` found this by parsing its own
printer's output"), and it recurred here anyway. -/
#guard !refusesFile ("gadget g(a) spans 3 µs:\n  @0 µs  measure  basis=0  [q[a]]\n" ++
                     "@0 µs  call g(9*(1 + 2))")
#guard (Parser.parseFile ("gadget g(a) spans 3 µs:\n  @0 µs  measure  basis=0  [q[a]]\n" ++
                          "@0 µs  call g(9*(1 + 2))")).toOption.map
         (fun f => (Parser.callsOf f.body).length) == some 1

/-! ⚠ `witness` MUST BIND ONLY DECLARED NAMES — without this a stray binding is ignored and the
variable it was meant to set silently evaluates to `0`. -/
#guard refusesFile "params  n\nwitness m=2\nskip"
#guard !refusesFile "params  n\nwitness n=2\nskip"
/-! ⚠ AND A LISTING HAS **ONE** PARAMETER POINT: two `witness` lines are two schedules. -/
#guard refusesFile "params  n\nwitness n=2\nwitness n=3\nskip"

/-! ⚠ A `gadget` BLOCK AFTER THE PROGRAM BODY IS DIAGNOSED, NOT MISREAD.  Falling through to
`parseOp` would report it as an *unknown opcode*, which points a reader at the wrong thing entirely:
the file is well-formed, it is ORDERED wrong. -/
#guard refusesFile "skip\ngadget g(a) spans 6 µs:\n  @0 µs  measure  basis=0  [q[a]]"

/-! ## §6. ⚠ THE FUEL, EXERCISED.

`lexAux` and `pExpr`/`pClimb` are fuel-bounded, so their totality is only as good as the budget.
These are deliberately deeper than anything a compiler emits. -/

/-- `((((a^b)^b)^b)…)^b`, 24 deep — every level forces a parenthesis, so the lexer sees 24 nested
`(` and the climber recurses 24 times. -/
private def deepPow : Nat → IdxExpr
  | 0 => .var "a"
  | n + 1 => .pow (deepPow n) (.var "b")

/-- A 40-term sum. -/
private def longSum : Nat → IdxExpr
  | 0 => .var "a"
  | n + 1 => .add (longSum n) (.lit n)

#guard parseIdx (deepPow 24).pretty == some (deepPow 24)
#guard parseIdx (longSum 40).pretty == some (longSum 40)

/-- Loop nesting to depth 12 — `parseBlock`'s fuel is the remaining line count. -/
private def deepLoops : Nat → SysProg
  | 0 => op (.measure 0) [.lit 0] 0
  | n + 1 => .forRange s!"i{n}" (.lit 0) (.lit 4) (cy 1) (deepLoops n)

#guard rt (deepLoops 12)
/-! ★ and the two printers agree at depth 12 too. -/
#guard prettySafe (deepLoops 12) == (deepLoops 12).pretty

/-! ## §7. ⚠ WHAT THE LISTING CANNOT CARRY, PINNED.

`seq` association is not in the text.  These two programs are DIFFERENT TREES that print the SAME
LISTING, which is exactly why §0 compares against `seqNorm`.  Pinning it here means the day someone
claims a bare `parse ∘ pretty = id`, this file contradicts them. -/

private def a1 : SysProg := op (.measure 0) [.lit 0] 0
private def a2 : SysProg := op (.measure 0) [.lit 1] 1
private def a3 : SysProg := op (.measure 0) [.lit 2] 2

private def leftNest  : SysProg := .seq (.seq a1 a2) a3
private def rightNest : SysProg := .seq a1 (.seq a2 a3)

#guard leftNest != rightNest                         -- ⚠ genuinely different trees
#guard leftNest.pretty == rightNest.pretty           -- ⚠ …and the SAME text
#guard seqNorm leftNest == rightNest                 -- the reader's representative
#guard rt leftNest
#guard rt rightNest

/-! ★ AND NORMALISING CHANGES NO CHARACTER OF THE LISTING — so the normal form loses nothing that
the system layer's audit artifact records. -/
#guard (seqNorm leftNest).pretty == leftNest.pretty
#guard (seqNorm pLoops).pretty == pLoops.pretty

end FormalRV.QParamSys.RoundTrip
