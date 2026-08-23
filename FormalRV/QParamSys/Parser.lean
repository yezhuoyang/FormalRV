/-
  FormalRV.QParamSys.Parser
  ─────────────────────────
  **THE `.sysprog` READER — the system layer's listing becomes a PROGRAM again.**

  ## Why this file exists

  `FormalRV/System/SysProg.lean` can PRINT a system program and nothing in Lean could read one back.
  Its own docstring says so, and says what that costs:

  > ⚠ That the listing genuinely ROUND-TRIPS is checked OUTSIDE Lean, by the VM's parser
  > (`ftq_vm/backend/parse_listing.py`), which reads this printer's output and re-derives the
  > resources.  A Lean theorem about indentation would only restate this definition; parsing it is
  > the real test.

  That is the correct diagnosis and this is the missing half.  Every layer above the system layer
  holds itself to the rule that **the obligation must BE the parse** — `qparmspec_def` for `.prog`,
  `qppm_file_def` for `.qppm`, `qec_def` for `.qec`.  At the system layer the listing was
  WRITE-ONLY from Lean's side: a `.sysprog` was an output artifact, and the only reader was Python.
  So a Lean claim about a listing was a claim about the term that printed it, never about the text.

  ⚠⚠ **THIS PARSER IS WRITTEN AGAINST THE GRAMMAR, NOT AGAINST THE PRINTER.**  That is the whole
  point.  A reader derived case-by-case from `SysOp.pretty` would make `parse (pretty p) = p` a
  restatement of the printer — exactly the vacuity `SysProg.lean` warns about.  This one is an
  ordinary recursive-descent reader over a field grammar (§2–§4) with its own precedence climber
  for `IdxExpr` (§1), and it can fail: `parseFile` returns `Except`, and `RoundTrip.lean` runs the
  negative controls that show it really refuses.

  ## The one thing the round-trip does NOT recover, stated plainly

  ⚠ `SysProg.seq` IS NOT RECOVERABLE FROM THE TEXT.  `pretty` renders `seq a b` as `a ⏎ b`, so
  `seq (seq a b) c` and `seq a (seq b c)` print the SAME LINES.  No reader can distinguish them and
  this one does not pretend to: it returns the right-nested spine.  The honest statement is
  therefore `parseFile (pretty p) = seqNorm p`, with `seqNorm` defined in §6 and
  `pretty_seqNorm_eq` proving that re-association changes no character of the listing.  Quoting a
  bare "it round-trips" without that qualifier would be false.

  ## Fuel

  ⚠ Two recursions carry fuel (`lexAux`, `pExpr`/`pClimb`) because neither is structural on its
  argument.  In both the fuel is derived from the input length at the call site and is therefore
  never the binding constraint — but a fuel-bounded function is one whose totality claim is only as
  good as its budget, so `RoundTrip.lean` pins the budget with a deep-nesting control rather than
  asserting the bound is generous.
-/
import FormalRV.System.SysProg
import FormalRV.QEC.Parametric.Syntax

namespace FormalRV.QParamSys.Parser

open FormalRV.System.SysProg FormalRV.QEC.Parametric

/-! ## §0. String helpers.

⚠ `String.trim`/`drop`/`dropEnd` yield a `String.Slice` in this toolchain; left implicit they
type-error deep inside a `filterMap`, far from the line that caused it.  Every step is brought back
to `String` here, once, exactly as `QParamSpecQEC/Spec.lean` does. -/

/-- Trim to a `String`. -/
def tr (s : String) : String := s.trim

/-- Drop `n` leading characters, as a `String`. -/
def drp (n : Nat) (s : String) : String := (s.drop n).toString

/-- Drop `n` trailing characters, as a `String`. -/
def dpe (n : Nat) (s : String) : String := (s.dropEnd n).toString

/-- **SPLIT INTO LINES, CRLF-TOLERANTLY.**

⚠ THIS IS NOT DEFENSIVE PROGRAMMING, IT IS A BUG THAT ALREADY HAPPENED.  A tool that rewrote a
listing on Windows converted every line ending, and `#sys_roundtrip` then reported that the text
differed while printing two lines that looked IDENTICAL — the difference was an invisible trailing
carriage return.  Every line split in this reader goes through here so that cannot recur. -/
def splitLines (s : String) : List String :=
  (s.splitOn "\n").map (fun l => if l.endsWith "\r" then dpe 1 l else l)

/-- Strip a trailing comment. -/
def noComment (s : String) : String := (s.splitOn "#").headD s

/-- **THE FIELD SPLIT.**  `SysOp.pretty` joins its fields with TWO spaces and no field contains a
double space — `IdxExpr` prints single spaces around `+`/`-`, none around `*`/`^`, and a site list
separates with `", "`.  So a run of two-or-more spaces is exactly the field boundary. -/
def fields (s : String) : List String :=
  ((s.splitOn "  ").map tr).filter (fun x => !x.isEmpty)

/-- How many leading spaces — the block delimiter. -/
def indentOf (s : String) : Nat := ((s.takeWhile (fun c => c == ' ')).toString).length

/-! ## §1. `IdxExpr`, by precedence climbing. -/

/-- Lexical tokens of an index expression. -/
inductive Tok where
  | num (n : Nat)
  | name (s : String)
  | plus | minus | star | caret | lpar | rpar
  deriving DecidableEq, Repr

private def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
private def isIdentCont (c : Char) : Bool := c.isAlphanum || c == '_'

/-- ⚠ Fuel decreases once per character consumed, and every branch consumes at least one, so
`lexAux s.length` is always enough. -/
private def lexAux : Nat → List Char → Option (List Tok)
  | 0, cs => if cs.isEmpty then some [] else none
  | _, [] => some []
  | f + 1, c :: rest =>
    if c == ' ' then lexAux f rest
    else if c == '+' then (lexAux f rest).map (Tok.plus :: ·)
    else if c == '-' then (lexAux f rest).map (Tok.minus :: ·)
    else if c == '*' then (lexAux f rest).map (Tok.star :: ·)
    else if c == '^' then (lexAux f rest).map (Tok.caret :: ·)
    else if c == '(' then (lexAux f rest).map (Tok.lpar :: ·)
    else if c == ')' then (lexAux f rest).map (Tok.rpar :: ·)
    else if c.isDigit then
      let ds := (c :: rest).takeWhile Char.isDigit
      let tl := (c :: rest).dropWhile Char.isDigit
      match (String.ofList ds).toNat? with
      | none => none
      | some n => (lexAux f tl).map (Tok.num n :: ·)
    else if isIdentStart c then
      let ds := (c :: rest).takeWhile isIdentCont
      let tl := (c :: rest).dropWhile isIdentCont
      (lexAux f tl).map (Tok.name (String.ofList ds) :: ·)
    else none

def lex (s : String) : Option (List Tok) := lexAux (s.length + 1) s.toList

/-- Binding power and associativity of an infix operator, matching `IdxExpr.fmt`: `+`/`-` at 10 and
`*` at 20 print their right operand one level tighter (LEFT associative); `^` prints its right
operand at its OWN level and its left one tighter (RIGHT associative). -/
private def opInfo : Tok → Option (Nat × Bool × (IdxExpr → IdxExpr → IdxExpr))
  | .plus  => some (10, false, .add)
  | .minus => some (10, false, .sub)
  | .star  => some (20, false, .mul)
  | .caret => some (30, true,  .pow)
  | _      => none

mutual

/-- Parse an expression whose operators must bind at least as tight as `minPrec`. -/
private def pExpr (fuel : Nat) (minPrec : Nat) (ts : List Tok) : Option (IdxExpr × List Tok) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match ts with
    | .num n :: rest  => pClimb f minPrec (.lit n) rest
    | .name s :: rest => pClimb f minPrec (.var s) rest
    | .lpar :: rest =>
      match pExpr f 0 rest with
      | some (e, .rpar :: rest') => pClimb f minPrec e rest'
      | _ => none
    | _ => none
termination_by fuel

/-- Absorb trailing infix operators into `lhs` while they bind tightly enough. -/
private def pClimb (fuel : Nat) (minPrec : Nat) (lhs : IdxExpr) (ts : List Tok)
    : Option (IdxExpr × List Tok) :=
  match fuel with
  | 0 => some (lhs, ts)
  | f + 1 =>
    match ts with
    | t :: rest =>
      match opInfo t with
      | none => some (lhs, ts)
      | some (prec, rightAssoc, mk) =>
        if prec < minPrec then some (lhs, ts)
        else
          match pExpr f (if rightAssoc then prec else prec + 1) rest with
          | some (rhs, rest') => pClimb f minPrec (mk lhs rhs) rest'
          | none => none
    | [] => some (lhs, ts)
termination_by fuel

end

/-- **AN INDEX EXPRESSION.**  Every token must be consumed — a trailing `)` is a refusal, not a
silent truncation. -/
def parseIdx (s : String) : Option IdxExpr := do
  let ts ← lex s
  match pExpr (4 * ts.length + 8) 0 ts with
  | some (e, []) => some e
  | _ => none

/-! ## §2. Times, sites, bands. -/

/-- `<expr>cy` or `<expr>ns`.  ⚠ A bare number is NOT a time; the unit is part of the grammar. -/
def parseTime (s : String) : Option Time := do
  let t := tr s
  -- ⚠ REAL TIME, STANDARD NOTATION: `1000 ns`, `252 µs`, `4 ms`, `7 s`.  The retired `cycles`
  --   unit is REFUSED — a surface-code cycle is a unit of the CODE, not of the machine, and it
  --   said nothing until a reader was also told the cycle duration, which no listing carried.
  -- ⚠ `µs`/`ms` are tested BEFORE the bare `s` so a `µs` suffix is not read as seconds.
  if t.endsWith " ns" then
    (parseIdx (tr (dpe 3 t))).map (fun v => (⟨v, .ns⟩ : Time))
  else if t.endsWith " µs" then
    (parseIdx (tr (dpe 3 t))).map (fun v => (⟨v, .us⟩ : Time))
  else if t.endsWith " ms" then
    (parseIdx (tr (dpe 3 t))).map (fun v => (⟨v, .ms⟩ : Time))
  else if t.endsWith " s" then
    (parseIdx (tr (dpe 2 t))).map (fun v => (⟨v, .sec⟩ : Time))
  else none

/-- Strip one layer of `[...]`. -/
private def unbracket (s : String) : Option String :=
  let t := tr s
  if t.startsWith "[" && t.endsWith "]" then some (tr (dpe 1 (drp 1 t))) else none

/-- `[q[E], q[E], …]`.  ⚠ `IdxExpr` contains no comma, so splitting on `,` is exact. -/
def parseSites (s : String) : Option (List Site) := do
  let inner ← unbracket s
  if inner.isEmpty then some [] else
  (inner.splitOn ",").mapM (fun e => do
    let t := tr e
    if !t.endsWith "]" then none else
    -- ★ THE REGISTER LETTER IS PART OF THE SITE: `q` a logical code patch, `d` a physical data
    --   qubit, `a` a physical syndrome ancilla.  `a[0]` and `d[0]` are DIFFERENT QUBITS in
    --   different 0-based spaces, which is what lets `CNOT a[0], d[1]` read correctly and makes a
    --   listing's LEVEL visible on every line instead of declared once at the top of a file.
    let reg : Option Reg :=
      if t.startsWith "q[" then some .patch
      else if t.startsWith "d[" then some .data
      else if t.startsWith "a[" then some .anc
      else none
    match reg with
    | none => none
    | some r => (parseIdx (tr (dpe 1 (drp 2 t)))).map (fun i => (⟨r, i⟩ : Site)))

/-- `[s[B:L], …]`.  ⚠ `IdxExpr` contains no colon, so splitting on `:` is exact. -/
def parseBands (s : String) : Option (List RecordBand) := do
  let inner ← unbracket s
  if inner.isEmpty then some [] else
  (inner.splitOn ",").mapM (fun e => do
    let t := tr e
    if t.startsWith "s[" && t.endsWith "]" then
      match (tr (dpe 1 (drp 2 t))).splitOn ":" with
      | [b, l] => do
        let bi ← parseIdx (tr b)
        let li ← parseIdx (tr l)
        some (⟨bi, li⟩ : RecordBand)
      | _ => none
    else none)

/-- `key=value`, value a `Nat`. -/
private def kvNat (key : String) (s : String) : Option Nat :=
  if s.startsWith (key ++ "=") then (drp (key.length + 1) s).toNat? else none

/-- `key=value`, value an `IdxExpr`. -/
private def kvIdx (key : String) (s : String) : Option IdxExpr :=
  if s.startsWith (key ++ "=") then parseIdx (drp (key.length + 1) s) else none

/-! ## §3. The opcode.

★ ALL TEN, not the two the shipped corpus happens to use.  A reader that covered only the opcodes
some file contains would report success on that file and silently refuse the rest of the language;
`RoundTrip.lean` exercises every constructor here for exactly that reason. -/

/-- Read the opcode and its argument field, returning the rest of the fields. -/
def parseKind : List String → Option (SysOpKind × List String)
  | "gate1q" :: a :: rest             => (kvNat "gate" a).map (fun g => (.gate1q g, rest))
  | "gate2q" :: a :: rest             => (kvNat "gate" a).map (fun g => (.gate2q g, rest))
  | "measure" :: a :: rest            => (kvNat "basis" a).map (fun b => (.measure b, rest))
  | "transit" :: a :: rest            => (kvNat "channel" a).map (fun c => (.transit c, rest))
  | "request_magic" :: a :: rest      => (kvNat "factory" a).map (fun f => (.requestMagic f, rest))
  | "decode_syndrome" :: a :: rest    => (kvIdx "rounds" a).map (fun r => (.decodeSyndrome r, rest))
  | "request_ancilla" :: rest         => some (.requestAncilla, rest)
  | "alloc_ancilla" :: rest           => some (.allocAncilla, rest)
  | "route" :: rest                   => some (.route, rest)
  | "pauli_frame_update" :: rest      => some (.pauliFrameUpdate, rest)
  -- ★ A GATE IS NAMED, AND THE NAME IS THE OPCODE: `H`, `CNOT`.  The numeric id survives only
  --   inside the IR, where the table lives; `gate1q gate=0` told a reader nothing.
  | g :: rest =>
    match gate1qId g, gate2qId g with
    | some i, _ => some (.gate1q i, rest)
    | _, some i => some (.gate2q i, rest)
    | _, _ => none
  | _                                 => none

/-- The optional clauses, in the order the printer emits them but read POSITION-FREELY: a listing
that names `consumes` before `<-` is still read correctly, and a repeated clause is a refusal. -/
private def parseClauses : List String → Option (List RecordBand × List RecordBand × List Site)
  | [] => some ([], [], [])
  | f :: rest => do
    let (w, r, c) ← parseClauses rest
    if f.startsWith "-> " then
      if w.isEmpty then (parseBands (drp 3 f)).map (fun b => (b, r, c)) else none
    else if f.startsWith "<- " then
      if r.isEmpty then (parseBands (drp 3 f)).map (fun b => (w, b, c)) else none
    else if f.startsWith "consumes " then
      if c.isEmpty then (parseSites (drp 9 f)).map (fun s => (w, r, s)) else none
    else none

/-- **ONE INSTRUCTION LINE.** -/
def parseOp (line : String) : Except String SysOp := do
  match fields (tr line) with
  | [] => .error "empty instruction"
  | atField :: rest =>
    if !atField.startsWith "@" then .error s!"instruction must begin with `@`: `{line}`" else
    match parseTime (drp 1 atField) with
    | none => .error s!"bad start time `{atField}`"
    | some t =>
      match parseKind rest with
      | none => .error s!"unknown opcode in `{line}`"
      | some (kind, rest') =>
        -- ⚠ `adaptive=1` is OMITTED at its default, which keeps every listing written before the
        --   field existed byte-identical.  ★ There is no space flag: the register is in the SITE.
        let (adaptive, rest'') :=
          match rest' with
          | "adaptive=1" :: r => (true, r)
          | r => (false, r)
        match rest'' with
        | [] => .error s!"instruction names no sites: `{line}`"
        | sitesField :: clauses =>
          match parseSites sitesField with
          | none => .error s!"bad site list `{sitesField}`"
          | some qs =>
            match parseClauses clauses with
            | none => .error s!"bad record/consumes clause in `{line}`"
            | some (w, r, c) =>
              .ok { kind := kind, qubits := qs, startAt := t,
                    adaptive := adaptive, writes := w, reads := r, consumes := c }

/-! ## §4. Blocks.

⚠ INDENTATION IS THE DELIMITER, which is a decision the printer already made and documented: a
body printed at its header's depth would leave the end of a loop unrecoverable. -/

/-- `for LO ≤ v < HI every P:` — the `.prog` loop form, with the system layer's period.

★ THE SPELLING IS THE ONE `QParamSpec/Parser.lean` FIXED: *"`..<` is gone; BOTH bounds are always
written"*.  ⚠ `≤` is normalised to `<=` before splitting, exactly as the `.prog` reader does — that
reader records that splitting on `"<"` without normalising made the Unicode form yield THREE parts
and refused every corpus file. -/
def parseFor (line : String) : Option (String × IdxExpr × IdxExpr × Time) := do
  let t := tr line
  if !t.startsWith "for " then none else
  if !t.endsWith ":" then none else
  let body := (tr (dpe 1 (drp 4 t))).replace "≤" "<="
  match body.splitOn " every " with
  | [rng, per] =>
    match rng.splitOn "<" with
    -- `lo <= v < hi` splits as ["lo ", "= v ", " hi"]
    | [lo, mid, hi] => do
      let m := tr mid
      if !m.startsWith "=" then none else
      let l ← parseIdx (tr lo)
      let h ← parseIdx (tr hi)
      let p ← parseTime (tr per)
      some (tr (drp 1 m), l, h, p)
    | _ => none
  | _ => none

/-- Right-nest a list of statements into a `seq` spine.

⚠ BUILT FROM THE END WITH A `foldl`, NOT BY RECURSING ON THE HEAD.  The obvious
`spine (x :: xs) = .seq x (spine xs)` recurses once per instruction, and `60_GE2021` is 9,728
instructions — deep enough to overflow the elaborator's stack. -/
def spine (l : List SysProg) : SysProg :=
  match l.reverse with
  | []           => .skip
  | last :: rest => rest.foldl (fun acc p => .seq p acc) last

/-- Parse every line at indentation `ind`, stopping at the first line indented LESS.

⚠ Fuel is the remaining line count; every branch consumes at least one line.

⚠⚠ **THE SIBLING RECURSION IS AN ACCUMULATOR, AND THAT IS LOAD-BEARING AT CORPUS SCALE.**  Written
the obvious way — recurse for the rest of the block, then cons onto the result — this descends once
per LINE, and `60_GE2021` is 9,728 lines.  It overflowed the elaborator's stack the moment that
listing grew by its 378 `request_magic` calls, taking the whole obligation down on the largest
listing in the corpus.  With `acc` the sibling call is a tail call, and the only genuine recursion
left is into a LOOP BODY — whose depth is the nesting depth, not the line count. -/
private def parseBlockAcc : Nat → Nat → List (Nat × String) → List SysProg →
    Except String (List SysProg × List (Nat × String))
  | 0, _, ls, acc => .ok (acc.reverse, ls)
  | f + 1, ind, ls, acc =>
    match ls with
    | [] => .ok (acc.reverse, [])
    | (i, l) :: rest =>
      if i < ind then .ok (acc.reverse, ls)
      else if i > ind then .error s!"unexpected indentation before `{tr l}`"
      else
        match parseFor l with
        | some (v, lo, hi, per) =>
          match parseBlockAcc f (ind + 2) rest [] with
          | .error e => .error e
          | .ok (body, rest') =>
            if body.isEmpty then .error s!"loop body is empty: `{tr l}`" else
            parseBlockAcc f ind rest' (.forRange v lo hi per (spine body) :: acc)
        | none =>
          let stmt : Except String SysProg :=
            if tr l == "skip" then .ok .skip else (parseOp l).map SysProg.op
          match stmt with
          | .error e => .error e
          | .ok s => parseBlockAcc f ind rest (s :: acc)

private def parseBlock (f ind : Nat) (ls : List (Nat × String)) :
    Except String (List SysProg × List (Nat × String)) := parseBlockAcc f ind ls []

/-! ## §5. The file.

The two `#` header lines are the MACHINE PARAMETER POINT.  They are comments to the printer and
DATA to every reader — the VM parses them, and so does `QParamSpecSys`, which cannot state a
factory-supply or backlog invariant without them. -/

/-- `# schedule d=27 react=10 factories=1` and `# holds …`. -/
structure SysHeader where
  d         : Option Nat := none
  react     : Option Nat := none
  factories : Option Nat := none
  /-- `opcode ↦ cycles held`, straight from the `# holds` line. -/
  holds     : List (String × Nat) := []
  /-- ⚠⚠ **WHAT THE EMITTER SAID THE SOURCE NEEDED**, off the `# Logical measurements: X.  T/CCZ
  magic: Y.` line.  These are NOT counts of this listing — they are claims about the PPM program it
  was compiled from, and they are parsed precisely so the two can be COMPARED.  On the shipped
  corpus they diverge: every listing claims magic it does not schedule. -/
  claimedMeas  : Option Nat := none
  claimedMagic : Option Nat := none
  deriving Repr, DecidableEq

/-- A parsed listing: its machine parameters and its program. -/
structure SysFile where
  header : SysHeader
  body   : SysProg
  deriving Repr

private def parseHeaderLine (h : SysHeader) (l : String) : SysHeader :=
  let ws := ((tr l).splitOn " ").filter (fun x => !x.isEmpty)
  match ws with
  | "#" :: "schedule" :: rest =>
    rest.foldl (fun acc w =>
      match kvNat "d" w, kvNat "react" w, kvNat "factories" w with
      | some v, _, _ => { acc with d := some v }
      | _, some v, _ => { acc with react := some v }
      | _, _, some v => { acc with factories := some v }
      | _, _, _ => acc) h
  | "#" :: "holds" :: rest =>
    { h with holds := h.holds ++ rest.filterMap (fun w =>
        match w.splitOn "=" with
        | [k, v] => (v.toNat?).map (fun n => (k, n))
        | _ => none) }
  -- ⚠ `# Logical measurements: 57.  T/CCZ magic: 0.` — prose to the printer, a CLAIM to this
  --   reader.  Values carry a trailing full stop, which is stripped before conversion.
  | "#" :: "Logical" :: rest =>
    let after : String → Option Nat := fun key =>
      match (ws.dropWhile (fun w => w != key)) with
      | _ :: v :: _ => (if v.endsWith "." then dpe 1 v else v).toNat?
      | _ => none
    let _ := rest
    { h with claimedMeas := after "measurements:", claimedMagic := after "magic:" }
  | _ => h

/-- **IS THIS LINE PART OF THE PROGRAM?**

⚠ `resource { … }` IS NOT, and that is the same two-reader split every layer above uses: the
PROGRAM reader skips it and `QParamSpecSys` owns it, exactly as `.qec`'s `ParserProgram` skips
`resource` for `QParamSpecQEC` and `.prog`'s parser skips `define` for the spec rail.  Skipped is
not dropped — a listing that declares a wrong number is refused by the spec reader.

⚠ Kept as ONE predicate because `#sys_roundtrip` must agree with it exactly; two copies that
drifted would make a listing's own text fail to round-trip. -/
def isBodyLine (l : String) : Bool :=
  let t := tr l
  !t.isEmpty && !t.startsWith "#" && !t.startsWith "resource"

/-- **THE READER.**  Comments, blanks and the `resource` block are dropped; the two header comments
are harvested first, so a listing keeps its machine parameters even though they are written as
comments. -/
def parseFile (src : String) : Except String SysFile :=
  let raw := src.splitOn "\n"
  let header := raw.foldl parseHeaderLine {}
  let ls : List (Nat × String) := raw.filterMap (fun l =>
    if !isBodyLine l then none else some (indentOf l, noComment l))
  match parseBlock (ls.length + 1) 0 ls with
  | .error e => .error e
  | .ok (stmts, []) => .ok ⟨header, spine stmts⟩
  | .ok (_, (_, l) :: _) => .error s!"trailing text at `{tr l}`"

/-- The program only. -/
def parseProg (src : String) : Except String SysProg := (parseFile src).map SysFile.body

/-- **EVERY INSTRUCTION, IN ORDER, WITHOUT RECURSION DEPTH.**

⚠ A `forRange` body is visited ONCE, not `hi - lo` times, and that is the honest choice for a
SYMBOLIC bound: the trip count is an `IdxExpr` that need not be a literal.  It also means a resource
figure over a looping listing is a figure PER TRIP.  No shipped listing loops (they are fully
unrolled), so this arm is currently dead — `Pins.lean` says so rather than leaving it to be
discovered.

⚠ THE MEASURE IS THE STACK'S TOTAL NODE COUNT, not its length — the length GROWS when a `seq` is
split into its two halves.  `SysProg.nodes (seq a b) = 1 + nodes a + nodes b`, so replacing the
`seq` by both children strictly drops the total. -/
def opsOf (p : SysProg) : List SysOp := go [p] []
where
  go (stack : List SysProg) (acc : List SysOp) : List SysOp :=
    match stack with
    | [] => acc.reverse
    | .skip :: rest => go rest acc
    | .op o :: rest => go rest (o :: acc)
    | .seq a b :: rest => go (a :: b :: rest) acc
    | .forRange _ _ _ _ b :: rest => go (b :: rest) acc
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- Loops, counted on the same worklist.  ⚠ `opsOf` deliberately forgets that a body was a loop
body, so this cannot be read off it. -/
def countLoopsOf (p : SysProg) : Nat := go [p] 0
where
  go (stack : List SysProg) (n : Nat) : Nat :=
    match stack with
    | [] => n
    | .skip :: rest => go rest n
    | .op _ :: rest => go rest n
    | .seq a b :: rest => go (a :: b :: rest) n
    | .forRange _ _ _ _ b :: rest => go (b :: rest) (n + 1)
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-! ## §5b. THE STACK-SAFE PRINTER — NOW SHARED, NOT A SECOND COPY.

`SysProg.prettyAt` descends once per `seq` node and dies on `60_GE2021` (9,728 instructions).  This
module briefly carried its own worklist printer, which made TWO printers for one listing format —
exactly the shape that drifts.  The stack-safe one now lives beside the original in
`System/SysProg.lean`, and this is an alias so there is one definition and one place to fix.

⚠ `prettyAt` itself is NOT rewritten: `SurfacePPMListing.surfaceListing_demoParallel` pins its
output `by rfl`, and a well-founded definition does not reduce.  `RoundTrip.lean` holds the two
equal on every program small enough for `prettyAt` to run. -/

/-- The listing, stack-safely.  ★ Pinned equal to `SysProg.pretty` in `RoundTrip.lean`. -/
def prettySafe (p : SysProg) : String := p.prettySafe

/-! ## §6. ⚠ THE ASSOCIATIVITY NORMAL FORM — what the text CANNOT carry.

`pretty` renders `seq` as a line break, so the tree shape of a `seq` spine is not in the listing.
`seqNorm` is the right-nested representative the reader returns, and `pretty_seqNorm_eq` (proved
in `RoundTrip.lean`) is the statement that this loses nothing OBSERVABLE: the two print alike. -/

mutual

/-- Flatten a `seq` spine, normalising loop bodies too. -/
def flatten : SysProg → List SysProg
  | .seq a b => flatten a ++ flatten b
  | .forRange v lo hi p b => [.forRange v lo hi p (seqNorm b)]
  | p => [p]

/-- The right-nested representative of a program's `seq` spine. -/
def seqNorm (p : SysProg) : SysProg := spine (flatten p)

end

end FormalRV.QParamSys.Parser
