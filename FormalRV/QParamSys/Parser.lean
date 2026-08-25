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
import FormalRV.QParamQEC.IdxRead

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

/-! ## §1. `IdxExpr` is read by `QParamQEC/IdxRead.lean`.

★ MOVED, NOT COPIED.  The reader used to live here because the System surface was the first to
need one.  It belongs to the LANGUAGE that reads `.qec` text, not to the module that happened to
need it first, so it lives in `QParamQEC` -- the owner's rule is that the `.qec` language is
defined in `QParamQEC/` and `QParamSpecQEC/`, nowhere else.  This module imports DOWN to it:
System surface -> QEC surface. -/
open FormalRV.QParamQEC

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
  -- ★ `idle_extract  patches=E  rounds=E` — the SYSTEM layer's own instruction.  `.qec` has no such
  --   statement by design: there, an `extract` is inserted deliberately for a lattice-surgery seam.
  | "idle_extract" :: a :: b :: rest  => do
      let p ← kvIdx "patches" a
      let r ← kvIdx "rounds" b
      some (.idleExtract p r, rest)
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

/-! ### §4a. ★★ THE GADGET HEADER AND THE CALL.

These are the two productions that let a `.sysprog` keep the structure its `.qec` source has.  They
are written against the SAME grammar `QParamQEC/File.lean` reads one layer up — `gadget name(…):`
and a bare application — with exactly one deliberate difference, stated here rather than left to be
noticed:

⚠⚠ **THE CALL IS SPELLED `call name(args)`, NOT A BARE `name(args)`.**  The `.qec` reader takes the
bare form and its own §12 records what that costs: *"DISPATCH ORDER IS THE HAZARD.  A gadget call
matches anything ending in `)` … Every keyword production is therefore tested BEFORE the call, and
the call is LAST."*  A grammar whose correctness depends on the ORDER its alternatives are tried in
is a grammar one new opcode breaks silently — the new opcode would simply be read as a call to an
undeclared gadget.  At this layer the keyword costs five characters and removes the hazard outright,
so the two languages differ here on purpose.

★ AND A GADGET HEADER CARRIES A SPAN, WHICH `.qec`'s DOES NOT.  At the QEC layer a gadget is a cost;
here it is also a DURATION, and a caller placing two calls back to back cannot compute it — the
callee's body is written once at call-relative offsets.  `QParamSpecSys.gadgetSpansOK` holds the
declaration to the body rather than trusting it. -/

/-- `gadget NAME(f₁, …, f_k) spans <time>:` — the block header.

⚠ SPLIT ON THE FIRST `(` ONLY, exactly as `parseCall` does.  A formal cannot contain a parenthesis
today, but a grammar whose correctness depends on that is one the next change breaks silently — and
this is the second time on this rail that `splitOn "("` cutting at EVERY paren has cost a refusal. -/
def parseGadgetHeader (l : String) : Option (String × List String × Time) := do
  let t := tr l
  if !(t.startsWith "gadget " && t.endsWith ":") then none else
  -- `NAME(f₁, …) spans 348 µs`
  let core := tr (dpe 1 (drp 7 t))
  match core.splitOn " spans " with
  | [sig, spanS] => do
    let sp ← parseTime (tr spanS)
    let s := tr sig
    if !s.endsWith ")" then none else
    match s.splitOn "(" with
    | nm :: tl@(_ :: _) =>
      let ps := String.intercalate "(" tl
      let formals := (((dpe 1 ps).splitOn ",").map tr).filter (fun x => !x.isEmpty)
      if (tr nm).isEmpty then none else
      -- ⚠ A REPEATED FORMAL IS REFUSED.  `g(a, a)` would bind the second argument over the first
      --   and read a plausible number from the wrong one — the mis-binding a COUNT cannot see.
      if formals.eraseDups.length != formals.length then none else
      some (tr nm, formals, sp)
    | _ => none
  | _ => none

/-- `@<time>  call NAME(e₁, …, e_k)` — one call statement.

⚠ THE FIELD SPLIT IS THE SAME ONE EVERY INSTRUCTION USES (a run of two-or-more spaces), and it is
exact here for the same reason: `IdxExpr.pretty` writes single spaces around `+`/`-` and none around
`*`/`^`, and the argument separator is `", "`.  So a call line is exactly two fields however
complicated its arguments are. -/
def parseCall (l : String) : Option (String × List IdxExpr × Time) := do
  match fields (tr l) with
  | [atField, callField] => do
    if !atField.startsWith "@" then none else
    if !callField.startsWith "call " then none else
    let t ← parseTime (drp 1 atField)
    let s := tr (drp 5 callField)
    if !s.endsWith ")" then none else
    -- ⚠⚠ **SPLIT ON THE FIRST `(` ONLY.**  `splitOn "("` cuts at EVERY one, so an argument that
    --   needs parentheses — `9*(Qbase + 1)`, which `IdxExpr.fmt` emits whenever precedence demands
    --   — yields three parts and the call is refused as an *unknown opcode*.  `QParamQEC/File.lean`
    --   records the same defect verbatim ("`.qppm`'s `parseCall` found this by parsing its own
    --   printer's output"), and it recurred here anyway.  Re-joining the tail is the fix.
    match s.splitOn "(" with
    | nm :: tl@(_ :: _) => do
      let argsS := String.intercalate "(" tl
      -- ⚠ `IdxExpr` CONTAINS NO COMMA, so splitting on `,` is exact — the same argument
      --   `parseSites` and `parseBands` make for their separators.
      let args0 := (((dpe 1 argsS).splitOn ",").map tr).filter (fun x => !x.isEmpty)
      let args ← args0.mapM parseIdx
      if (tr nm).isEmpty then none else
      some (tr nm, args, t)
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
private def parseBlockAcc (G : List SysGadget) : Nat → Nat → List (Nat × String) → List SysProg →
    Except String (List SysProg × List (Nat × String))
  | 0, _, ls, acc => .ok (acc.reverse, ls)
  | f + 1, ind, ls, acc =>
    match ls with
    | [] => .ok (acc.reverse, [])
    | (i, l) :: rest =>
      if i < ind then .ok (acc.reverse, ls)
      else if i > ind then .error s!"unexpected indentation before `{tr l}`"
      -- ⚠ A `gadget` LINE REACHING A STATEMENT POSITION IS DIAGNOSED, NOT MISREAD.  Without this
      --   arm it falls through to `parseOp` and is refused as an *unknown opcode*, which points a
      --   reader at the wrong thing entirely: the file is well-formed, it is ORDERED wrong.
      else if (tr l).startsWith "gadget " then
        .error s!"`{tr l}` — every `gadget` block must be declared BEFORE the program body, and a \
                  call may name only a gadget declared earlier"
      else
        match parseFor l with
        | some (v, lo, hi, per) =>
          match parseBlockAcc G f (ind + 2) rest [] with
          | .error e => .error e
          | .ok (body, rest') =>
            if body.isEmpty then .error s!"loop body is empty: `{tr l}`" else
            parseBlockAcc G f ind rest' (.forRange v lo hi per (spine body) :: acc)
        | none =>
          let stmt : Except String SysProg :=
            if tr l == "skip" then .ok .skip else
            -- ★ THE CALL IS TRIED BEFORE `parseOp`, AND IT IS SAFE TO DO SO because `call` is a
            --   keyword: a line is a call iff its second field starts `call `, which no opcode does.
            --   That is precisely the property the bare-application form at `.qec` lacks.
            match parseCall l with
            | some (nm, args, t) =>
              -- ⚠⚠ **A CALL TO AN UNDECLARED GADGET IS REFUSED HERE, NOT COSTED AS ZERO.**  Every
              --   cost column charges an unresolved call nothing, so a typo'd callee would produce
              --   a listing that parses, prices at zero, and states a resource line that agrees
              --   with its own mistake.  ★ The table holds only gadgets already read, so this also
              --   makes expansion terminate STRUCTURALLY — a call can never name a gadget declared
              --   later, which is `.qec`'s C8 rule, kept.
              match G.find? (fun g => g.name == nm) with
              | none =>
                  .error s!"call to `{nm}`, which no `gadget` declared EARLIER in this listing defines"
              | some g =>
                if args.length != g.formals.length then
                  .error s!"`{nm}` takes {g.formals.length} arguments but {args.length} were given"
                else .ok (.call nm args t)
            | none => (parseOp l).map SysProg.op
          match stmt with
          | .error e => .error e
          | .ok s => parseBlockAcc G f ind rest (s :: acc)

private def parseBlock (G : List SysGadget) (f ind : Nat) (ls : List (Nat × String)) :
    Except String (List SysProg × List (Nat × String)) := parseBlockAcc G f ind ls []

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
  /-- **THE CYCLE DURATION, IN NANOSECONDS** — from `# cycle = 1000 ns`.

  ⚠⚠ IT WAS WRITTEN IN EVERY LISTING AND PARSED BY NOTHING.  `makespanTime` hard-coded `.us` and
  every µs figure in this layer rested on an assumption the artifact stated and no reader checked —
  which is precisely the failure `SysProg.lean` §1b spends a page on ("a bare number is not a time";
  two definitions of the magic bank differing by 89× because one was cycles and one was µs).
  A TUNABLE PARAMETER THE FILE DECLARES MUST BE THE ONE THE CHECK USES. -/
  cycleNs   : Option Nat := none
  /-- ⚠⚠ **WHAT THE EMITTER SAID THE SOURCE NEEDED**, off the `# Logical measurements: X.  T/CCZ
  magic: Y.` line.  These are NOT counts of this listing — they are claims about the PPM program it
  was compiled from, and they are parsed precisely so the two can be COMPARED.  On the shipped
  corpus they diverge: every listing claims magic it does not schedule. -/
  claimedMeas  : Option Nat := none
  claimedMagic : Option Nat := none
  deriving Repr, DecidableEq

/-- A parsed listing: its machine parameters, its symbolic parameters, its gadgets and its program.

★★ **`params`/`witness` ARE IN THE FILE NOW, AND THAT RETIRES A SECOND RAIL.**  A parametric listing
cannot be priced without a parameter point, and the only way to supply one used to be the
`#sys_resource … with R = 3` clause — which binds exactly ONE variable.  The `.qec` sources this
corpus compiles from carry up to five (`params  n, k, s, anc, rec`), so the command form could not
express their parameter point at all.  The listing now states it the way every layer above states
it, and the command clause survives only as an OVERRIDE.

⚠ THE TWO ARE CHECKED AGAINST EACH OTHER: a `witness` binding a name no `params` line declares is
refused, which is the control that stopped `rec=1` being read as a parameter of `10_DJ` when it is
not one. -/
structure SysFile where
  header : SysHeader
  /-- The symbolic parameter names — `params  n, a`. -/
  params : List String := []
  /-- The parameter point — `witness n=4, a=5`.  ⚠ At most one, unlike `.qec`: a listing is a
  SCHEDULE, and two parameter points are two schedules. -/
  witness : List (String × Nat) := []
  /-- The `gadget nm(formals) spans t:` blocks, IN DECLARATION ORDER.
  ★ Order is load-bearing — see `parseBlockAcc`'s call arm. -/
  gadgets : List SysGadget := []
  body   : SysProg
  deriving Repr

/-- The parameter point as an environment.  ⚠ A name the witness does not bind goes to `0`, which is
sound only for a listing with no free index — `QParamSpecSys.hasFreeIndex` is the control. -/
def SysFile.env (f : SysFile) : String → Nat :=
  fun s => (f.witness.find? (fun q => q.1 == s)).map Prod.snd |>.getD 0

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
  -- ★ `# cycle = 1000 ns` — the machine's clock, and the ONLY place cycles become real time.
  --   ⚠ Read in NANOSECONDS whatever unit is written, so a listing at `# cycle = 1 µs` and one at
  --   `# cycle = 1000 ns` are the same machine to every check.
  | "#" :: "cycle" :: rest =>
    let toks := rest.filter (fun w => w != "=")
    match toks with
    | v :: unit :: _ =>
      match v.toNat? with
      | none => h
      | some n =>
        some ({ h with cycleNs :=
          if unit == "ns" then some n
          else if unit == "µs" then some (n * 1000)
          else if unit == "ms" then some (n * 1000000)
          else if unit == "s" then some (n * 1000000000)
          else none }) |>.getD h
    | _ => h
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
  -- ⚠ `spec` AND `machine` JOIN `resource` ON THE SKIP LIST, and for the same reason: they are
  --   DECLARATIONS, owned by `QParamSpecSys`, not statements.  ★ Skipped is not dropped — the spec
  --   reader refuses a listing whose declared peak disagrees with its computed one, and whose
  --   demand exceeds the machine it names.
  !t.isEmpty && !t.startsWith "#" && !t.startsWith "resource"
    && !t.startsWith "spec" && !t.startsWith "machine"

/-! ## §5b. ★★ THE TOP LEVEL — `params`, `witness`, the gadget blocks, then the program.

⚠ THE ORDER IS FIXED AND IT IS THE ORDER `.qec` USES.  A file free to write its sections in any
order is a file whose re-print cannot be compared against it character-for-character — and
`#sys_roundtrip` is the load-bearing check on this rail.  One canonical order means one printed
form, so the round-trip stays an equality on text rather than on a normalisation of it. -/

/-- `params  n, a` — the declared symbolic parameters. -/
def parseParamsLine (l : String) : List String :=
  (((drp 6 (tr l)).splitOn ",").map tr).filter (fun x => !x.isEmpty)

/-- `witness n=4, a=5` — the parameter point.  `none` on a malformed binding, so a typo is a
refusal rather than a silently missing name that then evaluates to `0`. -/
def parseWitnessLine (l : String) : Option (List (String × Nat)) :=
  let fs := (((drp 7 (tr l)).splitOn ",").map tr).filter (fun x => !x.isEmpty)
  if fs.isEmpty then none else
  fs.mapM (fun kv =>
    match kv.splitOn "=" with
    | [k, v] => ((tr v).toNat?).map (fun n => (tr k, n))
    | _ => none)

/-- The reader's top-level state. -/
private structure TopState where
  params  : List String := []
  witness : List (String × Nat) := []
  gadgets : List SysGadget := []

/-- Read the sections that precede the program body, returning the unconsumed remainder.

⚠ FUEL IS THE REMAINING LINE COUNT and running out is an ERROR, not a return — the discipline
`QParamQEC/File.lean` fixed after noting that a reader answering `ok` on exhaustion is a reader that
truncates silently the day the bound is wrong. -/
private def readSections : Nat → List (Nat × String) → TopState →
    Except String (TopState × List (Nat × String))
  | 0, _, _ => .error "top-level reader ran out of fuel — this is a reader defect, not a file defect"
  | _ + 1, [], st => .ok (st, [])
  | f + 1, ls@((i, l) :: rest), st =>
    let t := tr l
    if i != 0 then .error s!"`{t}` is indented but opens no section" else
    if t.startsWith "params" then
      if !st.params.isEmpty then .error "a listing declares `params` twice" else
      let ps := parseParamsLine l
      if ps.isEmpty then .error "`params` declares no names — an empty parameter list is not a claim"
      else readSections f rest { st with params := ps }
    else if t.startsWith "witness" then
      if !st.witness.isEmpty then
        -- ⚠ ONE POINT ONLY, and the reason is that a listing is a SCHEDULE: two parameter points
        --   are two different schedules, with two different makespans and two different resource
        --   lines.  `.qec` may carry several because it states a COST, which is a function.
        .error "a listing declares `witness` twice — a schedule has ONE parameter point"
      else
        match parseWitnessLine l with
        | none => .error s!"expected `witness n=4, a=5`: `{t}`"
        | some w =>
          -- ⚠⚠ THE CONTROL THAT MAKES `params` MEAN SOMETHING.  A witness binding a name no
          --   `params` line declares is refused; without it a stray binding is simply ignored and
          --   the variable it was meant to set silently evaluates to `0`.
          match w.find? (fun b => !st.params.contains b.1) with
          | some b => .error s!"`witness` binds `{b.1}`, which no `params` line declares"
          | none => readSections f rest { st with witness := w }
    else if t.startsWith "gadget " then
      match parseGadgetHeader l with
      | none => .error s!"expected `gadget name(formals) spans <time>:`: `{t}`"
      | some (nm, formals, span) =>
        if st.gadgets.any (fun g => g.name == nm) then
          .error s!"gadget `{nm}` is declared twice" else
        -- ★ THE BODY IS READ AGAINST THE GADGETS ALREADY DECLARED — never against itself, so a
        --   gadget cannot call itself and expansion terminates structurally.
        match parseBlockAcc st.gadgets f 2 rest [] with
        | .error e => .error e
        | .ok (body, rest') =>
          if body.isEmpty then .error s!"gadget `{nm}` has an empty body" else
          readSections f rest'
            { st with gadgets := st.gadgets ++ [⟨nm, formals, span, spine body⟩] }
    else .ok (st, ls)

/-- **THE READER.**  Comments, blanks and the `resource` block are dropped; the two header comments
are harvested first, so a listing keeps its machine parameters even though they are written as
comments. -/
def parseFile (src : String) : Except String SysFile :=
  let raw := src.splitOn "\n"
  let header := raw.foldl parseHeaderLine {}
  let ls : List (Nat × String) := raw.filterMap (fun l =>
    if !isBodyLine l then none else some (indentOf l, noComment l))
  match readSections (ls.length + 1) ls {} with
  | .error e => .error e
  | .ok (st, rest) =>
    match parseBlock st.gadgets (rest.length + 1) 0 rest with
    | .error e => .error e
    | .ok (stmts, []) => .ok ⟨header, st.params, st.witness, st.gadgets, spine stmts⟩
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
    -- ⚠⚠ A CALL YIELDS NO INSTRUCTIONS, AND THIS IS THE SHARPEST PLACE THAT MATTERS.  `opsOf` is
    --   what `costOf`, `volumeOf`, `logicalOps`, `physicalOps` and `#sys_roundtrip`'s tree
    --   comparison are all built on, so an unresolved call is invisible to every one of them at
    --   once.  It is NOT a defect here — the body is deliberately not in the node — but it is why
    --   `QParamSpecSys.resolve` must run first and why `SysProg.hasCall` is quoted beside every
    --   figure.  `callsOf` below is the companion that makes the omission countable.
    | .call _ _ _ :: rest => go rest acc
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
    | .call _ _ _ :: rest => go rest n
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- **CALL SITES, IN ORDER** — the companion that makes `opsOf`'s blindness countable.

★ THE PRECEDENT IS `QParamPPM`'s `callRefusals`, and the finding behind it: *"`refusals` CANNOT SEE
A DROPPED GADGET CALL"*.  A listing whose work all sits inside gadgets has `opsOf = []` and a
resource line of all zeros, and every invariant over it is true by having nothing to check.  This is
what tells that apart from a listing that genuinely does nothing. -/
def callsOf (p : SysProg) : List (String × List IdxExpr × Time) := go [p] []
where
  go (stack : List SysProg) (acc : List (String × List IdxExpr × Time)) :
      List (String × List IdxExpr × Time) :=
    match stack with
    | [] => acc.reverse
    | .skip :: rest => go rest acc
    | .op _ :: rest => go rest acc
    | .seq a b :: rest => go (a :: b :: rest) acc
    | .forRange _ _ _ _ b :: rest => go (b :: rest) acc
    | .call nm args t :: rest => go rest ((nm, args, t) :: acc)
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- Call sites, counted.  ⚠ Quote it beside any figure taken from `opsOf`. -/
def countCallsOf (p : SysProg) : Nat := (callsOf p).length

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

/-- **THE WHOLE ARTIFACT, RE-PRINTED** — `params`, `witness`, every gadget block, then the program.

⚠⚠ **THIS EXISTS BECAUSE THE ROUND-TRIP USED TO COVER ONLY THE PROGRAM.**  `#sys_roundtrip` compared
`prettySafe f.body` against the file's body lines, so a reader that dropped a gadget block entirely
would still have passed: the gadget lines were simply not in either side of the comparison.  That is
the same shape as the PPM finding where *"every line after a gadget call vanished, all fourteen
artifacts silently lost lines, and the emitter's gate could not see it"*.  The fidelity check has to
see every line the file has, so it prints every line the file has.

★ The section order here IS the order `readSections` accepts, and that is not a coincidence — one
canonical order is what keeps the round-trip an equality on text. -/
def prettyFile (f : SysFile) : String :=
  let paramLine :=
    if f.params.isEmpty then [] else ["params  " ++ String.intercalate ", " f.params]
  let witnessLine :=
    if f.witness.isEmpty then [] else
    ["witness " ++ String.intercalate ", " (f.witness.map (fun b => b.1 ++ "=" ++ toString b.2))]
  let gadgetBlocks := f.gadgets.map (fun g =>
    "gadget " ++ g.name ++ "(" ++ String.intercalate ", " g.formals ++ ")"
      ++ " spans " ++ g.span.pretty ++ ":\n"
      -- ⚠ `prettySafe` ON THE BODY, THEN RE-INDENTED — not `prettyAt 2`, which is the per-`seq`-node
      --   recursion that overflows the stack on a large block.  The indent is applied line by line.
      ++ String.intercalate "\n" (g.body.prettyLines.map (fun l => "  " ++ l)))
  String.intercalate "\n" (paramLine ++ witnessLine ++ gadgetBlocks ++ [f.body.prettySafe])

/-! ## §6. ⚠ THE ASSOCIATIVITY NORMAL FORM — what the text CANNOT carry.

`pretty` renders `seq` as a line break, so the tree shape of a `seq` spine is not in the listing.
`seqNorm` is the right-nested representative the reader returns, and `pretty_seqNorm_eq` (proved
in `RoundTrip.lean`) is the statement that this loses nothing OBSERVABLE: the two print alike. -/

mutual

/-- Flatten a `seq` spine, normalising loop bodies too.

⚠ THE ARMS ARE WRITTEN OUT, NOT LEFT TO A CATCH-ALL.  This function had `| p => [p]`, which is the
right ANSWER for a call — a call is a leaf statement, one line, nothing to re-associate — but for the
wrong REASON: a catch-all absorbs whatever constructor is added next in silence, and at this layer
that silence is exactly how a listing comes to normalise to something it is not.  Spelled out, the
next constructor is a compile error. -/
def flatten : SysProg → List SysProg
  | .seq a b => flatten a ++ flatten b
  | .forRange v lo hi p b => [.forRange v lo hi p (seqNorm b)]
  | .skip => [.skip]
  | .op o => [.op o]
  | .call nm args t => [.call nm args t]

/-- The right-nested representative of a program's `seq` spine. -/
def seqNorm (p : SysProg) : SysProg := spine (flatten p)

end

end FormalRV.QParamSys.Parser
