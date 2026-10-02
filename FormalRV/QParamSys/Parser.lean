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
import FormalRV.QParamQEC.DelimitedText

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

/-- **ONE SITE** — `data[E]`, `ancilla[E]`, `syndrome[E]`, or a collapsed RUN `data[lo:hi]`.

⚠⚠ THE REGISTER IS A WORD, NOT A LETTER, and there are no wrapping brackets around the list.
`[a[0], d[1]]` was the older spelling; the compiler`s own note records the owner`s ruling —
*"ONE NAME PER REGISTER, SPELLED OUT"* — and that the abbreviation `anc` is banned outright.

★ THE SECOND ENDPOINT OF A RUN IS THE LAST INDEX — and so is a `RecordBand`s, since 2026-09-04.
⚠ IT WAS A LENGTH THERE, and reading either as the other was a silent off-by-a-whole-band.  One
  reading now covers both, so `parseSite` and `parseBand` differ only in which registers they
  accept. -/
def parseSite (t0 : String) : Option Site := do
  let t0 := tr t0
  -- ★ AN OPTIONAL LEADING PAULI: `Z data[0:8]`.  Only a frame operand carries one, but the
  --   grammar is uniform — the reader does not need to know the opcode to read a site.
  let (pa, t) : Option Nat × String :=
    if t0.length > 2 && t0.get ⟨1⟩ == ' ' then
      match pauliCode ((t0.take 1).toString) with
      | some p => (some p, tr (drp 2 t0))
      | none => (none, t0)
    else (none, t0)
  if !t.endsWith "]" then none else
  let hit : Option (Reg × Nat) :=
    if t.startsWith "data[" then some (.data, 5)
    else if t.startsWith "ancilla[" then some (.anc, 8)
    else if t.startsWith "syndrome[" then some (.syn, 9)
    else none
  match hit with
  | none => none
  | some (r, n) =>
    let inner := tr (dpe 1 (drp n t))
    match inner.splitOn ":" with
    | [e] => (parseIdx (tr e)).map (fun x => (⟨r, x, none, pa⟩ : Site))
    | [a, b] => do
        let lo ← parseIdx (tr a)
        let hi ← parseIdx (tr b)
        some (⟨r, lo, some hi, pa⟩ : Site)
    | _ => none

/-- Site separators are outside the brackets, including nested table expressions. -/
def parseSites (s : String) : Option (List Site) :=
  let inner := tr s
  if inner.isEmpty then some [] else (DelimitedText.splitTop ',' inner).mapM parseSite

/-- **ONE RECORD BAND** — `syndrome[lo:hi]`, `c[lo:hi]`, or the one-bit `syndrome[i]`.

⚠ THE BAND NAMES ITS REGISTER.  It was always printed `s[..]`, so a syndrome bit and an
algorithm outcome shared one index space and only a cursor kept them apart.

★★ THE SECOND ENDPOINT IS THE LAST INDEX, exactly as a site run's is.  It used to be a LENGTH,
which is why the note on `parseSite` above warned that reading either as the other was a silent
off-by-a-whole-band; there is now nothing to confuse, because `[a:b]` means `a .. b` on both.
⚠ A BAND WITH NO COLON IS ONE BIT, not a parse error.  `syndrome[7]` is `⟨7, 7⟩` — the compiler
  collapses a one-bit band to that spelling, and refusing it would reject 375 lines of `DJ`
  alone. -/
def parseBand (t0 : String) : Option RecordBand := do
  let t := tr t0
  if !t.endsWith "]" then none else
  let hit : Option (CReg × Nat) :=
    if t.startsWith "syndrome[" then some (.syndrome, 9)
    else if t.startsWith "c[" then some (.c, 2)
    else none
  match hit with
  | none => none
  | some (r, n) =>
    match (tr (dpe 1 (drp n t))).splitOn ":" with
    | [e] => (parseIdx (tr e)).map (fun x => (⟨x, x, r⟩ : RecordBand))
    | [b, h] => do
        let bi ← parseIdx (tr b)
        let hn ← parseIdx (tr h)
        some (⟨bi, hn, r⟩ : RecordBand)
    | _ => none

/-- ⚠ `IdxExpr` contains no colon, so splitting on `:` inside one band is exact. -/
def parseBands (s : String) : Option (List RecordBand) :=
  let inner := tr s
  if inner.isEmpty then some [] else (DelimitedText.splitTop ',' inner).mapM parseBand

/-- `key=value`, value taken verbatim.  ⚠ REFUSES a key that is not there, rather than
returning the whole field — a silent mis-read is what a `kv` helper exists to prevent. -/
private def kvStr (key : String) (s : String) : Option String :=
  if s.startsWith (key ++ "=") then some (drp (key.length + 1) s) else none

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
  -- ⚠ `basis=X` / `basis=Z`, NOT `basis=1`.  A number required the reader to know a
  --   convention the artifact never stated.
  | "measure" :: a :: rest            =>
      if a.startsWith "basis=" then (basisId (drp 6 a)).map (fun b => (.measure b, rest))
      else none
  -- ⚠ ONE FIELD, AND IT IS THE STATE.  It used to be `factory=`, carrying the state code under
  -- a label that said factory — all 862 shipped lines printed `0`, so the two readings agreed by
  -- coincidence.  There is no factory index at this layer at all: a factory is a virtual supply,
  -- counted by `machine { factories: N }`, not a position an instruction names.
  | "request_magic" :: a :: rest =>
      match kvStr "state" a with
      | some sn => (magicStateCode sn).map (fun s => (.requestMagic s, rest))
      | none => none
  | "decode_syndrome" :: a :: rest => do
      let rounds ← kvIdx "rounds" a
      match rest with
      | field :: tail =>
          if field.startsWith "input_ns=" then do
            let quantity ← kvStr "input_ns" field
            let input ← parseTime quantity
            if input.unit == .ns then some (.decodeSyndromeInput rounds input.value, tail)
            else none
          else some (.decodeSyndrome rounds, rest)
      | [] => some (.decodeSyndrome rounds, [])
  | "idle_extract" :: a :: b :: rest  => do
      let p ← kvIdx "patches" a
      let r ← kvIdx "rounds" b
      some (.idleExtract p r, rest)
  -- ⚠ THE COUNT IS PART OF THE INSTRUCTION: a patch is a RANGE of the one `ancilla`
  --   register, so without it two allocations cannot be told apart from one.
  | "request_ancilla" :: a :: rest    => (kvIdx "count" a).map (fun n => (.requestAncilla n, rest))
  -- ★ THE ONLY WAY LIVENESS ENTERS THIS LAYER.  See `SysOpKind.releaseAncilla`.
  | "release_ancilla" :: a :: rest    => (kvIdx "count" a).map (fun n => (.releaseAncilla n, rest))
  | "ppm_rotate" :: a :: b :: c :: d :: rest => do
      let negative := a.startsWith "angle=-pi/2^"
      let e ← if negative then parseIdx (drp 12 a)
        else if a.startsWith "angle=pi/2^" then parseIdx (drp 11 a) else none
      let m ← kvIdx "magic" b
      let r ← kvIdx "rounds" c
      let bt ← kvIdx "bits" d
      some ((if negative then .ppmRotateNeg e m r bt else .ppmRotate e m r bt), rest)
  | "route" :: rest                   => some (.route, rest)
  -- ★ THE THREE THAT GIVE A RESOURCE BACK.  Without them `peak_routes` and `peak_qubits`
  --   never come down, which is exactly the defect the compiler records at its own `R2.2`.
  | "pauli_frame_update" :: rest      => some (.pauliFrameUpdate, rest)
  -- ★ A GATE IS NAMED, AND THE NAME IS THE OPCODE: `H`, `CNOT`.  The numeric id survives only
  --   inside the IR, where the table lives; `gate1q gate=0` told a reader nothing.
  | g :: rest =>
    match gate1qId g, gate2qId g with
    | some i, _ => some (.gate1q i, rest)
    | _, some i => some (.gate2q i, rest)
    | _, _ => none
  | _                                 => none

/-- **ONE INSTRUCTION LINE.**

```
@1375 ns  measure  basis=X  ancilla[abase]  -> syndrome[0:1]
@8100 ns  syndrome[0:24] -> decode_syndrome  rounds=3
@0 ns  request_magic  factory=0
```

⚠⚠ **THE ARROW ALWAYS POINTS RIGHT, SO A READ`S SOURCE IS ON THE LEFT OF THE OPCODE.**  The
older dialect wrote `<- bands` on the right, which leaves the arrow pointing at nothing.  With
the source on the left, *left is the source, right is the destination* is true of every line in
the listing — a measurement`s `data[0]  -> c[0:1]` and a decoder`s alike.

⚠ AN INSTRUCTION MAY NAME NO SITES AT ALL.  `request_magic  factory=0` draws from a supply and
touches no qubit; refusing it (the older reader did, with *"instruction names no sites"*) makes
every listing that schedules magic unreadable.

⚠ `consumes` AND `adaptive=1` ARE GONE FROM THE GRAMMAR.  The owner`s ruling: *"There is no need
to add `consumes data[0]` … anywhere for any resource."*  They said nothing the operand list did
not.  The FIELDS survive on `SysOp` because the request and declaration checks count a consumed
site as a USE. -/
def parseOp (line : String) : Except String SysOp := do
  match fields (tr line) with
  | [] => .error "empty instruction"
  | atField :: rest0 =>
    if !atField.startsWith "@" then .error s!"instruction must begin with `@`: `{line}`" else
    match parseTime (drp 1 atField) with
    | none => .error s!"bad start time `{atField}`"
    | some t =>
      -- the READS clause, when present, is fused to the opcode field: `bands -> opcode`
      let (reads, rest) : List RecordBand × List String :=
        match rest0 with
        | f :: tl =>
          match f.splitOn " -> " with
          | [bs, op] =>
            match parseBands bs with
            | some b => (b, op :: tl)
            | none   => ([], rest0)
          | _ => ([], rest0)
        | [] => ([], rest0)
      -- ★★★ **A DESTINATION MAY PRECEDE THE OPCODE, WHEN THE INSTRUCTION BURNS A WORKSPACE.**
      --   Owner's form: `@t  ancilla[218:226] request_magic  state=|T>  with ancilla[227:1045]`
      --   — the RESULT on the left, the workspace behind `with`.  `fields` splits on TWO spaces,
      --   so a prefixed destination arrives fused to the opcode in one field, separated by one.
      -- ⚠ SPLIT AT THE LAST SPACE, NOT THE FIRST: a site list may contain spaces (`a[0], a[1]`)
      --   and an opcode may not, so the last token is the opcode and everything before it is the
      --   destination.  Tried ONLY when the whole field is not itself an opcode, so no existing
      --   line changes meaning.
      let (preSites, rest) : List Site × List String :=
        match rest with
        | f :: tl =>
          if (parseKind (f :: tl)).isSome then ([], rest)
          else
            match f.splitOn " " with
            | [] => ([], rest)
            | parts =>
              let op := parts.getLast!
              let pre := " ".intercalate (parts.dropLast)
              match parseSites pre with
              | some qs => if (parseKind (op :: tl)).isSome then (qs, op :: tl) else ([], rest)
              | none => ([], rest)
        | [] => ([], rest)
      match parseKind rest with
      | none => .error s!"unknown opcode in `{line}`"
      | some (kind, tail) =>
        -- what is left is at most a SITE LIST and at most one `-> bands` WRITES clause,
        -- in that order.  Anything else is a refusal, by name.
        -- ★ `with <sites>` — the WORKSPACE the instruction consumed while running.
        let isWork : String → Bool := fun f => f.startsWith "with "
        let workF := tail.filter isWork
        let tail := tail.filter (fun f => !isWork f)
        let isWrite : String → Bool := fun f => f.startsWith "-> "
        let writesF := tail.filter isWrite
        let sitesF  := tail.filter (fun f => !isWrite f)
        if workF.length > 1 then .error s!"two workspace clauses in `{line}`" else
        if writesF.length > 1 then .error s!"two `->` clauses in `{line}`" else
        if sitesF.length > 1 then .error s!"two site lists in `{line}`" else
        if !preSites.isEmpty && !sitesF.isEmpty then
          .error s!"both prefixed and trailing site lists in `{line}`" else
        match (sitesF.head?.map parseSites).getD (some []) with
        | none => .error s!"bad site list `{sitesF.headD ""}`"
        | some qs =>
          match (writesF.head?.map (fun f => parseBands (drp 3 f))).getD (some []) with
          | none => .error s!"bad record band `{writesF.headD ""}`"
          | some w =>
          match (workF.head?.map (fun f => parseSites (drp 5 f))).getD (some []) with
          | none => .error s!"bad workspace site list `{workF.headD ""}`"
          | some wk =>
            -- ★★★ **AN ALLOCATION AND A RELEASE MUST NAME THE SET THEY MOVE.**
            --
            -- ⚠⚠ `count=` LIVES IN THE OPCODE FIELD AND THE SET LIVES IN THE OPERAND LIST, and
            --   nothing required the operand list to be non-empty.  So `release_ancilla count=60`
            --   with no site PARSED, and `peakLive` closed `qubits.map …` over an EMPTY list —
            --   a release of sixty qubits that silently released none.  `request_ancilla` had the
            --   same hole in the opening direction.
            -- ★ THE TWO ARE SYMMETRIC BY CONSTRUCTION NOW: `request_ancilla count=N ancilla[b]`
            --   opens `b … b+N-1` and `release_ancilla count=N ancilla[b]` closes the same range,
            --   and NEITHER can be written without saying which range it is.
            -- ⚠ MEASURED BEFORE ADDING IT: zero listings in the corpus carry a siteless
            --   allocation, so this refuses nothing that exists — it closes the door before
            --   something walks through it, which is the only time a gate like this is cheap.
            match kind, qs with
            | .requestAncilla _, [] =>
                .error s!"`request_ancilla` names no ancilla — an allocation must say WHICH                           qubits it takes: `request_ancilla  count=N  ancilla[b]`.  In `{line}`"
            | .releaseAncilla _, [] =>
                .error s!"`release_ancilla` names no ancilla — a release must say WHICH qubits                           it returns, symmetrically with the allocation that took them:                           `release_ancilla  count=N  ancilla[b]`.  In `{line}`"
            | _, _ =>
            -- ⚠ A PREFIXED DESTINATION AND A TRAILING SITE LIST ARE THE SAME FIELD, so whichever
            --   was written is the operand list.  An instruction cannot carry both.
            .ok { kind := kind, qubits := (if preSites.isEmpty then qs else preSites),
                  startAt := t, adaptive := false, writes := w, reads := reads,
                  consumes := [], work := wk }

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

/-- **THE DECLARED WIDTHS** — `[data: E, ancilla: E, c: E, syndrome: E]`.

Index expressions can contain nested commas, but no colon. A missing key is a
REFUSAL rather than a zero: a header that under-declares is exactly what the bounds check
exists to catch, and defaulting it to `0` would make that check vacuous instead of failing. -/
def parseTotals (inner : String) : Option Totals := do
  let fs := DelimitedText.splitTop ',' (tr inner)
  let kv ← fs.mapM (fun f =>
    match f.splitOn ":" with
    | [k, v] => (parseIdx (tr v)).map (fun e => (tr k, e))
    | _ => none)
  if kv.length != 4 then none else
  let get : String → Option IdxExpr := fun k => (kv.find? (fun q => q.1 == k)).map Prod.snd
  let d ← get "data"
  let a ← get "ancilla"
  let c ← get "c"
  let y ← get "syndrome"
  some { data := d, ancilla := a, c := c, syndrome := y }

/-- `gadget NAME[data: E, …](f₁, …, f_k) spans <time>:` — the block header.

⚠⚠ THE WIDTH BRACKET COMES BEFORE THE FORMALS, as `.prog` and `.qec` write it.  It was once a
SUFFIX at this layer (`gadget f(x) uses c: 8, …:`) — a different language, and the shape every
reader that inspected the END of a header line tripped over.

⚠ SPLIT ON THE FIRST `(` ONLY, exactly as `parseCall` does.  A formal cannot contain a
parenthesis today, but a grammar whose correctness depends on that is one the next change breaks
silently — and this is the third time on this rail that `splitOn "("` cutting at EVERY paren has
cost a refusal. -/
def parseGadgetHeader (l : String) : Option (String × List String × Time × Option Totals) := do
  let t := tr l
  if !(t.startsWith "gadget " && t.endsWith ":") then none else
  let core := tr (dpe 1 (drp 7 t))
  match core.splitOn " spans " with
  | [sig, spanS] => do
    let sp ← parseTime (tr spanS)
    let s := tr sig
    if !s.endsWith ")" then none else
    -- ⚠ THE WIDTH BRACKET IS OPTIONAL, AND ABSENT IS NOT ZERO.  A hand-built listing that
    --   declares no widths gets `none`, so the bounds check reports that there is NO
    --   declaration to check against rather than passing every access as inside a
    --   zero-width register.
    let (nm, tt?, argsPart) ←
      match s.splitOn "[" with
      | n0 :: rest@(_ :: _) => do
        let (inner, ap) ← DelimitedText.bracketPrefix ("[" ++ String.intercalate "[" rest)
        let totals ← parseTotals inner
        some (tr n0, some totals, tr ap)
      | _ => do
        match s.splitOn "(" with
        | n0 :: tl@(_ :: _) => some (tr n0, none, "(" ++ String.intercalate "(" tl)
        | _ => none
    if nm.isEmpty then none else
    if !(argsPart.startsWith "(" && argsPart.endsWith ")") then none else
    let formals := (((tr (dpe 1 (drp 1 argsPart))).splitOn ",").map tr).filter (fun x => !x.isEmpty)
    -- ⚠ A REPEATED FORMAL IS REFUSED.  `g(a, a)` would bind the second argument over the
    --   first and read a plausible number from the wrong one - the mis-binding a COUNT
    --   cannot see.
    if formals.eraseDups.length != formals.length then none else
    some (nm, formals, sp, tt?)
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
    let s0 := tr (drp 5 callField)
    -- ★ `call uncompute g(…)` IS A REVERSED CALL.  The AST convention is `!rev!g` — the
    --   direction rides on the NAME, the one field of a call that survives substitution and
    --   inlining — so the surface keyword is folded back into the name here and the printer
    --   folds it out again.  Reader and printer are inverse or the round-trip fails.
    let s := if s0.startsWith "uncompute " then "!rev!" ++ (s0.drop 10).toString else s0
    if !s.endsWith ")" then none else
    -- ⚠⚠ **SPLIT ON THE FIRST `(` ONLY.**  `splitOn "("` cuts at EVERY one, so an argument that
    --   needs parentheses — `9*(Qbase + 1)`, which `IdxExpr.fmt` emits whenever precedence demands
    --   — yields three parts and the call is refused as an *unknown opcode*.  `QParamQEC/File.lean`
    --   records the same defect verbatim ("`.qppm`'s `parseCall` found this by parsing its own
    --   printer's output"), and it recurred here anyway.  Re-joining the tail is the fix.
    match s.splitOn "(" with
    | nm :: tl@(_ :: _) => do
      let argsS := String.intercalate "(" tl
      let argsText := tr (dpe 1 argsS)
      let args0 := if argsText.isEmpty then [] else DelimitedText.splitTop ',' argsText
      let args ← args0.mapM parseIdx
      if (tr nm).isEmpty then none else
      some (tr nm, args, t)
    | _ => none
  | _ => none

/-- Right-nest a list of statements into a `seq` spine.

⚠ BUILT FROM THE END WITH A `foldl`, NOT BY RECURSING ON THE HEAD.  The obvious
`spine (x :: xs) = .seq x (spine xs)` recurses once per instruction, and `GE2021` is 9,728
instructions — deep enough to overflow the elaborator's stack. -/
def spine (l : List SysProg) : SysProg :=
  match l.reverse with
  | []           => .skip
  | last :: rest => rest.foldl (fun acc p => .seq p acc) last

/-- A runtime guard retains its record bands and complete indented body. The selector is
not an arithmetic loop bound; the conjunction of the bands' parities controls execution. -/
def parseGuard (line : String) : Option (List RecordBand) := do
  let text := tr line
  if !(text.startsWith "when " && text.endsWith ":") then none else
  let records ← parseBands (dpe 1 (drp 5 text))
  if records.isEmpty then none else some records

/-- Parse every line at indentation `ind`, stopping at the first line indented LESS.

⚠ Fuel is the remaining line count; every branch consumes at least one line.

⚠⚠ **THE SIBLING RECURSION IS AN ACCUMULATOR, AND THAT IS LOAD-BEARING AT CORPUS SCALE.**  Written
the obvious way — recurse for the rest of the block, then cons onto the result — this descends once
per LINE, and `GE2021` is 9,728 lines.  It overflowed the elaborator's stack the moment that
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
      else if (tr l).startsWith "when " then
        match parseGuard l with
        | none => .error s!"expected nonempty record selector `when bands:`: `{tr l}`"
        | some records =>
          match parseBlockAcc G f (ind + 2) rest [] with
          | .error e => .error e
          | .ok (body, rest') =>
            if body.isEmpty then .error s!"guard body is empty: `{tr l}`" else
            parseBlockAcc G f ind rest' (.guard records (spine body) :: acc)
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
refused, which is the control that stopped `rec=1` being read as a parameter of `DJ` when it is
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
  /-- The program`s own declared widths, off its `program[…]:` header. -/
  totals : Option Totals := none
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
    -- [!] `schedule` IS NOT ON THIS LIST, AND THAT IS DELIBERATE.  The `schedule { … }` block
    --   was removed from the language on the owner`s decision; a line that opens one is
    --   therefore not a declaration to skip but a statement that does not parse, and the
    --   reader says so rather than ignoring it.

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
  /-- The `program[data: …, ancilla: …, c: …, syndrome: …]:` header, once seen. -/
  totals  : Option Totals := none
  /-- ⚠ THE BODY`S INDENT DEPENDS ON WHETHER THAT HEADER IS THERE.  With it the body is a
  BLOCK at depth 2, exactly like a gadget`s; without it the listing is header-less and the
  body sits at 0.  Reading a depth-2 body at depth 0 finds NO statements and reports a
  program that does nothing — green, and about nothing. -/
  progIndent : Nat := 0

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
      | some (nm, formals, span, tt) =>
        if st.gadgets.any (fun g => g.name == nm) then
          .error s!"gadget `{nm}` is declared twice" else
        -- ★★★ THE BODY IS READ AGAINST THE GADGETS ALREADY DECLARED **PLUS THIS ONE**.
        --
        -- ⚠⚠⚠ IT USED TO BE READ AGAINST `st.gadgets` ALONE, and the comment here said why: "a
        --   gadget cannot call itself and expansion terminates structurally".  The termination
        --   argument was real; the CONCLUSION was that two of the three papers in this repo could
        --   not be read at all.  `unaryQROMSegCoh` — the address-decode tree of a unary QROM — calls
        --   itself twice per level, in `GE2021.sysprog` (declared :2580, self-calls :3414 and
        --   :3530) and in `CainXu2026.sysprog`.  Both files were REFUSED outright, which means
        --   every obligation anyone believed they had discharged against those artifacts was
        --   discharged against something this reader cannot parse.
        --
        -- ★ SELF-REFERENCE ONLY.  The stub carries this gadget's own name, formals and span, so a
        --   self-call is arity-checked exactly like any other; a call to a gadget declared LATER is
        --   still refused, so the call graph is still a DAG **plus self-loops**, and declaration
        --   order still bounds every chain that does not close on itself.
        -- ⚠ THE STUB'S BODY IS `.skip` AND IS NEVER READ: `parseBlockAcc` consults the table only
        --   for the NAME and the ARITY.  It is `.skip` rather than the real body because the real
        --   body is the thing being parsed.
        -- ⚠⚠ WHAT THIS MOVES DOWNSTREAM, RECORDED HERE BECAUSE THIS LINE IS WHAT CAUSES IT:
        --   `QParamSpecSys.resolveStep` may no longer inline every call — inlining a self-call does
        --   not terminate.  `Spec.recursiveNames` is what stops it, and a residual call is priced
        --   from the callee's DECLARED `spans`, which the emitter now solves as a closed form.
        let selfStub : SysGadget := ⟨nm, formals, span, .skip, tt⟩
        match parseBlockAcc (st.gadgets ++ [selfStub]) f 2 rest [] with
        | .error e => .error e
        | .ok (body, rest') =>
          if body.isEmpty then .error s!"gadget `{nm}` has an empty body" else
          readSections f rest'
            { st with gadgets := st.gadgets ++ [⟨nm, formals, span, spine body, tt⟩] }
    -- ★ `program[data: …, …]:` — the entry point`s own declaration, and the body BELOW it.
    else if t.startsWith "program[" then
      if !(t.endsWith "]:") then .error s!"expected `program[data: …, …]:`: `{t}`" else
      match parseTotals (dpe 2 (drp 8 t)) with
      | none => .error s!"expected `program[data: E, ancilla: E, c: E, syndrome: E]:`: `{t}`"
      | some tt => .ok ({ st with totals := some tt, progIndent := 2 }, rest)
    else .ok (st, ls)

/-- Canonical line endings and exactly the lines owned by the program reader. -/
def significantLines (src : String) : List String :=
  (splitLines src).filter isBodyLine

private def parseBodyLines (lines : List String) : Except String SysFile :=
  let ls := lines.map (fun l ↦ (indentOf l, noComment l))
  match readSections (ls.length + 1) ls {} with
  | .error e => .error e
  | .ok (st, rest) =>
    -- [!] THE BODY'S INDENT IS THE ONE ITS HEADER IMPLIES.  `parseBlock`'s `ind` is the
    --   body's OWN depth - a gadget body passes 2 - so a `program[...]:` body passes 2 and a
    --   header-less listing passes 0.  Reading a depth-2 body at any other depth finds NO
    --   statements and yields a program that does nothing, silently.
    match parseBlock st.gadgets (rest.length + 1) st.progIndent rest with
    | .error e => .error e
    | .ok (stmts, []) =>
        .ok ⟨{}, st.params, st.witness, st.gadgets, spine stmts, st.totals⟩
    | .ok (_, (_, l) :: _) => .error s!"trailing text at `{tr l}`"

/-- The fields of a listing's `machine { … }` declaration, as `(name, value, unit)`. -/
def machineEntries (src : String) : List (String × Nat × String) :=
  match (splitLines src).find? (fun l => (tr l).startsWith "machine {") with
  | none => []
  | some line =>
    let inner := (((tr line).splitOn "{").getD 1 "" |>.splitOn "}").headD ""
    (inner.splitOn ",").filterMap fun entry =>
      match ((tr entry).splitOn " ").filter (fun w => !w.isEmpty) with
      | [key, value, unit] =>
        if key.endsWith ":" then
          (value.toNat?).map fun n => ((key.splitOn ":").headD "", n, unit)
        else none
      | _ => none

/-- One `machine` field written in the given unit. -/
def machineField (src : String) (name unit : String) : Option Nat :=
  ((machineEntries src).find? (fun e => e.1 == name && e.2.2 == unit)).map (·.2.1)

/-- The eight primitive durations of a listing written WITHOUT the `# holds` comment, read from its
`machine { … }` declaration (owner decision 2026-10-02: program files carry no `#` comments by
default, and a reader must accept both forms).  Each hold is the declaration's nanosecond field of
the same primitive: `gate1q_ns`, `gate2q_ns`, `measure_ns`, `reset_ns` (`request_ancilla`),
`route_latency_ns` (`transit`), `decoder_latency_ns` (`decode_syndrome`), `magic_state_latency_ns`
(`request_magic`) and `pauli_frame_update_ns`; a field written in any other unit is not read.  A
listing that has the `# holds` line keeps it: `parseFile` uses this only when that line is absent. -/
def machineHolds (src : String) : List (String × Nat) :=
  let names : List (String × String) :=
    [("gate1q", "gate1q_ns"), ("gate2q", "gate2q_ns"), ("measure", "measure_ns"),
     ("request_ancilla", "reset_ns"), ("transit", "route_latency_ns"),
     ("decode_syndrome", "decoder_latency_ns"), ("request_magic", "magic_state_latency_ns"),
     ("pauli_frame_update", "pauli_frame_update_ns")]
  names.filterMap fun (hold, field) => (machineField src field "ns").map fun n => (hold, n)

/-- The header of a listing: the `#` header comments when they are written, and otherwise the same
facts from the `machine { … }` declaration: the holds (`machineHolds`), the factory count
(`factories: N total`) and the reaction time (`decoder_latency_ns`, the quantity `# schedule
react=` states).  The code distance `d` has no declaration in a listing and stays `none` without
its comment. -/
def headerOf (src : String) : SysHeader :=
  let header := (splitLines src).foldl parseHeaderLine {}
  { header with
    holds := if header.holds.isEmpty then machineHolds src else header.holds
    factories := header.factories <|> machineField src "factories" "total"
    react := header.react <|> machineField src "decoder_latency_ns" "ns" }

/-- **THE READER.**  Comments, blanks and the `resource` block are dropped; the two header comments
are harvested first, so a listing keeps its machine parameters even though they are written as
comments. -/
def parseFile (src : String) : Except String SysFile :=
  (parseBodyLines (significantLines src)).map fun file ↦
    { file with header := headerOf src }

/-- The printer retains all executable fields and declarations. Machine header comments
are checked separately by the resource rail and are not part of its textual round-trip. -/
def programPart (file : SysFile) : SysFile := { file with header := {} }

/-- Equal significant lines give exactly equal parsed programs, including every gadget body,
scope, argument, timestamp and capacity. A second parse is unnecessary after text equality. -/
theorem parseFile_same_lines (source target : String)
    (same : significantLines source = significantLines target) :
    (parseFile source).map programPart = (parseFile target).map programPart := by
  unfold parseFile
  rw [same]
  cases parseBodyLines (significantLines target) <;> rfl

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
    | .guard _ b :: rest => go (b :: rest) acc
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
    | .guard _ b :: rest => go (b :: rest) n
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
    | .guard _ b :: rest => go (b :: rest) acc
    | .call nm args t :: rest => go rest ((nm, args, t) :: acc)
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- Call sites, counted.  ⚠ Quote it beside any figure taken from `opsOf`. -/
def countCallsOf (p : SysProg) : Nat := (callsOf p).length

/-- Scope delimiters make guard and loop placement observable independently of sequential
parenthesization. Operations, selectors, scalar arguments, and timing fields are all retained. -/
inductive StructureEvent where
  | skip
  | operation (op : SysOp)
  | call (name : String) (arguments : List IdxExpr) (atTime : Time)
  | loopBegin (var : String) (lo hi : IdxExpr) (period : Time)
  | guardBegin (records : List RecordBand)
  | endScope

private def eventWorkSize : Option SysProg → Nat
  | none => 1
  | some p => 2 * p.nodes

/-- A stack-safe, complete structural comparison view for parsed system programs. -/
def structureEvents (p : SysProg) : List StructureEvent := go [some p] []
where
  go (stack : List (Option SysProg)) (acc : List StructureEvent) : List StructureEvent :=
    match stack with
    | [] => acc.reverse
    | none :: rest => go rest (.endScope :: acc)
    | some .skip :: rest => go rest (.skip :: acc)
    | some (.op op) :: rest => go rest (.operation op :: acc)
    | some (.call name args atTime) :: rest => go rest (.call name args atTime :: acc)
    | some (.seq a b) :: rest => go (some a :: some b :: rest) acc
    | some (.forRange var lo hi period body) :: rest =>
        go (some body :: none :: rest) (.loopBegin var lo hi period :: acc)
    | some (.guard records body) :: rest =>
        go (some body :: none :: rest) (.guardBegin records :: acc)
  termination_by (stack.map eventWorkSize).sum
  decreasing_by all_goals (simp [eventWorkSize, SysProg.nodes]; try omega)

/-! ## §5b. THE STACK-SAFE PRINTER — NOW SHARED, NOT A SECOND COPY.

`SysProg.prettyAt` descends once per `seq` node and dies on `GE2021` (9,728 instructions).  This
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
    "gadget " ++ g.name ++ (g.totals.map Totals.pretty).getD ""
      ++ "(" ++ String.intercalate ", " g.formals ++ ")"
      ++ " spans " ++ g.span.pretty ++ ":\n"
      -- ⚠ `prettySafe` ON THE BODY, THEN RE-INDENTED — not `prettyAt 2`, which is the per-`seq`-node
      --   recursion that overflows the stack on a large block.  The indent is applied line by line.
      ++ String.intercalate "\n" (g.body.prettyLines.map (fun l => "  " ++ l)))
  -- * THE PROGRAM HEADER AND ITS INDENTED BODY - the same shape a gadget block has.
  --   [!] Without it the entry point declares NO widths, and the bounds check has nothing
  --       to check an access against.
  -- ⚠ A LISTING WITHOUT A `program[…]:` HEADER RE-PRINTS WITHOUT ONE.  Emitting `program:`
  --   for it would add a line the source never had, and `#sys_roundtrip` is an equality on
  --   TEXT - the reprint would be one line longer on every hand-built listing.
  let progBlock :=
    match f.totals with
    | none => f.body.prettySafe
    | some tt =>
        "program" ++ tt.pretty ++ ":\n"
          ++ String.intercalate "\n" (f.body.prettyLines.map (fun l => "  " ++ l))
  String.intercalate "\n" (paramLine ++ witnessLine ++ gadgetBlocks ++ [progBlock])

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
  | .guard records body => [.guard records (seqNorm body)]
  | .skip => [.skip]
  | .op o => [.op o]
  | .call nm args t => [.call nm args t]

/-- The right-nested representative of a program's `seq` spine. -/
def seqNorm (p : SysProg) : SysProg := spine (flatten p)

end

end FormalRV.QParamSys.Parser
