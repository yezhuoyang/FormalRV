import FormalRV.System.SysProg
import FormalRV.QParamQEC.IdxRead
import FormalRV.QParamQEC.DelimitedText

/-!
# Reader for `.sysprog` listings

This module reads a system listing back into a `SysProg`, so that the system layer's printed form
can be parsed in Lean. It reads times, sites and bands (`parseTime`, `parseSite`, `parseBand`),
opcodes (`parseKind`, `parseOp`), loops, gadget headers and calls, the top-level `params` and
`witness` lines and the program (`parseProg`, `parseFile`). It shares the stack-safe printer
(`prettySafe`, `prettyFile`) and defines the associativity normal form `seqNorm`, which the text
cannot carry.

## Written against the grammar, not the printer

Every layer above this one holds itself to the rule that the obligation is the parse
(`qparmspec_def` for `.prog`, `qppm_file_def` for `.qppm`, `qec_def` for `.qec`); this reader gives
the system layer the same, so a Lean claim about a listing is about its text rather than about the
term that printed it. A reader derived case by case from `SysOp.pretty` would make
`parse (pretty p) = p` a restatement of the printer. This one is an ordinary reader over the field
grammar (§2–§5), and it can fail: `parseFile` returns `Except`, and `RoundTrip.lean` runs the
negative controls that show it refuses malformed text.

## What the round trip does not recover

`pretty` renders `seq a b` as `a` followed by `b` on the next line, so `seq (seq a b) c` and
`seq a (seq b c)` print the same lines. No reader can distinguish them; this one returns the
right-nested spine. The round trip is therefore `parseProg (pretty p) = seqNorm p` (`rt` in
`RoundTrip.lean`, which also checks that `seqNorm` changes no character of the listing), and a bare
"it round-trips" would be false.

## Fuel

The recursions that are not structural on their argument (`IdxExpr` lexing and precedence climbing
in `IdxRead.lean`, `readSections` and `parseBlock` here) carry fuel derived from the input length at
the call site, so it is never the binding constraint. A fuel-bounded function is only as total as
its budget, so `RoundTrip.lean` pins the budget with deep-nesting controls.
-/

namespace FormalRV.QParamSys.Parser

open FormalRV.System.SysProg FormalRV.QEC.Parametric

/-! ## §0. String helpers.

`String.trim`/`drop`/`dropEnd` yield a `String.Slice` in this toolchain; left implicit they
type-error deep inside a `filterMap`, far from the line that caused it.  Every step is brought back
to `String` here, once, exactly as `QParamSpecQEC/Spec.lean` does. -/

/-- Trim to a `String`. -/
def tr (s : String) : String := s.trimAscii.copy

/-- Drop `n` leading characters, as a `String`. -/
def drp (n : Nat) (s : String) : String := (s.drop n).toString

/-- Drop `n` trailing characters, as a `String`. -/
def dpe (n : Nat) (s : String) : String := (s.dropEnd n).toString

/-- **Split into lines, CRLF-TOLERANTLY.**

This is not defensive programming, it is a bug that already happened.  A tool that rewrote a
listing on Windows converted every line ending, and `#sys_roundtrip` then reported that the text
differed while printing two lines that looked identical — the difference was an invisible trailing
carriage return.  Every line split in this reader goes through here so that cannot recur. -/
def splitLines (s : String) : List String :=
  (s.splitOn "\n").map (fun l => if l.endsWith "\r" then dpe 1 l else l)

/-- Strip a trailing comment. -/
def noComment (s : String) : String := (s.splitOn "#").headD s

/-- **The field split.**  `SysOp.pretty` joins its fields with two spaces and no field contains a
double space — `IdxExpr` prints single spaces around `+`/`-`, none around `*`/`^`, and a site list
separates with `", "`.  So a run of two-or-more spaces is exactly the field boundary. -/
def fields (s : String) : List String :=
  ((s.splitOn "  ").map tr).filter (fun x => !x.isEmpty)

/-- How many leading spaces — the block delimiter. -/
def indentOf (s : String) : Nat := ((s.takeWhile (fun c => c == ' ')).toString).length

/-! ## §1. `IdxExpr` is read by `QParamQEC/IdxRead.lean`.

One reader, not a copy.  It belongs to the language that reads `.qec` text, not to the module
that happened to need it first, so it lives in `QParamQEC` -- the owner's rule is that the `.qec`
language is defined in `QParamQEC/` and `QParamSpecQEC/`, nowhere else.  This module imports
down to it: System surface -> QEC surface. -/
open FormalRV.QParamQEC

/-! ## §2. Times, sites, bands. -/

/-- `<expr>cy` or `<expr>ns`.  A bare number is not a time; the unit is part of the grammar. -/
def parseTime (s : String) : Option Time := do
  let t := tr s
  -- Real time, standard notation: `1000 ns`, `252 µs`, `4 ms`, `7 s`.  A `cycles` unit is
  --   Refused — a surface-code cycle is a unit of the code, not of the machine, and it says
  --   nothing until a reader is also told the cycle duration, which no listing carries.
  -- `µs`/`ms` are tested before the bare `s` so a `µs` suffix is not read as seconds.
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

/-- **One site** — `data[E]`, `ancilla[E]`, `syndrome[E]`, or a collapsed run `data[lo:hi]`.

The register is a word, not a letter, and there are no wrapping brackets around the list: one name
per register, spelled out; the abbreviation `anc` is not accepted.

The second endpoint of a run is the last index, as is a `RecordBand`'s, so `parseSite` and
`parseBand` differ only in which registers they accept. -/
def parseSite (t0 : String) : Option Site := do
  let t0 := tr t0
  -- An optional leading Pauli: `Z data[0:8]`.  Only a frame operand carries one, but the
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

/-- **One record band** — `syndrome[lo:hi]`, `c[lo:hi]`, or the one-bit `syndrome[i]`.

The band names its register.  A single `s[..]` spelling would put a syndrome bit and an
algorithm outcome in one index space, kept apart only by a cursor.

The second endpoint is the last index, exactly as a site run's is, so there is nothing to
confuse: `[a:b]` means `a .. b` on both.  Reading a length as a last index, or the reverse, would
be a silent off-by-a-whole-band.
A band with no colon is one bit, not a parse error.  `syndrome[7]` is `⟨7, 7⟩` — the compiler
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

/-- `IdxExpr` contains no colon, so splitting on `:` inside one band is exact. -/
def parseBands (s : String) : Option (List RecordBand) :=
  let inner := tr s
  if inner.isEmpty then some [] else (DelimitedText.splitTop ',' inner).mapM parseBand

/-- `key=value`, value taken verbatim.  Refuses a key that is not there, rather than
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

All ten, not the two the shipped corpus happens to use.  A reader that covered only the opcodes
some file contains would report success on that file and silently refuse the rest of the language;
`RoundTrip.lean` exercises every constructor here for exactly that reason. -/

/-- Read the opcode and its argument field, returning the rest of the fields. -/
def parseKind : List String → Option (SysOpKind × List String)
  | "gate1q" :: a :: rest             => (kvNat "gate" a).map (fun g => (.gate1q g, rest))
  | "gate2q" :: a :: rest             => (kvNat "gate" a).map (fun g => (.gate2q g, rest))
  -- `basis=X` / `basis=Z`, not `basis=1`.  A number required the reader to know a
  --   convention the artifact never stated.
  | "measure" :: a :: rest            =>
      if a.startsWith "basis=" then (basisId (drp 6 a)).map (fun b => (.measure b, rest))
      else none
  -- One field, and it is the state (`state=`), not a `factory=` label carrying the state code.
  -- There is no factory index at this layer at all: a factory is a virtual supply,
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
  -- The count is part of the instruction: a patch is a range of the one `ancilla`
  --   register, so without it two allocations cannot be told apart from one.
  | "request_ancilla" :: a :: rest    => (kvIdx "count" a).map (fun n => (.requestAncilla n, rest))
  -- The only way liveness enters this layer.  See `SysOpKind.releaseAncilla`.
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
  -- The three that give a resource back.  Without them `peak_routes` and `peak_qubits`
  --   never come down, which is exactly the defect the compiler records at its own `R2.2`.
  | "pauli_frame_update" :: rest      => some (.pauliFrameUpdate, rest)
  -- A gate is named, and the name is the opcode: `H`, `CNOT`.  The numeric id survives only
  --   inside the IR, where the table lives; `gate1q gate=0` told a reader nothing.
  | g :: rest =>
    match gate1qId g, gate2qId g with
    | some i, _ => some (.gate1q i, rest)
    | _, some i => some (.gate2q i, rest)
    | _, _ => none
  | _                                 => none

/-- **One instruction line.**

```
@1375 ns  measure  basis=X  ancilla[abase]  -> syndrome[0:1]
@8100 ns  syndrome[0:24] -> decode_syndrome  rounds=3
@0 ns  request_magic  state=|T>
```

**The arrow always points right, so a read`S source is on the left of the opcode.**  Writing
`<- bands` on the right would leave the arrow pointing at nothing.  With the source on the left,
*left is the source, right is the destination* is true of every line in the listing — a
measurement`s `data[0]  -> c[0:1]` and a decoder`s alike.

An instruction may name no sites at all.  `request_magic  state=|T>` draws from a supply and
touches no qubit; refusing it (with *"instruction names no sites"*) would make every listing that
schedules magic unreadable.

`consumes` and `adaptive=1` are not in the grammar.  The owner`s ruling: *"There is no need
to add `consumes data[0]` … anywhere for any resource."*  They say nothing the operand list does
not.  The fields stay on `SysOp` because the request and declaration checks count a consumed
site as a use. -/
def parseOp (line : String) : Except String SysOp := do
  match fields (tr line) with
  | [] => .error "empty instruction"
  | atField :: rest0 =>
    if !atField.startsWith "@" then .error s!"instruction must begin with `@`: `{line}`" else
    match parseTime (drp 1 atField) with
    | none => .error s!"bad start time `{atField}`"
    | some t =>
      -- the reads clause, when present, is fused to the opcode field: `bands -> opcode`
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
      -- **A destination may precede the opcode, when the instruction burns a workspace.**
      --   Owner's form: `@t  ancilla[218:226] request_magic  state=|T>  with ancilla[227:1045]`
      --   — the result on the left, the workspace behind `with`.  `fields` splits on two spaces,
      --   so a prefixed destination arrives fused to the opcode in one field, separated by one.
      -- Split at the last space, not the first: a site list may contain spaces (`a[0], a[1]`)
      --   and an opcode may not, so the last token is the opcode and everything before it is the
      --   destination.  Tried only when the whole field is not itself an opcode, so a line whose
      --   field is an opcode keeps its meaning.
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
        -- what is left is at most a site list and at most one `-> bands` writes clause,
        -- in that order.  Anything else is a refusal, by name.
        -- `with <sites>` — the workspace the instruction consumed while running.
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
            -- **An allocation and a release must name the set they move.**
            --
            -- `count=` lives in the opcode field and the set lives in the operand list.  Without
            --   this check nothing requires the operand list to be non-empty, so
            --   `release_ancilla count=60` with no site would parse and `peakLive` would close
            --   `qubits.map …` over an empty list — a release of sixty qubits that silently
            --   releases none.  `request_ancilla` has the same hole in the opening direction.
            -- The two are symmetric by construction: `request_ancilla count=N ancilla[b]`
            --   opens `b … b+N-1` and `release_ancilla count=N ancilla[b]` closes the same range,
            --   and neither can be written without saying which range it is.
            -- No listing in the corpus carries a siteless allocation, so this refuses nothing
            --   that exists.
            match kind, qs with
            | .requestAncilla _, [] =>
                .error s!"`request_ancilla` names no ancilla — an allocation must say WHICH                           qubits it takes: `request_ancilla  count=N  ancilla[b]`.  In `{line}`"
            | .releaseAncilla _, [] =>
                .error s!"`release_ancilla` names no ancilla — a release must say WHICH qubits                           it returns, symmetrically with the allocation that took them:                           `release_ancilla  count=N  ancilla[b]`.  In `{line}`"
            | _, _ =>
            -- A prefixed destination and a trailing site list are the same field, so whichever
            --   was written is the operand list.  An instruction cannot carry both.
            .ok { kind := kind, qubits := (if preSites.isEmpty then qs else preSites),
                  startAt := t, adaptive := false, writes := w, reads := reads,
                  consumes := [], work := wk }

/-- `for LO ≤ v < HI every P:` — the `.prog` loop form, with the system layer's period.

The spelling is the one `QParamSpec/Parser.lean` fixed: *"`..<` is gone; both bounds are always
written"*.  `≤` is normalised to `<=` before splitting, exactly as the `.prog` reader does — that
reader records that splitting on `"<"` without normalising made the Unicode form yield three parts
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

/-! ### §4a. The gadget header and the call.

These are the two productions that let a `.sysprog` keep the structure its `.qec` source has.  They
are written against the same grammar `QParamQEC/File.lean` reads one layer up — `gadget name(…):`
and a bare application — with exactly one deliberate difference, stated here rather than left to be
noticed:

**The call is spelled `call name(args)`, not a bare `name(args)`.**  The `.qec` reader takes the
bare form and its own §12 records what that costs: *"dispatch order is the hazard.  A gadget call
matches anything ending in `)` … Every keyword production is therefore tested before the call, and
the call is last."*  A grammar whose correctness depends on the order its alternatives are tried in
is a grammar one new opcode breaks silently — the new opcode would simply be read as a call to an
undeclared gadget.  At this layer the keyword costs five characters and removes the hazard outright,
so the two languages differ here on purpose.

And a gadget header carries a span, which `.qec`'s does not.  At the QEC layer a gadget is a cost;
here it is also a duration, and a caller placing two calls back to back cannot compute it — the
callee's body is written once at call-relative offsets.  `QParamSpecSys.gadgetSpansOK` holds the
declaration to the body rather than trusting it. -/

/-- **The declared widths** — `[data: E, ancilla: E, c: E, syndrome: E]`.

Index expressions can contain nested commas, but no colon. A missing key is a
refusal rather than a zero: a header that under-declares is exactly what the bounds check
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

The width bracket comes before the formals, as `.prog` and `.qec` write it.  A suffix
(`gadget f(x) uses c: 8, …:`) would be a different language, and the shape every reader that
inspects the end of a header line trips over.

Split on the first `(` only, exactly as `parseCall` does.  A formal cannot contain a
parenthesis, but a grammar whose correctness depends on that is one the next change breaks
silently — `splitOn "("` cutting at every paren costs a refusal. -/
def parseGadgetHeader (l : String) : Option (String × List String × Time × Option Totals) := do
  let t := tr l
  if !(t.startsWith "gadget " && t.endsWith ":") then none else
  let core := tr (dpe 1 (drp 7 t))
  match core.splitOn " spans " with
  | [sig, spanS] => do
    let sp ← parseTime (tr spanS)
    let s := tr sig
    if !s.endsWith ")" then none else
    -- The width bracket is optional, and absent is not zero.  A hand-built listing that
    --   declares no widths gets `none`, so the bounds check reports that there is no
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
    -- A repeated formal is refused.  `g(a, a)` would bind the second argument over the
    --   first and read a plausible number from the wrong one - the mis-binding a count
    --   cannot see.
    if formals.eraseDups.length != formals.length then none else
    some (nm, formals, sp, tt?)
  | _ => none

/-- `@<time>  call NAME(e₁, …, e_k)` — one call statement.

The field split is the same one every instruction uses (a run of two-or-more spaces), and it is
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
    -- `call uncompute g(…)` is a reversed call.  The AST convention is `!rev!g` — the
    --   direction rides on the name, the one field of a call that survives substitution and
    --   inlining — so the surface keyword is folded back into the name here and the printer
    --   folds it out again.  Reader and printer are inverse or the round-trip fails.
    let s := if s0.startsWith "uncompute " then "!rev!" ++ (s0.drop 10).toString else s0
    if !s.endsWith ")" then none else
    -- **Split on the first `(` only.**  `splitOn "("` cuts at every one, so an argument that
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

Built from the end with a `foldl`, not by recursing on the head.  The obvious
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

/-- Parse every line at indentation `ind`, stopping at the first line indented less.

Fuel is the remaining line count; every branch consumes at least one line.

**The sibling recursion is an accumulator, and that is load-bearing at corpus scale.**  Written
the obvious way — recurse for the rest of the block, then cons onto the result — this descends once
per line, and `GE2021` is 9,728 lines.  It overflowed the elaborator's stack the moment that
listing grew by its 378 `request_magic` calls, taking the whole obligation down on the largest
listing in the corpus.  With `acc` the sibling call is a tail call, and the only genuine recursion
left is into a loop body — whose depth is the nesting depth, not the line count. -/
private def parseBlockAcc (G : List SysGadget) : Nat → Nat → List (Nat × String) → List SysProg →
    Except String (List SysProg × List (Nat × String))
  | 0, _, ls, acc => .ok (acc.reverse, ls)
  | f + 1, ind, ls, acc =>
    match ls with
    | [] => .ok (acc.reverse, [])
    | (i, l) :: rest =>
      if i < ind then .ok (acc.reverse, ls)
      else if i > ind then .error s!"unexpected indentation before `{tr l}`"
      -- A `gadget` line reaching a statement position is diagnosed, not misread.  Without this
      --   arm it falls through to `parseOp` and is refused as an *unknown opcode*, which points a
      --   reader at the wrong thing entirely: the file is well-formed, it is ordered wrong.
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
            -- The call is tried before `parseOp`, and it is safe to do so because `call` is a
            --   keyword: a line is a call iff its second field starts `call `, which no opcode
            --   does. That is precisely the property the bare-application form at `.qec` lacks.
            match parseCall l with
            | some (nm, args, t) =>
              -- **A call to an undeclared gadget is refused here, not costed as zero.**  Every
              --   cost column charges an unresolved call nothing, so a typo'd callee would produce
              --   a listing that parses, prices at zero, and states a resource line that agrees
              --   with its own mistake.  The table holds only gadgets already read, so this also
              --   makes expansion terminate structurally — a call can never name a gadget declared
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

The two `#` header lines are the machine parameter point.  They are comments to the printer and
data to every reader — the VM parses them, and so does `QParamSpecSys`, which cannot state a
factory-supply or backlog invariant without them. -/

/-- `# schedule d=27 react=10 factories=1` and `# holds …`. -/
structure SysHeader where
  d         : Option Nat := none
  react     : Option Nat := none
  factories : Option Nat := none
  /-- `opcode ↦ cycles held`, straight from the `# holds` line. -/
  holds     : List (String × Nat) := []
  /-- **The cycle duration, in nanoseconds** — from `# cycle = 1000 ns`.

  It is written in every listing, and it is parsed so that the check uses it.  A hard-coded
  `.us` in `makespanTime` would rest every µs figure in this layer on an assumption the artifact
  states and no reader checks — precisely the failure `SysProg.lean` §1b is about ("a bare number
  is not a time").  A tunable parameter the file declares must be the one the check uses. -/
  cycleNs   : Option Nat := none
  /-- **What the emitter said the source needed**, off the `# Logical measurements: X.  T/CCZ
  magic: Y.` line.  These are not counts of this listing — they are claims about the PPM program it
  was compiled from, and they are parsed precisely so the two can be compared.  On the shipped
  corpus they diverge: every listing claims magic it does not schedule. -/
  claimedMeas  : Option Nat := none
  claimedMagic : Option Nat := none
  deriving Repr, DecidableEq

/-- A parsed listing: its machine parameters, its symbolic parameters, its gadgets and its program.

**`params`/`witness` are in the file, so no second rail supplies the parameter point.**  A
parametric listing cannot be priced without a parameter point.  The `#sys_resource … with R = 3`
clause binds exactly one variable, and the `.qec` sources this corpus compiles from carry up to
five (`params  n, k, s, anc, rec`), so the command form cannot express their parameter point at
all.  The listing states it the way every layer above states it, and the command clause serves
only as an override.

The two are checked against each other: a `witness` binding a name no `params` line declares is
refused, which is the control that keeps `rec=1` from being read as a parameter of `DJ` when it
is not one. -/
structure SysFile where
  header : SysHeader
  /-- The symbolic parameter names — `params  n, a`. -/
  params : List String := []
  /-- The parameter point — `witness n=4, a=5`.  At most one, unlike `.qec`: a listing is a
  schedule, and two parameter points are two schedules. -/
  witness : List (String × Nat) := []
  /-- The `gadget nm(formals) spans t:` blocks, in declaration order.
  Order is load-bearing — see `parseBlockAcc`'s call arm. -/
  gadgets : List SysGadget := []
  body   : SysProg
  /-- The program`s own declared widths, off its `program[…]:` header. -/
  totals : Option Totals := none
  deriving Repr

/-- The parameter point as an environment.  A name the witness does not bind goes to `0`, which is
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
  -- `# cycle = 1000 ns` — the machine's clock, and the only place cycles become real time.
  --   Read in nanoseconds whatever unit is written, so a listing at `# cycle = 1 µs` and one at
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
  -- `# Logical measurements: 57.  T/CCZ magic: 0.` — prose to the printer, a claim to this
  --   reader.  Values carry a trailing full stop, which is stripped before conversion.
  | "#" :: "Logical" :: rest =>
    let after : String → Option Nat := fun key =>
      match (ws.dropWhile (fun w => w != key)) with
      | _ :: v :: _ => (if v.endsWith "." then dpe 1 v else v).toNat?
      | _ => none
    let _ := rest
    { h with claimedMeas := after "measurements:", claimedMagic := after "magic:" }
  | _ => h

/-- **Is this line part of the program?**

`resource { … }` is not, and that is the same two-reader split every layer above uses: the
program reader skips it and `QParamSpecSys` owns it, exactly as `.qec`'s `ParserProgram` skips
`resource` for `QParamSpecQEC` and `.prog`'s parser skips `define` for the spec rail.  Skipped is
not dropped — a listing that declares a wrong number is refused by the spec reader.

Kept as one predicate because `#sys_roundtrip` must agree with it exactly; two copies that
drifted would make a listing's own text fail to round-trip. -/
def isBodyLine (l : String) : Bool :=
  let t := tr l
  -- `spec` and `machine` join `resource` on the skip list, and for the same reason: they are
  --   Declarations, owned by `QParamSpecSys`, not statements.  Skipped is not dropped — the spec
  --   reader refuses a listing whose declared peak disagrees with its computed one, and whose
  --   demand exceeds the machine it names.
  !t.isEmpty && !t.startsWith "#" && !t.startsWith "resource"
    && !t.startsWith "spec" && !t.startsWith "machine"
    -- [!] `schedule` is not on this list, and that is deliberate.  The language has no
    --   `schedule { … }` block (the owner`s decision); a line that opens one is therefore not a
    --   declaration to skip but a statement that does not parse, and the reader says so rather
    --   than ignoring it.

/-! ## §5b. The top level — `params`, `witness`, the gadget blocks, then the program.

The order is fixed and it is the order `.qec` uses.  A file free to write its sections in any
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
  /-- The body`S indent depends on whether that header is there.  With it the body is a
  block at depth 2, exactly like a gadget`s; without it the listing is header-less and the
  body sits at 0.  Reading a depth-2 body at depth 0 finds no statements and reports a
  program that does nothing — green, and about nothing. -/
  progIndent : Nat := 0

/-- Read the sections that precede the program body, returning the unconsumed remainder.

Fuel is the remaining line count and running out is an error, not a return — the discipline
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
      if ps.isEmpty then .error
        "`params` declares no names — an empty parameter list is not a claim"
      else readSections f rest { st with params := ps }
    else if t.startsWith "witness" then
      if !st.witness.isEmpty then
        -- One point only, and the reason is that a listing is a schedule: two parameter points
        --   are two different schedules, with two different makespans and two different resource
        --   lines.  `.qec` may carry several because it states a cost, which is a function.
        .error "a listing declares `witness` twice — a schedule has ONE parameter point"
      else
        match parseWitnessLine l with
        | none => .error s!"expected `witness n=4, a=5`: `{t}`"
        | some w =>
          -- The control that makes `params` mean something.  A witness binding a name no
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
        -- The body is read against the gadgets already declared **plus this one**.
        --
        -- Reading it against `st.gadgets` alone ("a gadget cannot call itself and expansion
        --   terminates structurally") would keep two of the three papers in this repo from being
        --   read at all.  `unaryQROMSegCoh` — the address-decode tree of a unary QROM — calls
        --   itself twice per level, in `GE2021.sysprog` (declared :2580, self-calls :3414 and
        --   :3530) and in `CainXu2026.sysprog`; both files would be refused outright.
        --
        -- Self-reference only.  The stub carries this gadget's own name, formals and span, so a
        --   self-call is arity-checked exactly like any other; a call to a gadget declared later is
        --   refused, so the call graph is a DAG **plus self-loops**, and declaration order bounds
        --   every chain that does not close on itself.
        -- The stub's body is `.skip` and is never read: `parseBlockAcc` consults the table only
        --   for the name and the arity.  It is `.skip` rather than the real body because the real
        --   body is the thing being parsed.
        -- What this moves downstream, recorded here because this line is what causes it:
        --   `QParamSpecSys.resolveStep` cannot inline every call — inlining a self-call does
        --   not terminate.  `Spec.recursiveNames` is what stops it, and a residual call is priced
        --   from the callee's declared `spans`, which the emitter solves as a closed form.
        let selfStub : SysGadget := ⟨nm, formals, span, .skip, tt⟩
        match parseBlockAcc (st.gadgets ++ [selfStub]) f 2 rest [] with
        | .error e => .error e
        | .ok (body, rest') =>
          if body.isEmpty then .error s!"gadget `{nm}` has an empty body" else
          readSections f rest'
            { st with gadgets := st.gadgets ++ [⟨nm, formals, span, spine body, tt⟩] }
    -- `program[data: …, …]:` — the entry point`s own declaration, and the body below it.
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
    -- [!] The body's indent is the one its header implies.  `parseBlock`'s `ind` is the
    --   body's own depth - a gadget body passes 2 - so a `program[...]:` body passes 2 and a
    --   header-less listing passes 0.  Reading a depth-2 body at any other depth finds no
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

/-- The eight primitive durations of a listing written without the `# holds` comment, read from its
`machine { … }` declaration (program files carry no `#` comments by default, and a reader must
accept both forms).  Each hold is the declaration's nanosecond field of
the same primitive: `gate1q_ns`, `gate2q_ns`, `measure_ns`, `reset_ns` (`request_ancilla`),
`route_latency_ns` (`transit`), `decoder_latency_ns` (`decode_syndrome`), `magic_state_latency_ns`
(`request_magic`) and `pauli_frame_update_ns`; a field written in any other unit is not read.  A
listing that has the `# holds` line keeps it: `parseFile` uses this only when that line is
absent. -/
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

/-- **The reader.**  Comments, blanks and the `resource` block are dropped; the two header comments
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

/-- **Every instruction, in order, without recursion depth.**

A `forRange` body is visited once, not `hi - lo` times, and that is the honest choice for a
symbolic bound: the trip count is an `IdxExpr` that need not be a literal.  It also means a resource
figure over a looping listing is a figure per trip.  No shipped listing loops (they are fully
unrolled), so this arm is currently dead — `Pins.lean` says so rather than leaving it to be
discovered.

The measure is the stack's total node count, not its length — the length grows when a `seq` is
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
    -- A call yields no instructions, and this is the sharpest place that matters.  `opsOf` is
    --   what `costOf`, `volumeOf`, `logicalOps`, `physicalOps` and `#sys_roundtrip`'s tree
    --   comparison are all built on, so an unresolved call is invisible to every one of them at
    --   once.  It is not a defect here — the body is deliberately not in the node — but it is why
    --   `QParamSpecSys.resolve` must run first and why `SysProg.hasCall` is quoted beside every
    --   figure.  `callsOf` below is the companion that makes the omission countable.
    | .call _ _ _ :: rest => go rest acc
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- Loops, counted on the same worklist.  `opsOf` deliberately forgets that a body was a loop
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

/-- **Call sites, in order** — the companion that makes `opsOf`'s blindness countable.

The precedent is `QParamPPM`'s `callRefusals`, and the finding behind it: *"`refusals` cannot see
a dropped gadget call"*.  A listing whose work all sits inside gadgets has `opsOf = []` and a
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

/-- Call sites, counted.  Quote it beside any figure taken from `opsOf`. -/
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

/-! ## §5b. The stack-safe printer — shared, not a second copy.

`SysProg.prettyAt` descends once per `seq` node and dies on `GE2021` (9,728 instructions).  A
worklist printer of this module's own would make two printers for one listing format — exactly
the shape that drifts.  The stack-safe one lives beside the original in
`System/SysProg.lean`, and this is an alias so there is one definition and one place to fix.

`prettyAt` itself is not rewritten: `SurfacePPMListing.surfaceListing_demoParallel` pins its
output `by rfl`, and a well-founded definition does not reduce.  `RoundTrip.lean` holds the two
equal on every program small enough for `prettyAt` to run. -/

/-- The listing, stack-safely.  Pinned equal to `SysProg.pretty` in `RoundTrip.lean`. -/
def prettySafe (p : SysProg) : String := p.prettySafe

/-- **The whole artifact, re-printed** — `params`, `witness`, every gadget block, then the program.

**This exists so the round-trip covers more than the program.**  A `#sys_roundtrip` that compared
only `prettySafe f.body` against the file's body lines would pass a reader that dropped a gadget
block entirely: the gadget lines would not be in either side of the comparison — the same shape as
a PPM emitter's gate that cannot see lines vanishing after a gadget call.  The fidelity check has to
see every line the file has, so it prints every line the file has.

The section order here is the order `readSections` accepts, and that is not a coincidence — one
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
      -- `prettySafe` on the body, then re-indented — not `prettyAt 2`, which is the per-`seq`-node
      --   recursion that overflows the stack on a large block.  The indent is applied line by line.
      ++ String.intercalate "\n" (g.body.prettyLines.map (fun l => "  " ++ l)))
  -- * The program header and its indented body - the same shape a gadget block has.
  --   [!] Without it the entry point declares no widths, and the bounds check has nothing
  --       to check an access against.
  -- A listing without a `program[…]:` header re-prints without one.  Emitting `program:`
  --   for it would add a line the source never had, and `#sys_roundtrip` is an equality on
  --   Text - the reprint would be one line longer on every hand-built listing.
  let progBlock :=
    match f.totals with
    | none => f.body.prettySafe
    | some tt =>
        "program" ++ tt.pretty ++ ":\n"
          ++ String.intercalate "\n" (f.body.prettyLines.map (fun l => "  " ++ l))
  String.intercalate "\n" (paramLine ++ witnessLine ++ gadgetBlocks ++ [progBlock])

/-! ## §6. The associativity normal form — what the text cannot carry.

`pretty` renders `seq` as a line break, so the tree shape of a `seq` spine is not in the listing.
`seqNorm` is the right-nested representative the reader returns.  `RoundTrip.lean` checks by
`#guard` that this loses nothing observable on its examples: a program and its `seqNorm` print
alike. -/

mutual

/-- Flatten a `seq` spine, normalising loop bodies too.

The arms are written out, not left to a catch-all.  This function had `| p => [p]`, which is the
right answer for a call — a call is a leaf statement, one line, nothing to re-associate — but for
the wrong reason: a catch-all absorbs whatever constructor is added next in silence, and at this
layer that silence is exactly how a listing comes to normalise to something it is not.  Spelled out,
the next constructor is a compile error. -/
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
