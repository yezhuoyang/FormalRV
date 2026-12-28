import FormalRV.QParamQEC.Parser

/-!
# Reader for the `program[...]` section of a `.qec` file

This module reads the `program[...]` section, in which a merge creates a new code block and consumes
an ancilla range: `alloc`, `merge` and `mergeBatch` with their `with anc[lo,hi)` ranges, `extract`,
`split` and `decode`. It parses the header and its register declarations (`parseHeader`,
`parseRegDeclP`), the declared parameters and ancilla ranges, and the program (`parseProgram`),
checking among other things that every ancilla range used by a merge was allocated.

The main statement shapes, as the reader's error messages spell them:

    program[q: n, c: n, anc: n] (Type[N] Name, …):
    alloc anc[lo,hi)
    <Type> <name> = merge <factors> with anc[lo,hi)
    <Type> <name> = mergeBatch <factors> & <factors> with anc[lo,hi)
    extract <addr> rounds=n -> c[lo,hi)
    <factors> = split <name>
    decode rounds=n c[lo,hi)

## What is checked

- `with anc[lo,hi)` must name a range that was `alloc`ed.
- The merged block's declared `n` must equal the data qubits of the distinct patches it merges: a
  merge preserves data qubits.
- `split` must name the open merged block and yield exactly the operands that were merged.
- The header must match the body: `q` the logical qubits the registers declare, `c` the highest
  syndrome bit written, `anc` the total allocated.

The merged block's `k` and `d` are not checked: they need the merged stabilizer group, which this
reader does not construct, so they are the author's claim. `File.obMergedK` checks `k` at `Σ k − t`
on the other reader (`File.parseQecFile`); this reader runs no obligations, so a file can parse
here and still be refused there. A batch (`mergeBatch`, Cain–Xu App. C.1: one gadget measuring `t`
logical products, separated by `&` and closed by a written `split`) is written flat because this
reader trims every line (`logicalLines`) and cannot see `File.lean`'s indented block form. The
pairwise disjointness of the targets' supports is not checked here, so a batch that parses is not
thereby a physical operation.
-/

namespace FormalRV.QParamQEC.Parser

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC QecDecl
open FormalRV.PPM.Prog

/-- The `program[q: .., c: .., anc: ..]` header — the resource the file declares it uses. -/
structure Header where
  logical : Nat
  cbits   : Nat
  anc     : Nat
  deriving DecidableEq, Repr

/-! ## Typed registers reach this reader too (`File.lean` §0b).

`qec_def` binds `01`–`09` through `parseProgram`, so if only the newer reader learned the grammar
the corpus would be split across two spellings of the same thing — which is exactly how two rails
start disagreeing about what a file means.  `codes:` here lists types; the program header's
`(Surface[2] P, …)` list declares the blocks; and the family table is the second resolved against
the first, so a register whose type `codes:` does not list is refused. -/

/-- `Surface [[9,1,3]]` — a `codes:` type line.  A line naming a register is refused: that named
global block is what a gadget must not be able to reach. -/
def parseCodeTypeP (l : String) : Except String (String × CSSCode × Nat × Nat) :=
  -- A trailing `:` opens a §0c group block — it does not name a register.  Strip it first, then
  --   the register test below still catches a real `Surface[2] P` entry.
  let t0 := l.trimAscii.copy
  let t := if t0.endsWith ":" then (t0.dropEnd 1).copy.trimAscii.copy else t0
  if (t.splitOn ":").length != 1 then
    .error s!"`codes:` entry `{t}` names a register — `codes:` lists TYPES only"
  else
    match t.splitOn "[[" with
    | [nm, rest] =>
        match (rest.trimAscii.copy.dropEnd 2).copy.splitOn "," with
        | [nS, kS, dS] =>
            match nS.trimAscii.copy.toNat?, kS.trimAscii.copy.toNat? with
            | some dn, some dk =>
                let nm := nm.trimAscii.copy
                match codeOfName nm ((dS.trimAscii.copy.toNat?).getD 0) with
                -- Constructible — `[[n,k,d]]` is checked against the registry.
                | some c =>
                    if c.n != dn then .error s!"declared [[{dn},…]] but `{nm}` has n = {c.n}"
                    else if FormalRV.QEC.derivedK c != dk then
                      .error s!"declared [[{dn},{dk},…]] but `{nm}` has k = {FormalRV.QEC.derivedK c}"
                    else .ok (nm, c, dk, dn)
                -- Declared only — a merged block cannot be constructed.  `default` is never used
                --   as a code: `parseRegDeclP`'s caller refuses a declared-only type for a
                --   register, and a merge binding reads only `n`/`k`.
                | none => .ok (nm, default, dk, dn)
            | _, _ => .error s!"expected [[n,k,d]] with numeric n and k in `{t}`"
        | _ => .error s!"expected [[n,k,d]] in `{t}`"
    | _ => .error s!"expected `Name [[n,k,d]]` in `{t}`"

/-- `Surface[2] P` — one register a unit declares.  The count is a numeral here: this reader is the
ground rail (`Header` is all `Nat`), which is why the parametric files live on the other one. -/
def parseRegDeclP (l : String) : Except String (String × Nat × String) :=
  let t := l.trimAscii.copy
  match t.splitOn "]" with
  | [lhs, nm] =>
      match lhs.splitOn "[" with
      | [ty, cnt] =>
          match cnt.trimAscii.copy.toNat? with
          | none => .error s!"bad block count in register declaration `{t}`"
          | some c =>
              if nm.trimAscii.copy.isEmpty then .error s!"register declaration `{t}` has no NAME"
              else .ok (ty.trimAscii.copy, c, nm.trimAscii.copy)
      | _ => .error s!"expected `Type[count] Name` in `{t}`"
  | _ => .error s!"expected `Type[count] Name` in `{t}`"

/-- A merge binding names a type `codes:` declares.  Owner: *"you should declare code type
`mergedSurface[[18,1,3]]` in the code declaration"*.  This reader gets the same rule as
`File.lean`'s, or the two rails disagree about what a merge line means.
`n` is still verified against the operands by `mergeAt`; the declaration moved, the obligation
did not. -/
def mergedTyP (tys : List (String × CSSCode × Nat × Nat)) (nm : String) :
    Except String (String × Nat × Nat) :=
  match tys.find? (fun t => t.1 == nm.trimAscii.copy) with
  | some (n', _, dk, dn) => .ok (n', dn, dk)
  | none => .error s!"merge binds code type `{nm.trimAscii.copy}`, which the `codes:` section does not declare"

/-- Strip a trailing `uses c: N, anc: M, q: K` declaration.

The owner requires every gadget and program header to declare its totals — *"this is helpful for
reviewing/checking our SSA convention/index bounding, also helpful for our resource verification"*.
It is a suffix, so every production that looked at the end of a header line saw it instead of what
it was looking for. -/
def dropUses (t : String) : String :=
  match t.splitOn " uses " with
  | head :: _ :: _ => head.trimAscii.copy
  | _ => t

/-- The register list of a `program[…] (regs):` header, unparsed; `""` when there is none. -/
def headerRegs (l : String) : String :=
  -- `dropUses` before the `endsWith ")"` test.  With the suffix present the tail reads
  --   `(Q[1] Q) uses c: 1, anc: 10, q: 3` — it starts with `(` and ends with `3`, so this returned
  --   `""` and the file was refused for "declaring no registers": a message about the one thing
  --   the line demonstrably did declare.
  let t := dropUses ((l.dropEnd 1).copy.trimAscii.copy)
  match t.splitOn "]" with
  | _ :: rest =>
      let tail := (String.intercalate "]" rest).trimAscii.copy
      if tail.startsWith "(" &&
        tail.endsWith ")" then ((tail.drop 1).toString.dropEnd 1).copy else ""
  | _ => ""

/-- Parse `program[q: 2, c: 24, anc: 10] (Surface[2] P):`.
The bracketed fields end at the first `]`; the register list follows it. -/
def parseHeader (l : String) : Option Header :=
  if !(l.startsWith "program[" && l.endsWith ":") then none else
  let t := dropUses ((l.dropEnd 1).copy.trimAscii.copy)
  let inner := match t.splitOn "]" with
               | fieldsPart :: _ => (fieldsPart.drop 8).toString
               | _ => ""
  let fields := (inner.splitOn ",").map (·.trimAscii.copy)
  let get (k : String) : Option Nat :=
    (fields.find? (fun f => f.startsWith (k ++ ":"))).bind
      (fun f => (f.drop (k.length + 1)).toString.trimAscii.copy.toNat?)
  -- `anc` is optional, and its absence means zero — not "unparseable".  The emitter omits a
  --   field whose value is absent rather than writing `anc: 0`, so demanding all three refused
  --   every program that allocates no ancilla patches at the top level.  `q` and `c` stay
  --   mandatory: a program declaring no logical register has nothing to run on.
  -- `ancilla:` is the spelling; `anc:` is accepted only so the shipped corpus keeps
  --   parsing.  Owner: *"Please use ancilla directly, not anc!"*
  -- `data:` is the field name, after the register it counts; `q:` is accepted so
  --   the shipped corpus and `.prog` keep parsing.
  -- At the QEC layer the field counts code blocks, so `LogicData:` is its name;
  -- `data:` and `q:` are read too, for the shipped corpus and for `.prog`.
  match ((get "LogicData").orElse (fun _ => (get "data").orElse (fun _ => get "q"))),
        get "c" with
  | some q, some c =>
      some ⟨q, c, ((get "LogicalAncilla").orElse (fun _ =>
        (get "ancilla").orElse (fun _ => get "anc"))).getD 0⟩
  | _, _ => none

/-- **The merged block's parameters, declared — because it cannot be constructed.**

A merged code is not in the registry and cannot be: two `rotatedSurface[[9,1,3]]` patches merge to
`n = 18`, and no `d` gives `rotatedSurface` 18 data qubits.  So the merged block's `[[n,k,d]]` is
read as a declaration, and only `n` is verified — against the sum of the operands' data qubits.

Its check count is modelled as the sum of the operands' checks.  That is a first-order model, not
a derivation: a real merged code gains seam stabilizers and loses boundary ones.  Every syndrome
width taken on a merged block inherits that approximation, and this comment is the only warning a
reader gets — so it is stated here rather than buried. -/
def parseDeclaredParams (s : String) : Except String (String × Nat × Nat) :=
  match s.trimAscii.copy.splitOn "[[" with
  | [nm, rest] =>
      match (rest.trimAscii.copy.dropEnd 2).copy.splitOn "," with
      | [nS, kS, _] =>
          match nS.trimAscii.copy.toNat?, kS.trimAscii.copy.toNat? with
          | some n, some k => .ok (nm.trimAscii.copy, n, k)
          | _, _ => .error s!"expected [[n,k,d]] with numeric n and k in `{s}`"
      | _ => .error s!"expected [[n,k,d]] in `{s}`"
  | _ => .error s!"expected `name[[n,k,d]]` in `{s}`"

/-- `anc[0,10)` → a `CRange`.  Shares `parseCRange` by re-tagging the prefix, so there is one
range parser, not two. -/
def parseAncRange (s : String) : Option CRange :=
  let t := s.trimAscii.copy
  -- The long spelling first, AND the order is load-bearing.  `"ancilla[0,5)"` does start with
  --   `"anc"`, so the old body took it, dropped exactly three characters, and asked `parseCRange`
  --   for `"cilla[0,5)"` — which fails on `startsWith "c["`.  The emitted `.qec` therefore died at
  --   its first `alloc ancilla[0,5)` with `expected `alloc anc[lo,hi)``: a message naming the one
  --   spelling the owner had banned.
  -- Longest first, and `LogicalAncilla[` leads: every shorter spelling is a prefix
  -- hazard of the same kind that made `ancilla[0,5)` parse as `cilla[0,5)`.
  if t.startsWith "LogicalAncilla[" then parseCRange ("c[" ++ (t.drop 15).toString)
  else if t.startsWith "ancilla[" then parseCRange ("c[" ++ (t.drop 8).toString)
  else if t.startsWith "anc[" then parseCRange ("c[" ++ (t.drop 4).toString)
  else none

/-- **The parse.** -/
def parseProgram (src : String) :
    Except String (QecDecl × List QECStmt × List CRange × Header) := do
  let ls := logicalLines src
  let mut fams : List BlockFamily := []
  -- `codes:` fills this; the program header's register list turns it into `fams`.
  let mut tys : List (String × CSSCode × Nat × Nat) := []
  let mut stmts : List QECStmt := []
  let mut rngs : List CRange := []
  let mut allocd : List CRange := []
  let mut ancTotal : Nat := 0
  let mut hdr : Option Header := none
  let mut sect : String := ""
  let mut openMerge : Option (String × List Addr × Nat) := none
  let mut lastExtract : Option CRange := none
  let mut cbitsHigh : Nat := 0
  for (ln, l) in ls do
    if l == "codes:" then sect := "codes"
    else if l.startsWith "program[" then
      match parseHeader l with
      | none   => throw s!"line {ln}: expected `program[q: n, c: n, anc: n] (Type[N] Name, …):`"
      | some h =>
        -- The registers are the file's blocks.  Resolved against `codes:`, in declaration
        --    order, so the flat patch layout is the order the header writes.
        let rs := ((headerRegs l).splitOn ",").map (·.trimAscii.copy)
                    |>.filter (fun x => !x.isEmpty)
        if rs.isEmpty then
          throw s!"line {ln}: `program` declares no registers — `codes:` lists TYPES, so the program header is what brings blocks into existence"
        for r in rs do
          match parseRegDeclP r with
          | .error e => throw s!"line {ln}: {e}"
          | .ok (ty, cnt, nm) =>
            match tys.find? (fun t => t.1 == ty) with
            | none => throw s!"line {ln}: register `{nm}` has code type `{ty}`, which `codes:` does not list"
            | some (_, cd, k, _) =>
              if fams.any (fun f => f.name == nm) then
                throw s!"line {ln}: register `{nm}` is declared twice"
              else fams := fams ++ [⟨nm, cnt, cd, k⟩]
        hdr := some h; sect := "program"
    else if sect == "codes" then
      -- §0c continuation lines.  A type may carry a declared stabilizer group, written as
      --   Indented `stab` / `logX[j]` / `logZ[j]` lines under a header ending in `:`.  This is the
      --   Ground reader: it does not check the group — `File.stabOK` / `File.declMatchesCode` own
      --   that, and this reader has no `StabDecl` to put it in — but it must step over the lines
      --   rather than hand each one to `parseCodeTypeP`.
      --   `parseCodeTypeP` reads any `:` as "this line names a register", so handing it these
      --   lines would refuse every `qec_def` binding of `FormalRV/Examples/QECLanguage/Proof.lean`.
      --   A `.qec` edit does not invalidate the olean of the module that parses it: `touch` that
      --   module before believing a green build.
      if (l.trimAscii.copy.startsWith "stab" || l.trimAscii.copy.startsWith "logX" ||
        l.trimAscii.copy.startsWith "logZ") then
        pure ()
      else
      match parseCodeTypeP l with
      | .ok t =>
          if tys.any (fun u => u.1 == t.1) then
            throw s!"line {ln}: code type `{t.1}` is listed twice"
          else tys := tys ++ [t]
      | .error e => throw s!"line {ln}: {e}"
    else if sect == "program" then
      let D : QecDecl := ⟨fams⟩
      if l.startsWith "alloc LogicalAncilla" || l.startsWith "alloc anc" then
        match parseAncRange (l.drop 6).toString with
        | some r => allocd := allocd ++ [r]; ancTotal := ancTotal + (r.hi - r.lo)
        | none   => throw s!"line {ln}: expected `alloc LogicalAncilla[lo,hi)`"
      -- `syscall magic |T> xN` / `syscall magic |CCZ> xN` — the magic draw.
      -- Spelled exactly as `QECStmt.pretty` prints it, so the printed form is readable back.
      --   Before this production existed, `QECStmt.magic` was a node no `.qec` file could contain
      --   and `QECCost.magic` was a column that could only ever read 0.
      else if l.startsWith "syscall magic " then
        match ((l.drop 14).toString.splitOn " ").filter (fun x => !x.trimAscii.copy.isEmpty) with
        | [k, cnt] =>
          let kind : Option MagicKind :=
            if k.trimAscii.copy == "|T>" then some .tState
            else if k.trimAscii.copy == "|CCZ>" then some .cczState
            else none
          let n : Option Nat :=
            if cnt.trimAscii.copy.startsWith
              "x" then ((cnt.trimAscii.copy.drop 1).toString.trimAscii.copy).toNat? else none
          match kind, n with
          | some kk, some nn =>
            if nn == 0 then
              throw s!"line {ln}: `syscall magic` draws ZERO states — a draw of nothing is not a draw"
            else stmts := stmts ++ [magicStmt kk nn]
          | _, _ => throw s!"line {ln}: expected `syscall magic |T> xn` or `syscall magic |CCZ> xn`"
        | _ => throw s!"line {ln}: expected `syscall magic |T> xn` or `syscall magic |CCZ> xn`"
      -- The frame productions.  Spelled exactly as `QECStmt.pretty` and
      --    `Render.stmtItems` print them, so the printed form reads back — which is what makes a
      --    theorem about the term a theorem about the file.
      -- `frame on parity[` is tested first: `frame ` is a prefix of it, and a careless reorder
      --   would parse a conditional frame as an unconditional one — silently dropping the guard.
      else if l.startsWith "frame on parity[" then
        match (l.drop 16).toString.splitOn "]" with
        | sel :: rest =>
          let sels := ((sel.splitOn ",").map (fun x => x.trimAscii.copy.toNat?))
          match sels.mapM id, parseFactors (String.intercalate "]" rest) with
          | some ss, some fs =>
            match condFrameStmt D ss fs with
            | some st => stmts := stmts ++ [st]
            | none => throw s!"line {ln}: `frame on parity` names an address the codes: section does not declare"
          | _, _ => throw s!"line {ln}: expected `frame on parity[i, …] <P>`"
        | _ => throw s!"line {ln}: expected `frame on parity[i, …] <P>`"
      else if l.startsWith "frame " then
        match parseFactors (l.drop 6).toString with
        | some fs =>
          match frameStmt D fs with
          | some st => stmts := stmts ++ [st]
          | none => throw s!"line {ln}: `frame` names an address the codes: section does not declare"
        | none => throw s!"line {ln}: expected `frame <P>`"
      -- `syscall release` — the corridor handed back.  `request` is not accepted: it carries a
      --   RegionE the reader has no floorplan to resolve, and inventing one would put a fabricated
      --   corridor into every parsed program.  Refused by name rather than guessed at.
      else if l.trimAscii.copy == "syscall release" then
        stmts := stmts ++ [QECStmt.release]
      else if l.startsWith "syscall request" then
        throw s!"line {ln}: `syscall request` carries a routing corridor (a RegionE), and this reader has no floorplan to resolve it against.  Emitting the statement without one would put a FABRICATED corridor into the parsed program.  Refused rather than guessed."
      else if l.startsWith "extract " then
        match (l.drop 8).toString.splitOn "->" with
        | [lhs, rng] =>
          match (lhs.trimAscii.copy.splitOn " ").filter (fun x => !x.trimAscii.copy.isEmpty) with
          | [tgt, r] =>
            match parseAddr tgt, parseRounds r, parseCRange rng with
            | some a, some rr, some cr =>
              let ck : Option Nat :=
                match QecDecl.codeOf D a with
                | some cd => if QecDecl.addrOK D a then some (checkCount cd) else none
                | none => match openMerge with
                          | some (nm, _, mc) => if a.family == nm then some mc else none
                          | none => none
              match ck with
              | none => throw s!"line {ln}: `extract` names `{a.family}`, which is neither a declared family nor the open merged block"
              | some c0 =>
                if cr.hi - cr.lo != rr * c0 then
                  throw s!"line {ln}: syndrome range holds {cr.hi - cr.lo} bits but {rr} rounds x {c0} checks needs {rr * c0}"
                else
                  stmts := stmts ++ [extractStmt rr]
                  rngs := rngs ++ [cr]
                  lastExtract := some cr
                  cbitsHigh := max cbitsHigh cr.hi
            | _, _, _ => throw s!"line {ln}: expected `extract addr rounds=n -> c[lo,hi)`"
          | _ => throw s!"line {ln}: expected `extract addr rounds=n -> c[lo,hi)`"
        | _ => throw s!"line {ln}: expected `extract addr rounds=n -> c[lo,hi)`"
      else if l.startsWith "decode " then
        match ((l.drop 7).toString.splitOn " ").filter (fun x => !x.trimAscii.copy.isEmpty) with
        | [r, rng] =>
          match parseRounds r, parseCRange rng with
          | some rr, some cr =>
            if lastExtract != some cr then
              throw s!"line {ln}: `decode` reads a range the preceding `extract` did not write"
            else stmts := stmts ++ [decodeStmt rr]
          | _, _ => throw s!"line {ln}: expected `decode rounds=n c[lo,hi)`"
        | _ => throw s!"line {ln}: expected `decode rounds=n c[lo,hi)`"
      else if (l.splitOn " = split ").length == 2 then
        match l.splitOn " = split " with
        | [lhsF, blk] =>
          match openMerge with
          | none => throw s!"line {ln}: `split {blk.trimAscii.copy}` with no open merged block"
          | some (nm, mergedAs, _) =>
            if blk.trimAscii.copy != nm then
              throw s!"line {ln}: `split {blk.trimAscii.copy}` but the open merged block is `{nm}`"
            -- Address-only, not `commonAxis`.  The uniform-axis demand forced the whole yield
            --   list onto one axis; a `mergeBatch` of several products need not share one, so a
            --   mixed-axis batch was unclosable — and `File.lean` accepts exactly that text.
            --   Nothing is lost: the `merge` line itself still goes through `commonAxis`, and the
            --   axis of a split was never compared with the axis of its merge, so this clause only
            --   ever constrained the split line against itself.  The obligation it exists for —
            --   "a split yields exactly the operands that were merged" — is unchanged and still
            --   checked, on the addresses, which is what `mergedAs` holds.
            else match parseFactors lhsF with
              | some fs =>
                if fs.map Prod.snd != mergedAs then
                  throw s!"line {ln}: `split` must yield exactly the operands that were merged"
                else
                  stmts := stmts ++ [splitStmt]
                  openMerge := none
              | none => throw s!"line {ln}: bad factor list on the left of `= split`"
        | _ => throw s!"line {ln}: expected `<factors> = split <block>`"
      -- The parallel seam — Cain–Xu 2026 App. C.1: one gadget measures `t` logical products at
      --   once.  Without this production `qec_def` could bind no file containing a batch:
      --   `QECStmt.mergeBatch` would be a node this reader's grammar has no way to produce.
      -- Flat, and that is forced.  `logicalLines` trims every line, so this reader cannot see
      --   indentation and `File.lean`'s block form (`… with anc[lo,hi):` + indented body) is
      --   unreadable here.  The flat form is what both readers can agree on — the same choice
      --   `merge` already made, and `loop_seam.qec:38` writes one.
      -- Per-factor axis, no `commonAxis`: matches `File.targetAt` exactly.  Two readers that
      --   disagree about one text is a defect in itself.
      -- `k` is deliberately not checked here — this reader's own header states that a merged
      --   block's `k` and `d` are the author's claim, and `File.obMergedK` owns the rule.  Stating
      --   it in a second home would let a width-blind `k` disagree with physics in one place and
      --   not the other.
      -- `mergeBatchHR` — the hypergraph gadget (main.tex:439).  Same node, same costs; the two
      --   forms differ only in which non-interference condition `File.lean` checks (C11′ logical
      --   disjointness vs C11 physical-support disjointness).
      -- This reader checks neither, and that is the point of writing it down: `Parser.parseProgram`
      --   runs no obligations at all, so a `qec_def`-bound constant carries the batch's shape and
      --   none of its conditions.  `File.parseQecFile` is the rail that checks.  What this
      --   production buys is that the two readers do not disagree about a text — without it,
      --   `File.lean` would accept `mergeBatchHR` and this reader would answer `unknown statement`,
      --   a defect in itself regardless of which one checks more.
      else if (l.splitOn " = mergeBatchHR ").length == 2 then
        match l.splitOn " with " with
        | [lhs, ancS] =>
          match lhs.splitOn " = mergeBatchHR " with
          | [decl, tgtsS] =>
            match (decl.trimAscii.copy.splitOn " ").filter (fun x => !x.trimAscii.copy.isEmpty) with
            | [ty, nm] =>
              match (tgtsS.splitOn " & ").mapM parseFactors, parseAncRange ancS with
              | some tgts, some ar =>
                if tgts.isEmpty || tgts.any List.isEmpty then
                  throw s!"line {ln}: a `mergeBatchHR` target measures nothing"
                else if !(allocd.contains ar) then
                  throw s!"line {ln}: `with anc[{ar.lo},{ar.hi})` names ancillas that were never `alloc`ed"
                else
                  let addrs := (tgts.flatMap id).map Prod.snd
                  match mergedTyP tys ty, mergeBatchAt D tgts with
                  | .error e, _ => throw s!"line {ln}: {e}"
                  | _, none => throw s!"line {ln}: address out of range"
                  | .ok (_, mn, _), some st =>
                    -- Sum over distinct patches, not operands — the same rule `merge` follows,
                    --   and it must be, because a batch may name two logicals of one block.
                    let patches := (addrs.map (fun a => (a.family, a.block))).eraseDups
                    let opCodes := patches.filterMap (fun (f, b) => QecDecl.codeOf D ⟨f, b, 0⟩)
                    let dataSum := (opCodes.map CSSCode.n).foldl (· + ·) 0
                    let checkSum := (opCodes.map checkCount).foldl (· + ·) 0
                    if mn != dataSum then
                      throw s!"line {ln}: merged block declared n = {mn} but its operands hold {dataSum} data qubits — a merge preserves data"
                    else
                      stmts := stmts ++ [st]
                      openMerge := some (nm.trimAscii.copy, addrs, checkSum)
              | _, _ => throw s!"line {ln}: expected `<factors> & <factors> with anc[lo,hi)`"
            | _ => throw s!"line {ln}: expected `<code[[n,k,d]]> <name> = mergeBatchHR ...`"
          | _ => throw s!"line {ln}: expected `<code[[n,k,d]]> <name> = mergeBatchHR ...`"
        | _ => throw s!"line {ln}: expected `... with anc[lo,hi)`"
      else if (l.splitOn " = mergeBatch ").length == 2 then
        match l.splitOn " with " with
        | [lhs, ancS] =>
          match lhs.splitOn " = mergeBatch " with
          | [decl, tgtsS] =>
            match (decl.trimAscii.copy.splitOn " ").filter (fun x => !x.trimAscii.copy.isEmpty) with
            | [ty, nm] =>
              match (tgtsS.splitOn " & ").mapM parseFactors, parseAncRange ancS with
              | some tgts, some ar =>
                if tgts.isEmpty || tgts.any List.isEmpty then
                  throw s!"line {ln}: a `mergeBatch` target measures nothing"
                else if !(allocd.contains ar) then
                  throw s!"line {ln}: `with anc[{ar.lo},{ar.hi})` names ancillas that were never `alloc`ed"
                else
                  let addrs := (tgts.flatMap id).map Prod.snd
                  match mergedTyP tys ty, mergeBatchAt D tgts with
                  | .error e, _ => throw s!"line {ln}: {e}"
                  | _, none => throw s!"line {ln}: address out of range"
                  | .ok (_, mn, _), some st =>
                    -- Sum over distinct patches, not operands — the same rule `merge` follows,
                    --   and it must be, because a batch may name two logicals of one block.
                    let patches := (addrs.map (fun a => (a.family, a.block))).eraseDups
                    let opCodes := patches.filterMap (fun (f, b) => QecDecl.codeOf D ⟨f, b, 0⟩)
                    let dataSum := (opCodes.map CSSCode.n).foldl (· + ·) 0
                    let checkSum := (opCodes.map checkCount).foldl (· + ·) 0
                    if mn != dataSum then
                      throw s!"line {ln}: merged block declared n = {mn} but its operands hold {dataSum} data qubits — a merge preserves data"
                    else
                      stmts := stmts ++ [st]
                      openMerge := some (nm.trimAscii.copy, addrs, checkSum)
              | _, _ => throw s!"line {ln}: expected `<factors> & <factors> with anc[lo,hi)`"
            | _ => throw s!"line {ln}: expected `<code[[n,k,d]]> <name> = mergeBatch ...`"
          | _ => throw s!"line {ln}: expected `<code[[n,k,d]]> <name> = mergeBatch ...`"
        | _ => throw s!"line {ln}: expected `... with anc[lo,hi)`"
      else if (l.splitOn " = merge ").length == 2 then
        match l.splitOn " = merge " with
        | [decl, rhs] =>
          match (decl.trimAscii.copy.splitOn " ").filter (fun x => !x.trimAscii.copy.isEmpty) with
          | [ty, nm] =>
            match rhs.splitOn " with " with
            | [fs, ancS] =>
              match parseFactors fs >>= commonAxis, parseAncRange ancS with
              | some (ax, as), some ar =>
                if as.length < 2 then
                  throw s!"line {ln}: `merge` needs TWO OR MORE logical qubits; got {as.length}"
                else if !(allocd.contains ar) then
                  throw s!"line {ln}: `with anc[{ar.lo},{ar.hi})` names ancillas that were never `alloc`ed"
                else match mergedTyP tys ty, mergeAt D ax as with
                  | .error e, _ => throw s!"line {ln}: {e}"
                  | _, none => throw s!"line {ln}: address out of range"
                  | .ok (_, mn, _), some st =>
                    -- Sum over distinct patches, not operands.  An intra-block merge joins two
                    -- logical qubits of one block: the data qubits are counted once, because
                    -- merging two logicals inside a block adds no data.  Summing per operand
                    -- double-counted it, and the `n` check above is what caught that.
                    let patches := (as.map (fun a => (a.family, a.block))).eraseDups
                    let opCodes := patches.filterMap (fun (f, b) => QecDecl.codeOf D ⟨f, b, 0⟩)
                    let dataSum := (opCodes.map CSSCode.n).foldl (· + ·) 0
                    let checkSum := (opCodes.map checkCount).foldl (· + ·) 0
                    if mn != dataSum then
                      throw s!"line {ln}: merged block declared n = {mn} but its operands hold {dataSum} data qubits — a merge preserves data"
                    else
                      stmts := stmts ++ [st]
                      openMerge := some (nm.trimAscii.copy, as, checkSum)
              | _, _ => throw s!"line {ln}: expected `<factors> with anc[lo,hi)`"
            | _ => throw s!"line {ln}: expected `... with anc[lo,hi)`"
          | _ => throw s!"line {ln}: expected `<code[[n,k,d]]> <name> = merge ...`"
        | _ => throw s!"line {ln}: expected `<code[[n,k,d]]> <name> = merge ...`"
      -- A `resource` line is skipped here because another reader owns it.
      --   `QParamSpecQEC.Spec.parseResource` reads the same file for it, exactly as the `.prog`
      --   rail splits `define`/`assumes` between two readers.  Skipped is not dropped: the
      --   spec layer refuses a file whose declared cost disagrees with the compiled one, and
      --   `resourceKeysPresent` refuses to call a file that declares nothing evidence.
      else if l.startsWith "resource" then pure ()
      else throw s!"line {ln}: unknown statement `{l}`"
    else throw s!"line {ln}: text before any section header"
  if fams.isEmpty then throw "no `codes:` section — a .qec file must declare its code blocks"
  match hdr with
  | none => throw "no `program[q:…, c:…, anc:…]:` header"
  | some h =>
    let qDecl := (fams.map (fun f => f.count * f.k)).foldl (· + ·) 0
    if h.logical != qDecl then
      throw s!"header says q: {h.logical} but `codes:` declares {qDecl} logical qubits"
    else if h.cbits != cbitsHigh then
      throw s!"header says c: {h.cbits} but the body writes syndrome up to bit {cbitsHigh}"
    else if h.anc != ancTotal then
      throw s!"header says anc: {h.anc} but the body allocates {ancTotal} ancilla qubits"
    else return (⟨fams⟩, stmts, rngs, h)

end FormalRV.QParamQEC.Parser
