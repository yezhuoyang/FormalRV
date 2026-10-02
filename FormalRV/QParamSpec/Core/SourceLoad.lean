import FormalRV.QParamSpec.Core.ProgramSource
/-
  FormalRV.QParamSpec.Core.SourceLoad — ★★★★★ **PATH → SOURCE TEXT. ONE HOME, BOTH RAILS.**

  Everything that turns a `.prog` PATH into the STRING a parser sees lives here, and nowhere else.
  Two readers need it and they are on opposite rails:

    * the PROGRAM rail — `FromProg.lean`'s `prog_def` / `prog_env` / `spec_def`, over `Parser.lean`
    * the SPEC rail    — `QParamFromProg.lean`'s `qparmspec_def` / `qparmspec_defs`, over
                         `QParamParser.lean`

  ⚠ **WHY A SHARED MODULE AND NOT AN IMPORT BETWEEN THE TWO.**  Either rail could have imported the
  other, and both directions are wrong: the spec rail would drag in the whole program parser, or the
  program rail would depend on the spec grammar it predates.  This module depends on NOTHING but
  `IO` and `String`, so it couples nothing.  It is also the only way `use` can mean the same thing
  on both rails — two implementations of file inclusion would be exactly the second rail the
  one-home rule forbids.

  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace FormalRV.QParamSpec.Core.SourceLoad

/-- ★★★★★ **RESOLVE A `.prog` PATH — REPO ROOT FIRST, `Exercise/` SECOND.**

⚠⚠ **THIS FUNCTION IS WHAT LETS A `.prog` FILE LIVE ANYWHERE.**  The three readers in
`FromProg.lean` opened `"Exercise/" ++ p` UNCONDITIONALLY.  That single hardcoded prefix — not a
layering rule, not an import restriction, not the grammar — is the reason every source-bound program
in this tree sat under `Exercise/programs/`: a `.prog` beside the algorithm it describes, at
`FormalRV/Shor/Program/…` or `FormalRV/Audit/…`, was **unnameable by construction**.

Order is REPO-ROOT-FIRST so a new caller writes the honest path it can see in the file tree; the
`Exercise/` fallback keeps the five shipped call sites (`prog_def dj from "FormalRV/Examples/DJ/DJLegacy.prog"`)
working with no edit.

⚠ **A MISS NAMES BOTH CANDIDATES.**  Falling back silently would report "file not found" against
whichever path was tried last, which is how a typo becomes a mystery — and how a binding that reads
nothing looks like a binding that read something. -/
def resolveProgPath (p : String) : IO System.FilePath := do
  let direct : System.FilePath := p
  if ← direct.pathExists then return direct
  -- ⚠ THE FALLBACK USED TO BE `"Exercise/" ++ p`.  That suite now lives under
  --   `FormalRV/Examples/<Name>/`, so the old prefix resolves to nothing.
  let alt : System.FilePath := "FormalRV/Examples/" ++ p
  if ← alt.pathExists then return alt
  throw <| IO.userError s!"no such `.prog` file: tried `{p}` and `FormalRV/Examples/{p}`, both relative to \
    the repo root (the CWD `lake` runs in).  Give a repo-root-relative path."

/-- ★★★★★ **`use <file>` — `GRAMMAR.md`'s CROSS-FILE PRODUCTION, IMPLEMENTED.**

The grammar has ruled on this since 2026-08-19:

    use <file>                     at the top of a file, before any declaration

> `use` makes another file's `define`s and gadgets visible. **A name declared in two files in scope
> is an error**, not a shadowing.

⚠⚠ **IT WAS NEVER IMPLEMENTED.**  The keyword sits in `QParamParser.logicalLines`' terminator list,
so a `use` line correctly ENDED a wrapped `define` — and nothing anywhere ever opened the file it
names.  A `use` line was read as a NO-OP, silently.

★★ **AND IT WAS ALREADY COSTING THE CORPUS A SILENT FALSE NUMBER.**  `FormalRV/Examples/DJ/DJLegacy.prog`
records the damage in its own margin: `FormalRV/QParamSpec/QParam/DJ.prog` opens with
`use primer.prog` and takes `popCountBelow` from there, so with `use` inert that block MEANT
`clifford: 3*n + 2 + 0` and `depth: 4` — an undeclared name parses as `.app`, and `SExpr.evalF`'s
`.app` arm returns `0` for a name it cannot find.  DJ's shipped file had to INLINE the two functions
to avoid importing that vacuity.  Measured after implementing it: `DJ.prog` goes from **1** define
in scope to **7**, and `popCountBelow` resolves.

★★★ **AND IT IS WHAT LETS A SPEC LIVE IN ITS OWN FILE.**  `parseSpecFile` needs exactly three things
out of the text handed to it — the `params`/`amps` header, the `define` table, and, through
`parseQWidth`, the unit's `program[q: …]` / `gadget X[q: …]` DECLARATION LINE, which fixes the
record base.  A spec split into its own file has none of the three, and `parseQWidth`'s failure is
SILENT (`Option` ⇒ `qWidth = none` ⇒ record base 0, i.e. the DATA band).  Textual inclusion supplies
all three at once, which is why the split needs no change to either parser.

⚠ **PATHS RESOLVE RELATIVE TO THE USING FILE'S DIRECTORY FIRST**, then the repo root.  The corpus
writes the bare `use primer.prog` from inside `FormalRV/QParamSpec/QParam/`, which is the
convention every include system uses and the only one under which the corpus means what it says.
⚠ A cycle or a runaway chain is REFUSED, never silently truncated — a truncated include is exactly
the silent under-read this function exists to end. -/
partial def expandUses (fuel : Nat) (seen : List String) (p : String) : IO String := do
  if fuel == 0 then
    throw <| IO.userError s!"`use` chain too deep at `{p}` — cycle, or more than 8 files deep"
  if seen.contains p then
    throw <| IO.userError
      s!"`use` cycle: `{p}` is already in scope via {String.intercalate " → " seen.reverse}"
  let src ← FormalRV.ProgramSource.readText p
  -- the using file's directory, WITH its trailing separator, or "" when `p` has no directory part
  let cs := p.toList
  let dir : String :=
    (cs.take (cs.length - (cs.reverse.takeWhile (fun c => c != '/' && c != '\\')).length)).asString
  let lines := src.splitOn "\n"
  let isUse (l : String) : Bool := l.trim.startsWith "use "
  let targets := (lines.filter isUse).map (fun l => ((l.trim.toList.drop 4).asString).trim)
  let mut acc : String := ""
  for t in targets do
    -- sibling-relative FIRST (what the corpus writes), then repo-root-relative
    let sib := dir ++ t
    let sibOk ← System.FilePath.pathExists (System.FilePath.mk sib)
    let rootOk ← System.FilePath.pathExists (System.FilePath.mk t)
    let tgt : String := if sibOk then sib else t
    if !sibOk && !rootOk then
      throw <| IO.userError s!"`use {t}` in `{p}`: no such file — tried `{sib}` and `{t}`"
    acc := acc ++ (← expandUses (fuel - 1) (p :: seen) tgt) ++ "\n"
  -- ⚠⚠ **HEADERS MERGE; BODIES CONCATENATE.  A FLAT `acc ++ body` IS WRONG.**
  -- `parseFile` pass 1 reads the header (`params`/`arrays`/`define`/`amps`/`map`) and STOPS at
  -- the first `gadget`/`program` line.  Splicing the used file WHOLE put its gadgets ahead of the
  -- using file's own `params`, so `DJ.prog` reported `got: params  n, a` — its header had
  -- landed in the body.  ⇒ every file's header is hoisted above every file's body.
  let mine := lines.filter (fun l => !isUse l)
  let isBodyHead (l : String) : Bool :=
    -- ⚠ `spec ` IS A BODY START TOO.  A pure SPECIFICATION file (`DJLegacy.spec`) has no `gadget`
    --   and no `program`; without this its blocks were classed as HEADER and hoisted ABOVE the
    --   used file's gadgets, where `parseFile` pass 1 meets them and refuses them as
    --   header-position specs.  Splitting the suite into `.prog` + `.spec` is precisely the
    --   shape that exposes it.
    (l.trimLeft.startsWith "gadget ") || (l.trimLeft.startsWith "program")
      || (l.trimLeft.startsWith "spec ")
  let splitFile (ls : List String) : List String × List String :=
    match ls.findIdx? isBodyHead with
    | some k => (ls.take k, ls.drop k)
    | none   => (ls, [])
  let (usedHdr, usedBody) := splitFile (acc.splitOn "\n")
  let (myHdr, myBody)     := splitFile mine
  return String.intercalate "\n" (usedHdr ++ myHdr ++ usedBody ++ myBody)

/-- ★ **THE ONE ENTRY POINT BOTH RAILS CALL.**  Resolve the path, then follow every `use`.
    A reader that opens a `.prog` any other way is a second rail. -/
def loadProg (p : String) : IO String := do
  let path ← resolveProgPath p
  expandUses 8 [] path.toString

end FormalRV.QParamSpec.Core.SourceLoad
