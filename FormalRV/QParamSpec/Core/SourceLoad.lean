import FormalRV.QParamSpec.Core.ProgramSource

/-!
# Program path resolution and source loading

This module turns a `.prog` path into the string a parser sees, for both the program rail
(`prog_def`, `prog_env` and `spec_def` over `Parser.lean`) and the spec rail (`qparmspec_def` over
`QParamParser.lean`). `resolveProgPath` resolves a path, `expandUses` expands `use` inclusions, and
`loadProg` combines them. It depends only on `IO` and `String`, so `use` means the same on both
rails.
-/

namespace FormalRV.QParamSpec.Core.SourceLoad

/-- **Resolve a `.prog` path — repo root first, `FormalRV/Examples/` second.**

**This function is what lets a `.prog` file live anywhere.**  A reader that opened a fixed prefix
`dir ++ p` unconditionally would make a `.prog` beside the algorithm it describes, at
`FormalRV/Shor/Program/…` or `FormalRV/Audit/…`, unnameable by construction.

Order is repo-root-first so a caller writes the honest path it can see in the file tree (as in
`prog_def dj from "FormalRV/Examples/DJ/DJLegacy.prog"`); the `FormalRV/Examples/` fallback
resolves a path relative to the example suite.

**A miss names both candidates.**  Falling back silently would report "file not found" against
whichever path was tried last, which is how a typo becomes a mystery — and how a binding that reads
nothing looks like a binding that read something. -/
def resolveProgPath (p : String) : IO System.FilePath := do
  let direct : System.FilePath := p
  if ← direct.pathExists then return direct
  -- The fallback is the example suite, `FormalRV/Examples/<Name>/`.
  let alt : System.FilePath := "FormalRV/Examples/" ++ p
  if ← alt.pathExists then return alt
  throw <| IO.userError s!"no such `.prog` file: tried `{p}` and `FormalRV/Examples/{p}`, both relative to \
    the repo root (the CWD `lake` runs in).  Give a repo-root-relative path."

/-- `use <file>` — the cross-file production of `GRAMMAR.md`:

    use <file>                     at the top of a file, before any declaration

> `use` makes another file's `define`s and gadgets visible. **A name declared in two files in scope
> is an error**, not a shadowing.

This expands each `use` line into the named file's text.  An unresolved name parses as `.app`, and
`SExpr.evalF`'s `.app` arm returns `0` for a name it cannot find, so an inert `use` would make a
block that relies on an imported `define` (as `DJ.prog` takes `popCountBelow` from
`use primer.prog`) mean a different number silently.

Textual inclusion also lets a spec live in its own file.  `parseSpecFile` needs three things out
of the text handed to it — the `params`/`amps` header, the `define` table, and, through
`parseQWidth`, the unit's `program[q: …]` / `gadget X[q: …]` declaration line, which fixes the
record base.  A spec split into its own file has none of the three, and `parseQWidth`'s failure is
silent (`Option` ⇒ `qWidth = none` ⇒ record base 0, i.e. the data band).  Inclusion supplies all
three at once, so neither parser changes.

Paths resolve relative to the using file's directory first, then the repo root; the corpus writes
the bare `use primer.prog` from inside `FormalRV/QParamSpec/QParam/`.  A cycle or a runaway chain
is refused, never silently truncated. -/
partial def expandUses (fuel : Nat) (seen : List String) (p : String) : IO String := do
  if fuel == 0 then
    throw <| IO.userError s!"`use` chain too deep at `{p}` — cycle, or more than 8 files deep"
  if seen.contains p then
    throw <| IO.userError
      s!"`use` cycle: `{p}` is already in scope via {String.intercalate " → " seen.reverse}"
  let src ← FormalRV.ProgramSource.readText p
  -- the using file's directory, with its trailing separator, or "" when `p` has no directory part
  let cs := p.toList
  let dir : String :=
    (String.ofList (cs.take (cs.length -
      (cs.reverse.takeWhile (fun c => c != '/' && c != '\\')).length)))
  let lines := src.splitOn "\n"
  let isUse (l : String) : Bool := l.trimAscii.copy.startsWith "use "
  let targets := (lines.filter isUse).map
    (fun l => (String.ofList (l.trimAscii.copy.toList.drop 4)).trimAscii.copy)
  let mut acc : String := ""
  for t in targets do
    -- sibling-relative first (what the corpus writes), then repo-root-relative
    let sib := dir ++ t
    let sibOk ← System.FilePath.pathExists (System.FilePath.mk sib)
    let rootOk ← System.FilePath.pathExists (System.FilePath.mk t)
    let tgt : String := if sibOk then sib else t
    if !sibOk && !rootOk then
      throw <| IO.userError s!"`use {t}` in `{p}`: no such file — tried `{sib}` and `{t}`"
    acc := acc ++ (← expandUses (fuel - 1) (p :: seen) tgt) ++ "\n"
  -- **Headers merge; bodies concatenate.  A flat `acc ++ body` is wrong.**
  -- `parseFile` pass 1 reads the header (`params`/`arrays`/`define`/`amps`/`map`) and stops at
  -- the first `gadget`/`program` line.  Splicing the used file whole put its gadgets ahead of the
  -- using file's own `params`, so `DJ.prog` reported `got: params  n, a` — its header had
  -- landed in the body.  ⇒ every file's header is hoisted above every file's body.
  let mine := lines.filter (fun l => !isUse l)
  let isBodyHead (l : String) : Bool :=
    -- `spec ` is a body start too.  A pure specification file (`DJLegacy.spec`) has no `gadget`
    --   and no `program`; without this its blocks were classed as header and hoisted above the
    --   used file's gadgets, where `parseFile` pass 1 meets them and refuses them as
    --   header-position specs.  Splitting the suite into `.prog` + `.spec` is precisely the
    --   shape that exposes it.
    (l.trimAsciiStart.copy.startsWith "gadget ") || (l.trimAsciiStart.copy.startsWith "program")
      || (l.trimAsciiStart.copy.startsWith "spec ")
  let splitFile (ls : List String) : List String × List String :=
    match ls.findIdx? isBodyHead with
    | some k => (ls.take k, ls.drop k)
    | none   => (ls, [])
  let (usedHdr, usedBody) := splitFile (acc.splitOn "\n")
  let (myHdr, myBody)     := splitFile mine
  return String.intercalate "\n" (usedHdr ++ myHdr ++ usedBody ++ myBody)

/-- **The one entry point both rails call.**  Resolve the path, then follow every `use`.
    A reader that opens a `.prog` any other way is a second rail. -/
def loadProg (p : String) : IO String := do
  let path ← resolveProgPath p
  expandUses 8 [] path.toString

end FormalRV.QParamSpec.Core.SourceLoad
