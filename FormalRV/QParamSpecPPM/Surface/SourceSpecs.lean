import FormalRV.QParamSpec.Parser

/-!
# Spec clauses of a `.qppm` taken from its `.prog`

This module extracts the spec clauses a `.qppm` artifact inherits unchanged from the `.prog` it was
compiled from: `specBlocksOf` slices the spec blocks, dropping the `resource` line and its
continuations, blank lines and comments, and `headerTablesOf` carries the source header's tables as
text, including wrapped `define` bodies. It also resolves the files of a corpus unit (`unitDir`,
`srcOf`, `dstOf`, `qecOf`, `sysprogOf`, `corpusUnits`) and the IO resolvers `resolveProg` and
`resolveQppm`.
-/

namespace FormalRV.QParamSpecPPM.SourceSpecs

/-- The source `.prog`'s spec blocks, by unit, as text.

Why text and not `parseSpecBlock`.  The clauses are transferred unchanged, so re-parsing them
into `Assertion` only to print them back would need an `Assertion` printer that agrees with the
reader exactly -- a round-trip this corpus has already been bitten by nine times.  Reading the
lines out and writing the same lines cannot disagree with itself. -/
def specBlocksOf (src : String) : List (String × List String) := Id.run do
  -- CRLF-TOLERANT: a corpus file has been committed with CRLF before, and a stray carriage
  --   return would then ride into every emitted spec line.
  let ls := (src.splitOn "\n").map (fun l => l.replace "\r" "")
  let mut out : List (String × List String) := []
  let mut cur : Option String := none
  let mut acc : List String := []
  let mut inRes := false
  for l in ls do
    let tl := l.trimAscii.copy
    -- Whitespace and comments do not close a live spec (or its multiline resource field).
    -- In particular, an empty line has no indentation but is not the next top-level block.
    if tl.isEmpty || tl.startsWith "#" then continue
    if l.startsWith "spec " && tl.endsWith ":" then
      if let some u := cur then out := out ++ [(u, acc)]
      cur := some ((tl.drop 5).toString.dropEnd 1).copy.trimAscii.copy
      acc := []; inRes := false
    else if l.startsWith " " then
      if cur.isSome then
        -- the `.prog` `resource` line spans several lines; skip it and its continuations.
        --   It prices a circuit (`toffoli`, `t`, `depth`) and has no meaning at PPM.
        if tl.startsWith "resource" then
          inRes := !tl.endsWith "}"
        else if inRes then
          if tl.endsWith "}" then inRes := false
        -- A `#` comment must not ride into the artifact.  `Render.lean`'s directive is that a
        --   `.qppm` carries no comments — it is read as a program — and the reader enforces that
        --   by stripping `#` to end-of-line.  Ten commentary lines were being copied verbatim out
        --   of `Gidney2025.prog`'s spec blocks, and the reader then deleted them: the one file
        --   in the corpus that still would not round-trip after the reader was fixed.
        else if !tl.isEmpty && !tl.startsWith "#" then acc := acc ++ ["  " ++ tl]
    else
      if let some u := cur then out := out ++ [(u, acc)]
      cur := none; acc := []; inRes := false
  if let some u := cur then out := out ++ [(u, acc)]
  return out

/-- **The `amps` line and the `define` table, as text — the other half of what a spec means.**

Without these the transferred clauses are vacuous, and silently so.  `specBlocksOf` moves the
clause text across unchanged, which is necessary and is not sufficient: a clause is a term over a
`define` table, and `SExpr.evalF`'s `.app` arm is `| none => 0` while `parseAtom` emits `.app f ps`
for any name, declared or not.  So a `.qppm` carrying `ensures {{ Σ x . l1Update(…)(x) * … }}` and
no table for `l1Update` states that the gadget produces the zero vector — with no error, no warning,
and every text gate still byte-green.

Measured before the table was carried: 65 of 126 transferred triples had at least one unresolved
name, including all 8 of `Grover`'s.

Verbatim text, for `specBlocksOf`'s own reason: folding the table here and re-printing it would
need a `Defn` printer agreeing with the reader exactly — the round-trip this corpus has been bitten
by nine times.  Lines out, same lines in.  The reader folds them.

A `define` body may wrap.  `Grover.prog`'s `grvAmp` and five lines of `MeasAdder.prog`
continue onto an indented next line; taking only the `define` line would truncate the body into a
different, well-formed expression.  Continuations are collected until the first unindented line. -/
def headerTablesOf (src : String) : List String × List String := Id.run do
  let ls := (src.splitOn "\n").map (fun l => l.replace "\r" "")
  let mut amps : List String := []
  let mut defs : List String := []
  let mut inDef := false
  for l in ls do
    -- A `#` comment must not ride into the artifact — `Render.lean`'s directive is that a `.qppm`
    --   carries none, and the reader enforces it by stripping `#` to end of line.
    let noc := (l.splitOn "#").headD l
    let tl := noc.trimAscii.copy
    if noc.startsWith "amps" then
      inDef := false
      amps := amps ++ (((noc.drop 4).toString.splitOn ",").map (·.trimAscii.copy)).filter
                        (fun x => !x.isEmpty)
    else if noc.startsWith "define" then
      inDef := true
      defs := defs ++ [tl]
    else if inDef && noc.startsWith " " && !tl.isEmpty then
      defs := defs ++ ["  " ++ tl]
    else if !tl.isEmpty then
      inDef := false
  return (amps.eraseDups, defs)

/-- **The `Examples/` subject folder — the one place that knows where an example lives.**

Every example lives in its own folder under `FormalRV/Examples/`.  This file's header states why a
wrong path matters: *"a stale entry does not fail loudly — it reads as a missing source, which the
emitter reports and skips, so the artifact silently keeps its old contents."*  The OCaml port of
this table is `compiler/lib/prog_to_qppm/progc.ml`.

`srcOf` and `dstOf` are both derived from this function, so they stay duals: adding an example is
one line here, and the two cannot be edited apart. -/
def subjectOf (nm : String) : String :=
  -- an exercise `ex_X` lives in subject `X` — `DJLegacy` compiles
  -- `FormalRV/Examples/DJ/DJLegacy.prog`
  if nm.endsWith "Legacy" then (nm.dropEnd 6).toString
  else if nm == "primer" then "Primer"
  else if nm == "DJ" then "DJ"
  else if nm == "Grover" then "Grover"
  else if nm == "MeasAdder" then "MeasAdder"
  else if nm == "Lookup" then "Lookup"
  else if nm == "Shor" then "Shor"
  else if nm == "cuccaro" then "Cuccaro"
  else if nm == "gidney" then "Gidney"
  else if nm == "modmult" then "ModMult"
  else if nm == "Pauli" then "Pauli"
  else if nm == "PauliSeq" then "PauliSeq"
  else if nm == "PauliLoop" then "PauliLoop"
  else if nm == "PauliCond" then "PauliCond"
  else if nm == "PauliCall" then "PauliCall"
  -- the three papers are a separate lane under `Audit/<Paper>/`
  else if nm == "GE2021" then "GidneyEkera2021"
  else if nm == "Gidney2025" then "Gidney2025"
  else if nm == "CainXu2026" then "CainXu2026"
  else nm

/-- The three paper units live under `FormalRV/Audit/<Paper>/` beside the proofs that audit them.
`Examples/README.md`: *"`FormalRV/Audit/` is a separate lane and is not part of this tree."* -/
def isPaper (nm : String) : Bool :=
  nm == "GE2021" || nm == "Gidney2025" || nm == "CainXu2026"

/-- The directory every derived artifact of `nm` is written to. -/
def unitDir (nm : String) : String :=
  if isPaper nm then s!"FormalRV/Audit/{subjectOf nm}" else s!"FormalRV/Examples/{subjectOf nm}"

/-- Where each program lives.  The corpus is not one directory: the arithmetic libraries sit
beside the code they belong to, each example's programs sit in `FormalRV/Examples/<Subject>/`, and
the three papers' programs sit in `FormalRV/Audit/<Paper>/` beside the proofs that audit them.
The routing goes through `subjectOf` above.  A stale entry here does not fail loudly — it reads as
a missing source, which the emitter reports and skips, so the artifact silently keeps its old
contents. -/
def srcOf (nm : String) : String :=
  if nm == "cuccaro" then "FormalRV/Arithmetic/Cuccaro/cuccaro.prog"
  else if nm == "gidney" then "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog"
  else if nm == "MeasAdder" then "FormalRV/Examples/MeasAdder/MeasAdder.prog"
  else if nm == "GE2021" then "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  else if nm == "Gidney2025" then "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  else if nm == "CainXu2026" then "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  else if nm == "Shor" then "FormalRV/Examples/Shor/Shor.prog"
  else if nm == "modmult" then "FormalRV/Arithmetic/ModMult/modmult.prog"
  -- An exercise lives in `FormalRV/Examples/<Name>/` with everything else belonging to that
  --   example.
  else if nm.endsWith "Legacy" then s!"FormalRV/Examples/{subjectOf nm}/{nm}.prog"
  -- The three papers — under `Audit/<Paper>/`, not under the corpus.
  else if nm == "GE2021" then "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  else if nm == "Gidney2025" then "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  else if nm == "CainXu2026" then "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  else s!"FormalRV/Examples/{subjectOf nm}/{nm}.prog"

/-- **Where each artifact is written — the dual of the source lookup, and it must stay its dual.**

The paper artifacts live under `FormalRV/Audit/<Paper>/`, and the emitter writes each compiled
artifact next to its source through this function rather than a hardcoded directory, so no stale
`.qppm` is left beside a fresh source.  A `.qppm` is derived, so a stale one is not obviously wrong
— it parses, it renders, `CheckQppmSpecs` accepts it — and only a comparison against the source
catches it.

Keyed on the same names as `srcOf`; a program added to one is added to both. -/
def dstOf (nm : String) : String := s!"{unitDir nm}/{nm}.qppm"

/-- Where the `.qec` lowering of a unit is written, by the same convention as `dstOf`.  The OCaml
driver's `lower` subcommand writes through the same convention. -/
def qecOf (nm : String) : String := s!"{unitDir nm}/{nm}.qec"

/-- The physical system listing compiled from `qecOf nm`. -/
def sysprogOf (nm : String) : String := s!"{unitDir nm}/{nm}.sysprog"

/-! ## The io resolvers

`resolveProg` / `resolveQppm` are used by the check scripts (`scripts/lean_checks/`).  They are
thin wrappers over `srcOf`/`dstOf`: the location table stays in one place, and a resolver that
searched instead of consulting it would be a second, drifting copy. -/

/-- **The corpus — one list, and every producer and checker reads it.**

A hand-written list per check script cannot answer "is every artifact checked?": the units it
omits are exactly the ones nothing looks at, and an omission is invisible because the report only
counts the units it was given.  So every producer and checker reads this list, and adding a
program to `srcOf`/`dstOf` adds it to every gate.

A checker may deliberately cover a subset, but it says so by filtering this list, not by retyping a
shorter one, so the omission is visible as a filter rather than as an absence. -/
def corpusUnits : List String :=
  [ "primer", "DJ", "Grover", "MeasAdder", "Lookup", "Shor"
  , "GE2021", "Gidney2025", "CainXu2026"
  , "cuccaro", "gidney", "modmult"
  , "DJLegacy", "GroverLegacy", "LookupLegacy", "MeasAdderLegacy", "ShorLegacy"
  , "Pauli", "PauliSeq", "PauliLoop", "PauliCond", "PauliCall" ]

/-- The `.prog` behind an artifact name, as a path that exists.  Names both candidates on a miss:
a silent fallback is how a stale binding looks like a fresh one.

Returns `String`, not `System.FilePath`.  Half the callers feed it to
`SourceLoad.loadProg : String → IO String` (which resolves `use` lines) and half to
`IO.FS.readFile`; `String` serves both, because `FilePath` coerces from it and not to it. -/
def resolveProg (nm : String) : IO String := do
  let p : System.FilePath := srcOf nm
  if ← p.pathExists then return srcOf nm
  throw <| IO.userError s!"no `.prog` for `{nm}`: `srcOf` says `{srcOf nm}`, which does not exist \
(relative to the repo root, the CWD `lake` runs in).  Add `{nm}` to BOTH `srcOf` and `dstOf`."

/-- The compiled `.qppm` for an artifact name.  Consults `dstOf`, the same table the emitter
writes through, so a probe can never read a different file from the one that was produced. -/
def resolveQppm (nm : String) : IO String := do
  let p : System.FilePath := dstOf nm
  if ← p.pathExists then return dstOf nm
  throw <| IO.userError s!"no `.qppm` for `{nm}`: `dstOf` says `{dstOf nm}`, which does not exist \
(relative to the repo root, the CWD `lake` runs in).  Add `{nm}` to BOTH `srcOf` and `dstOf`."

end FormalRV.QParamSpecPPM.SourceSpecs
