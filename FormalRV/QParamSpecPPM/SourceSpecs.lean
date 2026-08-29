/-
  FormalRV.QParamSpecPPM.SourceSpecs
  ──────────────────────────────────
  **WHERE A `.qppm`'s SEMANTIC CLAUSES COME FROM — the `.prog` that was compiled.**

  ★★ THE PREMISE OF THE WHOLE PPM SPEC COLUMN IS THAT THE CLAUSES ARE INHERITED UNCHANGED.
  `Circ.toQParamPPMAST` compiles the SAME circuit, so the states a gadget assumes and ensures are not
  altered by lowering it; the PPM layer adds an ERROR TERM and nothing else.  That is why the
  emitter transfers `assumes`/`ensures`/`outcomes`/`requires` verbatim instead of re-deriving them,
  and it is the step every transport argument starts from.

  ⚠ IT IS ALSO A HAND-ROLLED LINE SLICER WITH FOUR SKIP RULES, AND IT HAD NEVER BEEN CHECKED.
  `specBlocksOf` drops the `resource` line and its continuations, drops blank lines, drops `#`
  comments, and re-indents to two spaces.  Any one of those can silently eat a clause — and then
  the `.qppm` states something the `.prog` does not, while every resource number still checks out.
  `scripts/CheckQppmClauseTransfer.lean` holds all 217 units to it.

  ★ THIS MODULE EXISTS SO THERE IS ONE COPY.  The emitter and the checker must slice the source the
  SAME way; two copies of a four-rule slicer is the duplication that makes a checker agree with a
  bug instead of catching it.
-/
import FormalRV.QParamSpec.Parser

namespace FormalRV.QParamSpecPPM.SourceSpecs

/-- ★★ THE SOURCE `.prog`'s SPEC BLOCKS, BY UNIT, AS TEXT.

⚠ WHY TEXT AND NOT `parseSpecBlock`.  The clauses are transferred UNCHANGED, so re-parsing them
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
    let tl := l.trim
    if l.startsWith "spec " && tl.endsWith ":" then
      if let some u := cur then out := out ++ [(u, acc)]
      cur := some ((tl.drop 5).toString.dropRight 1).trim
      acc := []; inRes := false
    else if l.startsWith " " then
      if cur.isSome then
        -- ⚠ the `.prog` `resource` line SPANS SEVERAL LINES; skip it and its continuations.
        --   It prices a CIRCUIT (`toffoli`, `t`, `depth`) and has no meaning at PPM.
        if tl.startsWith "resource" then
          inRes := !tl.endsWith "}"
        else if inRes then
          if tl.endsWith "}" then inRes := false
        -- ⚠⚠ A `#` COMMENT MUST NOT RIDE INTO THE ARTIFACT.  `Render.lean`'s directive is that a
        --   `.qppm` carries no comments — it is read as a PROGRAM — and the reader enforces that
        --   by STRIPPING `#` to end-of-line.  Ten commentary lines were being copied verbatim out
        --   of `70_Gidney2025.prog`'s spec blocks, and the reader then deleted them: the one file
        --   in the corpus that still would not round-trip after the reader was fixed.
        else if !tl.isEmpty && !tl.startsWith "#" then acc := acc ++ ["  " ++ tl]
    else
      if let some u := cur then out := out ++ [(u, acc)]
      cur := none; acc := []; inRes := false
  if let some u := cur then out := out ++ [(u, acc)]
  return out

/-- ★★★ **THE `amps` LINE AND THE `define` TABLE, AS TEXT — the other half of what a spec MEANS.**

⚠⚠ WITHOUT THESE THE TRANSFERRED CLAUSES ARE VACUOUS, AND SILENTLY SO.  `specBlocksOf` moves the
clause TEXT across unchanged, which is necessary and is not sufficient: a clause is a term over a
`define` table, and `SExpr.evalF`'s `.app` arm is `| none => 0` while `parseAtom` emits `.app f ps`
for ANY name, declared or not.  So a `.qppm` carrying `ensures {{ Σ x . l1Update(…)(x) * … }}` and
no table for `l1Update` states that the gadget produces the ZERO VECTOR — with no error, no warning,
and every TEXT gate still byte-green.

★ Measured before the table was carried: 65 of 126 transferred triples had at least one unresolved
name, including all 8 of `20_Grover`'s.

⚠ VERBATIM TEXT, for `specBlocksOf`'s own reason: folding the table here and re-printing it would
need a `Defn` printer agreeing with the reader exactly — the round-trip this corpus has been bitten
by nine times.  Lines out, same lines in.  The READER folds them.

⚠ A `define` BODY MAY WRAP.  `20_Grover.prog`'s `grvAmp` and five lines of `30_MeasAdder.prog`
continue onto an indented next line; taking only the `define` line would truncate the body into a
DIFFERENT, well-formed expression.  Continuations are collected until the first unindented line.

⚠ RESTORED 2026-08-24 — a git operation reverted it along with `QppmFile.amps`/`.defines`. -/
def headerTablesOf (src : String) : List String × List String := Id.run do
  let ls := (src.splitOn "\n").map (fun l => l.replace "\r" "")
  let mut amps : List String := []
  let mut defs : List String := []
  let mut inDef := false
  for l in ls do
    -- ⚠ A `#` COMMENT MUST NOT RIDE INTO THE ARTIFACT — `Render.lean`'s directive is that a `.qppm`
    --   carries none, and the reader enforces it by stripping `#` to end of line.
    let noc := (l.splitOn "#").headD l
    let tl := noc.trim
    if noc.startsWith "amps" then
      inDef := false
      amps := amps ++ (((noc.drop 4).toString.splitOn ",").map String.trim).filter
                        (fun x => !x.isEmpty)
    else if noc.startsWith "define" then
      inDef := true
      defs := defs ++ [tl]
    else if inDef && noc.startsWith " " && !tl.isEmpty then
      defs := defs ++ ["  " ++ tl]
    else if !tl.isEmpty then
      inDef := false
  return (amps.eraseDups, defs)

/-- ★ WHERE EACH PROGRAM LIVES.  The corpus is NOT one directory: the arithmetic libraries sit
beside the code they belong to, and `Exercise/` is a separate lineage.

⚠ THE CORPUS MOVED.  `FormalRV/QParamSpec/QParam/*.prog` became
`FormalRV/QParamSpec/Corpus/<Subject>/*.prog`.  The emitter kept pointing at the old directory and
wrote NOTHING — no error, just an empty run, because a missing source reads as empty text. -/
-- ⚠⚠⚠ **THE THREE PAPERS LEFT THE CORPUS — AND THIS ROUTING HAS NOW BEEN REVERTED THREE TIMES.**
--   On the owner's instruction the paper artifacts live beside the proofs that audit them:
--       FormalRV/Audit/GidneyEkera2021/60_GE2021.{prog,qppm}
--       FormalRV/Audit/Gidney2025/70_Gidney2025.{prog,qppm}
--       FormalRV/Audit/CainXu2026/80_CainXu2026.{prog,qppm}
--   The EXERCISES stay under `QParamSpec/Corpus/<Subject>/`.  ⚠ `srcOf` and `dstOf` are DUALS and
--   must be edited TOGETHER: restoring only `dstOf` (as happened at 19:54) leaves the emitter able
--   to WRITE to the right place but unable to READ, and it refuses every paper with
--   "no such `.prog` file".  Measured immediately after that partial restore.
-- ⚠⚠ **THE CORPUS HAS MOVED THREE TIMES AND THIS TABLE IS THE ONLY PLACE THAT KNOWS WHERE.**
--   `Arithmetic/Adder/` no longer exists (`371e7814` split it); `30_MeasAdder` left
--   `Corpus/MeasAdder/` (`eb23a442`); and the three PAPERS left the corpus entirely for
--   `Audit/<Paper>/`.  A stale entry here does not fail loudly — it reads as a missing source,
--   which the emitter reports and SKIPS, so the artifact silently keeps its old contents.
def srcOf (nm : String) : String :=
  if nm == "cuccaro" then "FormalRV/Arithmetic/Cuccaro/cuccaro.prog"
  else if nm == "gidney" then "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog"
  else if nm == "30_MeasAdder" then "FormalRV/Arithmetic/MeasuredAdder/30_MeasAdder.prog"
  else if nm == "60_GE2021" then "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  else if nm == "70_Gidney2025" then "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
  else if nm == "80_CainXu2026" then "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  else if nm == "modmult" then "FormalRV/Arithmetic/ModMult/modmult.prog"
  else if nm.startsWith "ex_" then s!"Exercise/programs/{nm.drop 3}.prog"
  -- ★ THE THREE PAPERS — under `Audit/<Paper>/`, not under the corpus.
  else if nm == "60_GE2021" then "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  else if nm == "70_Gidney2025" then "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
  else if nm == "80_CainXu2026" then "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  else
    let subject :=
      -- ★ the small Pauli-only test pairs — the fragment the EXACT meta theory carries end to end
      if nm.startsWith "90_" || nm.startsWith "91_" || nm.startsWith "92_"
         || nm.startsWith "93_" || nm.startsWith "94_" then "Small"
      else if nm == "01_primer" then "Primer"
      else if nm == "10_DJ" then "DJ"
      else if nm == "20_Grover" then "Grover"
      else if nm == "30_MeasAdder" then "MeasAdder"
      else if nm == "40_Lookup" then "Lookup"
      else if nm == "50_Shor" then "Shor"
      else "Lookup"
    s!"FormalRV/QParamSpec/Corpus/{subject}/{nm}.prog"

/-- ★★★ **WHERE EACH ARTIFACT IS WRITTEN — the dual of the source lookup, and it must stay its dual.**

⚠⚠ **THIS EXISTS BECAUSE THE FAILURE IT PREVENTS HAS NOW HAPPENED TWICE.**  The three PAPER
artifacts live under `FormalRV/Audit/<Paper>/`, not under `FormalRV/PPM/Examples/`.  The emitter
resolves its SOURCE correctly (via `resolveProg`) but its write site was a hardcoded
`FormalRV/PPM/Examples/{nm}.qppm`, so it read `60_GE2021.prog` from `Audit/` and wrote the
compiled artifact back to the OLD directory — leaving a STALE `.qppm` beside the fresh source.
Measured 2026-08-24: fresh files appeared at `PPM/Examples/` at 19:52 while the `Audit/` copies sat
at 18:08, and the stale ones still round-tripped and still passed every gate.

★ THAT IS THE WHOLE DANGER: a `.qppm` is DERIVED, so a stale one is not obviously wrong — it
parses, it renders, `CheckQppmSpecs` accepts it.  Only a comparison against the source catches it.

⚠ Keyed on the SAME names as `srcOf`.  **If you add a program, add it to BOTH.**  A previous
version of this function was removed by a concurrent session and the defect reappeared within the
hour. -/
def dstOf (nm : String) : String :=
  if nm == "60_GE2021" then "FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm"
  else if nm == "70_Gidney2025" then "FormalRV/Audit/Gidney2025/70_Gidney2025.qppm"
  else if nm == "80_CainXu2026" then "FormalRV/Audit/CainXu2026/80_CainXu2026.qppm"
  else s!"FormalRV/PPM/Examples/{nm}.qppm"

/-! ## THE IO RESOLVERS — ⚠ RESTORED 2026-08-25, SIX SCRIPTS WERE DEAD WITHOUT THEM

⚠⚠ **`resolveProg` / `resolveQppm` WERE REFERENCED BY SIX `scripts/*.lean` AND DEFINED NOWHERE.**
`git log -S` finds them arriving with `5f1838f6` in the scripts and never landing in any module —
so `CheckQppmObligations`, `CheckQppmSpecParse`, `DiffCompiledArtifact`, `ProbeCallInlining`,
`ProbeExactFragment`, `ProbeOneGadgetEndToEnd` and `ProbeSmallShapes` all failed at ELABORATION
with `unknown identifier`, i.e. every audit they perform had silently stopped running.  That is the
[[renames-silently-disable-check-scripts]] failure with the rename being a deletion.

★ They are thin wrappers over `srcOf`/`dstOf` on purpose: the location table stays in ONE place, and
a resolver that searched instead of consulting it would be a second, drifting copy. -/

/-- The `.prog` behind an artifact name, as a path that exists.  ⚠ NAMES BOTH CANDIDATES on a miss:
a silent fallback is how a stale binding looks like a fresh one.

⚠ RETURNS `String`, NOT `System.FilePath`.  Half the callers feed it to
`SourceLoad.loadProg : String → IO String` (which resolves `use` lines) and half to
`IO.FS.readFile`; `String` serves both, because `FilePath` coerces from it and not to it. -/
def resolveProg (nm : String) : IO String := do
  let p : System.FilePath := srcOf nm
  if ← p.pathExists then return srcOf nm
  throw <| IO.userError s!"no `.prog` for `{nm}`: `srcOf` says `{srcOf nm}`, which does not exist \
(relative to the repo root, the CWD `lake` runs in).  Add `{nm}` to BOTH `srcOf` and `dstOf`."

/-- The compiled `.qppm` for an artifact name.  ⚠ Consults `dstOf`, the same table the EMITTER
writes through, so a probe can never read a different file from the one that was produced. -/
def resolveQppm (nm : String) : IO String := do
  let p : System.FilePath := dstOf nm
  if ← p.pathExists then return dstOf nm
  throw <| IO.userError s!"no `.qppm` for `{nm}`: `dstOf` says `{dstOf nm}`, which does not exist \
(relative to the repo root, the CWD `lake` runs in).  Add `{nm}` to BOTH `srcOf` and `dstOf`."

end FormalRV.QParamSpecPPM.SourceSpecs

-- reparse-2026-08-29
