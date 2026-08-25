/-
  FormalRV.QParamSpecPPM.SourceSpecs
  ──────────────────────────────────
  **WHERE A `.qppm`'s SEMANTIC CLAUSES COME FROM — the `.prog` that was compiled.**

  ★★ THE PREMISE OF THE WHOLE PPM SPEC COLUMN IS THAT THE CLAUSES ARE INHERITED UNCHANGED.
  `Circ.toPPMSymN` compiles the SAME circuit, so the states a gadget assumes and ensures are not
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

/-- ★ WHERE EACH PROGRAM LIVES.  The corpus is NOT one directory: the arithmetic libraries sit
beside the code they belong to, and `Exercise/` is a separate lineage.

⚠ THE CORPUS MOVED.  `FormalRV/QParamSpec/QParam/*.prog` became
`FormalRV/QParamSpec/Corpus/<Subject>/*.prog`.  The emitter kept pointing at the old directory and
wrote NOTHING — no error, just an empty run, because a missing source reads as empty text. -/
def srcOf (nm : String) : String :=
  if nm == "cuccaro" || nm == "gidney" then s!"FormalRV/Arithmetic/Adder/{nm}.prog"
  else if nm == "modmult" then "FormalRV/Arithmetic/ModMult/modmult.prog"
  else if nm.startsWith "ex_" then s!"Exercise/programs/{nm.drop 3}.prog"
  else
    let subject :=
      if nm == "01_primer" then "Primer"
      else if nm == "10_DJ" then "DJ"
      else if nm == "20_Grover" then "Grover"
      else if nm == "30_MeasAdder" then "MeasAdder"
      else if nm == "40_Lookup" then "Lookup"
      else if nm == "50_Shor" then "Shor"
      else if nm == "60_GE2021" then "GE2021"
      else "Gidney2025"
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

end FormalRV.QParamSpecPPM.SourceSpecs
