/-
  FormalRV.QParamSpec.Core.ProgramSource — a program stage given as a FILE or as a source FOLDER.

  Owner decision 2026-10-01: a stage `NAME.<ext>` (`.prog`, `.qppm`, `.qec`, `.sysprog`) may be a folder
  holding the stage's top-level blocks in several files and a build list `sources`:
    * `NAME.<ext>` the header (shared declarations), `main.<ext>` the main program,
    * `<gadget>.<ext>` one gadget's implementation, `<gadget>.spec.<ext>` its specification.
  The stage's text is the listed files joined in order; `scripts/program_sources.py` splits a stage so that
  the join is byte-identical to the single-file text, so every reader below sees exactly the same string.

  Every Lean reader of program text goes through `readText` / `readBytes`, and every writer of a stage that
  may be a folder through `writeText`.  Depends on nothing but `IO`.

  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace FormalRV.ProgramSource

/-- The member files of a stage folder, in build order: the `sources` list, which must name exactly the
    folder's other files. -/
def members (dir : System.FilePath) : IO (List String) := do
  let listed ← IO.FS.readFile (dir / "sources")
  let names := (listed.splitOn "\n").map (·.trimAscii.toString) |>.filter (· ≠ "")
  let entries ← dir.readDir
  let present := (entries.toList.map (·.fileName)).filter (· ≠ "sources")
  let missing := names.filter (fun n => !present.contains n)
  let unlisted := present.filter (fun n => !names.contains n)
  unless missing.isEmpty && unlisted.isEmpty do
    throw <| IO.userError
      s!"{dir}: `sources` must list exactly the folder's files (missing {missing}, not listed {unlisted})"
  return names

/-- The text of a program stage: a folder's listed members joined in order, or a single file's text. -/
def readText (p : System.FilePath) : IO String := do
  if ← p.isDir then
    let mut out := ""
    for n in ← members p do
      out := out ++ (← IO.FS.readFile (p / n))
    return out
  else
    IO.FS.readFile p

/-- The bytes of a program stage (a folder's joined text, UTF-8). -/
def readBytes (p : System.FilePath) : IO ByteArray := do
  if ← p.isDir then
    return (← readText p).toUTF8
  else
    IO.FS.readBinFile p

/-- Write a program stage, keeping the target's form.  A stage FOLDER is re-split from `text` by
    `python3 scripts/program_sources.py split` (run from the repo root, the CWD `lake` runs in) into a
    staging folder beside it, swapped in whole, and its join checked against `text`; any other target is
    written as a single file.  Leftovers of an interrupted write are refused, never removed: the set-aside
    copy may be the only one. -/
def writeText (p : System.FilePath) (text : String) : IO Unit := do
  unless ← p.isDir do
    IO.FS.writeFile p text
    return
  let some name := p.fileName
    | throw <| IO.userError s!"{p}: a stage folder has no name"
  let parent : System.FilePath := match p.parent with
    | some d => if d.toString.isEmpty then "." else d
    | none => "."
  let tmp := parent / s!".{name}.write"
  let staging := parent / s!".{name}.staging"
  let old := parent / s!".{name}.old"
  for q in [tmp, staging, old] do
    if ← q.pathExists then
      throw <| IO.userError s!"{q}: left over from an interrupted write of {p}; inspect it and remove it"
  let staged := staging / name
  try
    IO.FS.writeFile tmp text
    IO.FS.createDirAll staging
    let out ← IO.Process.output
      { cmd := "python3", args := #["scripts/program_sources.py", "split", tmp.toString, staged.toString] }
    unless out.exitCode == 0 do
      throw <| IO.userError s!"{p}: `program_sources.py split` refused the new text: {out.stderr}{out.stdout}"
    unless (← readText staged) == text do
      throw <| IO.userError s!"{p}: the split of the new text does not join back to it"
    IO.FS.rename p old
    try
      IO.FS.rename staged p
    catch e =>
      IO.FS.rename old p
      throw e
    IO.FS.removeDirAll old
  finally
    if ← tmp.pathExists then IO.FS.removeFile tmp
    if ← staging.pathExists then IO.FS.removeDirAll staging
  unless (← readText p) == text do
    throw <| IO.userError s!"{p}: the rewritten folder does not join back to the written text"

end FormalRV.ProgramSource
