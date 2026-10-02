/-  **DOES EVERY EXAMPLE DECLARE ITS CODES, AND DOES EVERY DECLARATION HOLD?**

    §0c gives a `.qec` file a way to write its stabilizer group down, and `resolveRegs` now REQUIRES
    one of every register-backing type.  This probe reads the whole corpus — `QEC/Examples` and
    `QEC/Exercises` — and reports, per file, whether the reader accepts it.

    ⚠⚠ THE PARSE IS NOT THE POINT ON ITS OWN.  A block could agree with nothing and still parse, so
    `declMatchesCode` compares each declared generator against the one the REGISTRY BUILDS, set
    against set.  A file that names `Surface [[9,1,3]]` and lists someone else's group is refused
    here even though every line of it is well-formed.  The count below is therefore a count of
    files whose codes are BOTH stated and TRUE, not merely stated.

    ★ Merge results (`mergedSurface`, `bridged`) are exempt by design — nothing constructs their
    group, so a declaration would be invention.  See `.refactor/PPM_TO_SURGERY.md` §2. -/
import FormalRV.QParamQEC.File
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.QParamQEC

def main : IO Unit := do
  let mut ok := 0
  let mut tot := 0
  let mut decls := 0
  for dir in ["FormalRV/QEC/Examples", "FormalRV/QEC/Exercises"] do
    let ents ← System.FilePath.readDir dir
    for e in ents.qsort (fun a b => a.fileName < b.fileName) do
      if e.fileName.endsWith ".qec" then
        tot := tot + 1
        let t ← FormalRV.ProgramSource.readText s!"{dir}/{e.fileName}"
        match File.parseQecFile t with
        | .ok f =>
            ok := ok + 1
            let d := (f.types.filter (fun ty => ty.stab.isSome)).length
            decls := decls + d
            IO.println s!"{e.fileName}: ✔ {d}/{f.types.length} types declare a group"
        | .error err => IO.println s!"{e.fileName}: ✗ {err.take 150}"
  IO.println ""
  IO.println s!"--- {ok}/{tot} files accepted; {decls} declared groups, each checked against its construction ---"
  -- ★ AND THE DERIVATION AGREES WITH THE CHECKER, on every registry code this corpus uses.
  for (nm, c, k) in [("Surface d=3", FormalRV.QEC.Codes.Surface.rotatedSurface 3, 1),
                     ("Surface d=5", FormalRV.QEC.Codes.Surface.rotatedSurface 5, 1),
                     ("Steane",      FormalRV.QEC.steaneCSS, 1),
                     ("LP39",        FormalRV.QEC.Codes.LP.CostModel.lp39, 7)] do
    match File.declOfCode c with
    | none => IO.println s!"{nm}: ✗ declOfCode FAILED"
    | some d =>
      let a := File.stabOK nm c.n k d
      let b := File.declMatchesCode nm c d
      IO.println s!"{nm}: declOfCode → {d.stabs.length} gens, {d.logX.length} logX/{d.logZ.length} logZ | stabOK {(if a.isNone then "✔" else "✗ " ++ a.getD "")} | matches-construction {(if b.isNone then "✔" else "✗ " ++ b.getD "")}"
