/-
  scripts/ProbePaperArtifactsParse.lean
  ─────────────────────────────────────
  **DO THE TWO PAPER ARTIFACTS PARSE — FROM DISK, AND UNDER THE READER THAT IS BUILT RIGHT NOW?**

      LEAN_NUM_THREADS=2 lake env lean --run scripts/ProbePaperArtifactsParse.lean

  ⚠⚠ AN EMITTER THAT PARSES ITS OWN OUTPUT IN MEMORY HAS NOT CHECKED THE FILE.  `EmitQecPapers`
  reads back the STRING it is about to write, and `emit_sysprog_from_qec.py` is Python and reads
  nothing back at all — so the only statement either makes about the bytes ON DISK is that they
  were written.  This reads them.

  ⚠⚠ AND THE READER MOVES UNDER YOU.  `FormalRV/QParamQEC/File.lean` was edited and rebuilt three
  times by other sessions in the hours these artifacts were generated, so "it parsed when it was
  emitted" is a statement about a reader that no longer exists.  Re-run this after any `lake build`.

  ## ⚠ WHY THIS IS THE TWO PAPER FILES AND NOT THE WHOLE `Exercises/` CORPUS

  It was the whole corpus, and it never returned.  Three siblings are known NOT to parse as `.qec`
  at all (`cuccaro`, `gidney`, `modmult` — `#`-prefixed loop binders, and `#` is the comment
  character) and at least one of the rest takes many minutes in the program walk.  A probe that
  hangs on a neighbour says NOTHING about the file under test, and reporting it as "still running"
  is indistinguishable from reporting nothing.  Scope it to what it is a gate for.

  ★ The two paper artifacts are the reason this exists: `60_GE2021` is `d = 27` and `70_Gidney2025`
  is `d = 25`, which means a 728- and a 624-generator stabilizer block (`stabOK`: GF(2) rank,
  pairwise commutation, the basis condition — and `declMatchesCode` against `rotatedSurface d`
  generator by generator), a syndrome band of `rounds × Σ(d² − 1)` per extract, and merged blocks of
  `k·d²` data qubits.  Not one of those was exercised while the corpus was `d = 3`.
-/
import FormalRV.QParamQEC.File
import FormalRV.QParamSys.Parser
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamSpec.Core

def papers : List String := ["60_GE2021", "70_Gidney2025"]

def main : IO Unit := do
  let mut bad := 0
  for nm in papers do
    let src ← SourceLoad.loadProg s!"FormalRV/QEC/Exercises/{nm}.qec"
    let t0 ← IO.monoMsNow
    let r := FormalRV.QParamQEC.File.parseQecFile src
    let t1 ← IO.monoMsNow
    match r with
    | .ok f =>
        -- ★ REPORT THE DISTANCE THE FILE DECLARES.  A probe that only says "PARSES" cannot tell a
        --   d = 27 artifact from a d = 3 one silently regenerated over the top of it.
        let d := ((f.types.find? (fun t => t.tyName == "Surface")).map
                    FormalRV.QParamQEC.File.CodeType.dStr).getD "?"
        IO.println s!"{nm}.qec: PARSES  Surface d={d}  types={f.types.length}  \
claims={f.claims.length}  ({t1 - t0} ms)"
    | .error e => IO.println s!"{nm}.qec: REFUSED ({t1 - t0} ms) — {e.take 400}"; bad := bad + 1
    let s2 ← SourceLoad.loadProg s!"FormalRV/System/Exercises/{nm}.sysprog"
    let u0 ← IO.monoMsNow
    let r2 := FormalRV.QParamSys.Parser.parseFile s2
    let u1 ← IO.monoMsNow
    match r2 with
    | .ok _    => IO.println s!"{nm}.sysprog: PARSES  ({u1 - u0} ms)"
    | .error e => IO.println s!"{nm}.sysprog: REFUSED ({u1 - u0} ms) — {e.take 400}"
                  bad := bad + 1
  IO.println ""
  IO.println s!"--- {bad} refusal(s) across {2 * papers.length} files ---"
  IO.println "⚠ PARSING IS NOT CHECKING.  No `qec_def` or `sys_def` binds these two artifacts, so \
`obMergedN` / `obExtract` / `specQECCostOK` / `#sys_resource` are discharged by nobody."
