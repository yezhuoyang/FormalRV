/-
  scripts/ProbeAuditPapers.lean — THE THREE PAPERS AT THEIR NEW HOME.

  The `.prog` and `.qppm` artifacts moved to `FormalRV/Audit/<Paper>/` on 2026-08-24 (owner's
  instruction).  This answers the only two questions that matter after a move:

    1. does each `.prog` still come through `parseChecked` — the door `prog_def` uses — from the
       new path?  ⚠ `resolveProgPath` tries repo-root first, so a repo-root-relative path works
       from anywhere; but that is a claim to TEST, not to assume.  This repo has lost a corpus to
       a path table twice (`SourceSpecs.srcOf`'s own docstring records both).
    2. does each `.qppm` still bind through `qppm_file_def`?

  ★ CONTROLS.  `50_Shor.prog` (did NOT move) must stay clean, and `10_DJ.qppm` (did NOT move) must
  stay bound.  If a control fails, the probe or the checker moved — not the papers.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.QParamSpecPPM.FromQppm

open Exercise.Parser
open FormalRV.QParamSpec.Core
open FormalRV.QParamPPM

/-! The `.qppm` half is decided at ELABORATION — a constant existing is the evidence. -/
qppm_file_def djCtlQ from "FormalRV/PPM/Examples/10_DJ.qppm"
qppm_file_def geQ    from "FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm"
qppm_file_def g25Q   from "FormalRV/Audit/Gidney2025/70_Gidney2025.qppm"

def progVerdict (label path : String) : IO Unit := do
  let src ← try SourceLoad.loadProg path catch e => pure s!"\x00{e}"
  if src.startsWith "\x00" then
    IO.println s!"  {label}: ⚠ SOURCE UNREADABLE — {(src.drop 1).take 120}"
  else if src.isEmpty then
    IO.println s!"  {label}: ⚠ SOURCE EMPTY at {path}"
  else
    -- `parseChecked` is the SAME door `prog_def` goes through.  A bare `parseFile` would report
    -- green on a file `checkFile` refuses, which is the whole distinction this probe exists for.
    match parseChecked src with
    | .error e => IO.println s!"  {label}: REFUSED — {e.take 150}"
    | .ok f    => IO.println s!"  {label}: ✅ ACCEPTED — {f.gadgets.length} gadgets, program `{f.progName}`"

def main : IO Unit := do
  IO.println "══ .prog, through parseChecked, from FormalRV/Audit/ ══"
  progVerdict "60_GE2021    " "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  progVerdict "70_Gidney2025" "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
  progVerdict "80_CainXu2026" "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  IO.println "── CONTROLS (did not move; must be unchanged) ──"
  progVerdict "50_Shor  CTL " "FormalRV/QParamSpec/Corpus/Shor/50_Shor.prog"
  progVerdict "01_primer CTL" "FormalRV/QParamSpec/Corpus/Primer/01_primer.prog"
  IO.println ""
  IO.println "══ .qppm, through qppm_file_def ══"
  IO.println s!"  10_DJ  CTL   : {djCtlQ.gadgets.length} gadgets"
  IO.println s!"  60_GE2021    : {geQ.gadgets.length} gadgets, {geQ.specs.length} spec blocks"
  IO.println s!"  70_Gidney2025: {g25Q.gadgets.length} gadgets, {g25Q.specs.length} spec blocks"
