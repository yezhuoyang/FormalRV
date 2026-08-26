/-
  scripts/ProbeQppmCensus.lean — SCRATCH PROBE (delete when done).

  MEASURE the census columns of the three artifacts BEFORE writing a theorem about any of them.
  Writing `= 0` first and proving it second is how a number gets asserted rather than found; this
  tree has a memory entry for exactly that.

  ★ `10_DJ` is the control: its numbers are already pinned in `DJTransport.lean`
  (frameCs 0, prepMagics 0, prepAll 9, hasBareMeas false), so a disagreement here means the PROBE
  is wrong, not the corpus.
-/
import FormalRV.QParamSpecPPM.Census

open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Census

qppm_file_def djF  from "FormalRV/PPM/Examples/10_DJ.qppm"
qppm_file_def geF  from "FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm"
qppm_file_def g25F from "FormalRV/Audit/Gidney2025/70_Gidney2025.qppm"

def show1 (nm : String) (f : QppmFile) : IO Unit := do
  IO.println s!"── {nm}   ({f.gadgets.length} gadgets)"
  IO.println s!"     approxSources(prog) = {approxSources f.prog}"
  IO.println s!"     frameCs(prog)       = {frameCs f.prog}"
  IO.println s!"     prepMagics(prog)    = {prepMagics f.prog}"
  IO.println s!"     prepAll(prog)       = {prepAll f.prog}"
  IO.println s!"     hasBareMeas(prog)   = {hasBareMeas f.prog}"
  IO.println s!"     someGadgetHas approx = {someGadgetHas f approxSources}"
  IO.println s!"     someGadgetHas magic  = {someGadgetHas f prepMagics}"
  IO.println s!"     someGadgetHas frameC = {someGadgetHas f frameCs}"
  -- which gadgets carry magic / approximation — the names a control can cite
  let mg := f.gadgets.filter (fun g => 0 < prepMagics g.body) |>.map (·.name)
  let ap := f.gadgets.filter (fun g => 0 < approxSources g.body) |>.map (·.name)
  let fc := f.gadgets.filter (fun g => 0 < frameCs g.body) |>.map (·.name)
  IO.println s!"  ── WHOLE-FILE (program + every gadget body) — the column that is not call-blind"
  IO.println s!"     fileCensus approxSources = {fileCensus f approxSources}"
  IO.println s!"     fileCensus prepMagics    = {fileCensus f prepMagics}"
  IO.println s!"     fileCensus prepAll       = {fileCensus f prepAll}"
  IO.println s!"     fileCensus frameCs       = {fileCensus f frameCs}"
  IO.println s!"     magic-bearing gadgets      : {mg}"
  IO.println s!"     approximating gadgets      : {ap}"
  IO.println s!"     frameC-bearing gadgets     : {fc}"

def main : IO Unit := do
  show1 "10_DJ (CONTROL)" djF
  show1 "60_GE2021" geF
  show1 "70_Gidney2025" g25F
