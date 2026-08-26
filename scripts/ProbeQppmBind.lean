/-
  scripts/ProbeQppmBind.lean — SCRATCH PROBE (delete when done).

  Layer 2's foundation, tested rather than assumed: do the two PAPER `.qppm` artifacts come
  through `qppm_file_def` — the same door `DJTransport.lean:75` uses for `10_DJ.qppm`?

  ⚠ THE REASON TO TEST RATHER THAN ASSUME: the `.sysprog` versions of these SAME two papers
  OVERFLOW the elaborator as terms (`QParamSpecSys/Check.lean`), so "it is only a bigger file" is
  not an argument.  `70_Gidney2025.qppm` is 2351 lines against `10_DJ.qppm`'s 696.

  ★ `10_DJ.qppm` is the POSITIVE CONTROL: it is already bound in a shipped module, so if it fails
  here the probe is wrong, not the corpus.
-/
import FormalRV.QParamSpecPPM.FromQppm

open FormalRV.QParamPPM

qppm_file_def djCtl  from "FormalRV/PPM/Examples/10_DJ.qppm"
qppm_file_def geQppm from "FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm"
qppm_file_def g25Qppm from "FormalRV/Audit/Gidney2025/70_Gidney2025.qppm"

def main : IO Unit := do
  IO.println s!"10_DJ        (control): {djCtl.gadgets.length} gadgets, {djCtl.specs.length} spec blocks"
  IO.println s!"60_GE2021             : {geQppm.gadgets.length} gadgets, {geQppm.specs.length} spec blocks"
  IO.println s!"70_Gidney2025         : {g25Qppm.gadgets.length} gadgets, {g25Qppm.specs.length} spec blocks"
  IO.println "QPPM BIND OK"
