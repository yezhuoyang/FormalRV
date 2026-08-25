/-  **THE `ppms` / `ppmrank` COLUMNS, ON THE REAL CORPUS, IN BOTH DIRECTIONS.**

    `Kernel.Resource.stmtMerges` prices `.mergeBatch _ => 1`: a batch is ONE seam.  That is correct
    and it is why the seam count could never state a batch's WIDTH — a width-1160 seam and a
    width-1 seam were the same file as far as a `resource` line could tell.  `ppms` is the width;
    `ppmrank` is `dim⟨L⟩`, the width a duplicated batch CANNOT inflate.

    ## ⚠ THE VACUITY THESE CONTROLS EXIST AGAINST

    An implementer adding `ppms` to `countedColumn` but wiring it to `progMerges` by mistake would
    pass every batch-free pin below, because the two columns AGREE on every statement that is not a
    `mergeBatch`.  So the batch-file controls in `ProbeBatchDisjoint.lean` are what discriminate,
    and these are the no-regression half: the new columns must not disturb any existing file.

    ⚠ `13_gadget_call.qec` is the `.call` control.  Every merge in it is inside a gadget, and every
    cost column charges an unresolved `.call` ZERO — so `ppms: 0` is exactly what a column with a
    broken `.call` arm would satisfy.  It must be REFUSED. -/
import FormalRV.QParamQEC.File
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamQEC

def sub (a b s : String) : String := String.intercalate b (s.splitOn a)
def has (e n : String) : Bool := (e.splitOn n).length != 1

def wantOK (label src : String) : IO Bool := do
  match File.parseQecFile src with
  | .ok _ => IO.println s!"  ✔ {label}: ACCEPTED"; return true
  | .error e => IO.println s!"  ✗ {label}: expected ACCEPT, got REFUSE — {e.take 200}"; return false

def wantNo (label needle src : String) : IO Bool := do
  match File.parseQecFile src with
  | .ok _ => IO.println s!"  ✗ {label}: expected REFUSE, got ACCEPT"; return false
  | .error e =>
      if has e needle then IO.println s!"  ✔ {label}: REFUSED, naming `{needle}`"; return true
      else IO.println s!"  ✗ {label}: refused, but not on that clause — {e.take 200}"; return false

def load (n : String) : IO String :=
  FormalRV.QParamSpec.Core.SourceLoad.loadProg s!"FormalRV/QEC/Examples/{n}.qec"

def main : IO Unit := do
  let mut pass := 0
  let mut total := 0
  let out ← IO.getStdout

  -- 12_loop_seam: `merges: n` under a loop, so `ppms` must also be `n` — a NONZERO file, which is
  -- what carries the weight.  Two counters agreeing on zero is not agreement.
  let f12 ← load "12_loop_seam"
  IO.println "── 12_loop_seam.qec — merges: n, so ppms: n and ppmrank: n"
  total := total + 1
  if ← wantOK "spliced ppms: n" (sub "merges: n" "merges: n, ppms: n" f12) then pass := pass + 1
  total := total + 1
  if ← wantOK "spliced ppmrank: n" (sub "merges: n" "merges: n, ppmrank: n" f12) then
    pass := pass + 1
  total := total + 1
  if ← wantNo "ppms: n+1 must be refused" "ppms"
       (sub "merges: n" "merges: n, ppms: n+1" f12) then pass := pass + 1
  total := total + 1
  if ← wantNo "ppmrank: n+1 must be refused" "ppmrank"
       (sub "merges: n" "merges: n, ppmrank: n+1" f12) then pass := pass + 1
  -- ★ THE KEY LIST MUST STAY CLOSED, and the message must have grown with it.
  total := total + 1
  if ← wantNo "an unknown key is still refused, and the enumeration now says seven"
       "the seven are merges, ppms, ppmrank, extracts, decodes, allocs, magic"
       (sub "merges: n" "merges: n, widgets: 3" f12) then pass := pass + 1
  out.flush

  -- 11_memory_loop: no seam at all.  ⚠ DELIBERATELY THE WEAK PIN.
  let f11 ← load "11_memory_loop"
  IO.println "── 11_memory_loop.qec — no seam.  ⚠ the WEAK pin: agreeing on zero is not agreement"
  total := total + 1
  if ← wantOK "ppms: 0" (sub "extracts:" "ppms: 0, extracts:" f11) then pass := pass + 1
  total := total + 1
  if ← wantNo "ppms: 1 must be refused" "ppms"
       (sub "extracts:" "ppms: 1, extracts:" f11) then pass := pass + 1
  out.flush

  -- 13_gadget_call: THE `.call` CONTROL.
  let f13 ← load "13_gadget_call"
  IO.println "── 13_gadget_call.qec — every seam is inside a gadget.  THE `.call` CONTROL."
  total := total + 1
  if ← wantOK "ppms: n (the resolved count)" (sub "merges: n" "merges: n, ppms: n" f13) then
    pass := pass + 1
  total := total + 1
  if ← wantNo "ppms: 0 — what a broken `.call` arm would satisfy" "ppms"
       (sub "merges: n" "merges: n, ppms: 0" f13) then pass := pass + 1
  out.flush

  -- 21: the file where the two columns DISAGREE.  This is the whole point.
  let f21 ← load "21_merge_batch"
  IO.println "── 21_merge_batch.qec — ONE seam, TWO products: the columns MUST disagree here"
  total := total + 1
  if ← wantOK "merges: 1, ppms: 2, ppmrank: 2 as shipped" f21 then pass := pass + 1
  total := total + 1
  if ← wantNo "ppms: 1 (i.e. `ppms` wired to `progMerges`) is refused" "ppms"
       (sub "ppms: 2" "ppms: 1" f21) then pass := pass + 1
  out.flush

  IO.println s!"--- {pass}/{total} ---"
  if pass != total then throw (IO.userError "ProbePPMColumn: not all controls passed")
