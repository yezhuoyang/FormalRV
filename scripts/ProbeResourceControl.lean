/-  **THE PERTURB → RED → RESTORE → GREEN CONTROL for the `.qec` `resource` obligation.**

    A refusal is not evidence that a checker works.  `19_wrong_resource_control.qec` was refused
    for MONTHS by a reader that could not read `decodes: r` at all — the file went red, the gate
    looked alive, and the number it was built around (`extracts: 5` against a loop that extracts
    `r` times) was never compared to anything.

    So the obligation is exercised in BOTH directions, on the SAME bytes:

      RED    19 as it ships must be refused, and the message must name `extracts`.
      GREEN  19 with `extracts: 5` corrected to `extracts: r` must be ACCEPTED — otherwise the
             refusal is coming from somewhere else and the control proves nothing.
      RED    a file that ships GREEN must go red when its `resource` line is perturbed — otherwise
             the obligation is not reading the line at all, which is precisely the defect
             `qec_resource_def` was introduced to close.

    ⚠ The perturbation is done in MEMORY.  Editing the corpus to test it and editing it back is how
    a corpus acquires an edit nobody meant to keep. -/
import FormalRV.QParamQEC.File
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamQEC

def verdict (label : String) (want : Bool) (r : Except String File.QecFile) : IO Bool := do
  match r with
  | .error e =>
      if want then
        IO.println s!"  ✗ {label}: expected ACCEPT, got REFUSE — {e.take 150}"; return false
      else
        IO.println s!"  ✔ {label}: REFUSED — {e.take 150}"; return true
  | .ok _ =>
      if want then
        IO.println s!"  ✔ {label}: ACCEPTED"; return true
      else
        IO.println s!"  ✗ {label}: expected REFUSE, got ACCEPT"; return false

def main : IO Unit := do
  let mut pass := 0
  let mut total := 0

  IO.println "── 19_wrong_resource_control.qec — the shipped negative control"
  let t19 ← FormalRV.QParamSpec.Core.SourceLoad.loadProg
              "FormalRV/QEC/Examples/19_wrong_resource_control.qec"
  total := total + 1
  let r1 := File.parseQecFile t19
  if ← verdict "as it ships (extracts: 5 vs a loop of r)" false r1 then pass := pass + 1
  -- ★ AND THE MESSAGE MUST NAME THE RIGHT KEY.  A refusal for a stray space would also be a
  --   refusal, and would look identical in a pass/fail column.
  total := total + 1
  match r1 with
  | .error e =>
      if (e.splitOn "extracts").length != 1 then
        IO.println "  ✔ the refusal NAMES `extracts` — it is the resource obligation talking"
        pass := pass + 1
      else
        IO.println s!"  ✗ refused, but NOT about `extracts` — the control is firing on something \
else: {e.take 150}"
  | .ok _ => IO.println "  ✗ not refused at all"

  total := total + 1
  let fixed := t19.replace "extracts: 5" "extracts: r"
  if ← verdict "corrected to `extracts: r`" true (File.parseQecFile fixed) then pass := pass + 1

  IO.println ""
  IO.println "── 11_memory_loop.qec — a file that ships GREEN, perturbed"
  let t11 ← FormalRV.QParamSpec.Core.SourceLoad.loadProg
              "FormalRV/QEC/Examples/11_memory_loop.qec"
  total := total + 1
  if ← verdict "as it ships" true (File.parseQecFile t11) then pass := pass + 1
  total := total + 1
  let bad := t11.replace "extracts: r" "extracts: 999"
  if bad == t11 then
    IO.println "  ✗ PERTURBATION DID NOT APPLY — the string was not found, so this proves nothing"
  else if ← verdict "with `extracts: 999`" false (File.parseQecFile bad) then pass := pass + 1

  IO.println ""
  IO.println "── 13_gadget_call.qec — ★★ DOES A CALL COST ITS BODY, OR ZERO?"
  -- ⚠⚠ THIS IS THE CONTROL FOR `QECProg.call`.  13's program is `for 0 <= i < n: seam(…)` and
  --    EVERY merge, extract, decode and alloc it performs is inside the gadget.  So:
  --      · it ships claiming `merges: n` — if a call cost ZERO the claim would have to be 0,
  --        and accepting it proves `resolve` reached the body;
  --      · perturbing the claim to `merges: 0` must go RED — which is the same statement from
  --        the other side, and the one that fails if the call arm ever silently returns 0.
  --    A single direction proves nothing here: `merges: n` passing is also what a checker that
  --    is not running would do if `n` happened to be what it counted.
  let t13 ← FormalRV.QParamSpec.Core.SourceLoad.loadProg
              "FormalRV/QEC/Examples/13_gadget_call.qec"
  total := total + 1
  if ← verdict "as it ships (all work is INSIDE `seam`)" true (File.parseQecFile t13) then
    pass := pass + 1
  total := total + 1
  let z13 := t13.replace "merges: n" "merges: 0"
  if z13 == t13 then
    IO.println "  ✗ PERTURBATION DID NOT APPLY — proves nothing"
  else if ← verdict "with `merges: 0` (what a ZERO-cost call would satisfy)" false
            (File.parseQecFile z13) then pass := pass + 1

  IO.println ""
  IO.println s!"--- {pass}/{total} control checks pass ---"
