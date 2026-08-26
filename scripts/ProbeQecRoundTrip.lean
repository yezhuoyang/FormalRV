/-  **THE ROUND-TRIP CHECK — `Render`'s only remaining job (owner's ruling 1a).**

    A `.qec` produced by printing a Lean term is a REPORT ABOUT that term.  So `Render` may not be
    used to CREATE an artifact; what it may still do is answer whether a file that was PARSED comes
    back out as itself.  That is this probe, over the ten hand-written `FormalRV/QEC/Examples`.

    Two questions are asked, and they are DIFFERENT:

      REPARSE    does `render (parse t)` parse at all?  A `no` means the printer emits text outside
                 the language the reader accepts — the two halves of the language disagree.
      FIXPOINT   is `render (parse (render (parse t))) = render (parse t)`?  A `no` means the
                 printer is not stable even where it IS accepted.

    ⚠ `render (parse t) = t` is NOT asked, and could not be: `parse` drops comments and normalises
    whitespace, so the hand-written header of every Example would fail it.  Asking a question the
    artifact cannot pass is how a gate gets quietly deleted. -/
import FormalRV.QParamQEC.File
import FormalRV.QParamQEC.Render
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamQEC

/-- ⚠ `21_merge_batch.qec` IS DELIBERATELY ABSENT, and the omission is not an oversight to fix by
adding it.  `QECStmt.mergeBatch` carries no `MergedBlk` — no type, no name, no `with anc[lo,hi)` —
so those three are simply not in the term and `Render` cannot emit a line either reader accepts.
It prints the short form, which is REFUSED, exactly as `mergeOp t none` does.  Adding the file here
would report a failure that no printer fix can close; the fix is the constructor's arity (24 match
sites in 16 files), recorded at `Render.lean`'s `.mergeBatch` arm. -/
def examples : List String :=
  [ "10_memory_parametric", "11_memory_loop", "12_loop_seam", "13_gadget_call"
  , "14_mixed_axis_merge", "15_if_guard", "16_magic", "17_ppmrot"
  , "18_multi_code_ldpc", "19_wrong_resource_control" ]

def main : IO Unit := do
  let mut parsed := 0
  let mut reparsed := 0
  let mut fixpoint := 0
  let mut refusedByDesign := 0
  for nm in examples do
    let p := s!"FormalRV/QEC/Examples/{nm}.qec"
    let t ← FormalRV.QParamSpec.Core.SourceLoad.loadProg p
    match File.parseQecFile t with
    | .error e =>
        -- ★ `19_wrong_resource_control` is the NEGATIVE CONTROL: it declares `extracts: 5`
        --   against a loop that extracts `r` times and MUST be refused.  A refusal here is the
        --   file doing its job, so it is counted separately and never as a failure.
        if nm == "19_wrong_resource_control" then
          IO.println s!"{nm}: ✔ REFUSED AS DESIGNED — {e.take 120}"
          refusedByDesign := refusedByDesign + 1
        else
          IO.println s!"{nm}: ✗ PARSE FAILED — {e.take 200}"
    | .ok f1 =>
      parsed := parsed + 1
      if nm == "19_wrong_resource_control" then
        IO.println s!"{nm}: ⚠⚠ ACCEPTED, AND IT MUST NOT BE — the negative control is not refusing"
      let t2 := renderFile f1
      match File.parseQecFile t2 with
      | .error e =>
          IO.println s!"{nm}: parsed ✔  reparse ✗ — {e.take 200}"
      | .ok f2 =>
          reparsed := reparsed + 1
          let t3 := renderFile f2
          if t2 == t3 then
            IO.println s!"{nm}: parsed ✔  reparse ✔  fixpoint ✔"
            fixpoint := fixpoint + 1
          else
            IO.println s!"{nm}: parsed ✔  reparse ✔  fixpoint ✗ (render is not stable)"
  IO.println ""
  IO.println s!"--- parsed {parsed}/{examples.length - 1} (+{refusedByDesign} refused as designed) \
| reparse {reparsed} | fixpoint {fixpoint} ---"
