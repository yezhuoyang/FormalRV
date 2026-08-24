/-  A CENSUS, not a check: run the lowering over every `.qppm` in the corpus and report, per file,
    whether it lowers and — when it refuses — the REASON, verbatim.
    ⚠ Nothing here establishes correctness. It establishes REACH.

    ⚠⚠ **"DID NOT ERROR" IS NOT A RESULT, AND THIS CENSUS USED TO SAY IT WAS.**
    `01_primer`, `cuccaro`, `gidney` and `modmult` have NO `program` block — they are LIBRARIES,
    they exist to be called, and `QParamPPM/File.lean:404` admits them for exactly that reason.
    Their `prog` is `.nop`, `.nop` lowers to `.skip`, and the old census printed `OK nodes=1`.
    Four of fourteen "successes" were a program that does not exist.

    So this census partitions, and every arm is named:

      LIBRARY   no `program` block.  Its CONTENT is its gadgets, so they are lowered and counted —
                a library that reports `OK` while its gadgets refuse would be the same vacuous
                green one layer down.
      VACUOUS   a `program` block IS present and the lowering produced `nodes ≤ 1`.  There is no
                legitimate reason for this and it is reported as a FAILURE, not a success.
      OK        a program block, lowered, `nodes > 1`.
      REFUSED   the lowering said no, with its reason.

    ★ The partition is printed as a line that ADDS UP, so a file cannot fall out of the count. -/
import FormalRV.QParamQEC.Lower
import FormalRV.QParamPPM.File
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamQEC FormalRV.QParamPPM

def corpus : List String :=
  [ "FormalRV/PPM/Examples/01_primer.qppm"
  , "FormalRV/PPM/Examples/10_DJ.qppm"
  , "FormalRV/PPM/Examples/20_Grover.qppm"
  , "FormalRV/PPM/Examples/30_MeasAdder.qppm"
  , "FormalRV/PPM/Examples/40_Lookup.qppm"
  , "FormalRV/PPM/Examples/ex_DJ.qppm"
  , "FormalRV/PPM/Examples/ex_Grover.qppm"
  , "FormalRV/PPM/Examples/ex_Lookup.qppm"
  , "FormalRV/PPM/Examples/ex_MeasAdder.qppm"
  , "FormalRV/PPM/Examples/cuccaro.qppm"
  , "FormalRV/PPM/Examples/gidney.qppm"
  , "FormalRV/PPM/Examples/modmult.qppm"
  , "FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm"
  , "FormalRV/Audit/Gidney2025/70_Gidney2025.qppm" ]

/-- Lower a library's gadget table and report it as `lowered/total`, with the first refusal. -/
def gadgetReport (f : QppmFile) : String :=
  match lowerEnvOf (LowerCtx.ofDistance 3) f.gadgets with
  | .ok lg =>
      let ns := lg.foldl (fun a (e : String × List String × FormalRV.QEC.Kernel.QECProg × Drops) =>
                  a + FormalRV.QEC.Kernel.QECProg.nodes e.2.2.1) 0
      s!"all {lg.length}/{f.gadgets.length} gadgets lower, nodes={ns}"
  | .error e => s!"⚠ GADGETS REFUSE: {e.take 110}"

def main : IO Unit := do
  let mut ok := 0        -- a real program, lowered, nodes > 1
  let mut lib := 0       -- no program block
  let mut vac := 0       -- program block present, lowered to nothing
  let mut refused := 0
  let mut failed := 0    -- parse or IO
  for p in corpus do
    let nm := ((p.splitOn "/").getLastD p)
    try
      let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg p
      match Parser.parseFile src with
      | .error e => IO.println s!"{nm}: PARSE FAILED: {e.take 90}"; failed := failed + 1
      | .ok f =>
        -- ★ STRUCTURAL, not numeric.  `.nop` is what `Parser.parseFile` leaves when there is no
        --   `program` block; a node count could not tell that apart from a program that lowered
        --   to nothing, and those are opposite situations.
        if f.prog matches .nop then
          IO.println s!"{nm}: LIBRARY (no `program` block) — {gadgetReport f}"
          lib := lib + 1
        else
          match lowerBody f.gadgets 3 f.prog with
          | .error e => IO.println s!"{nm}: REFUSED: {e.take 150}"; refused := refused + 1
          | .ok prog =>
              let n := FormalRV.QEC.Kernel.QECProg.nodes prog
              -- ⚠⚠ THE TEST IS `.skip`, NOT `nodes ≤ 1`, AND THE DIFFERENCE APPEARED THE DAY
              --   `QECProg.call` LANDED.  A call is ONE node, so `30_MeasAdder` — whose whole
              --   program is a single gadget call — lowers to `nodes = 1` and is entirely
              --   legitimate.  `nodes ≤ 1` would have reported the parametricity fix as a
              --   regression.  What is vacuous is a program that lowered to NOTHING.
              if prog matches .skip then
                IO.println s!"{nm}: ⚠ VACUOUS — a `program` block lowered to `.skip`"
                vac := vac + 1
              else
                IO.println s!"{nm}: OK  nodes={n}  gadgets={f.gadgets.length}"
                ok := ok + 1
    catch e => IO.println s!"{nm}: IO: {e}"; failed := failed + 1
  IO.println ""
  IO.println s!"--- {ok} lowered | {lib} libraries | {vac} VACUOUS | {refused} refused | \
{failed} unparsed  =  {ok + lib + vac + refused + failed} / {corpus.length} ---"
  -- ★ The count must ADD UP, and it is asserted rather than eyeballed.
  if ok + lib + vac + refused + failed != corpus.length then
    IO.println "⚠⚠ THE PARTITION DOES NOT ADD UP — a file fell out of the census."
