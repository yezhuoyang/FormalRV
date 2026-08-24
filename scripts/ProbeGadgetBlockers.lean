/-  **WHICH GADGETS ACTUALLY REFUSE, AND WHY — the ROOT cause, not the first name in declaration
    order.**

    ⚠⚠ `lowerEnvOf` reports the FIRST gadget the fixpoint did not reach, and re-lowers it to get a
    message.  When that gadget's failure is itself a call to another unreached gadget, the message
    says "the call graph is CYCLIC" — about a graph that may be perfectly acyclic.  `ex_Grover`
    reports `groverOracle` → `mcz`; but if `mcz` refuses because a LEAF it calls refuses for an
    unrelated reason, then neither the named gadget nor the named cause is the real one.

    So this probe runs the fixpoint, then asks of EVERY unreached gadget what it says when lowered
    against the full table — and separates the two answers that look alike:

      BLOCKED-ON-CALL   its refusal is a call to a gadget that is itself unreached (it is a
                        VICTIM, not a cause)
      ROOT              its refusal is anything else — THIS is what has to be fixed

    ★ A gadget whose every callee IS reached and which still refuses is a ROOT by construction, so
    the partition needs no cycle detection to be correct. -/
import FormalRV.QParamQEC.Lower
import FormalRV.QParamPPM.File
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.QParamQEC FormalRV.QParamPPM

def targets : List String :=
  [ "FormalRV/PPM/Examples/40_Lookup.qppm"
  , "FormalRV/PPM/Examples/ex_Grover.qppm"
  , "FormalRV/PPM/Examples/ex_Lookup.qppm"
  , "FormalRV/Audit/GidneyEkera2021/60_GE2021.qppm"
  , "FormalRV/Audit/Gidney2025/70_Gidney2025.qppm" ]

def main : IO Unit := do
  for p in targets do
    let nm := ((p.splitOn "/").getLastD p)
    IO.println s!"╔══ {nm}"
    let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg p
    match Parser.parseFile src with
    | .error e => IO.println s!"║  PARSE FAILED: {e}"
    | .ok f =>
      let C := LowerCtx.ofDistance 3
      let declared := f.gadgets.map (fun g => g.name)
      -- The fixpoint table, reached WITHOUT the error-reporting step.
      let lg := lowerToFix C declared f.gadgets f.gadgets.length []
      let unreached := f.gadgets.filter (fun g => (LoweredEnv.find lg g.name).isNone)
      IO.println s!"║  {f.gadgets.length} gadgets, {lg.length} lowered, {unreached.length} unreached"
      let unreachedNames := unreached.map (fun g => g.name)
      let mut roots := 0
      for g in unreached do
        match lowerIn C declared lg 0 g.body with
        | .ok _ => IO.println s!"║  ?? `{g.name}` lowers in isolation — internal inconsistency"
        | .error e =>
          -- ★ "blocked on a call" is decided by whether the NAME in the message is itself
          --   unreached, not by matching the wording of the message.
          let victim := unreachedNames.any (fun u =>
            ((e.splitOn s!"`{u}`").length != 1) && (u != g.name))
          if victim then
            IO.println s!"║  · blocked-on-call  `{g.name}`"
          else
            roots := roots + 1
            IO.println s!"║  ★ ROOT            `{g.name}`"
            IO.println s!"║      {e.take 320}"
      IO.println s!"╚══ {roots} ROOT cause(s), {unreached.length - roots} victim(s)"
      IO.println ""
