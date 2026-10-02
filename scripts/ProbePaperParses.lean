/-
  scripts/ProbePaperParses.lean — SCRATCH PROBE (delete when done).

  ⚠ `checkFile` throws on the FIRST refusal, so a plain `prog_def` names one gadget and hides the
  rest.  This probe gets the WHOLE census in one run: run `checkFile`, and on a refusal DROP the
  gadget it names and run again, accumulating.  The residual list is every unit that has to be
  repaired before `GE2021.prog` / `Gidney2025.prog` can come through `prog_def` at all.

  ⚠ Dropping a gadget can MASK a downstream error (a caller of the dropped unit loses its record
  origin), so the census is a FLOOR, not a total.  Re-run after each real repair.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open Exercise.Parser

namespace ProbePaperParses

/-- The gadget name a refusal names — messages open with `` `name`: ``. -/
def namedUnit (msg : String) : Option String :=
  if msg.startsWith "`" then
    match (msg.drop 1).toString.splitOn "`" with
    | u :: _ => some u
    | _      => none
  else none

/-- Run `checkFile`; on refusal NEUTRALISE the named gadget and retry, accumulating.

★ NEUTRALISE, DO NOT DELETE.  Deleting the unit breaks its CALLERS ("calls undefined gadget `u`")
and orphans its `spec`, and the next `checkFile` reports THAT instead of the next real defect —
which is how the first two runs of this probe stopped at 2 and at 5.

⚠⚠ AND THE FIRST NEUTRALISATION MEASURED THE PROBE'S OWN BUG.  Replacing a body with a synthetic
`measure 0 ↦ c[base]` gives a *record-free* gadget a measurement site it never declared a `c:`
for, so `checkFile` refused the SAME unit forever — 76 identical lines about
`powerProductRelease`.  Hence `done`: a unit is reported ONCE, and if it comes back it is
neutralised HARDER (`.skip`).  ⚠ `.skip` drops the unit from `recBaseTable`, so a CALLER's
collision through it is then masked — the census stays a FLOOR. -/
partial def census (f : ProgFile) (fuel : Nat) (done : List String) (acc : List String)
    : List String :=
  if fuel == 0 then acc ++ ["(fuel exhausted — census truncated)"] else
  match checkFile f with
  | .ok _ => acc
  | .error e =>
      let msg := e.pretty
      match namedUnit msg with
      | some u =>
          match f.gadgets.find? (fun g => g.name == u) with
          | none => acc ++ [msg ++ "   [NOT A GADGET — sweep stops]"]
          | some d =>
            let seen := done.contains u
            -- FIRST sighting: keep the unit's record-base signature so its CALLERS are still
            -- analysed exactly as before.  REPEAT sighting: the synthetic body is itself the
            -- problem, so erase it entirely.
            let body :=
              if seen then Circ.skip
              else match recBaseTable f.gadgets d.name with
                   | some p => match d.params[p]? with
                               | some v => Circ.measure (.lit 0) (.var v)
                               | none   => Circ.skip
                   | none   => Circ.skip
            let d' := { d with body := body }
            census { f with gadgets := f.gadgets.map (fun g => if g.name == u then d' else g) }
              (fuel - 1) (u :: done) (if seen then acc else acc ++ [msg])
      | none => acc ++ [msg ++ "   [unattributable — sweep stops]"]

def report (path : String) : IO Unit := do
  let src ← FormalRV.ProgramSource.readText path
  IO.println s!"\n════════ {path}"
  match parseFile src with
  | .error e => IO.println s!"  parseFile REFUSED: {e}"
  | .ok f0 =>
      let f := resolveRecArgs f0
      IO.println s!"  parsed: {f.gadgets.length} gadgets, program `{f.progName}`"
      let errs := census f 400 [] []
      if errs.isEmpty then
        IO.println "  ✅ checkFile CLEAN"
      else
        IO.println s!"  ⚠ {errs.length} REFUSAL(S):"
        for (e, i) in errs.zipIdx do
          IO.println s!"   {i+1}. {e}"

end ProbePaperParses

def main : IO Unit := do
  ProbePaperParses.report "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  ProbePaperParses.report "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  -- ★ CONTROL: a file that IS in the survey must come back clean, or the probe is measuring
  --   its own bug rather than the two papers'.
  ProbePaperParses.report "FormalRV/QParamSpec/Corpus/DJ/DJ.prog"
  ProbePaperParses.report "FormalRV/Examples/Shor/Shor.prog"
