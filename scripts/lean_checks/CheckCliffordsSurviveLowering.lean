/-
  scripts/lean_checks/CheckCliffordsSurviveLowering.lean — DID THE π/4 REPAIR ACTUALLY REACH THE GROUND LAYER?

      LEAN_NUM_THREADS=4 lake env lean --run scripts/lean_checks/CheckCliffordsSurviveLowering.lean

  ⚠⚠ **`frameRefusals = 0` IS NOT THE CLAIM.**  That counter says "no `frameC` remains to be
  dropped" — which a program containing no Cliffords AT ALL would satisfy just as well, and which
  the corpus satisfied for the wrong reason for as long as the defect existed.  The claim is that
  the Cliffords now PRODUCE GROUND EVENTS, and the only way to see that is to count the events.

  ★ THE STANDARD THIS ENFORCES: *list the leaves your model refuses; if the interesting ones are on
  that list, you have not proved what you think.*  So this prints the event census per file, the
  BEFORE number for DJ is written down so the after number cannot be read as a success on its own,
  and the one file that cannot be lowered at all is NAMED rather than quietly skipped.

  ★★ AND IT CHECKS THE SPEC COLUMN, not just the program.  `specPPMCostOK` compares the file's own
  `resource` line against what the LOWERED program counts; before the repair that comparison was
  against a program with its Cliffords deleted.  ⚠ Only the keys the emitter WRITES and the checker
  READS are actually compared — the emitter writes `meas`/`frame`/`magicT`/`synthEps`/`bound` and
  the checker reads `meas`/`correct`/`magicT`/`magicCCZ`/`stmts`, so the rest pass VACUOUSLY.  The
  overlap is printed per file so an `OK` is never read as covering five keys.
-/
import FormalRV.QParamSpecPPM.Surface.Spec
import FormalRV.QParamPPM.File
import FormalRV.Descent.CoherentPPM
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.SourceSpecs

/-- Count the ground events by kind, INCLUDING inside `cond` bodies — a correction nested under a
`when` is still an emitted instruction, and a flat `length` would miss every one of them.

⚠⚠ **A WORKLIST, NOT PER-NODE RECURSION.**  The obvious shape — recurse on the tail, then recurse
into the `cond` body — is not tail-recursive and the interpreter blows its stack.  ★ Flattening
`cond` bodies INTO the worklist is what makes it tail-recursive, and it is also why the count is
unchanged: a `cond` contributes nothing itself, only its body. -/
partial def tally (acc : Nat × Nat × Nat) : List Event → Nat × Nat × Nat
  | []      => acc
  | e :: es =>
      let (m, p, f) := acc
      match e with
      | .measP _ _ => tally (m + 1, p, f) es
      | .meas _ _  => tally (m + 1, p, f) es
      | .frameP _  => tally (m, p + 1, f) es
      | .rot _     => tally (m, p, f + 1) es
      | .cond _ b  => tally acc (b ++ es)

/-- ⚠⚠ **THE UNITS `eventsIn` CANNOT GROUND — a REFUSAL, not a pass.**  `QParamPPMAST.eventsIn` is
per-node recursive, so a program whose expansion is deep enough kills the interpreter outright
(`deep recursion detected at 'interpreter'`, and `--tstack` does not lift it).  Filtered here so the
rest of the corpus still reports; the fix is a worklist rewrite of `eventsIn`, exactly like the one
`tally` above already needed.

★ MEASURED, NOT ASSUMED — `… --run scripts/lean_checks/CheckCliffordsSurviveLowering.lean Lookup` re-runs any
name on this list against the current artifact. -/
def groundOverflows : List String := ["Lookup", "LookupLegacy", "GE2021", "CainXu2026"]

def envFor : VarEnv := [("n", 3), ("a", 5), ("dim", 8), ("k", 2), ("w", 2), ("m", 2)]

def pad (s : String) (w : Nat) : String := s ++ String.ofList (List.replicate (w - s.length) ' ')

def probe (nm : String) : IO Unit := do
  -- ⚠⚠ HARDCODED `PPM/Examples/` + `catch _ => pure ""` = A UNIT THAT SILENTLY SCORES NOTHING.
  --   The papers live under `Audit/<Paper>/` (`dstOf`); this addressed the old directory, so every
  --   paper row in this report was either an abandoned orphan or an empty string.
  let txt ← try FormalRV.ProgramSource.readText (← resolveQppm nm) catch _ => pure ""
  if txt.isEmpty then IO.println s!"  {pad nm 16} ⚠ UNREADABLE"; return
  match Parser.parseFile txt with
  | .error e => IO.println s!"  {pad nm 16} ⚠ REFUSED — {e.take 70}"
  | .ok f =>
    let env := envFor
    let evs := QParamPPMAST.eventsIn f.gadgets env [] 0 f.prog
    let (meas, frames, rots) := tally (0, 0, 0) evs
    let fr := frameRefusals f.gadgets env [] f.prog
    let cr := QParamPPMAST.callRefusals f.gadgets env [] f.prog
    let cost := specPPMCostOK f env (f.qubits.eval env [])
    let keys := (resourceKeysPresent f).filter
                  (fun k => ["meas", "correct", "magicT", "magicCCZ", "stmts"].contains k)
    let verdict := if cost then "OK" else "⚠ NO"
    -- ⚠ THE VERDICT ALONE HIDES *WHICH* KEY DISAGREES, and the two disagree for entirely
    --   different reasons — so both numbers are printed beside it.
    let g := costOf (lowerAt f env (f.qubits.eval env []))
    let dM := (declaredAt f env "meas").map toString |>.getD "-"
    let dT := (declaredAt f env "magicT").map toString |>.getD "-"
    IO.println s!"  {pad nm 16} meas {pad (toString meas) 6}frameP {pad (toString frames) 6}\
rot {pad (toString rots) 3}| frameRef {pad (toString fr) 3}callRef {pad (toString cr) 3}\
| cost {pad verdict 6}on {keys}"
    let blank := pad "" 16
    IO.println s!"  {blank}   declared meas={pad dM 6}ground meas={pad (toString g.meas) 6}\
| declared magicT={pad dT 6}ground magicT={g.magicT}"

def main (args : List String) : IO Unit := do
  -- ⚠⚠ A SELF-TEST FIRST.  `tally` returning 0 everywhere would make every line below look like a
  --   catastrophe, and a `tally` that ignored `cond` bodies would UNDERCOUNT exactly the events the
  --   π/4 gadget puts there.  So it is shown counting a hand-built list with one event nested under
  --   a `cond` — the case a flat `List.length` gets wrong.
  let probe1 : List Event :=
    [ .measP [⟨0, .z⟩] 0, .cond 0 [.frameP [⟨1, .x⟩]], .frameP [⟨2, .z⟩] ]
  let (m, p, r) := tally (0, 0, 0) probe1
  if m != 1 || p != 2 || r != 0 then
    IO.println s!"[self-test] ⚠ tally FAILED — got meas {m}, frameP {p}, rot {r}; want 1, 2, 0"
    return
  IO.println "[self-test] tally counts through `cond` bodies: OK (1 meas, 2 frameP, 0 rot)"
  IO.println ""
  IO.println "⚠ BEFORE THE π/4 REPAIR `DJ` LOWERED TO 7 EVENTS — one frameP and three measP,"
  IO.println "  i.e. the read-off skeleton.  All 12 of its Cliffords were deleted on the way down,"
  IO.println "  and `refusals + callRefusals` read 0 the whole time."
  IO.println ""
  -- ⚠ WAS A HAND-WRITTEN SUBSET; `corpusUnits` is the one list every gate reads, minus the units
  --   `eventsIn` cannot ground (`groundOverflows`, below).  ★ A NAME ON THE COMMAND LINE OVERRIDES
  --   the filter, so the excluded units can be re-measured without editing this file — which is how
  --   the exclusion list stops being folklore.
  for nm in (if args.isEmpty then corpusUnits.filter (fun n => !groundOverflows.contains n)
             else args) do
    probe nm
  IO.println ""
  IO.println "★ A π/4 rotation now contributes 2 `measP` + 2-3 `frameP`; a `frameC` contributed"
  IO.println "  NOTHING.  `rot` must be 0 everywhere — a surviving rotation means `injectT` did not run."
  IO.println ""
  IO.println "⚠⚠ FOUR FILES ARE OFF THIS LIST, AND THAT IS A REFUSAL, NOT A PASS:"
  IO.println "   `Lookup`, `LookupLegacy`, `GE2021`, `CainXu2026` — `eventsIn` dies with"
  IO.println "   `deep recursion detected at 'interpreter'` (`--tstack` does not lift it)."
  IO.println "     ★ PRE-EXISTING and STRUCTURAL: `eventsIn` is per-node recursive, so the limit is"
  IO.println "       expansion DEPTH, not size — `Shor` at 4636 lines grounds fine while"
  IO.println "       `Lookup` at 374 does not, because `unaryQROMSegCoh` recurses on itself."
  IO.println "       The fix is the worklist rewrite `tally` above already needed."
  IO.println "     ⚠⚠ `GE2021` IS NEW TO THIS LIST AND THAT IS THE PATH FIX SHOWING ITS WORK."
  IO.println "       It used to pass — against `PPM/Examples/GE2021.qppm`, an ABANDONED copy from"
  IO.println "       2026-08-29 that this script addressed by a hardcoded path while `dstOf` had"
  IO.println "       long since routed the emitter to `Audit/GidneyEkera2021/`.  The green row was"
  IO.println "       about a file nothing produces any more."
  IO.println "   ★ `Shor`/`ShorLegacy` NOW GROUND — the note here said they had no `.qppm` at all."
  IO.println "   `primer` appears with 0 events because it is a LIBRARY: no top-level program."
  IO.println ""
  IO.println "⚠⚠ `cost ⚠ NO` ABOVE IS **NOT** A FAILURE OF THE π/4 GADGET — two separate causes,"
  IO.println "   both diagnosed in scripts/probes/BisectMeasCounters.lean and neither introduced here:"
  IO.println "   (1) `meas`   — `countsWith` scores `.ite` as x + y (a documented resource CEILING)"
  IO.println "       while `eventsIn` takes the branch that runs.  So the declared figure is an"
  IO.println "       UPPER BOUND, and `specPPMCostOK` tests `declared == actual`.  The right"
  IO.println "       relation is `actual <= declared`.  DJ: one `if`, three π/4 in its branch,"
  IO.println "       3 x 2 = 6 = the whole 63-vs-57 gap."
  IO.println "   (2) `magicT` — `events`/`eventsIn` map `.prepMagic _ _ => []` (documented: the"
  IO.println "       ground layer records CONSUMPTION via `useT`, never supply), so ground `magicT`"
  IO.println "       is structurally 0 and any file declaring nonzero magic fails.  `primer`"
  IO.println "       passes only because it declares 0."
  IO.println "   ★ BEFORE the repair both were INVISIBLE in the `meas` column: a Clifford scored 0"
  IO.println "     on BOTH sides, so DJ declared `meas: n` and the ground counted `n`.  Fixing the"
  IO.println "     deletion is what made these two comparable — and therefore what made them fail."
