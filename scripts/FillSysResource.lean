/-
  scripts/FillSysResource.lean — WRITE EACH LISTING'S `resource` LINE FROM ITS OWN PARSE.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/FillSysResource.lean
      LEAN_NUM_THREADS=4 lake env lean --run scripts/FillSysResource.lean 10_DJ.sysprog …

  ⚠ The second form names listings explicitly and is currently the only one that TERMINATES — see
  `main`'s docstring for the two artifacts that do not.

  ## ⚠⚠ WHY THE EMITTER DOES NOT COMPUTE THIS NUMBER ITSELF

  `scripts/emit_sysprog_from_qec.py` writes the listing and leaves `resource { }` empty.  It could
  count its own output — and that is exactly the mistake `QParamSpecQEC` already paid for:

  > `renderResource` exists "so a listing's declaration can be DERIVED from its own parse rather
  > than from an emitter's private bookkeeping.  `QParamSpecQEC` records why that matters: its
  > emitter computed the line from its own counters and was wrong on two keys."

  An emitter that both produces a listing and declares its cost is checking its own arithmetic
  against itself, so the two can only ever agree.  This script instead PARSES the emitted text with
  the same reader `#sys_resource` uses and asks `QParamSpecSys` what it costs — so the declaration
  and the check come from one walk, and the emitter is not a party to it.

  ★ THE OBLIGATION IS STILL REAL AFTER THIS RUNS.  Filling the line does not make `#sys_resource`
  vacuous: the line is written from the parse of the text AS IT IS ON DISK, and any later edit to
  that text — by hand, or by a regeneration against a changed `.qec` — makes the two disagree and
  the build fail.  What this removes is the busywork of transcribing seventeen integers, not the
  check.

  ⚠ `newline := ""`-equivalent: the file is written with `IO.FS.writeFile`, which does not translate
  line endings.  A text-mode rewrite once turned all six listings CRLF and `#sys_roundtrip` then
  reported two IDENTICAL-LOOKING lines as different.
-/
import FormalRV.QParamSpecSys.Spec

open FormalRV.QParamSys FormalRV.QParamSys.Parser FormalRV.QParamSpecSys

/-- Every `.sysprog` under `FormalRV/System/Exercises/`. -/
def listingsOf : IO (List String) := do
  let entries ← System.FilePath.readDir "FormalRV/System/Exercises"
  let names := entries.toList.map (fun e => e.fileName)
  return (names.filter (fun n => n.endsWith ".sysprog")).mergeSort (· ≤ ·)

/-- **★★★ THE PARAMETER POINTS THAT ARE NOT IN THEIR OWN ARTIFACT — NAMED, ONE FILE AT A TIME.**

⚠⚠ **THIS REPLACED A BLANKET `fun s => if s == "R" then 3 else file.env s`.**  That env was applied
to EVERY listing, so any file using the name `R` for anything at all was silently priced at 3, and a
listing that carried a free index and no `witness` was filled with figures computed at every other
variable = 0 — the exact mispricing `hasFreeIndex` exists to refuse.  A default that fires on a name
rather than on a file is not an override, it is a guess with a comment attached.

★ ONE ENTRY, KEYED BY FILE NAME, MIRRORING `#sys_resource "…/90_PhysExtraction_d3.sysprog" with
R = 3`.  `90_PhysExtraction_d3` is emitted by `scripts/EmitPhysExtraction.lean` rather than by the
`.qec` compiler, so it carries no `params`/`witness` line and its point can only come from the
caller.  Any OTHER listing that needs one is REFUSED below, by name, rather than filled. -/
def pointOverrides : List (String × List (String × Nat)) :=
  [("90_PhysExtraction_d3.sysprog", [("R", 3)])]

/-- ⚠⚠ **NAMING LISTINGS ON THE COMMAND LINE IS A NECESSITY, NOT A CONVENIENCE.**

    lake env lean --run scripts/FillSysResource.lean 95_ParallelExtraction_d3.sysprog

⚠⚠ MEASURED: `60_GE2021.sysprog` did not finish in **30 minutes** and was killed; `70_Gidney2025`
was never reached.  The suspect is `specOf` → `peakLive`, which maintains the live set as a
`List (Reg × Nat)` and does `acc.1 ++ opened.filter (…contains…)` PER INSTRUCTION — quadratic in the
live population, and those two are the largest artifacts in the corpus by an order of magnitude.
Both still carry an empty `resource { }`, so this script has never filled either of them.  ★ THAT is
why the argument form exists: they sort BEFORE the eight listings that need filling, so without it a
corpus-wide run never reaches the artifacts `Pins.lean` actually pins.

★ NO ARGUMENTS STILL MEANS ALL OF THEM.  The default is the whole directory, so a run that omits a
listing is a run someone TYPED an omission into. -/
def main (args : List String) : IO Unit := do
  let all ← listingsOf
  let files := if args.isEmpty then all else args
  let mut refused : List String := []
  for f in files do
    let path := "FormalRV/System/Exercises/" ++ f
    let src ← IO.FS.readFile path
    match Parser.parseFile src with
    | .error e =>
      refused := f :: refused
      IO.println s!"REFUSED  {f}: {e}"
    | .ok file =>
      -- ★★ THE `machine` BLOCK IS THE PROJECTION OF `Machine.surface_d3`, NOT NUMBERS INVENTED HERE.
      -- ★★ WHICH MACHINE A LISTING TARGETS IS A PROPERTY OF THE LISTING, not of this script's
      --    default.  `96_ParallelMagic_d3` needs a FACTORY BANK — a one-factory device cannot peak
      --    above one draw whatever the schedule does — so it names the bank preset.
      --    ⚠ Selected by NAME rather than derived from the listing's own demand: a supply computed
      --    from the demand makes `demand ≤ supply` an equality by construction.
      let M := if f.startsWith "96_" then FormalRV.System.Machine.surface_d3_bank
               else FormalRV.System.Machine.surface_d3
      -- ★★★ **THE TIMING PARAMETERS ARE THE MACHINE'S OWN, AND THEY ARE TOTAL.**
      -- ⚠⚠ `let d := file.header.d.getD 3` STOOD HERE.  A code distance is not a system-layer
      --   quantity any more (`opHoldNs` prices in atomic nanoseconds, `machineTunables` dropped
      --   `d`), and the `getD` was the second of the TWO different silent defaults this rail
      --   shipped for one parameter — `getD 27` in the checker, `getD 3` here.  `paramsOfMachine`
      --   is a projection of the SAME record `renderMachine` writes below, so the `spec` line this
      --   script computes and the `machine` line it declares cannot be at different parameter
      --   points, and `#sys_resource` re-reads that block with `paramsOf` and gets this back.
      let P := paramsOfMachine M
      -- ⚠ THE POINT COMES FROM THE ARTIFACT'S OWN `witness`, or from a NAMED override — never from
      --   a name-matching default.  See `pointOverrides`.
      let over : List (String × Nat) :=
        match pointOverrides.find? (fun q => q.1 == f) with
        | some q => q.2
        | none   => []
      let env : String → Nat := fun s =>
        match over.find? (fun q => q.1 == s) with
        | some q => q.2
        | none   => file.env s
      let rp := resolved file
      -- ⚠⚠ **FAIL LOUDLY, DO NOT FILL.**  A listing with a free index and no parameter point would
      --   be filled with every variable sent to 0 — a `resource` line that is wrong and that
      --   `#sys_resource` would then agree with, because both walks made the same substitution.
      if hasFreeIndex rp && file.witness.isEmpty && over.isEmpty then
        refused := f :: refused
        IO.println s!"REFUSED  {f}: contains a FREE INDEX and states no `witness`, and this script \
                      declares no point for it.  Add `params`/`witness` to the listing, or a \
                      `pointOverrides` entry naming the file — the figures must not be computed \
                      with every variable at 0."
        continue
      let rline := renderResourceOf file
      let sline := renderSpec P env rp
      -- ⚠ `runtime_us` IS GONE FROM `renderMachine`.  A deadline is a property of a MISSION, not of
      --   a machine; `machineSupply` states the six supplies and `machineTunables` the seven atomic
      --   latencies, and `Pins` carries the boundary at which each bites.
      let mline := renderMachine M
      -- ⚠ REPLACE EACH BLOCK IN PLACE.  Appending would leave two, and `parseBlockKV` reads BOTH —
      --   a stale one and a fresh one would silently merge into one contradictory declaration.
      let ls := (src.splitOn "\n").map (fun l =>
        let t := l.trim
        if t.startsWith "resource" then rline
        else if t.startsWith "spec" then sline
        else if t.startsWith "machine" then mline
        else l)
      -- ★ A LISTING THAT HAS NO `spec`/`machine` BLOCK YET GAINS ONE, immediately after `resource`
      --   — so this script is idempotent on a file it has already processed and additive on one it
      --   has not.
      let hasSpec := ls.any (fun l => (l.trim).startsWith "spec")
      let hasMach := ls.any (fun l => (l.trim).startsWith "machine")
      let ls := ls.flatMap (fun l =>
        if (l.trim).startsWith "resource" then
          [l] ++ (if hasSpec then [] else [sline]) ++ (if hasMach then [] else [mline])
        else [l])
      IO.FS.writeFile path (String.intercalate "\n" ls)
      IO.println s!"{f}: {(countedKeysOf file).length} resource + \
                   {(specKeys P env rp).length} spec + \
                   {(machineSupply M).length + (machineTunables M).length} machine keys ({M.name})"
  -- ⚠⚠ **A SCRIPT THAT PRINTS A REFUSAL AND EXITS 0 IS A SCRIPT WHOSE REFUSALS NOBODY READS.**
  --   CI runs this through `lake env lean --run`; the exit code is the only channel it watches.
  if !refused.isEmpty then
    throw (IO.userError s!"FillSysResource: {refused.length} listing(s) REFUSED — \
                           {String.intercalate ", " refused.reverse}")
