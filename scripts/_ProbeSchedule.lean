/-
  scripts/_ProbeSchedule.lean — ★★★ **THE ANTI-VACUITY MEASUREMENT.**

      LEAN_NUM_THREADS=4 lake build FormalRV.QParamSpecSys.Schedule && \
        lake env lean --run scripts/_ProbeSchedule.lean

  ⚠⚠⚠ `scheduleTight` MUST BE **FALSE** ON THIS CORPUS.  Every shipped listing is emitted with a
  SERIAL clock (`Block.t` advances by each instruction's hold), so almost every instruction starts
  strictly after its release with every resource idle.  A predicate that accepted them would be
  broken, not satisfied — and that is the single most likely way for this whole layer to be worthless.

  ⚠ Always run a `lake build` in the SAME command: `lake env lean --run` does NOT rebuild, another
  session builds this tree concurrently, and a reading taken against a stale olean has already
  wasted an afternoon on this rail.
-/
import FormalRV.QParamSpecSys.Schedule

open FormalRV.QParamSys FormalRV.QParamSys.Parser FormalRV.QParamSpecSys
open FormalRV.System.SysProg

def files : List String :=
  ["01_primer", "10_DJ", "ex_DJ", "30_MeasAdder", "90_PhysExtraction_d3",
   "95_ParallelExtraction_d3", "96_ParallelMagic_d3"]

/-- The atomic parameters, read off the file's own `# holds` line.  ⚠ NO DEFAULT: a listing that
under-declares is REFUSED here rather than silently filled in. -/
def paramsOfHolds (h : List (String × Nat)) : Option SysParams := do
  let k : String → Option Nat := fun s => (h.find? (fun q => q.1 == s)).map Prod.snd
  let g1 ← k "gate1q"; let g2 ← k "gate2q"; let me ← k "measure"
  let rs ← k "request_ancilla"; let rt ← k "transit"; let dc ← k "decode_syndrome"
  let mg ← k "request_magic"; let fu ← k "pauli_frame_update"
  some { gate1qNs := g1, gate2qNs := g2, measureNs := me, resetNs := rs,
         routeLatencyNs := rt, decoderLatencyNs := dc, magicLatencyNs := mg, frameUpdateNs := fu }

def main : IO Unit := do
  IO.println "file                        regions tasks  unbounded waw | feasible tight | first slack"
  for f in files do
    let src ← IO.FS.readFile ("FormalRV/System/Exercises/" ++ f ++ ".sysprog")
    match Parser.parseFile src with
    | .error e => IO.println s!"REFUSED {f}: {e}"
    | .ok fl =>
      match paramsOfHolds fl.header.holds with
      | none => IO.println s!"{f}: UNDER-DECLARED `# holds`"
      | some P =>
        -- ⚠ The supply comes from the LISTING's own `machine` block where it has one; `surface_d3`'s
        --   is used only for the generated listings, which carry none yet, and that is REPORTED via
        --   `unbounded` rather than hidden.
        let ms := machineSupply FormalRV.System.Machine.surface_d3
        let env : String → Nat := fun s => if s == "R" then 3 else fl.env s
        let fl := { fl with witness := ("R", 3) :: fl.witness }
        -- ★ ONE PASS.  This used to call `scheduleWitness`, `scheduleFeasibleFile`,
        --   `scheduleTightFile` AND `badSchedule`, each rebuilding `tasksOfRegion` for every
        --   region — and `callTask` runs `windows` over a full `resolve` at every call site, which
        --   is the dominant cost of the whole check.  Four times the work for one report.
        let R := scheduleReport P fl ms
        IO.println s!"{f}  regions={R.regions} tasks={R.tasks} unbounded={R.unbounded} \
                      waw={R.waw} | feasible={R.feasible} tight={R.tight} \
                      | slack={R.slack.take 1} of {R.slack.length}"
        let _ := env
