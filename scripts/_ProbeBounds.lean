/-
  scripts/_ProbeBounds.lean — ★★★ **LOWER BOUND vs ACHIEVED, PER REGION.**

      LEAN_NUM_THREADS=4 lake build FormalRV.QParamSpecSys.Bounds && \
        lake env lean --run scripts/_ProbeBounds.lean

  ⚠ Always build in the SAME command: `lake env lean --run` does not rebuild, and this tree is edited
  concurrently.  Check the listings' mtimes either side of the run.

  THE READING:  `crit` is the longest path (no hardware beats it);  `area` is total work over
  capacity (no dependence structure beats it);  `LB = max` of the two;  `ach` is what the emitter's
  greedy schedule actually did.  `LB == ach` ⇒ **provably optimal**.
-/
import FormalRV.QParamSpecSys.Bounds

open FormalRV.QParamSys FormalRV.QParamSys.Parser FormalRV.QParamSpecSys
open FormalRV.System.SysProg

-- ★ ALL ELEVEN SHIPPED LISTINGS.  A bound tested on four is a bound tested on the four that
--   happened to be quick.  ⚠ The two big paper listings are LAST: they are deliberately still
--   SERIAL (their idle-extraction background exceeds surface_d3 decoders), so they are the
--   control for "the bound is not just measuring the scheduler agreeing with itself".
def files : List String :=
  ["01_primer", "ex_DJ", "10_DJ", "96_ParallelMagic_d3", "95_ParallelExtraction_d3",
   "90_PhysExtraction_d3", "30_MeasAdder", "ex_MeasAdder", "20_Grover",
   "60_GE2021", "70_Gidney2025"]

def paramsOfHolds (h : List (String × Nat)) : Option SysParams := do
  let k : String → Option Nat := fun s => (h.find? (fun q => q.1 == s)).map Prod.snd
  let g1 ← k "gate1q"; let g2 ← k "gate2q"; let me ← k "measure"
  let rs ← k "request_ancilla"; let rt ← k "transit"; let dc ← k "decode_syndrome"
  let mg ← k "request_magic"; let fu ← k "pauli_frame_update"
  some { gate1qNs := g1, gate2qNs := g2, measureNs := me, resetNs := rs,
         routeLatencyNs := rt, decoderLatencyNs := dc, magicLatencyNs := mg, frameUpdateNs := fu }

def main : IO Unit := do
  for f in files do
    let src ← IO.FS.readFile ("FormalRV/System/Exercises/" ++ f ++ ".sysprog")
    match Parser.parseFile src with
    | .error e => IO.println s!"REFUSED {f}: {e}"
    | .ok fl =>
      match paramsOfHolds fl.header.holds with
      | none => IO.println s!"{f}: UNDER-DECLARED `# holds`"
      | some P =>
        let fl := { fl with witness := ("R", 3) :: fl.witness }
        -- ⚠⚠⚠ THE LISTING'S OWN `machine` BLOCK, NOT A PRESET.  Hardcoding `surface_d3` priced
        --   `96_ParallelMagic_d3` — which targets the FOUR-factory bank — against ONE factory,
        --   and reported a lower bound of 580 000 against an achieved 145 000.  A bound
        --   ABOVE the achieved makespan is only possible for an INFEASIBLE schedule, which
        --   is exactly what measuring against the wrong machine manufactures.
        let ms := let b := parseBlockKV "machine" src
                  if b.isEmpty then machineSupply FormalRV.System.Machine.surface_d3 else b
        let cap := capOf ms
        IO.println s!"\n=== {f} ==="
        IO.println "region                          tasks   crit      area      LB        achieved  optimal"
        let mut nOpt := 0
        let mut nTot := 0
        for r in regionsOf fl do
          let ts := rebaseTasks (tasksOfRegion P fl.env fl.gadgets r.2)
          if ts.isEmpty then continue
          let c := criticalPathFast P ts
          let a := areaBoundAll cap ts
          let lb := lowerBoundFast P cap ts
          let ac := achievedMakespan ts
          let opt := isProvablyOptimalFast P cap ts
          nTot := nTot + 1
          if opt then nOpt := nOpt + 1
          IO.println s!"{r.1}\t{ts.length}\t{c}\t{a}\t{lb}\t{ac}\t{opt}"
        -- ⚠⚠ THE COMPANION.  "k regions optimal" means nothing without the denominator, and a file
        --   whose regions are all singletons would score 100% while proving nothing.
        IO.println s!"  ★ {nOpt}/{nTot} regions PROVABLY OPTIMAL"
