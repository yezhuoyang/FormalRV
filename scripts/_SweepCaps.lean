/-
  scripts/_SweepCaps.lean — ★★★ **IS `max_parallel_gates` A LIVE CONSTRAINT, OR A DECORATION?**

      LEAN_NUM_THREADS=4 lake build FormalRV.QParamSpecSys.Schedule && \
        lake env lean --run scripts/_SweepCaps.lean <dir>

  THE EXPERIMENT.  One circuit (`10_DJ`), its PROGRAM STRUCTURE FIXED — same 666 instructions, same
  17 gadgets, same calls, same loops — re-scheduled at a range of gate caps.  Only the `@t` prefixes
  move.  Then measure, in Lean, from the emitted TEXT:

    - the makespan, which must RISE as the cap falls if the cap binds;
    - `peak_gates`, which must never EXCEED the cap it was scheduled at;
    - `siteExclusive`, which must hold at EVERY cap — an optimisation that breaks a system
      constraint is not an optimisation.

  ⚠⚠ **A BOUND NOTHING RESPONDS TO IS A BOUND IN NAME ONLY.**  If the makespan were invariant to this
  knob, `max_parallel_gates` would be a number written in a block and read by a scheduler that
  ignores it — which is precisely the class of defect this rail keeps finding.  The sweep is what
  tells a live constraint from a decorative one, and it is not a claim that can be made by reading
  the code.
-/
import FormalRV.QParamSpecSys.Schedule

open FormalRV.QParamSys FormalRV.QParamSys.Parser FormalRV.QParamSpecSys
open FormalRV.System.SysProg

/-- The atomic parameters, off the file's own `# holds` line.  ⚠ No default: under-declaration is
REFUSED here rather than filled in. -/
def paramsOfHolds (h : List (String × Nat)) : Option SysParams := do
  let k : String → Option Nat := fun s => (h.find? (fun q => q.1 == s)).map Prod.snd
  let g1 ← k "gate1q"; let g2 ← k "gate2q"; let me ← k "measure"
  let rs ← k "request_ancilla"; let rt ← k "transit"; let dc ← k "decode_syndrome"
  let mg ← k "request_magic"; let fu ← k "pauli_frame_update"
  some { gate1qNs := g1, gate2qNs := g2, measureNs := me, resetNs := rs,
         routeLatencyNs := rt, decoderLatencyNs := dc, magicLatencyNs := mg, frameUpdateNs := fu }

def caps : List Nat := [1, 2, 3, 4, 6, 8, 12, 16, 32, 256]
def prefix_ : String := "g"

def main (args : List String) : IO Unit := do
  let dir := args.headD "/tmp/sweep"
  let pre := (args.drop 1).headD prefix_
  let cs := if pre == "g" then caps else if pre == "d" then [1,2,4,6,8,16,64] else [1,2,4,8,32]
  IO.println "cap  makespan_ns   peak_gates  peak_routes  peak_dec  ops   siteExclusive  cap_respected"
  for g in cs do
    let path := dir ++ "/" ++ pre ++ toString g ++ ".sysprog"
    let src ← IO.FS.readFile path
    match Parser.parseFile src with
    | .error e => IO.println s!"REFUSED g={g}: {e}"
    | .ok fl =>
      match paramsOfHolds fl.header.holds with
      | none => IO.println s!"g={g}: UNDER-DECLARED `# holds`"
      | some P =>
        let p := resolved fl
        let s := specOf P fl.env p
        -- ★ THE TWO THINGS THAT MUST HOLD AT EVERY POINT OF THE SWEEP.
        -- ⚠⚠ COMPARE THE AXIS BEING SWEPT, NOT ALWAYS `gates`.  The first version of this line read
        --   `s.peakGates ≤ g` for every sweep, so the routes sweep reported `cap_respected=false`
        --   at routes=1 — comparing FOUR GATES against a ONE-ROUTE cap.  A column that answers a
        --   question nobody asked reads as a violation, and I nearly reported one.
        let peakOfAxis := if pre == "d" then s.peakDecode else if pre == "r" then s.peakRoute
                          else s.peakGates
        let respected := decide (peakOfAxis ≤ g)
        let excl := siteExclusive P fl.env p
        IO.println s!"{g}\t{s.runtimeNs}\t{s.peakGates}\t{s.peakRoute}\t{s.peakDecode}\t\
                      {(costOf p).ops}\t{excl}\t{respected}"
