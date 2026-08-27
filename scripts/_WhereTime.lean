/-
  scripts/_WhereTime.lean — ⚠ MEASURE BEFORE OPTIMISING AGAIN.

  Two optimisations, two negative results: sharing `tasksOfRegion` across the four file-level
  functions changed nothing, and computing `releaseOf` once per task instead of six times changed
  nothing.  Both were real redundancies and neither was the cost.  This prints per-region progress
  so the next change is aimed at something measured rather than something plausible.
-/
import FormalRV.QParamSpecSys.Schedule

open FormalRV.QParamSys FormalRV.QParamSys.Parser FormalRV.QParamSpecSys
open FormalRV.System.SysProg

def paramsOfHolds (h : List (String × Nat)) : Option SysParams := do
  let k : String → Option Nat := fun s => (h.find? (fun q => q.1 == s)).map Prod.snd
  let g1 ← k "gate1q"; let g2 ← k "gate2q"; let me ← k "measure"
  let rs ← k "request_ancilla"; let rt ← k "transit"; let dc ← k "decode_syndrome"
  let mg ← k "request_magic"; let fu ← k "pauli_frame_update"
  some { gate1qNs := g1, gate2qNs := g2, measureNs := me, resetNs := rs,
         routeLatencyNs := rt, decoderLatencyNs := dc, magicLatencyNs := mg, frameUpdateNs := fu }

def main (args : List String) : IO Unit := do
  let f := args.headD "30_MeasAdder"
  let src ← IO.FS.readFile ("FormalRV/System/Exercises/" ++ f ++ ".sysprog")
  match Parser.parseFile src with
  | .error e => IO.println s!"REFUSED: {e}"
  | .ok fl0 =>
    match paramsOfHolds fl0.header.holds with
    | none => IO.println "UNDER-DECLARED"
    | some P =>
      let fl := { fl0 with witness := ("R", 3) :: fl0.witness }
      let ms := let b := parseBlockKV "machine" src
                if b.isEmpty then machineSupply FormalRV.System.Machine.surface_d3 else b
      let bg := backgroundOf P fl.env fl
      let cap := capOf ms
      IO.println s!"=== {f}: {(regionsOf fl).length} regions ==="
      -- ★ STAGE 1 ALONE: how long does merely BUILDING the tasks take, per region?
      for r in regionsOf fl do
        let t0 ← IO.monoMsNow
        let ts := tasksOfRegion P fl.env fl.gadgets r.2
        let t1 ← IO.monoMsNow
        -- ★ STAGE 2: analysing them.
        let tight := scheduleTight P bg cap ts
        let t2 ← IO.monoMsNow
        IO.println s!"{r.1}\ttasks={ts.length}\tbuild={t1-t0}ms\tanalyse={t2-t1}ms\ttight={tight}"
