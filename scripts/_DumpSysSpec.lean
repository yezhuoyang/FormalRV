/-
  scripts/_DumpSysSpec.lean — MEASURE the system-parameter columns on the shipped corpus.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/_DumpSysSpec.lean

  ⚠⚠ EVERY PARAMETER COMES FROM THE FILE.  `paramsOf file.tunables` — not a default, not a literal.
  A listing that under-declares its tunables is REFUSED here rather than silently defaulted, which
  is the whole point of moving the machine block into the text.

  ★ `cover` IS THE NEW COLUMN.  `named` logical patches versus the `patches=` an `idle_extract`
  declares: every live logical qubit is extracted and decoded every round, and `idleExtractOK`
  refuses a listing whose coverage does not reach its patch count.
-/
import FormalRV.QParamSpecSys.Spec

open FormalRV.QParamSys FormalRV.QParamSys.Parser FormalRV.QParamSpecSys
open FormalRV.System.SysProg

def files : List String :=
  ["01_primer", "10_DJ", "20_Grover", "30_MeasAdder", "ex_DJ", "ex_MeasAdder",
   "90_PhysExtraction_d3", "95_ParallelExtraction_d3", "96_ParallelMagic_d3"]

/-- **THE ATOMIC PARAMETERS, READ OFF THE FILE'S OWN `# holds` LINE.**

⚠⚠ NO DEFAULT AND NO FALLBACK.  A listing that does not declare all eight is REFUSED here.  The
whole reason the machine block moved into the text is that a silent `getD` gave two modules two
different distances and nobody noticed; an `Option` that a caller must destructure cannot do that. -/
def paramsOfHolds (h : List (String × Nat)) : Option SysParams := do
  let k : String → Option Nat := fun s => (h.find? (fun q => q.1 == s)).map Prod.snd
  let g1 ← k "gate1q"; let g2 ← k "gate2q"; let me ← k "measure"
  let rs ← k "request_ancilla"; let rt ← k "transit"; let dc ← k "decode_syndrome"
  let mg ← k "request_magic"; let fu ← k "pauli_frame_update"
  some { gate1qNs := g1, gate2qNs := g2, measureNs := me, resetNs := rs,
         routeLatencyNs := rt, decoderLatencyNs := dc, magicLatencyNs := mg, frameUpdateNs := fu }

def main : IO Unit := do
  IO.println "file                       bw    live  width  dec  mag route gates | ovl   named cover OK"
  for f in files do
    let src ← IO.FS.readFile ("FormalRV/System/Exercises/" ++ f ++ ".sysprog")
    match Parser.parseFile src with
    | .error e => IO.println s!"REFUSED {f}: {e}"
    | .ok file =>
      match paramsOfHolds file.header.holds with
      | none => IO.println s!"{f}: UNDER-DECLARED `# holds` — {file.header.holds.map Prod.fst}"
      | some P =>
        -- ⚠ `90_*` carries no `witness`; its `R` is supplied here exactly as `#sys_resource … with`.
        let env : String → Nat := fun s => if s == "R" then 3 else file.env s
        let p := resolved file
        let s := specOf P env p
        IO.println s!"{f}  bw={s.bandwidth} live={s.peakQubits} width={s.peakWidth} \
                      dec={s.peakDecode} mag={s.peakMagic} route={s.peakRoute} gates={s.peakGates} | ovl={s.overlap} \
                      named={patchesNamed env p} cover={idleCover env p} \
                      OK={idleExtractOK env p}"
