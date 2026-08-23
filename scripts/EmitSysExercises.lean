/-
  scripts/EmitSysExercises.lean — THE CORPUS AT THE LOWEST LEVEL, AS `.sysprog` LISTINGS.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/EmitSysExercises.lean

  Writes `FormalRV/System/Exercises/*.sysprog`: each corpus example carried all the way down —

      .prog → Circ → PPMSymN → PPM → surfaceSerial d → LayeredPPM → SysProg → listing

  — where every line is a SYSTEM CALL (`measure`, `decode_syndrome`, `request_magic`,
  `request_ancilla`, `gate1q`, `gate2q`, `transit`, `pauli_frame_update`) at an explicit cycle
  offset, which is the form `ftq_vm` audits.

  ⚠⚠ **`sched` IS THE WRONG TOOL HERE AND `System/PPMListing.lean` SAYS SO.**  `System/Compile.lean`'s
  `sched : QecProgS → SysProg` is the shipped scheduler for `shorI`; its duration model is built from
  `holdCycles d`, and `QecProgS` has no batch constructor, so a PPM LAYER is not expressible in the
  language it reads.  The PPM route is `surfaceSerial`/`surfaceListing`, and that is what this uses.

  ⚠ **`lowerCirc` IS ALSO THE WRONG TOOL**, for a different reason: it maps `.X`, `.CX`, `.H`,
  `.Rz`, `.measure` and `.cif` ALL to `.skip`, keeping only Toffolis/QFT/modMul.  That is right for
  pricing Shor, where Cliffords are free beside T — but `10_DJ` is entirely H/CX/measure and would
  lower to the EMPTY program.  Measured, not assumed.

  ★ THE HEADER IS THE COMPILER'S OWN TABLE.  `surfaceHolds d` is `opHold`'s value at every opcode it
  names, for every `d` — not a transcription of it — so the listing cannot drift from the model it
  was scheduled under.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Descent.CoherentPPM
import FormalRV.Resource.PPMCount
import FormalRV.System.SurfacePPMListing

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.PPM.Prog FormalRV.Resource
open FormalRV.QParamSpec.Core
open FormalRV.System.SurfacePPMListing

/-- d = 27, react = 10, one factory — the `ge2021-d27-1factory` machine. -/
def DIST : Nat := 27
def REACT : Nat := 10
def FACTORIES : Nat := 1

def ppmGenvOf (pf : Exercise.Parser.ProgFile) : PPMGadgetEnv :=
  pf.gadgets.filterMap (fun g =>
    (Circ.toPPMSymN g.body).map (fun b =>
      ({ name := g.name, params := g.params, body := b } : PPMGadget)))

def buildPPM (nm : String) (env : VarEnv) (dataW : Nat) : IO (Option PPMProg) := do
  let src ← SourceLoad.loadProg s!"FormalRV/QParamSpec/QParam/{nm}.prog"
  match Exercise.Parser.parseFile src with
  | .error _ => return none
  | .ok pf0 =>
      let rb := Exercise.Parser.recBaseTable pf0.gadgets
      let pf := { pf0 with prog := Exercise.Parser.Circ.rebaseRecArgs rb pf0.qubits pf0.prog }
      match Circ.toPPMSymN pf.prog with
      | none   => return none
      | some p => return some (alloc dataW ⟨dataW + 1, 0, [], 0⟩
                                 (PPMSymN.eventsIn (ppmGenvOf pf) env [] 0 p)).1

def NL : String := "\n"

def emit (nm : String) (env : VarEnv) (dataW : Nat) : IO Unit := do
  match ← buildPPM nm env dataW with
  | none => IO.println s!"{nm}: no PPM (the arrow refused the program)"
  | some prog =>
      let B    := surfaceSerial DIST (by decide) prog
      let body := surfaceListing DIST REACT FACTORIES B
      let magic := countMagicT prog + countMagicCCZ prog
      let prov :=
        s!"# {nm} — THE CORPUS EXAMPLE AT THE SYSTEM LEVEL.  GENERATED; regenerate with\n" ++
        s!"#   scripts/EmitSysExercises.lean.  Parameter point: {env}.\n" ++
        s!"# CHAIN: .prog -> Circ -> PPMSymN -> PPM ({prog.length} stmts) -> surfaceSerial {DIST}\n" ++
        s!"#        -> LayeredPPM -> SysProg.  Every line below is a SYSTEM CALL at a cycle offset.\n" ++
        s!"# Logical measurements: {countMeas prog}.  T/CCZ magic: {magic}.\n" ++
        (if magic == 0 then "" else
          s!"# ⚠ the {magic} magic injections are scheduled here as holds, but the QEC merge\n" ++
          "#   schedule does not route them — see FormalRV/QEC/Exercises/.\n") ++
        "# ⚠ The two `# schedule`/`# holds` lines below are the COMPILER'S OWN TABLE (`surfaceHolds`\n" ++
        "#   is `opHold` at every opcode, for every d), not a transcription — the VM parses them.\n"
      IO.FS.writeFile s!"FormalRV/System/Exercises/{nm}.sysprog" (prov ++ body)
      IO.println s!"{nm}: {(prov ++ body).length} bytes, {((prov ++ body).splitOn NL).length} lines"

def main : IO Unit := do
  IO.FS.createDirAll "FormalRV/System/Exercises"
  emit "10_DJ"        [("theta",1),("phaseNum",1),("phaseDen",2),("n",3),("a",5)] 12
  emit "20_Grover"    [("n",2),("k",1),("s",1),("anc",8),("rec",16)] 24
  emit "30_MeasAdder" [("n",3)] 16
  emit "40_Lookup"    [("d",2),("W",4),("addrBase",0),("ancBase",8),("posBase",16),
                       ("posStride",1),("ctlW",20)] 28
  emit "60_GE2021"
    [("bits",2),("cm",1),("N",3),("Ninv",3),("pBase",0),("wBase",4),("accBase",8),
     ("addBase",10),("wExp",1),("wMul",1),("W",1),("w",2),("gSep",1),("pieceLen",1),
     ("addrZone",14),("expWire",20),("recBase",24),("numMults",1),("numWin",1),
     ("numWinMul",1),("tSize",2),("ctrl",30),("cb",0),("nA",1),
     ("ehM",2),("ehL",0),("ehD",2),("dim",64)] 68
  emit "70_Gidney2025"
    [("P",1),("m",2),("mx",1),("my",1),("D",2),("cl",1),("ell",1),("f",1),
     ("w1",1),("W1",2),("w3",1),("W3a",1),("W3b",1),("w4",1),("W4",1),
     ("trunc",1),("maskBits",1),("gradBits",1),("top",64),("recTop",64),("ehLogD",1),
     ("expBase",0),("dlogBase",8),("accBase",16),("resBase",24),("helpBase",32),
     ("addrBase",40),("ppBase",44),("recBase",48),("gradBase",52),("cb",0),
     ("primeStride",4),("offL1",0),("offL3a",0),("offL3b",0),("offL3c",0),("offL4",0)] 72

#eval main
