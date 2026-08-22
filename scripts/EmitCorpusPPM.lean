import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Descent.CoherentPPM
import FormalRV.PPM.Syntax.Notation
import FormalRV.Resource.PPMCount

/-! **COMPILE THE `.prog` CORPUS TO PPM.**  Each file is parsed, descended through
    `Circ.toPPMSymN`, elaborated at a parameter point with `eventsIn` (gadgets kept as calls,
    expanded only here), allocated, and written out.

    ⚠ BOTH refusal counters are reported: `refusals` sees statements the ALLOCATOR would drop,
    `callRefusals` sees calls the ELABORATOR dropped.  Neither alone is sound. -/

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.PPM.Prog FormalRV.Resource
open FormalRV.QParamSpec.Core

def ppmGenvOf (pf : Exercise.Parser.ProgFile) : PPMGadgetEnv :=
  pf.gadgets.filterMap (fun g =>
    (Circ.toPPMSymN g.body).map (fun b =>
      ({ name := g.name, params := g.params, body := b } : PPMGadget)))

def banner (nm : String) (env : VarEnv) : String :=
  "# ⚠⚠ OUTPUT, NOT SOURCE — regenerate with scripts/EmitCorpusPPM.lean.\n" ++
  s!"# {nm}.prog compiled to PPM at {env}.\n" ++
  "# ★ TWO CLASSICAL REGISTERS, both 0-based: `p0, p1, …` are the PPM machine's own measurement\n" ++
  "#   outcomes (three per `H`, from gate teleportation); `c0, c1, …` are THIS ALGORITHM'S\n" ++
  "#   records, written by `c<j> := p<i>`.\n" ++
  "# ★ Gadgets were kept as CALLS in the parametric AST and expanded only at elaboration\n" ++
  "#   (`PPMSymN.eventsIn`), not inlined into the source program.\n"

def emit (nm : String) (env : VarEnv) (dataW : Nat) : IO Unit := do
  let src ← SourceLoad.loadProg s!"FormalRV/QParamSpec/QParam/{nm}.prog"
  match Exercise.Parser.parseChecked src with
  | .error e => IO.println s!"{nm}: PARSE-FAIL {e.take 90}"
  | .ok pf =>
      match Circ.toPPMSymN pf.prog with
      | none   => IO.println s!"{nm}: ARROW REFUSED (a general `ctrl` or a `prim`)"
      | some p =>
          let genv := ppmGenvOf pf
          let ev   := PPMSymN.eventsIn genv env [] 0 p
          let cref := PPMSymN.callRefusals genv env [] p
          let prog := (alloc dataW ⟨dataW + 1, 0, [], 0⟩ ev).1
          let stats :=
            s!"# stmts={prog.length}  width={PPMProg.width prog}\n" ++
            s!"# PPM register  p0..  cwidth={PPMProg.cwidth prog}\n" ++
            s!"# prog register c0..  rwidth={PPMProg.rwidth prog}\n" ++
            s!"# meas={countMeas prog}  correct={countCorrect prog}  magicT={countMagicT prog}\n" ++
            s!"# wf={PPMProg.wf prog}  rwf={PPMProg.rwf prog}\n" ++
            s!"# refusals={refusals ev}  callRefusals={cref}\n"
          IO.FS.writeFile s!"FormalRV/PPM/Examples/corpus/{nm}.ppm"
            (banner nm env ++ stats ++ "\n" ++ PPMProg.render prog ++ "\n")
          IO.println s!"{nm}: stmts={prog.length} p={PPMProg.cwidth prog} c={PPMProg.rwidth prog} \
wfAll={PPMProg.wfAll prog} refusals={refusals ev} callRefusals={cref}"

#eval show IO Unit from do
  IO.FS.createDirAll "FormalRV/PPM/Examples/corpus"
  emit "10_DJ"        [("theta",1),("phaseNum",1),("phaseDen",2),("n",3),("a",5)] 12
  emit "20_Grover"    [("n",2),("k",1),("s",1),("anc",8),("rec",16)] 24
  emit "30_MeasAdder" [("n",3)] 16
  emit "40_Lookup"    [("d",2),("W",4),("addrBase",0),("ancBase",8),("posBase",16),
                       ("posStride",1),("ctlW",20)] 28
  emit "50_Shor"      [("m",2),("bits",2),("N",3),("a",2),("ainv",2),("rec",16)] 24
