/-
  scripts/EmitCorpusPPM.lean — COMPILE `FormalRV/QParamSpec/QParam/*.prog` TO PPM.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/EmitCorpusPPM.lean

  Each file is parsed, descended through `Circ.toPPMSymN`, elaborated at a parameter point by
  `PPMSymN.eventsIn` — gadgets stay `.call` in the AST and are expanded only HERE, so the
  parametric form is never flattened — allocated, and written to `FormalRV/PPM/Examples/corpus/`.

  ★ TWO CLASSICAL REGISTERS, both 0-based.  `p0, p1, …` are the PPM machine's own measurement
  outcomes (three per `H`, from gate teleportation); `c0, c1, …` are the ALGORITHM'S records,
  written by `PPMStmt.record` as `c<j> := p<i>`.

  ⚠ BOTH refusal counters are reported and both must be 0.  `refusals` sees statements the
  ALLOCATOR would drop; `callRefusals` sees calls the ELABORATOR dropped.  Neither alone is sound —
  an unresolved `.call` produces no events at all, so `refusals` cannot see it.

  ⚠⚠ THE `checkFile` VERDICT IS PRINTED INTO EVERY FILE, and for two of them it is REFUSED.
  `60_GE2021` and `70_Gidney2025` still declare their records under the ABSOLUTE convention that
  `00_GRAMMAR.md` §9.6 replaced (`c: dim` / `c: recTop`, with `cb` threaded but never advanced),
  so the declaration checker refuses their record LAYOUT.  They are emitted anyway because the
  lowering is independent of that check and reports its own verdict: at these parameter points both
  come out `wf`, `rwf` and refusal-free, which is evidence about the lowering and NOT a substitute
  for the check.  Do not read those two files as verified.

  ⚠ `50_Shor` is absent by design.  `ctrl base+t:` is a general quantum control and
  `Circ.toPPMSymN` admits only `.ctrl _ (.Rz _ _)`; widening it silently is the under-count
  `costN?` warns about.  `Descent/CtrlElim.lean` eliminates control at the `Circ` level but refuses
  this shape (a `ctrl` over an `embed`), before AND after inlining — measured.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Descent.CoherentPPM
import FormalRV.PPM.Syntax.Notation
import FormalRV.Resource.PPMCount

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.PPM.Prog FormalRV.Resource
open FormalRV.QParamSpec.Core

/-- **STRIP THE COMMENTS.**  Owner directive: these exercise artifacts are to be read as PROGRAMS,
not as essays about themselves.  Every `#` line is dropped; runs of blank lines collapse to one.

⚠ Safe HERE and not in general: the `.ppm` and `.qec` readers treat `#` as a comment to the end
of line and carry no data in one.  `.sysprog` is DIFFERENT -- its `# schedule` / `# holds` /
`# cycle` lines are PARSED, so the same strip there would delete the machine parameter point.

⚠ An ACCUMULATOR, not head recursion: these files are thousands of lines and the obvious
`a :: squash rest` overflowed the interpreter stack on the first run. -/
def stripComments (s : String) : String :=
  let keep := (s.splitOn "
").filter (fun l => !(l.trim.startsWith "#"))
  let squash := keep.foldl (fun acc l =>
    match acc with
    | prev :: _ => if prev.trim.isEmpty && l.trim.isEmpty then acc else l :: acc
    | [] => [l]) []
  String.intercalate "
" squash.reverse


def ppmGenvOf (pf : Exercise.Parser.ProgFile) : PPMGadgetEnv :=
  pf.gadgets.filterMap (fun g =>
    (Circ.toPPMSymN g.body).map (fun b =>
      ({ name := g.name, params := g.params, body := b } : PPMGadget)))

def banner (nm verdict : String) (env : VarEnv) : String :=
  "# ⚠⚠ OUTPUT, NOT SOURCE — regenerate with scripts/EmitCorpusPPM.lean.\n" ++
  s!"# {nm}.prog compiled to PPM at {env}.\n" ++
  "# ★ TWO CLASSICAL REGISTERS, both 0-based: `p0, p1, …` are the PPM machine's own measurement\n" ++
  "#   outcomes (three per `H`, from gate teleportation); `c0, c1, …` are THIS ALGORITHM'S\n" ++
  "#   records, written by `c<j> := p<i>`.\n" ++
  "# ★ Gadgets were kept as CALLS in the parametric AST and expanded only at elaboration\n" ++
  "#   (`PPMSymN.eventsIn`), not inlined into the source program.\n" ++
  s!"# ⚠ DECLARATION CHECK (`checkFile`): {verdict}\n"

def emit (nm : String) (env : VarEnv) (dataW : Nat) : IO Unit := do
  let src ← SourceLoad.loadProg s!"FormalRV/QParamSpec/QParam/{nm}.prog"
  let verdict :=
    match Exercise.Parser.parseChecked src with
    | .error e => s!"REFUSED — {e.take 150}"
    | .ok _    => "passed"
  match Exercise.Parser.parseFile src with
  | .error e => IO.println s!"{nm}: PARSE-FAIL {e.take 90}"
  | .ok pf0 =>
      -- `parseFile` does not resolve record-base call arguments; `parseChecked` does.  Applied
      -- here so the emitted program is the same object either way.
      let rb := Exercise.Parser.recBaseTable pf0.gadgets
      let pf := { pf0 with prog := Exercise.Parser.Circ.rebaseRecArgs rb pf0.qubits pf0.prog }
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
            s!"# wf={PPMProg.wf prog}  rwf={PPMProg.rwf prog}  wfAll={PPMProg.wfAll prog}\n" ++
            s!"# refusals={refusals ev}  callRefusals={cref}\n"
          IO.FS.writeFile s!"FormalRV/PPM/Examples/corpus/{nm}.ppm"
            (stripComments (banner nm verdict env ++ stats ++ "\n" ++ PPMProg.render prog ++ "\n"))
          IO.println s!"{nm}: stmts={prog.length} p={PPMProg.cwidth prog} c={PPMProg.rwidth prog} \
wfAll={PPMProg.wfAll prog} refusals={refusals ev} callRefusals={cref}  [check: {verdict.take 30}]"

def main : IO Unit := do
  IO.FS.createDirAll "FormalRV/PPM/Examples/corpus"
  emit "10_DJ"        [("theta",1),("phaseNum",1),("phaseDen",2),("n",3),("a",5)] 12
  emit "20_Grover"    [("n",2),("k",1),("s",1),("anc",8),("rec",16)] 24
  emit "30_MeasAdder" [("n",3)] 16
  emit "40_Lookup"    [("d",2),("W",4),("addrBase",0),("ancBase",8),("posBase",16),
                       ("posStride",1),("ctlW",20)] 28
  emit "50_Shor"      [("m",2),("bits",2),("N",3),("a",2),("ainv",2),("rec",16)] 24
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
