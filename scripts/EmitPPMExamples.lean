/-
  scripts/EmitPPMExamples.lean — REGENERATE `FormalRV/PPM/Examples/*.ppm`.

      LEAN_NUM_THREADS=2 lake env lean --run scripts/EmitPPMExamples.lean

  ⚠⚠ THE `.ppm` FILES ARE **OUTPUT**, NOT SOURCE.  Their Lean objects are produced by compiling
  `Exercise/programs/*.prog`; the text is printed FROM them by `PPMProg.render`.  A `.qec`-style
  `ppm_def` binding does not exist yet, so nothing parses these back.  Editing one changes nothing.

  ⚠ THE GADGETS ARE INLINED.  `Circ.toPPMSymN` refuses `.call`, so every gadget is expanded first
  (`Circ.expand`, fuel 8).  That is Phase L0 of `REFACTOR_PLAN_LOWER_LAYERS.md` — "`PPMSymN` gains
  `call`" — still undone, and its cost is exactly this: loops and gadget structure are gone from the
  emitted program, and the result is a GROUND program at one parameter point, not a parametric one.

  ⚠ ONE OF THE FIVE DOES NOT COMPILE (measured 2026-08-22: Lookup now does; only Shor refuses),
  and the reason is in `toPPMSymN`'s refusal set
  (`.prim`, `.call`, and a general `.ctrl` — only `.ctrl _ (.Rz _ _)` is admitted):
    * `Shor.prog:132` has `ctrl base+t:` over arithmetic — a general quantum control;
    * `Lookup.prog` controls `CCX`/`CX` the same way.
  Neither is a defect in the program: it is the coherent fragment's boundary, and the header of
  `Descent/CoherentPPM.lean` states why widening it silently would be an under-count.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.Descent.CoherentPPM
import FormalRV.PPM.Syntax.Notation
import FormalRV.Resource.PPMCount
open FormalRV.Shor.Program FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM FormalRV.PPM.Prog FormalRV.Resource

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

def genvOf (pf : Exercise.Parser.ProgFile) : GadgetEnv :=
  pf.gadgets.map (fun g => ({ name := g.name, params := g.params, body := g.body } : GadgetDef))
/-- ⚠⚠ THE BANNER EVERY GENERATED FILE CARRIES, AND WHY IT LIVES HERE.

It was hand-written into `10_DJ.ppm` — a GENERATED file — and the first regeneration deleted it,
which is what always happens to a note added to an output. Emitted from the generator, it survives.
-/
def banner : String :=
  "# ⚠⚠ OUTPUT, NOT SOURCE — do not edit; regenerate with scripts/EmitPPMExamples.lean.\n" ++
  "# Ground `PPMProg.render` at ONE parameter point: loops unrolled, gadgets inlined, and nothing\n" ++
  "# parses it back. ⇒ The PARAMETRIC form is the `.qppm` corpus in FormalRV/QParamSpecPPM/QParamPPM/.\n" ++
  "# ★ TWO CLASSICAL REGISTERS, both 0-based: `p0, p1, …` are the PPM machine's own measurement\n" ++
  "#   outcomes (three per `H`, from gate teleportation); `c0, c1, …` are THIS ALGORITHM'S records,\n" ++
  "#   written by `c<j> := p<i>`. Before they were split, one flat `c` register held both and an\n" ++
  "#   algorithm's answer sat at an index determined by how many rotations happened to precede it.\n"

def emit (nm out : String) (env : VarEnv) (dataW : Nat) (hdr : String) : IO Unit := do
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg s!"Exercise/programs/{nm}.prog"
  match Exercise.Parser.parseChecked src with
  | .error e => IO.println s!"PARSE-FAIL {nm}: {e.take 60}"
  | .ok pf =>
      match lower env [] dataW (Circ.expand (genvOf pf) 8 pf.prog) with
      | none => IO.println s!"REFUSED {nm}"
      | some p =>
          let stats := s!"# stmts={p.length}  width={PPMProg.width p}\n" ++
                       s!"# PPM register  p0..   cwidth={PPMProg.cwidth p}  (the machine's own outcomes)\n" ++
                       s!"# prog register c0..   rwidth={PPMProg.rwidth p}  (THIS ALGORITHM'S RECORDS)\n" ++
                       s!"# meas={countMeas p}  correct={countCorrect p}  magicT={countMagicT p}  magicCCZ={countMagicCCZ p}\n" ++
                       s!"# wf={PPMProg.wf p}  rwf={PPMProg.rwf p}\n"
          IO.FS.writeFile s!"FormalRV/PPM/Examples/{out}" (stripComments (banner ++ hdr ++ stats ++ "\n" ++ PPMProg.render p ++ "\n"))
          IO.println s!"  wrote {out}  stmts={p.length} width={PPMProg.width p} meas={countMeas p} wf={PPMProg.wf p}"
def main : IO Unit := do
  emit "DJ" "10_DJ.ppm" [("n",3),("a",5),("rec",8)] 20
    "# DJ, COMPILED TO PPM from Exercise/programs/DJ.prog at n=3, a=5, rec=8.\n# GENERATED - do not edit. Regenerate with scripts/EmitPPMExamples.lean.\n# The .prog gadgets were INLINED (Circ.expand fuel 8) because Circ.toPPMSymN refuses `.call`.\n"
  emit "Grover" "20_Grover.ppm" [("n",2),("k",1),("s",1),("anc",8),("rec",16)] 24
    "# Grover, COMPILED TO PPM from Exercise/programs/Grover.prog at n=2, k=1, s=1, anc=8, rec=16.\n# GENERATED - do not edit.\n# Gadgets INLINED (Circ.expand fuel 8): Circ.toPPMSymN refuses `.call`.\n"
  emit "MeasAdder" "30_MeasAdder.ppm" [("n",3)] 24
    "# MeasAdder, COMPILED TO PPM from Exercise/programs/MeasAdder.prog at n=3.\n# GENERATED - do not edit.\n# Gadgets INLINED (Circ.expand fuel 8): Circ.toPPMSymN refuses `.call`.\n"
  emit "Lookup" "40_Lookup.ppm" [("d",2),("W",4),("addrBase",0),("ancBase",8),("posBase",16),("posStride",1),("ctrl",20)] 24
    "# Lookup\n"
  emit "Shor" "50_Shor.ppm" [("m",2),("bits",2),("N",3),("a",2),("ainv",2),("rec",16)] 24
    "# Shor\n"
#eval! main
