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

  ⚠ TWO OF THE FIVE DO NOT COMPILE AT ALL, and the reason is in `toPPMSymN`'s refusal set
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
def genvOf (pf : FormalRV.QParamSpec.Parser.ProgFile) : GadgetEnv :=
  pf.gadgets.map (fun g => ({ name := g.name, params := g.params, body := g.body } : GadgetDef))
def emit (nm out : String) (env : VarEnv) (dataW : Nat) (hdr : String) : IO Unit := do
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg s!"Exercise/programs/{nm}.prog"
  match FormalRV.QParamSpec.Parser.parseChecked src with
  | .error e => IO.println s!"PARSE-FAIL {nm}: {e.take 60}"
  | .ok pf =>
      match lower env [] dataW (Circ.expand (genvOf pf) 8 pf.prog) with
      | none => IO.println s!"REFUSED {nm}"
      | some p =>
          let stats := s!"# stmts={p.length}  width={PPMProg.width p}  cwidth={PPMProg.cwidth p}\n" ++
                       s!"# meas={countMeas p}  correct={countCorrect p}  magicT={countMagicT p}  magicCCZ={countMagicCCZ p}\n" ++
                       s!"# wf={PPMProg.wf p}\n"
          IO.FS.writeFile s!"FormalRV/PPM/Examples/{out}" (hdr ++ stats ++ "\n" ++ PPMProg.render p ++ "\n")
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
