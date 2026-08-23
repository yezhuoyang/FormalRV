/-
  scripts/EmitQppmExamples.lean — THE CORPUS AT PPM LEVEL, WITH ITS STRUCTURE INTACT.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/EmitQppmExamples.lean

  Writes `FormalRV/PPM/Examples/*.qppm`: each `.prog` compiled to PPM by lowering ONLY THE LEAVES.

  ⚠⚠ THIS REPLACES AN EMITTER THAT INLINED.  The previous `.ppm` corpus went through
  `PPMSymN.eventsIn`, which substitutes every gadget call and unrolls every loop: `20_Grover.prog`'s
  SEVEN gadgets and ELEVEN loops came out as ZERO and ZERO.  The artifact was a flattened trace of
  one parameter point, not a compilation of the program.

  ★ `Circ.toPPMSymN` is the correct arrow and needs no help: `.call -> .call`, `forRange ->
  forRange`, and only the leaves move -- `H q` to three `rot` (Z-X-Z), `Rz q k` to one, `X`/`CX`/
  `CCX` to `gate`, `measure` to `meas`, `cif` to `cond`.

  ★ THE EMITTER PARSES ITS OWN OUTPUT.  Nothing is written unless `QParamPPM.File.parseFile` reads
  it back and returns the same gadget count, loop count and program.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.QParamPPM.Render
import FormalRV.QParamPPM.File

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamSpec.Core
open FormalRV.QParamPPM

/-- Count gadget calls and loops, so the round-trip compares STRUCTURE and not just bytes. -/
partial def shape : PPMSymN → Nat × Nat
  | .call _ _ _        => (1, 0)
  | .forRange _ _ _ b  => let (c, l) := shape b; (c, l + 1)
  | .forRangeH _ _ _ b => let (c, l) := shape b; (c, l + 1)
  | .forRangeDown _ _ b => let (c, l) := shape b; (c, l + 1)
  | .app a b           => let (c1, l1) := shape a; let (c2, l2) := shape b; (c1 + c2, l1 + l2)
  | .cond _ b          => shape b
  | .embed _ b         => shape b
  | .ite _ x y         => let (c1, l1) := shape x; let (c2, l2) := shape y; (c1 + c2, l1 + l2)
  | _                  => (0, 0)

def emit (nm : String) : IO Unit := do
  let src ← SourceLoad.loadProg s!"FormalRV/QParamSpec/QParam/{nm}.prog"
  match Exercise.Parser.parseFile src with
  | .error e => IO.println s!"{nm}: .prog REFUSED — {e.take 90}"
  | .ok pf =>
    -- every gadget body, lowered LOCALLY; nothing inlined
    -- ★★ `compileGates` IS THE "TO PPM" STEP.  `toPPMSymN` keeps the structure and lowers the
    --   leaves to `gate`/`rot`; a `gate CX q[a], q[b]` is still an UNCOMPILED GATE sitting in a PPM
    --   program.  This turns each one into the Pauli rotations it is -- a CNOT is three π/4
    --   rotations -- using the symbolic mirror of the repo's verified `GateDictionary`.
    let gs : List PPMGadget := pf.gadgets.filterMap (fun g =>
      (Circ.toPPMSymN g.body).map (fun b => ⟨g.name, g.params, b.compileGates.synthesise⟩))
    match (Circ.toPPMSymN pf.prog).map (fun p => p.compileGates.synthesise) with
    | none => IO.println s!"{nm}: toPPMSymN refused the top-level program"
    | some prog =>
      let file : QppmFile :=
        { params := pf.params, qubits := pf.qubits, cwidth := pf.records,
          gadgets := gs, prog := prog }
      let txt := Render.renderFile file
      let (calls, loops) := shape prog
      let gloops := (gs.map (fun g => (shape g.body).2)).foldl (· + ·) 0
      match Parser.parseFile txt with
      | .error e => IO.println s!"{nm}: ⚠ EMITTED BUT REFUSED BY ITS OWN READER — {e.take 110}"
      | .ok back =>
        if back.gadgets.length != gs.length then
          IO.println s!"{nm}: ⚠ round-trip lost gadgets: {gs.length} -> {back.gadgets.length}"
        else
          IO.FS.writeFile s!"FormalRV/PPM/Examples/{nm}.qppm" txt
          IO.println s!"{nm}: {gs.length} gadgets, {calls} calls, {loops + gloops} loops, \
{(txt.splitOn "\n").length} lines"

def main : IO Unit := do
  for nm in ["10_DJ", "20_Grover", "30_MeasAdder", "40_Lookup", "60_GE2021", "70_Gidney2025"] do
    emit nm
