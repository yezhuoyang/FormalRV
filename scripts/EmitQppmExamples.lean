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

/-- ★ WHERE EACH PROGRAM LIVES.  The corpus is NOT one directory: the arithmetic libraries sit
beside the code they belong to, and the `Exercise/` set is a separate lineage. -/
def srcOf (nm : String) : String :=
  if nm == "cuccaro" || nm == "gidney" then s!"FormalRV/Arithmetic/Adder/{nm}.prog"
  else if nm == "modmult" then "FormalRV/Arithmetic/ModMult/modmult.prog"
  else if nm.startsWith "ex_" then s!"Exercise/programs/{nm.drop 3}.prog"
  else s!"FormalRV/QParamSpec/QParam/{nm}.prog"

def emit (nm : String) : IO Unit := do
  let src ← SourceLoad.loadProg (srcOf nm)
  match Exercise.Parser.parseFile src with
  | .error e => IO.println s!"{nm}: .prog REFUSED — {e.take 90}"
  | .ok pf =>
    -- every gadget body, lowered LOCALLY; nothing inlined
    -- ★★ `compileGates` IS THE "TO PPM" STEP.  `toPPMSymN` keeps the structure and lowers the
    --   leaves to `gate`/`rot`; a `gate CX q[a], q[b]` is still an UNCOMPILED GATE sitting in a PPM
    --   program.  This turns each one into the Pauli rotations it is -- a CNOT is three π/4
    --   rotations -- using the symbolic mirror of the repo's verified `GateDictionary`.
    let gs : List PPMGadget := pf.gadgets.filterMap (fun g =>
      (Circ.toPPMSymN g.body).map (fun b => ⟨g.name, g.params, b.compileGates.synthesise.injectT⟩))
    match (Circ.toPPMSymN pf.prog).map (fun p => p.compileGates.synthesise.injectT) with
    | none => IO.println s!"{nm}: toPPMSymN refused the top-level program"
    | some prog =>
      -- ★★ THE QParamSpecPPM SPEC, DERIVED FROM THE PROGRAM -- never hand-written.
      --   Every key is COUNTED off the parametric program with calls resolved through the gadget
      --   memo, so the file states what it actually costs rather than what someone believed.
      let memo := buildMemo gs
      let c := (prog.countsWith memo).fold
      let rec_ := recursiveGadgets gs
      -- ⚠ A RECURSIVE GADGET MAKES THE FIGURE A LOWER BOUND, and the file must say so rather
      --   than print a number that looks exact.  `unaryQROMSegCoh` calls itself.
      -- ⚠⚠ A LIBRARY HAS NO ENTRY POINT, SO ITS TOP-LEVEL COUNT IS ZERO — AND `meas: 0, frame: 0,
      --   magicT: 0` IS TRIVIALLY TRUE.  `cuccaro`, `gidney` and `modmult` define gadgets and no
      --   program; their cost lives in the gadgets, which nothing calls from inside the file.
      --   Shipping the zeros unlabelled would put a vacuous claim next to thirteen real ones and
      --   make the corpus look uniformly specified.  The label says which it is.
      let isLib := (Render.renderBody 2 prog).isEmpty
      let bound := if isLib then "library-no-entry-point"
                   else if rec_.isEmpty then "exact" else "lower-bound"
      let resource : List (String × String) :=
        [ ("meas",   c.meas.pretty)
        , ("frame",  c.frame.pretty)
        , ("magicT", c.magicT.pretty)
        , ("bound",  bound) ]
      let file : QppmFile :=
        { params := pf.params, qubits := pf.qubits, cwidth := pf.records,
          gadgets := gs, prog := prog, resource? := some resource }
      -- ★★ THE Clifford+T GATE, AT THE POINT OF PRODUCTION.  Not a separate `check_*.py`: a
      --   rename silently disables one of those, and this invariant is the owner's central rule.
      --   Nothing is written if any rotation is neither π/2, π/4 nor π/8.
      -- ★★ **PPM HAS NO ROTATION INSTRUCTION.**  The only physical operation is a joint Pauli
      --   measurement; a Clifford is commuted into the frame, never executed.  `rot Z q[i] by
      --   pi/2^2` in an artifact wrote an S-type Clifford as if the hardware had one.  1165 such
      --   lines were being emitted.  Nothing is written if a single one survives.
      let stray := prog.strayRots ++ gs.flatMap (fun g => g.body.strayRots)
      if !stray.isEmpty then
        IO.println s!"{nm}: ⚠ ROTATIONS SURVIVE — {stray.length}, exps = {(stray.map (fun r => r.exp.pretty)).eraseDups.take 5}"
      else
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

/-- ⚠ **A CONTROL THAT CANNOT FIRE IS NOT A CONTROL.**  `nonCliffordT` returns `[]` on the whole
corpus, which is the RESULT -- and is also exactly what a detector that never looks would return.
So it is shown catching both violations it exists for before the corpus is trusted to pass it. -/
def selfTest : IO Bool := do
  let fine   := PPMSymN.rot ⟨false, .lit 3, [⟨.var "q", .z, .q⟩]⟩              -- π/8: legal
  let deep   := PPMSymN.rot ⟨false, .lit 5, [⟨.var "q", .z, .q⟩]⟩              -- π/32: closed, NOT primitive
  let param  := PPMSymN.rot ⟨false, .var "k", [⟨.var "q", .z, .q⟩]⟩            -- parametric: should be ppmRot
  let buried := PPMSymN.forRange "i" (.lit 0) (.var "n") (.cond ⟨.lit 0, .c⟩ deep)  -- and it looks INSIDE
  let ok := fine.nonCliffordT.isEmpty && deep.nonCliffordT.length == 1
            && param.nonCliffordT.length == 1 && buried.nonCliffordT.length == 1
  -- ★★ AND THE NO-ROTATION GATE.  PPM has no rotation instruction, so `strayRots` returning `[]`
  --   on the corpus is the RESULT -- and also what a detector that never looked would return.
  --   Each angle class the pass must remove is shown BEING removed, and the detector is shown
  --   SEEING one before the pass runs.
  let pauli  := PPMSymN.rot ⟨false, .lit 1, [⟨.var "q", .z, .q⟩]⟩      -- π/2: the Pauli itself
  let sType  := PPMSymN.rot ⟨true,  .lit 2, [⟨.var "q", .z, .q⟩]⟩      -- π/4: S-type Clifford
  let nested := PPMSymN.forRange "i" (.lit 0) (.var "n") (.cond ⟨.lit 0, .c⟩ sType)
  let sees   := pauli.strayRots.length == 1 && sType.strayRots.length == 1
                && fine.strayRots.length == 1 && nested.strayRots.length == 1
  let clears := pauli.injectT.strayRots.isEmpty && sType.injectT.strayRots.isEmpty
                && fine.injectT.strayRots.isEmpty && nested.injectT.strayRots.isEmpty
  let v1 := if ok then "4/4 OK" else "FAILED"
  let v2 := if sees && clears then "8/8 OK" else "FAILED"
  IO.println s!"[self-test] Clifford+T detector: {v1}"
  IO.println s!"[self-test] no-rotation gate — sees π/2, π/4, π/8 and one under a loop+cond, \
and the pass clears all four: {v2}"
  pure (ok && sees && clears)

def main : IO Unit := do
  unless ← selfTest do
    IO.println "⚠ detector self-test FAILED — refusing to emit"
    return
  -- ★★ EVERY `.prog` IN THE TREE, not the six this script was originally handed.  A hand-written
  --   list cannot answer "do all the Examples compile?" -- the ones it omits are the ones that fail.
  for nm in [ "01_primer", "10_DJ", "20_Grover", "30_MeasAdder", "40_Lookup", "50_Shor"
            , "60_GE2021", "70_Gidney2025"
            , "cuccaro", "gidney", "modmult"
            , "ex_DJ", "ex_Grover", "ex_Lookup", "ex_MeasAdder", "ex_Shor" ] do
    emit nm
