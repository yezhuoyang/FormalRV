/-
Compile the `.prog` source of every unit in `corpusUnits` and report the stage that refuses.

The stages are:

* parse: `QParamSpec.ProgParser.parseFile` reads the `.prog` text.
* lower: `Circ.toQParamPPMAST` translates the main program and each gadget body.
* postcondition: `nonCliffordT` finds no rotation that is not Clifford+T.
* round trip: the printed `.qppm` text parses again and has the same number of gadgets.

The sources are lowered as they are written. The elimination of controlled gadget calls that
`scripts/emitters/EmitQppmExamples.lean` does first is not run, so `Shor` and `ShorLegacy` are
refused at the stage `LOWER`. The pass chain in `FormalRV/Descent/Passes` is not tested. Nothing is
written, and the installed `.qppm` programs are not read.

Run: lake env lean --run scripts/lean_checks/CompileAllProgs.lean
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.QParamPPM.Render
import FormalRV.QParamPPM.File
import FormalRV.Descent.CoherentPPM
import FormalRV.QParamSpecPPM.Surface.SourceSpecs

open FormalRV.QParam.GateLang
open FormalRV.QParamSpec.Core
open FormalRV.QParamPPM

/-- The paths of the sources of all units in `corpusUnits`. -/
def allProgs : List String :=
  FormalRV.QParamSpecPPM.SourceSpecs.corpusUnits.map FormalRV.QParamSpecPPM.SourceSpecs.srcOf

structure Row where
  name    : String
  verdict : String
  detail  : String

/-- Take one source through all stages. -/
def compileOne (path : String) : IO Row := do
  let name := ((path.splitOn "/").getLast!).replace ".prog" ""
  let src ← try SourceLoad.loadProg path catch _ => pure ""
  if src.isEmpty then return ⟨name, "NO SOURCE", "could not read " ++ path⟩
  match FormalRV.QParamSpec.ProgParser.parseFile src with
  | .error e => return ⟨name, "PARSE", (e.take 78).toString⟩
  | .ok pf =>
    -- Lower every gadget body and the main program. `none` means that the compiler refuses it.
    let refusedG := pf.gadgets.filter (fun g => (Circ.toQParamPPMAST g.body).isNone)
    match Circ.toQParamPPMAST pf.prog with
    | none => return ⟨name, "LOWER", s!"toQParamPPMAST refused the top-level program"
                        ++ (if refusedG.isEmpty then "" else
                             s!" (+{refusedG.length} gadgets: {(refusedG.map (·.name)).take 3})")⟩
    | some prog0 =>
      if !refusedG.isEmpty then
        return ⟨name, "LOWER", s!"toQParamPPMAST refused {refusedG.length} gadget(s): "
                                ++ toString ((refusedG.map (·.name)).take 4)⟩
      -- `toQParamPPMAST` applies the compilation rules at the leaves, so its result is a PPM
      -- program.
      let gs : List PPMGadget := pf.gadgets.filterMap (fun g =>
        (Circ.toQParamPPMAST g.body).map (fun b => ⟨g.name, g.params, b⟩))
      let prog := prog0
      -- Postcondition: only Clifford+T rotations are left.
      let stray := prog.nonCliffordT ++ gs.flatMap (fun g => g.body.nonCliffordT)
      if !stray.isEmpty then
        return ⟨name, "NOT CLIFFORD+T",
                s!"{stray.length} stray rotation(s), exps = "
                  ++ toString ((stray.map (fun r => r.exp.pretty)).eraseDups.take 4)⟩
      -- Round trip: the printed program parses again and has the same number of gadgets.
      let file : QppmFile :=
        { params := pf.params, qubits := pf.qubits, cwidth := pf.records,
          gadgets := gs, prog := prog }
      let txt := Render.renderFile file
      match Parser.parseFile txt with
      | .error e => return ⟨name, "ROUND-TRIP", (e.take 78).toString⟩
      | .ok back =>
        if back.gadgets.length != gs.length then
          return ⟨name, "ROUND-TRIP", s!"gadgets {gs.length} -> {back.gadgets.length}"⟩
        let lines := (txt.splitOn "\n").length
        -- The gadgets count too: the measurement outcomes `m` can occur only in gadget bodies.
        let mb := if prog.needsMBase || gs.any (fun g => g.body.needsMBase)
                  then "required" else "unused"
        let magic := prog.magicCount.eval [] []
                       + ((gs.map (fun g => g.body.magicCount.eval [] [])).foldl (·+·) 0)
        return ⟨name, "OK", s!"{gs.length} gadgets, {lines} lines, magic {magic}, mBase {mb}"⟩

def main : IO Unit := do
  let rows ← allProgs.mapM compileOne
  for r in rows do
    let pad := String.ofList (List.replicate (max 0 (14 - r.name.length)) ' ')
    IO.println s!"  {r.name}{pad} {r.verdict}  {r.detail}"
  let ok := rows.filter (fun r => r.verdict == "OK")
  IO.println ""
  IO.println s!"COMPILED {ok.length}/{rows.length}"
  -- The refusal of the Shor units is expected here (see the header).
  IO.println "  (raw compiler.  The emitter runs the control pre-pass and compiles 22/22 --"
  IO.println "   see scripts/emitters/EmitQppmExamples.lean and FormalRV/Audit/Textbook/Semantic/Composition/CtrlDescend.lean.)"
  -- The stages that refused a program.
  let bad := rows.filter (fun r => r.verdict != "OK")
  if !bad.isEmpty then
    IO.println s!"BLOCKED  {(bad.map (fun r => r.verdict)).eraseDups}"
