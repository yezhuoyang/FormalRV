/-
  scripts/ProbeSmallShapes.lean — print the two `Circ` terms for a small unit, so the shape pins in
  `QParamSpecPPM/SmallPauli.lean` are TRANSCRIBED rather than guessed.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/ProbeSmallShapes.lean 92_PauliLoop
-/
import FormalRV.QParamSpecPPM.SourceSpecs
import FormalRV.QParamPPM.File
import FormalRV.QParamPPM.ToCirc
import FormalRV.QParamSpec.Core.SourceLoad

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.SourceSpecs

def show1 (nm : String) : IO Unit := do
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg (← resolveProg nm)
  let txt ← IO.FS.readFile (← resolveQppm nm)
  match Exercise.Parser.parseChecked src, Parser.parseFile txt with
  | .error e, _ => IO.println s!"  .prog REFUSED: {e}"
  | _, .error e => IO.println s!"  .qppm REFUSED: {e}"
  | .ok pf, .ok qf =>
    let strip (s : String) := s.replace "FormalRV.Shor.Program.GateLang." ""
    IO.println s!"══ {nm} ══"
    IO.println s!"  .prog  : {strip (toString (repr pf.prog))}"
    match toCircFresh (.lit 0) (.lit 0) (.lit 0) qf.prog with
    | none   => IO.println s!"  .qppm  : toCircFresh REFUSED"
    | some c => IO.println s!"  .qppm→C: {strip (toString (repr c))}"

def main (args : List String) : IO Unit := do
  for nm in (if args.isEmpty then ["90_Pauli", "91_PauliSeq", "92_PauliLoop", "93_PauliCond"]
             else args) do
    try show1 nm catch e => IO.println s!"  ⚠ {nm}: {e}"
