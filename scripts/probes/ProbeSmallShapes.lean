/-
  scripts/probes/ProbeSmallShapes.lean — print the two `Circ` terms for a small unit, so the shape pins in
  `PPM/Proofs/SmallPauli.lean` are TRANSCRIBED rather than guessed.

      LEAN_NUM_THREADS=4 lake env lean --run scripts/probes/ProbeSmallShapes.lean PauliLoop
-/
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamPPM.File
import FormalRV.QParamPPM.ToCirc
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.SourceSpecs

def show1 (nm : String) : IO Unit := do
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg (← resolveProg nm)
  let txt ← FormalRV.ProgramSource.readText (← resolveQppm nm)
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
  for nm in (if args.isEmpty then ["Pauli", "PauliSeq", "PauliLoop", "PauliCond"]
             else args) do
    try show1 nm catch e => IO.println s!"  ⚠ {nm}: {e}"
