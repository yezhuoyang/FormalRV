/-
  scripts/probes/ProbeCallInlining.lean — **DO THE TWO INLINERS AGREE?**

      LEAN_NUM_THREADS=4 lake env lean --run scripts/probes/ProbeCallInlining.lean

  ⚠⚠ A `.call` IS REFUSED BY BOTH `Circ.toBaseCom` AND `toCircFresh`, so a call-carrying program is
  inlined FIRST — and the two rails use DIFFERENT functions to do it:

      .prog : `FormalRV.QParam.elabAt genv aenv fuel env prog`
      .qppm : `ToCirc.toCircFreshInlined genv fuel …`   (what `ppmDenote` actually calls)

  ★ Rungs 90–93 cannot see a disagreement between those two, because none of them has a call.  This
  probe prints both terms for `PauliCall` so the shape pins are transcribed, not guessed — and so
  that a fuel or substitution difference shows up HERE rather than as a failed `decide` with no
  location.
-/
import FormalRV.QParamSpecPPM.Surface.SourceSpecs
import FormalRV.QParamPPM.File
import FormalRV.QParamPPM.ToCirc
import FormalRV.QParamSpec.Core.SourceLoad
import FormalRV.QParam.Elab
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.SourceSpecs

def main : IO Unit := do
  let nm := "PauliCall"
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg (← resolveProg nm)
  let txt ← FormalRV.ProgramSource.readText (← resolveQppm nm)
  match Exercise.Parser.parseChecked src, Parser.parseFile txt with
  | .error e, _ => IO.println s!"  .prog REFUSED: {e}"
  | _, .error e => IO.println s!"  .qppm REFUSED: {e}"
  | .ok pf, .ok qf =>
    let strip (s : String) := s.replace "FormalRV.Shor.Program.GateLang." ""
    -- the SOURCE gadget environment, as `elabAt` wants it
    let genv : GadgetEnv := pf.gadgets.map (fun g => ⟨g.name, g.params, g.body, ""⟩)
    let inlinedSrc := FormalRV.QParam.elabAt genv [] 64 [("n", 3), ("cst", 5)] pf.prog
    IO.println s!"══ {nm} — the SOURCE, after `elabAt` ══"
    IO.println s!"  {strip (toString (repr inlinedSrc))}"
    let pgenv : PPMGadgetEnv := qf.gadgets.map (fun g => ⟨g.name, g.params, g.body⟩)
    match toCircFreshInlined pgenv 64 (.lit 0) (.lit 0) (.lit 0) qf.prog with
    | none   => IO.println s!"══ the ARTIFACT: `toCircFreshInlined` REFUSED"
    | some c =>
        IO.println s!"══ {nm} — the ARTIFACT, after `toCircFreshInlined` ══"
        IO.println s!"  {strip (toString (repr c))}"
