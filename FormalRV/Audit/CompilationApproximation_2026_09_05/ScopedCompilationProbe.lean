import FormalRV.QParamPPM.ScopedCalls
import FormalRV.QParamSpecPPM.PPMCompileNorm
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.DJTransport

def prepare (gs : PPMGadgetEnv) (p : QParamPPMAST) : Option Circ := do
  let (body, _) ← inlineCallsScoped gs 1024 (railNorm p)
  ToCirc.toCircFresh (.var "__AB") (.var "__MB") (.var "__M") (railNorm body)

def main : IO Unit := do
  for nm in ["DJ/DJ", "Grover/Grover"] do
    let source ← FormalRV.QParamSpec.Core.SourceLoad.loadProg s!"FormalRV/Examples/{nm}.prog"
    let target ← FormalRV.ProgramSource.readText s!"FormalRV/Examples/{nm}.qppm"
    let .ok s := Exercise.Parser.parseChecked source | throw <| IO.userError "source parse"
    let .ok t := FormalRV.QParamPPM.Parser.parseFile target | throw <| IO.userError "target parse"
    let some p := compilePPM s.prog | throw <| IO.userError "source compile"
    let some gs := s.gadgets.mapM (fun g => (compilePPM g.body).map
        (fun body => (⟨g.name, g.params, railNorm body⟩ : PPMGadget)))
      | throw <| IO.userError "source gadget compile"
    let some a := prepare t.gadgets p | throw <| IO.userError "source allocation"
    let some b := prepare t.gadgets t.prog | throw <| IO.userError "target allocation"
    IO.println s!"{nm} root via target callees: {a == b}"
    let some independent := prepare gs p | throw <| IO.userError "independent source allocation"
    IO.println s!"{nm} root via independently compiled source callees: {independent == b}"
    let sa := toString (repr a)
    let sb := toString (repr b)
    let idx := ((sa.toList.zip sb.toList).takeWhile (fun (x,y) => x == y)).length
    if a != b then
      IO.println s!"first divergence at {idx}: {(sa.drop idx).take 400} vs {(sb.drop idx).take 400}"
    for g in s.gadgets do
      let some tg := t.gadgets.find? (fun x => x.name == g.name) | continue
      let some gp := compilePPM g.body | throw <| IO.userError s!"compile {g.name}"
      IO.println s!"  {g.name}: {prepare t.gadgets gp == prepare t.gadgets tg.body}"
