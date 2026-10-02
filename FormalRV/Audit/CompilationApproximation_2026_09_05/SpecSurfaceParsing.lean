import FormalRV.QParamPPM.File
import FormalRV.QParamPPM.Render
import FormalRV.QParamSpecPPM.CompilationChecks

/-! Runtime regressions for the actual `.qppm` surfaces. They make no quantum proof claim. -/

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

private def sourceText : String :=
  "gadget !rev!g(n):\n  frame X q[n]\n\nprogram[q: 4, c: 0]:\n" ++
  "  uncompute g(3)\n  frame X q[0]\n"

#guard (Parser.parseFile sourceText).toOption.map (fun f => f.prog) =
  some (.app (.call "!rev!g" [.lit 3] MapExpr.idM) (.frameP [⟨.lit 0, .x, .q⟩]))

private def placed : String :=
  "program[q: 8, c: 0]:\n  uncompute g(3) @ shift(offset)\n"

#guard (Parser.parseFile placed).toOption.map (fun f => f.prog) =
  some (.call "!rev!g" [.lit 3] (.gen (.add (.var "offset") (.var idxVar))))

#guard ((Parser.parseFile sourceText).toOption.bind
  (fun f => (Parser.parseFile (Render.renderFile f)).toOption)).map (fun f => f.prog) =
  (Parser.parseFile sourceText).toOption.map (fun f => f.prog)

#guard FormalRV.QParamSpecPPM.CompilationChecks.readComplete
    FormalRV.QParamSpecPPM.CompilationChecks.render |>.isOk
