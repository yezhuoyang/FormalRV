import FormalRV.QParamPPM.File

/- Runtime compatibility tests for the older partial source reader. The independent total
reader's rejection and placement theorems live in ArtifactCallConstruction. -/
open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang

def placementSource (suffix : String) : String :=
  "gadget touch():\n  measure Z q[0] -> c[0]\n\nprogram[q: 2, c: 1]:\n  touch()" ++
    suffix ++ "\n"

#eval show IO Unit from do
  for suffix in [" @ shfit(1)", " @ reverse()", " @ id(1)", " @ shift()",
      " @ shift(1, 2)", " @ id() trailing()", " @ shift(1) trailing()"] do
    match Parser.parseFile (placementSource suffix) with
    | .error _ => pure ()
    | .ok _ => throw (IO.userError ("placement silently accepted: " ++ suffix))
  for (suffix, expected) in [("", MapExpr.idM), (" @ id()", MapExpr.idM),
      (" @ shift(1)", .gen (.add (.lit 1) (.var idxVar)))] do
    let .ok source := Parser.parseFile (placementSource suffix)
      | throw (IO.userError ("valid placement refused: " ++ suffix))
    let .call "touch" [] actual := source.prog
      | throw (IO.userError "call structure changed")
    unless actual = expected do throw (IO.userError "placement map changed")
  let duplicated := "gadget touch():\n  measure Z q[0] -> c[0]\n\n" ++ placementSource ""
  match Parser.parseFile duplicated with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "duplicate gadget accepted")
  IO.println "Lean source reader: malformed maps/duplicates refused; identity and shift retained"
