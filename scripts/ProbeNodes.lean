import FormalRV.QParamSpecSys.Spec
open FormalRV.QParamSpecSys FormalRV.QParamSys FormalRV.System.SysProg
unsafe def run (p : String) : IO Unit := do
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg p
  match Parser.parseFile src with
  | .error e => IO.println s!"  REFUSED {p}: {e}"
  | .ok f => IO.println s!"  {p}  body.nodes = {f.body.nodes}"
unsafe def main : IO Unit := do
  run "FormalRV/Examples/DJ/10_DJ.sysprog"
  run "FormalRV/Examples/DJ/ex_DJ.sysprog"
  run "FormalRV/Examples/Grover/20_Grover.sysprog"
#eval main
