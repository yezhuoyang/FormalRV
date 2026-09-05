import FormalRV.QParamSpecSys.Spec
open FormalRV.QParamSpecSys FormalRV.QParamSys FormalRV.System.SysProg
unsafe def run (p : String) : IO Unit := do
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg p
  match Parser.parseFile src with
  | .error e => IO.println s!"  REFUSED {e}"
  | .ok f =>
    let ops := Parser.opsOf (resolved f)
    let withWork := ops.filter (fun o => !o.work.isEmpty)
    let magics := ops.filter (fun o => match o.kind with | .requestMagic _ => true | _ => false)
    IO.println s!"  {p}"
    IO.println s!"     request_magic ops = {magics.length}   ops carrying a workspace = {withWork.length}"
    match withWork.head? with
    | some o => IO.println s!"     first workspace: {(o.work.map Site.pretty)}  dest {(o.qubits.map Site.pretty)}"
    | none => IO.println "     (none parsed)"
unsafe def main : IO Unit := do
  run "FormalRV/Examples/DJ/10_DJ.sysprog"
  run "FormalRV/Audit/GidneyEkera2021/60_GE2021.sysprog"
#eval main
