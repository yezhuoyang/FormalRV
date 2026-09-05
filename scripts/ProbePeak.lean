import FormalRV.QParamSpecSys.Spec
open FormalRV.QParamSpecSys FormalRV.QParamSys FormalRV.System.SysProg
unsafe def run (p : String) : IO Unit := do
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg p
  match Parser.parseFile src with
  | .error e => IO.println s!"  REFUSED {p}: {e}"
  | .ok f =>
    let P : SysParams := ⟨25,50,550,250,1000,10000,135000,25⟩
    let rp := resolved f
    let ops := Parser.opsOf rp
    let nRel := (ops.filter (fun o => match o.kind with | .releaseAncilla _ => true | _ => false)).length
    let s := specOf P f.env rp f.gadgets
    IO.println s!"  {p}"
    IO.println s!"     release_ancilla ops (resolved) = {nRel}   peak_qubits = {s.peakQubits}"
unsafe def main : IO Unit := do
  run "FormalRV/Audit/GidneyEkera2021/60_GE2021.sysprog"
  run "FormalRV/Examples/DJ/10_DJ.sysprog"
#eval main
