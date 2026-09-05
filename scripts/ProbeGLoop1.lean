import FormalRV.QParamSpecSys.Spec
open FormalRV.QParamSpecSys FormalRV.QParamSys FormalRV.System.SysProg
unsafe def main : IO Unit := do
  let src ← FormalRV.QParamSpec.Core.SourceLoad.loadProg "FormalRV/Audit/Gidney2025/70_Gidney2025.sysprog"
  match Parser.parseFile src with
  | .error e => IO.println s!"REFUSED {e}"
  | .ok f =>
    match paramsOf (parseBlockKV "machine" src) with
    | none => IO.println "no machine"
    | some P => do
      let some g := f.gadgets.find? (fun g => g.name == "gLoop1") | IO.println "no gLoop1"
      let some q := (callSitesOf f).find? (fun q => q.1 == "gLoop1") | IO.println "no call site"
      let env' := bindFormals f.env g.formals q.2
      IO.println s!"gLoop1 formals={g.formals}"
      IO.println s!"  bound: W1={env' "W1"} m={env' "m"} w1={env' "w1"} i={env' "i"} j={env' "j"}"
      let rb := resolve f.gadgets (resolveFuel f.gadgets) g.body
      let ws := windows P env' rb
      IO.println s!"  resolved windows = {ws.length}"
      let top := ws.foldl (fun (acc : List (Nat × Nat × SysOp)) w =>
        ((w :: acc).toArray.qsort (fun a b => a.2.1 > b.2.1)).toList.take 3) []
      for (s0, e, o) in top do
        IO.println s!"    end={e} start={s0} kind={reprStr o.kind}"
      -- and the body's own (unresolved) windows for contrast
      let wu := windows P env' g.body
      IO.println s!"  UNresolved windows = {wu.length}   callEnds = {(callEnds env' f.gadgets g.body)}"
#eval main
