/- scripts/ProbeZY.lean — SCRATCH (delete when done). Per-unit record-clause replay of a fixture. -/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open Exercise.Parser
open FormalRV.QParamSpec.Core (normE)

namespace ProbeZY

def unitReport (gs : CalleeTable) (rb : String → Option Nat) (isCons : List (String × Nat))
    (cw : GExpr) (body : Circ) (ownBase : RecBase) (seed : RecWritten) : List String := Id.run do
  let mut out : List String := []
  let wrs := recWrites body
  for k in wrs do
    if (wrs.filter (fun e => e == k)).length > 1 then
      out := out ++ [s!"    slotWrittenTwice c[{k.pretty}]"]
  match firstUnwrittenReadX gs isCons seed body with
  | some k => out := out ++ [s!"    slotReadBeforeWrite c[{k.pretty}]"]
  | none   => pure ()
  let ordered := slotsInOrder body
  match ordered.head? with
  | some first =>
      let f0 := match first, cw with
        | .add b1 e1, .add b2 _ => if b1 == b2 then e1 else first
        | _, _ => first
      if closedE f0 && f0.eval [] [] != 0 then
        out := out ++ [s!"    slotsDoNotStartAtZero {f0.pretty}"]
  | none => pure ()
  for (a, b) in ordered.zip (ordered.drop 1) do
    let want := normE (.add a (.lit 1))
    if normE b != want then out := out ++ [s!"    slotOutOfOrder want {want.pretty} got {b.pretty}"]
  let origs := recOriginsX rb [] [] [] body
  unless origs.isEmpty do
    if cw == .lit 0 then out := out ++ ["    undeclaredRecords"]
  for o in origs do
    for v in o.loops do
      unless (o.e.freeVars []).contains v do
        out := out ++ [s!"    recOriginLoopInvariant `{v}` at c[{o.e.pretty}]"]
  for i in List.range origs.length do
    for j in List.range origs.length do
      if i < j then
        match origs[i]?, origs[j]? with
        | some o, some o' =>
            if sameBranch o.path o'.path && normE o.e == normE o'.e then
              out := out ++ [s!"    recOriginsCollide c[{(normE o.e).pretty}]"]
        | _, _ => pure ()
  match origs with
  | [] => pure ()
  | _ =>
      match ownBase with
      | .ambiguous => out := out ++ ["    recBaseAmbiguous"]
      | .literal =>
          for o in firstOriginsX rb [] [] body do
            let first := normE (o.e.subst o.bs)
            unless first == .lit 0 do
              out := out ++ [s!"    recBaseDoesNotStartAtBase first={first.pretty} base=0"]
      | .at b0 =>
          let b := normE b0
          for o in origs do
            unless basedAt b o.e do
              out := out ++ [s!"    recBaseNotOwn c[{o.e.pretty}] base={b.pretty}"]
          for o in firstOriginsX rb [] [] body do
            let first := normE (o.e.subst o.bs)
            unless first == b do
              out := out ++ [s!"    recBaseDoesNotStartAtBase first={first.pretty} base={b.pretty}"]
  return out

def report (path : String) : IO Unit := do
  let src ← FormalRV.ProgramSource.readText path
  IO.println s!"\n════════ {path}"
  match parseFile src with
  | .error e => IO.println s!"  parseFile REFUSED: {e}"
  | .ok f0 =>
      let f := resolveRecArgs f0
      let rb := recBaseTable f.gadgets
      let ct := calleeTable f.gadgets rb
      let isCons := consumerTable ct rb f.gadgets
      IO.println s!"  parsed: {f.gadgets.length} gadgets"
      IO.println s!"  consumers: {isCons.map Prod.fst}"
      let units :=
        (f.gadgets.map (fun d => (d.name, d.cwidth, d.body, recBaseOf rb d, consumerSeed ct rb d)))
        ++ f.programs.map (fun d =>
             (d.name, d.records, d.body, RecBase.at d.qubits, ({} : RecWritten)))
      let mut n := 0
      for (nm, cw, body, ob, seed) in units do
        let r := unitReport ct rb isCons cw body ob seed
        unless r.isEmpty do
          n := n + r.length
          IO.println s!"── {nm}   [c: {cw.pretty}]  base={repr ob}"
          for l in r do IO.println l
      IO.println s!"\n  TOTAL record-clause defects: {n}"
      match checkFile f with
      | .ok _ => IO.println "  ✅ checkFile CLEAN"
      | .error e => IO.println s!"  ⚠ checkFile first refusal: {e.pretty}"

end ProbeZY

def main (args : List String) : IO Unit := do
  for a in args do ProbeZY.report a
