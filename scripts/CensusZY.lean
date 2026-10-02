/- scripts/CensusZY.lean — SCRATCH (delete when done).
   Per-gadget replay of every `checkFile` record clause WITHOUT the early throw, so one run
   yields the whole work list instead of the first refusal.

   ⚠ 2026-08-24: REPAIRED against the live `Parser.lean` API.  It had been written against a
   consumer-table variant (`firstUnwrittenReadX` / `calleeTable` / `consumerSeed` / `RecWritten`)
   that no longer exists, so the script did not COMPILE — i.e. it ran NO clauses at all while
   looking like a tool.  The clause list below mirrors `checkFile` (1b)…(2b) one for one. -/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open Exercise.Parser
open FormalRV.QParamSpec.Core (normE)

namespace CensusZY

/-- `firstUnwrittenRead` reports ONE read per unit, so a fix reveals the next one only on the next
    run.  This mirrors its walk EXACTLY (same arms, same scoping) but COLLECTS, so one run gives
    the whole work list.  ⚠ scratch — the authority is `firstUnwrittenRead`. -/
partial def allUnwrittenReads (wr : List GExpr) : Circ → List GExpr
  | .measure _ _ => []
  | .cif c b => if wr.contains c then allUnwrittenReads wr b else c :: allUnwrittenReads (c :: wr) b
  | .seq a b => allUnwrittenReads wr a ++ allUnwrittenReads (wr ++ recWrites a) b
  | .ite _ a b => allUnwrittenReads wr a ++ allUnwrittenReads wr b
  | .ctrl _ b | .embed _ b => allUnwrittenReads wr b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b =>
      allUnwrittenReads (wr ++ recWrites b) b
  | _ => []

def unitReport (rb : String → Option Nat)
    (_nm : String) (cw : GExpr) (body : Circ) (ownBase : RecBase)
    : List String := Id.run do
  let mut out : List String := []
  -- (1b) duplicate writes
  let wrs := recWrites body
  for k in wrs do
    if (wrs.filter (fun e => e == k)).length > 1 then
      out := out ++ [s!"    slotWrittenTwice c[{k.pretty}]"]
  for k in allUnwrittenReads [] body do
    out := out ++ [s!"    slotReadBeforeWrite c[{k.pretty}]"]
  -- (1c)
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
    if cw == .lit 0 then out := out ++ [s!"    undeclaredRecords"]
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
      | .ambiguous => out := out ++ [s!"    recBaseAmbiguous"]
      | .literal =>
          for o in firstOriginsX rb [] [] body do
            let first := normE (o.e.subst o.bs)
            unless first == GExpr.lit 0 do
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
  -- (2)
  let sites := measSites body
  if closedE cw then
    let k := cw.eval [] []
    if 0 < sites && k == 0 then out := out ++ [s!"    undeclaredRecords {sites}"]
    if k < sites then out := out ++ [s!"    tooManyRecords {k} < {sites}"]
  -- (2b)
  for (bs, slot0) in slotExprsB [] body do
    let (slot, cwL) := match slot0, cw with
      | .add b1 e1, .add b2 e2 => if b1 == b2 then (e1, e2) else (slot0, cw)
      | _, _ => (slot0, cw)
    let cw := cwL
    if closedE slot && closedE cw then
      let sv := slot.eval [] []
      let dv := cw.eval [] []
      unless sv < dv do out := out ++ [s!"    slotOutOfWidth {slot.pretty} vs {cw.pretty}"]
    else if (dischargeWire bs slot cw).isSome then pure ()
    else if closedE cw then
      out := out ++ [s!"    slotOutOfWidth(closed) {slot.pretty} vs {cw.pretty}"]
    else pure ()
  return out

def report (path : String) : IO Unit := do
  let src ← FormalRV.ProgramSource.readText path
  IO.println s!"\n════════ {path}"
  match parseFile src with
  | .error e => IO.println s!"  parseFile REFUSED: {e}"
  | .ok f0 =>
      let f := resolveRecArgs f0
      let rb := recBaseTable f.gadgets
      IO.println s!"  parsed: {f.gadgets.length} gadgets, program `{f.progName}`"
      let units : List (String × GExpr × Circ × RecBase) :=
        (f.gadgets.map (fun d => (d.name, d.cwidth, d.body, recBaseOf rb d)))
        ++ f.programs.map (fun d => (d.name, d.records, d.body, RecBase.at d.qubits))
      let mut n := 0
      let mut bad := 0
      for (nm, cw, body, ob) in units do
        let r := unitReport rb nm cw body ob
        unless r.isEmpty do
          n := n + r.length
          bad := bad + 1
          IO.println s!"── {nm}   [c: {cw.pretty}]"
          for l in r do IO.println l
      IO.println s!"\n  UNITS with record-clause defects: {bad}   (total clause hits: {n})"
      match checkFile f with
      | .ok _ => IO.println "  ✅ checkFile CLEAN"
      | .error e => IO.println s!"  ⚠ checkFile first refusal: {e.pretty}"

end CensusZY

def main : IO Unit := do
  CensusZY.report "FormalRV/Audit/Gidney2025/Gidney2025.prog"
