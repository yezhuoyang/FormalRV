/-
  scripts/ProbeRecordLayout.lean — SCRATCH PROBE (delete when done).

  The record-base repair needs one table per file, and reading 1140 lines by eye is how the wrong
  width gets written.  For every gadget this prints:

    * the declared classical width `c: …`  (⚠ `recTop` means "no local budget" — those are the
      units that need a real `cb + W` written before a caller can partition them)
    * which FORMAL is its record base, as `recBaseTable` computes it
    * every call in its body WITH the expression sitting at the callee's record-base position

  Two calls showing the SAME base expression is the collision `checkFile` refuses; a base that
  does not mention an enclosing loop binder is the loop-invariant refusal.  Both are visible here
  BEFORE any edit, and the table is what the partition is computed from.
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamSpec.Core.ProgramSource

open FormalRV.Shor.Program.GateLang
open Exercise.Parser

namespace ProbeRecordLayout

/-- Every call in a body, with the enclosing loop binders, paired with the argument that lands on
    the callee's record-base formal (`none` if the callee has no record base). -/
partial def callsWithBase (rb : String → Option Nat) (loops : List String)
    : Circ → List (List String × String × Option GExpr)
  | .call n args _ =>
      let key := if isRev n then dropRev n else n
      [(loops, n, match rb key with | some p => args[p]? | none => none)]
  | .measure _ c => [(loops, "«measure»", some c)]
  | .cif _ b | .ctrl _ b | .embed _ b => callsWithBase rb loops b
  | .seq a b | .ite _ a b => callsWithBase rb loops a ++ callsWithBase rb loops b
  | .forRange v _ _ b | .forRangeH v _ _ b => callsWithBase rb (loops ++ [v]) b
  | .forRangeDown v _ b => callsWithBase rb (loops ++ [v]) b
  | _ => []

def report (path : String) : IO Unit := do
  let src ← FormalRV.ProgramSource.readText path
  IO.println s!"\n════════════════════════════════ {path}"
  match parseFile src with
  | .error e => IO.println s!"  parseFile REFUSED: {e}"
  | .ok f0 =>
      let f  := resolveRecArgs f0
      let rb := recBaseTable f.gadgets
      -- the PROGRAM first — it is a record origin site too
      IO.println s!"\n── program `{f.progName}`  [c: {f.records.pretty}]"
      for (loops, n, b) in callsWithBase rb [] f.prog do
        let bs := match b with | some e => e.pretty | none => "—"
        IO.println s!"     {if loops.isEmpty then "  " else "∀" ++ String.intercalate "," loops} {n} @ c[{bs}]"
      for d in f.gadgets do
        let base := match rb d.name with
                    | some p => match d.params[p]? with
                                | some v => s!"base={v}"
                                | none   => s!"base=#{p}?"
                    | none   => "base=NONE"
        IO.println s!"\n── {d.name}({String.intercalate ", " d.params})  [c: {d.cwidth.pretty}]  {base}"
        let cs := callsWithBase rb [] d.body
        if cs.isEmpty then IO.println "     (no record origin)"
        for (loops, n, b) in cs do
          let bs := match b with | some e => e.pretty | none => "—"
          IO.println s!"     {if loops.isEmpty then "  " else "∀" ++ String.intercalate "," loops} {n} @ c[{bs}]"

end ProbeRecordLayout

def main : IO Unit := do
  ProbeRecordLayout.report "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  ProbeRecordLayout.report "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
