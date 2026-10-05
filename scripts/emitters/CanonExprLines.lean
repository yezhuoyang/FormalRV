/-
  scripts/emitters/CanonExprLines.lean — **CANONICALISE EXPRESSION TEXT, ONE LINE AT A TIME, VERIFIED.**

  The in-place canonicaliser of the artifact corpus (`scripts/canon_artifact_text.py`) finds the
  expression spans of a `.qppm` / `.qec` / `.sysprog` file and asks this program for their
  canonical spelling.  Input: a TSV `dialect<TAB>expression` per line, dialect `g` (the
  `.prog`/`.qppm` grammar) or `i` (the `.qec`/`.sysprog` grammar).  Output: `expression<TAB>canon`
  per line, where `canon` is the layer's printing of `NExpr.canon`, `<same>` when the parsed tree
  IS its normal form already (printer spacing is not a difference) — or `<refused>` when the
  expression does not parse in that dialect, or when the printed canonical text does not parse
  back to the SAME normal form (the parse/print round trip is the one unverified step, so it is
  checked here on every row; the normaliser itself is proved value-preserving, `canon_eval`).

  Run:  lake env lean --run scripts/emitters/CanonExprLines.lean IN.tsv OUT.tsv
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamQEC.IdxRead
import FormalRV.Core.Symbolic.Canon

open FormalRV.Symbolic FormalRV.Shor.Program.GateLang FormalRV.QEC.Parametric

/-- The canonical `g`-dialect text, or none. -/
def canonG (src : String) : Option String :=
  match Exercise.Parser.parseExpr src with
  | .error _ => none
  | .ok e =>
    match NExpr.canon e with
    | none => none
    | some c =>
      if compare e c == .eq then some "<same>" else
      let out := GExpr.pretty c
      match Exercise.Parser.parseExpr out with
      | .ok e' => if norm e' == norm e then some out else none
      | .error _ => none

/-- The canonical `i`-dialect text, or none. -/
def canonI (src : String) : Option String :=
  match FormalRV.QParamQEC.parseIdx src with
  | none => none
  | some e =>
    match NExpr.canon e with
    | none => none
    | some c =>
      if compare e c == .eq then some "<same>" else
      let out := IdxExpr.pretty c
      match FormalRV.QParamQEC.parseIdx out with
      | some e' => if norm e' == norm e then some out else none
      | none => none

def main (args : List String) : IO Unit := do
  match args with
  | [inp, out] =>
    let text ← IO.FS.readFile inp
    let h ← IO.FS.Handle.mk out .write
    let mut n := 0
    let mut refused := 0
    for line in text.splitOn "\n" do
      let line := line.trimRight
      if line.isEmpty then continue
      match line.splitOn "\t" with
      | [d, src] =>
        let r := if d == "g" then canonG src else canonI src
        match r with
        | some c => h.putStrLn s!"{src}\t{c}"
        | none => h.putStrLn s!"{src}\t<refused>"; refused := refused + 1
        n := n + 1
      | _ => pure ()
    h.flush
    IO.println s!"canonicalised {n} expressions, {refused} refused"
  | _ => IO.eprintln "usage: CanonExprLines IN.tsv OUT.tsv"
