/-
The canonical spelling of expressions, one line at a time, computed by the verified normaliser.

`scripts/artifact_checks/check_artifact_canonical.py` finds the expressions of a `.qppm`, `.qec` or
`.sysprog` file and asks this program for their canonical spelling.

* Input: a TSV with one `dialect<TAB>expression` per line. Dialect `g` is the `.prog`/`.qppm`
  grammar, `i` the `.qec`/`.sysprog` grammar.
* Output: `expression<TAB>canon` per line. `canon` is the layer's printing of `NExpr.canon`,
  `<same>` when the expression is already in normal form up to spacing, or `<refused>` when it does
  not parse or its canonical text does not parse back to the same normal form.

`canon_eval` proves that the normaliser keeps the value. Printing and parsing are not verified, so
the round trip is checked on every row.

Run: lake env lean --run scripts/emitters/CanonExprLines.lean IN.tsv OUT.tsv
-/
import FormalRV.QParamSpec.Parser
import FormalRV.QParamQEC.IdxRead
import FormalRV.Core.Symbolic.Canon

open FormalRV.Core.Symbolic FormalRV.QParam.GateLang FormalRV.QEC.Parametric

/-- The canonical `g`-dialect text, or none. -/
def canonG (src : String) : Option String :=
  match QParamSpec.ProgParser.parseExpr src with
  | .error _ => none
  | .ok e =>
    match NExpr.canon e with
    | none => none
    | some c =>
      if compare e c == .eq then some "<same>" else
      let out := GExpr.pretty c
      match QParamSpec.ProgParser.parseExpr out with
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
