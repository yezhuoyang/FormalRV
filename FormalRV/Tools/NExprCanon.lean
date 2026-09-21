/-
  FormalRV.Tools.NExprCanon — **THE VERIFIED NORMALISER AS A SERVICE for the OCaml compiler.**

  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.6, revised 2026-09-21: there is ONE expression
  system.  The OCaml compiler does not keep a copy of the normaliser; it runs this executable
  (`lake build nexpr_canon`) as a child process and sends it expressions in a structural,
  dialect-free form, one request per line, and reads the canonical structure back.  Printing
  stays with the compiler's own printers, whose bytes the round-trip pins hold equal to Lean's.

  The executable imports only `FormalRV.Core.Symbolic.Poly` (zero further imports), so it
  links in seconds and everything it computes is `norm`, `Poly.toExpr` and `Poly.le?` — the
  functions with the theorems `norm_eval`, `canon_eval` and `le_of_norm_le` behind them.

  PROTOCOL (stdin → stdout, one line each, flushed per line):
    `norm <e>`       → `ok <toExpr (norm e)>`
    `le <a> <b>`     → `ok true` | `ok false`   (the conservative order `Poly.le?`)
    `eq <a> <b>`     → `ok true` | `ok false`   (`norm a = norm b`)
    anything else    → `err <message>`
  with `<e>` an S-expression over the `NExpr` constructors:
    (v NAME) (l NAT) (+ a b) (- a b) (* a b) (/ a b) (^ a b) (% a b)
    (arr NAME i) (if x y a b) (tmax NAME b) (sum NAME bound body)
  NAME is a run of non-space, non-parenthesis characters.
-/
import FormalRV.Core.Symbolic.Poly

open FormalRV.Symbolic

namespace FormalRV.Tools.NExprCanon

/-- Tokens: `(`, `)`, and runs of anything else. -/
def tokenize (s : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] => (if cur.isEmpty then acc else (String.mk cur.reverse) :: acc).reverse
    | c :: rest =>
        if c == '(' || c == ')' then
          let acc := if cur.isEmpty then acc else (String.mk cur.reverse) :: acc
          go rest [] ((String.mk [c]) :: acc)
        else if c == ' ' || c == '\t' then
          go rest [] (if cur.isEmpty then acc else (String.mk cur.reverse) :: acc)
        else go rest (c :: cur) acc
  go s.toList [] []

/-- Parse one S-expression; returns the term and the remaining tokens. -/
partial def parseS : List String → Except String (NExpr × List String)
  | "(" :: "v" :: n :: ")" :: rest => .ok (.var n, rest)
  | "(" :: "l" :: n :: ")" :: rest =>
      match n.toNat? with
      | some k => .ok (.lit k, rest)
      | none => .error s!"not a natural: {n}"
  | "(" :: op :: rest =>
      let bin (mk : NExpr → NExpr → NExpr) : Except String (NExpr × List String) := do
        let (a, r1) ← parseS rest
        let (b, r2) ← parseS r1
        match r2 with
        | ")" :: r3 => .ok (mk a b, r3)
        | _ => .error s!"expected `)` after ({op} …)"
      match op with
      | "+" => bin .add
      | "-" => bin .sub
      | "*" => bin .mul
      | "/" => bin .div
      | "^" => bin .pow
      | "%" => bin .mod
      | "arr" =>
          match rest with
          | n :: r1 => do
              let (i, r2) ← parseS r1
              match r2 with
              | ")" :: r3 => .ok (.arr n i, r3)
              | _ => .error "expected `)` after (arr …)"
          | _ => .error "arr needs a name"
      | "tmax" =>
          match rest with
          | n :: r1 => do
              let (b, r2) ← parseS r1
              match r2 with
              | ")" :: r3 => .ok (.tableMax n b, r3)
              | _ => .error "expected `)` after (tmax …)"
          | _ => .error "tmax needs a name"
      | "sum" =>
          match rest with
          | n :: r1 => do
              let (b, r2) ← parseS r1
              let (e, r3) ← parseS r2
              match r3 with
              | ")" :: r4 => .ok (.sum n b e, r4)
              | _ => .error "expected `)` after (sum …)"
          | _ => .error "sum needs a name"
      | "if" => do
          let (x, r1) ← parseS rest
          let (y, r2) ← parseS r1
          let (a, r3) ← parseS r2
          let (b, r4) ← parseS r3
          match r4 with
          | ")" :: r5 => .ok (.ifLt x y a b, r5)
          | _ => .error "expected `)` after (if …)"
      | _ => .error s!"unknown operator {op}"
  | t :: _ => .error s!"unexpected token {t}"
  | [] => .error "unexpected end of input"

def parseOne (toks : List String) : Except String (NExpr × List String) := parseS toks

partial def print : NExpr → String
  | .var s => s!"(v {s})"
  | .lit n => s!"(l {n})"
  | .add a b => s!"(+ {print a} {print b})"
  | .sub a b => s!"(- {print a} {print b})"
  | .mul a b => s!"(* {print a} {print b})"
  | .div a b => s!"(/ {print a} {print b})"
  | .pow a b => s!"(^ {print a} {print b})"
  | .mod a b => s!"(% {print a} {print b})"
  | .arr n i => s!"(arr {n} {print i})"
  | .ifLt x y a b => s!"(if {print x} {print y} {print a} {print b})"
  | .tableMax n b => s!"(tmax {n} {print b})"
  | .sum v b e => s!"(sum {v} {print b} {print e})"

def answer (line : String) : String :=
  match tokenize line with
  | "norm" :: rest =>
      match parseOne rest with
      | .ok (e, []) => "ok " ++ print (Poly.toExpr (norm e))
      | .ok (_, t :: _) => s!"err trailing token {t}"
      | .error m => "err " ++ m
  | "le" :: rest =>
      match parseOne rest with
      | .ok (a, r1) =>
          match parseOne r1 with
          | .ok (b, []) => "ok " ++ (if Poly.le? (norm a) (norm b) then "true" else "false")
          | .ok (_, t :: _) => s!"err trailing token {t}"
          | .error m => "err " ++ m
      | .error m => "err " ++ m
  | "eq" :: rest =>
      match parseOne rest with
      | .ok (a, r1) =>
          match parseOne r1 with
          | .ok (b, []) => "ok " ++ (if norm a == norm b then "true" else "false")
          | .ok (_, t :: _) => s!"err trailing token {t}"
          | .error m => "err " ++ m
      | .error m => "err " ++ m
  | "ping" :: _ => "ok pong"
  | _ => "err protocol: expected `norm <e>`, `le <a> <b>`, `eq <a> <b>` or `ping`"

end FormalRV.Tools.NExprCanon

open FormalRV.Tools.NExprCanon in
def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.dropRightWhile (fun c => c == '\n' || c == '\r')
    stdout.putStrLn (answer line)
    stdout.flush
