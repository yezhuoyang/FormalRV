/-
  FormalRV.Shor.Program.GateLang — a PARAMETRIC gate-level language over the repo's `Gate` IR.

  Symbolic index expressions (`GExpr`) + the elementary ops of the repo's `Gate` IR
  (X / CX(=CNOT) / CCX(=Toffoli)) + a first-class loop. `toGate` interprets a parametric program
  into the repo's actual `Gate` (unrolling loops at concrete parameters), so a transcription can be
  VERIFIED faithful by diffing its emitted gates against the repo's own builder.
-/
import FormalRV.Core.Gate

namespace FormalRV.Shor.Program.GateLang

open FormalRV.Framework

/-- Symbolic index/parameter expressions (explicit syntax). -/
inductive GExpr where
  | var (s : String)
  | lit (n : Nat)
  | add (a b : GExpr)
  | sub (a b : GExpr)
  | mul (a b : GExpr)
deriving Repr, DecidableEq

/-- Evaluate an index expression under a variable environment. -/
def GExpr.eval (env : List (String × Nat)) : GExpr → Nat
  | .var s   => ((env.find? (fun p => p.1 == s)).map (·.2)).getD 0
  | .lit n   => n
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env

/-- Render, wrapping in parens when `paren` (used to parenthesize `+`/`-` under `·`). -/
def GExpr.prettyP (paren : Bool) : GExpr → String
  | .var s   => s
  | .lit n   => toString n
  | .add a b => (if paren then "(" else "") ++ a.prettyP false ++ "+" ++ b.prettyP false ++ (if paren then ")" else "")
  | .sub a b => (if paren then "(" else "") ++ a.prettyP false ++ "-" ++ b.prettyP false ++ (if paren then ")" else "")
  | .mul a b => a.prettyP true ++ "·" ++ b.prettyP true

/-- Render an index expression (with correct `·` vs `+`/`-` precedence). -/
def GExpr.pretty (e : GExpr) : String := e.prettyP false

/-- Parametric gate-level statements: exactly the repo `Gate` primitives, plus a loop. -/
inductive GStmt where
  | X   (q : GExpr)
  | CX  (a b : GExpr)
  | CCX (a b c : GExpr)
  | seq (a b : GStmt)
  | forRange (loopVar : String) (lo hi : GExpr) (body : GStmt)
deriving Repr

@[inherit_doc] infixr:25 " ⨾ " => GStmt.seq

/-- Interpret a parametric program into the repo's `Gate` IR, unrolling loops at concrete params. -/
def GStmt.toGate (env : List (String × Nat)) : GStmt → Gate
  | .X q       => Gate.X (q.eval env)
  | .CX a b    => Gate.CX (a.eval env) (b.eval env)
  | .CCX a b c => Gate.CCX (a.eval env) (b.eval env) (c.eval env)
  | .seq a b   => Gate.seq (a.toGate env) (b.toGate env)
  | .forRange v lo hi body =>
      (List.range (hi.eval env - lo.eval env)).foldl
        (fun acc k => Gate.seq acc (body.toGate ((v, lo.eval env + k) :: env))) Gate.I

/-- Render a parametric program to lines. -/
def GStmt.render (ind : String) : GStmt → List String
  | .X q       => [ind ++ "X(" ++ q.pretty ++ ")"]
  | .CX a b    => [ind ++ "CX(" ++ a.pretty ++ ", " ++ b.pretty ++ ")"]
  | .CCX a b c => [ind ++ "CCX(" ++ a.pretty ++ ", " ++ b.pretty ++ ", " ++ c.pretty ++ ")"]
  | .seq a b   => GStmt.render ind a ++ GStmt.render ind b
  | .forRange v lo hi body =>
      (ind ++ "for " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do")
        :: GStmt.render (ind ++ "  ") body

/-- Human-auditable rendering. -/
def GStmt.pretty (s : GStmt) : String := String.intercalate "\n" (s.render "")

end FormalRV.Shor.Program.GateLang
