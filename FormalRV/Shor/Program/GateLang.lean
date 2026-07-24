/-
  FormalRV.Shor.Program.GateLang — THE general parametric quantum-circuit language.

  This is the definitional substrate (ARCHITECTURE.md §3): Shor's algorithm and its gadgets are
  DEFINED as programs in this language — the frozen spec — and the correctness proof operates on
  them through the `applyNat` semantics below. Nothing is defined twice; there is no "old circuit
  + prove-equal" — the program here IS the definition.

  General / reusable by design — it must express not only vanilla Shor but the (more complex, but
  clearly defined) gadgets of Gidney–Ekerå 2021 and Gidney 2025:
    * elementary reversible gates  X / CX(=CNOT) / CCX(=Toffoli)
    * measurement-and-reset        `mz`   (for the measured / uncompute circuits)
    * named primitives             `prim` (e.g. "QFTinv" — a defined unitary kept abstract, NOT an
                                    arbitrary-unitary escape hatch)
    * controlled blocks            `ctrl`
    * first-class loops + seq + skip, all over symbolic index expressions `GExpr`.

  Semantics: `applyNat` is the basis-state (reversible + measure-reset) denotation — enough to
  DEFINE and prove the arithmetic gadgets. The full superposition/QFT semantics (for the QPE success
  bound) is a separate matrix-level denotation over the same syntax (future layer).
-/
namespace FormalRV.Shor.Program.GateLang

/-- Symbolic index/parameter expressions (explicit syntax; the arithmetic gadgets and the Gidney
    layouts need this much). -/
inductive GExpr where
  | var (s : String)
  | lit (n : Nat)
  | add (a b : GExpr)
  | sub (a b : GExpr)
  | mul (a b : GExpr)
  | div (a b : GExpr)
  | pow (a b : GExpr)
  | mod (a b : GExpr)
deriving Repr, DecidableEq

/-- Evaluate an index expression under a variable environment. -/
def GExpr.eval (env : List (String × Nat)) : GExpr → Nat
  | .var s   => ((env.find? (fun p => p.1 == s)).map (·.2)).getD 0
  | .lit n   => n
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .div a b => a.eval env / b.eval env
  | .pow a b => a.eval env ^ b.eval env
  | .mod a b => a.eval env % b.eval env

/-- Render, parenthesizing `+`/`-` under a tighter operator. -/
def GExpr.prettyP (paren : Bool) : GExpr → String
  | .var s   => s
  | .lit n   => toString n
  | .add a b => (if paren then "(" else "") ++ a.prettyP false ++ "+" ++ b.prettyP false ++ (if paren then ")" else "")
  | .sub a b => (if paren then "(" else "") ++ a.prettyP false ++ "-" ++ b.prettyP false ++ (if paren then ")" else "")
  | .mul a b => a.prettyP true ++ "·" ++ b.prettyP true
  | .div a b => a.prettyP true ++ "/" ++ b.prettyP true
  | .pow a b => a.prettyP true ++ "^(" ++ b.prettyP false ++ ")"
  | .mod a b => a.prettyP true ++ " mod " ++ b.prettyP true

/-- Render an index expression (with correct operator precedence). -/
def GExpr.pretty (e : GExpr) : String := e.prettyP false

/-- The general parametric quantum-circuit language. Directly recursive ⇒ `Repr` derives. -/
inductive Circ where
  /-- No-op. -/
  | skip
  /-- Pauli-X (NOT) on qubit `q`. -/
  | X (q : GExpr)
  /-- CNOT: control `a`, target `b`. -/
  | CX (a b : GExpr)
  /-- Toffoli: controls `a`,`b`, target `c`. -/
  | CCX (a b c : GExpr)
  /-- Measure qubit `q` and reset it to `|0⟩` (the measured-uncompute primitive). -/
  | mz (q : GExpr)
  /-- A NAMED primitive unitary with parameters (e.g. `prim "QFTinv" [m]`). Auditable — it names a
      defined unitary; it is NOT an arbitrary-function escape hatch. -/
  | prim (name : String) (args : List GExpr)
  /-- `body`, all controlled by qubit `control`. -/
  | ctrl (control : GExpr) (body : Circ)
  /-- Sequential composition. -/
  | seq (a b : Circ)
  /-- `for loopVar in lo ..< hi do body`. -/
  | forRange (loopVar : String) (lo hi : GExpr) (body : Circ)
deriving Repr

@[inherit_doc] infixr:25 " ⨾ " => Circ.seq

/-- Update a basis state at one qubit (core-only; keeps this module Mathlib-free). -/
def setBit (f : Nat → Bool) (q : Nat) (b : Bool) : Nat → Bool := fun i => if i == q then b else f i

/-- **Basis-state semantics** (reversible + measure-reset): how a program acts on a computational
    basis state `f : Nat → Bool`. This is the denotation the arithmetic-gadget proofs use. `prim`
    (non-reversible on basis states, e.g. QFTinv) acts as identity here — its meaning lives in the
    superposition/matrix denotation (a separate layer). -/
def Circ.applyNat (env : List (String × Nat)) : Circ → (Nat → Bool) → (Nat → Bool)
  | .skip,       f => f
  | .X q,        f => setBit f (q.eval env) (!(f (q.eval env)))
  | .CX a b,     f => if f (a.eval env) then setBit f (b.eval env) (!(f (b.eval env))) else f
  | .CCX a b c,  f => if f (a.eval env) && f (b.eval env) then setBit f (c.eval env) (!(f (c.eval env))) else f
  | .mz q,       f => setBit f (q.eval env) false
  | .prim _ _,   f => f
  | .ctrl c b,   f => if f (c.eval env) then b.applyNat env f else f
  | .seq a b,    f => b.applyNat env (a.applyNat env f)
  | .forRange v lo hi b, f =>
      (List.range (hi.eval env - lo.eval env)).foldl
        (fun acc k => b.applyNat ((v, lo.eval env + k) :: env) acc) f

/-- Render a program to lines (structural; flattens `seq`, drops `skip`). -/
def Circ.render (ind : String) : Circ → List String
  | .skip        => []
  | .X q         => [ind ++ "X(" ++ q.pretty ++ ")"]
  | .CX a b      => [ind ++ "CX(" ++ a.pretty ++ ", " ++ b.pretty ++ ")"]
  | .CCX a b c   => [ind ++ "CCX(" ++ a.pretty ++ ", " ++ b.pretty ++ ", " ++ c.pretty ++ ")"]
  | .mz q        => [ind ++ "measure→reset(" ++ q.pretty ++ ")"]
  | .prim n args => [ind ++ n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"]
  | .ctrl c b    => (ind ++ "controlled by qubit " ++ c.pretty ++ ":") :: Circ.render (ind ++ "  ") b
  | .seq a b     => Circ.render ind a ++ Circ.render ind b
  | .forRange v lo hi b =>
      (ind ++ "for " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do")
        :: Circ.render (ind ++ "  ") b

/-- Human-auditable rendering. -/
def Circ.pretty (c : Circ) : String := String.intercalate "\n" (c.render "")

end FormalRV.Shor.Program.GateLang
