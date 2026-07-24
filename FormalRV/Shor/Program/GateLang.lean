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
import FormalRV.Core.Gate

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
  | .add (.lit 0) b => b.prettyP paren          -- display-only: drop `0 +`
  | .add a (.lit 0) => a.prettyP paren          -- display-only: drop `+ 0`
  | .add a b => (if paren then "(" else "") ++ a.prettyP false ++ "+" ++ b.prettyP false ++ (if paren then ")" else "")
  | .sub a b => (if paren then "(" else "") ++ a.prettyP false ++ "-" ++ b.prettyP false ++ (if paren then ")" else "")
  | .mul a b => (if paren then "(" else "") ++ a.prettyP true ++ "·" ++ b.prettyP true ++ (if paren then ")" else "")
  | .div a b => (if paren then "(" else "") ++ a.prettyP true ++ "/" ++ b.prettyP true ++ (if paren then ")" else "")
  | .pow a b => a.prettyP true ++ "^(" ++ b.prettyP false ++ ")"
  | .mod a b => (if paren then "(" else "") ++ a.prettyP true ++ " mod " ++ b.prettyP true ++ (if paren then ")" else "")

/-- Render an index expression (with correct operator precedence). -/
def GExpr.pretty (e : GExpr) : String := e.prettyP false

/-- Predicates over PARAMETERS (not qubit values): the repo's gadget definitions branch on the bits
    of a constant (`cond (c.testBit n) …`) and on `c = 0`, so the language must express that. -/
inductive GPred where
  /-- Bit `n` of the constant `c` is set. -/
  | testBit (c n : GExpr)
  /-- The parameter is zero. -/
  | isZero (e : GExpr)
deriving Repr, DecidableEq

/-- Evaluate a parameter predicate. -/
def GPred.eval (env : List (String × Nat)) : GPred → Bool
  | .testBit c n => (c.eval env).testBit (n.eval env)
  | .isZero e    => e.eval env == 0

/-- Render a parameter predicate. -/
def GPred.pretty : GPred → String
  | .testBit c n => "bit " ++ n.pretty ++ " of " ++ c.pretty
  | .isZero e    => e.pretty ++ " = 0"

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
  /-- A call to a GADGET defined in the gadget environment (e.g. `call "cAddModN" [bits,q,N,c,…]`).
      Keeps programs readable at gadget level; `expand` inlines it to elementary gates. -/
  | call (name : String) (args : List GExpr)
  /-- `body`, all controlled by qubit `control`. -/
  | ctrl (control : GExpr) (body : Circ)
  /-- **Register embedding**: run `body` with every qubit index shifted up by `off`. This is the
      first-class counterpart of the repo's `Gate.shift`, and is what lets a gadget be written once
      at base 0 and then placed anywhere — so gadgets need no `off` parameter. -/
  | embed (off : GExpr) (body : Circ)
  /-- Branch on a PARAMETER predicate (structure depends on the constant, not on qubit values). -/
  | ite (cond : GPred) (thenB elseB : Circ)
  /-- Sequential composition. -/
  | seq (a b : Circ)
  /-- `for loopVar in lo ..< hi do body` — ACCUMULATE shape when translated to `Gate`:
      `((I ; cell₀) ; cell₁) ; …` (the repo's `aux (k+1) = seq (aux k) (cell k)` idiom). -/
  | forRange (loopVar : String) (lo hi : GExpr) (body : Circ)
  /-- Same loop, HEAD-FIRST shape when translated to `Gate`: `cell₀ ; (cell₁ ; (… ; I))`
      (the repo's `chain (n+1) q = seq (cell q) (chain n (q+2))` idiom). Identical in action. -/
  | forRangeH (loopVar : String) (lo hi : GExpr) (body : Circ)
  /-- `for loopVar = hi-1 down to 0 do body` — DESCENDING. Lets a descending chain keep an
      `hi`-independent body (`cell (q+2·k)`) instead of encoding the direction as `hi-1-k`
      arithmetic. Accumulate shape when translated. -/
  | forRangeDown (loopVar : String) (hi : GExpr) (body : Circ)
deriving Repr, DecidableEq

@[inherit_doc] infixr:25 " ⨾ " => Circ.seq

/-- Update a basis state at one qubit (core-only; keeps this module Mathlib-free). -/
def setBit (f : Nat → Bool) (q : Nat) (b : Bool) : Nat → Bool := fun i => if i = q then b else f i

/-- **Basis-state semantics** (reversible + measure-reset): how a program acts on a computational
    basis state `f : Nat → Bool`. This is the denotation the arithmetic-gadget proofs use. `prim`
    (non-reversible on basis states, e.g. QFTinv) acts as identity here — its meaning lives in the
    superposition/matrix denotation (a separate layer). -/
def Circ.applyNat (env : List (String × Nat)) : Circ → (Nat → Bool) → (Nat → Bool)
  | .skip,       f => f
  | .X q,        f => setBit f (q.eval env) (!(f (q.eval env)))
  | .CX a b,     f => setBit f (b.eval env) (xor (f (b.eval env)) (f (a.eval env)))
  | .CCX a b c,  f => setBit f (c.eval env) (xor (f (c.eval env)) (f (a.eval env) && f (b.eval env)))
  | .mz q,       f => setBit f (q.eval env) false
  | .prim _ _,   f => f
  | .call _ _,   f => f   -- a call has no meaning until inlined: semantics = `applyNat ∘ expand`
  | .ctrl c b,   f => if f (c.eval env) then b.applyNat env f else f
  | .embed o b,  f =>
      let d := o.eval env
      fun i => if d ≤ i then b.applyNat env (fun j => f (j + d)) (i - d) else f i
  | .ite p a b,  f => if p.eval env then a.applyNat env f else b.applyNat env f
  | .seq a b,    f => b.applyNat env (a.applyNat env f)
  | .forRange v lo hi b, f =>
      (List.range (hi.eval env - lo.eval env)).foldl
        (fun acc k => b.applyNat ((v, lo.eval env + k) :: env) acc) f
  | .forRangeH v lo hi b, f =>
      (List.range (hi.eval env - lo.eval env)).foldl
        (fun acc k => b.applyNat ((v, lo.eval env + k) :: env) acc) f
  | .forRangeDown v hi b, f =>
      ((List.range (hi.eval env)).reverse).foldl
        (fun acc k => b.applyNat ((v, k) :: env) acc) f

/-- Shift every qubit index of a `Gate` up by `off`. Mirrors the repo's `Gate.shift` (defined in the
    arithmetic layer, which this frozen module must not import — they are proved equal in `Equiv`). -/
def gateShift (off : Nat) : FormalRV.Framework.Gate → FormalRV.Framework.Gate
  | .I         => .I
  | .X q       => .X (off + q)
  | .CX a b    => .CX (off + a) (off + b)
  | .CCX a b c => .CCX (off + a) (off + b) (off + c)
  | .seq g h   => .seq (gateShift off g) (gateShift off h)

/-- **Translation into the repo's `Gate` IR** (the reversible fragment). `forRange` builds the
    accumulate shape `((I ; cell₀) ; cell₁) ; …`, which is exactly how the repo's loop gadgets
    recurse (`aux (k+1) = seq (aux k) (cell k)`, `aux 0 = I`). `mz`/`prim` have no `Gate`
    counterpart and map to `I`; `call` must be `expand`ed before translating. -/
def Circ.toGate (env : List (String × Nat)) : Circ → FormalRV.Framework.Gate
  | .skip        => .I
  | .X q         => .X (q.eval env)
  | .CX a b      => .CX (a.eval env) (b.eval env)
  | .CCX a b c   => .CCX (a.eval env) (b.eval env) (c.eval env)
  | .mz _        => .I
  | .prim _ _    => .I
  | .call _ _    => .I
  | .ctrl _ b    => b.toGate env
  | .embed o b   => gateShift (o.eval env) (b.toGate env)
  | .ite p a b   => if p.eval env then a.toGate env else b.toGate env
  | .seq a b     => .seq (a.toGate env) (b.toGate env)
  | .forRange v lo hi b =>
      (List.range (hi.eval env - lo.eval env)).foldl
        (fun acc k => .seq acc (b.toGate ((v, lo.eval env + k) :: env))) .I
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env - lo.eval env)).foldr
        (fun k acc => .seq (b.toGate ((v, lo.eval env + k) :: env)) acc) .I
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env)).reverse).foldl
        (fun acc k => .seq acc (b.toGate ((v, k) :: env))) .I

/-- Render a program to lines (structural; flattens `seq`, drops `skip`). -/
def Circ.render (ind : String) : Circ → List String
  | .skip        => []
  | .X q         => [ind ++ "X(" ++ q.pretty ++ ")"]
  | .CX a b      => [ind ++ "CX(" ++ a.pretty ++ ", " ++ b.pretty ++ ")"]
  | .CCX a b c   => [ind ++ "CCX(" ++ a.pretty ++ ", " ++ b.pretty ++ ", " ++ c.pretty ++ ")"]
  | .mz q        => [ind ++ "measure→reset(" ++ q.pretty ++ ")"]
  | .prim n args => [ind ++ n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"]
  | .call n args => [ind ++ n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"]
  | .ctrl c b    => (ind ++ "controlled by qubit " ++ c.pretty ++ ":") :: Circ.render (ind ++ "  ") b
  | .embed o b   => (ind ++ "at offset " ++ o.pretty ++ ":") :: Circ.render (ind ++ "  ") b
  | .ite p a .skip => (ind ++ "if " ++ p.pretty ++ ":") :: Circ.render (ind ++ "  ") a
  | .ite p .skip b => (ind ++ "unless " ++ p.pretty ++ ":") :: Circ.render (ind ++ "  ") b
  | .ite p a b   => ((ind ++ "if " ++ p.pretty ++ ":") :: Circ.render (ind ++ "  ") a)
                      ++ ((ind ++ "else:") :: Circ.render (ind ++ "  ") b)
  | .seq a b     => Circ.render ind a ++ Circ.render ind b
  | .forRangeH v lo hi b =>
      (ind ++ "for " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do")
        :: Circ.render (ind ++ "  ") b
  | .forRangeDown v hi b =>
      (ind ++ "for " ++ v ++ " = " ++ hi.pretty ++ "-1 down to 0 do")
        :: Circ.render (ind ++ "  ") b
  | .forRange v lo hi b =>
      (ind ++ "for " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do")
        :: Circ.render (ind ++ "  ") b

/-- Human-auditable rendering. -/
def Circ.pretty (c : Circ) : String := String.intercalate "\n" (c.render "")

/-- Embed a program into a larger register by shifting every QUBIT index up by `off` (loop bounds
    and `prim` parameters are not qubit indices and are left alone). Mirrors the repo's
    `Gate.shift`. -/
def Circ.shift (off : GExpr) : Circ → Circ
  | .skip        => .skip
  | .X q         => .X (.add off q)
  | .CX a b      => .CX (.add off a) (.add off b)
  | .CCX a b c   => .CCX (.add off a) (.add off b) (.add off c)
  | .mz q        => .mz (.add off q)
  | .prim n args => .prim n args
  | .call n args => .call n args   -- opaque: shift a call only AFTER `expand`
  | .ctrl c b    => .ctrl (.add off c) (b.shift off)
  | .embed o b   => .embed (.add off o) b
  | .ite p a b   => .ite p (a.shift off) (b.shift off)
  | .seq a b     => .seq (a.shift off) (b.shift off)
  | .forRange v lo hi b => .forRange v lo hi (b.shift off)
  | .forRangeH v lo hi b => .forRangeH v lo hi (b.shift off)
  | .forRangeDown v hi b => .forRangeDown v hi (b.shift off)


/-! ## Gadget definitions: named, reusable, precisely defined sub-circuits.

A program stays READABLE by calling gadgets (`call "cAddModN" [...]`) while every gadget is
*defined* in a `GadgetEnv`. `expand` inlines calls down to elementary gates, so the readable
program and the fully-expanded circuit are the same object by construction. -/

namespace GExpr
/-- Capture-free substitution of parameters in an index expression. -/
def subst (σ : List (String × GExpr)) : GExpr → GExpr
  | .var s   => match σ.find? (fun p => p.1 == s) with | some p => p.2 | none => .var s
  | .lit n   => .lit n
  | .add a b => .add (a.subst σ) (b.subst σ)
  | .sub a b => .sub (a.subst σ) (b.subst σ)
  | .mul a b => .mul (a.subst σ) (b.subst σ)
  | .div a b => .div (a.subst σ) (b.subst σ)
  | .pow a b => .pow (a.subst σ) (b.subst σ)
  | .mod a b => .mod (a.subst σ) (b.subst σ)
end GExpr

namespace GPred
/-- Substitute parameters in a predicate. -/
def subst (σ : List (String × GExpr)) : GPred → GPred
  | .testBit c n => .testBit (c.subst σ) (n.subst σ)
  | .isZero e    => .isZero (e.subst σ)
end GPred

/-- Substitute parameters throughout a circuit. Loop binders SHADOW parameters (the binder is
    removed from `σ` inside the body), so substitution is capture-avoiding on binders. -/
def Circ.substE (σ : List (String × GExpr)) : Circ → Circ
  | .skip        => .skip
  | .X q         => .X (q.subst σ)
  | .CX a b      => .CX (a.subst σ) (b.subst σ)
  | .CCX a b c   => .CCX (a.subst σ) (b.subst σ) (c.subst σ)
  | .mz q        => .mz (q.subst σ)
  | .prim n args => .prim n (args.map (fun e => e.subst σ))
  | .call n args => .call n (args.map (fun e => e.subst σ))
  | .ctrl c b    => .ctrl (c.subst σ) (b.substE σ)
  | .embed o b   => .embed (o.subst σ) (b.substE σ)
  | .ite p a b   => .ite (p.subst σ) (a.substE σ) (b.substE σ)
  | .seq a b     => .seq (a.substE σ) (b.substE σ)
  | .forRange v lo hi b =>
      .forRange v (lo.subst σ) (hi.subst σ) (b.substE (σ.filter (fun p => p.1 != v)))
  | .forRangeH v lo hi b =>
      .forRangeH v (lo.subst σ) (hi.subst σ) (b.substE (σ.filter (fun p => p.1 != v)))
  | .forRangeDown v hi b =>
      .forRangeDown v (hi.subst σ) (b.substE (σ.filter (fun p => p.1 != v)))

/-- A named gadget: formal parameters + body. -/
structure GadgetDef where
  name   : String
  params : List String
  body   : Circ
  /-- One-line description shown when the gadget library is printed. -/
  doc    : String := ""

/-- The gadget environment (the definitions a program may call). -/
abbrev GadgetEnv := List GadgetDef

/-- Look a gadget up by name. -/
def GadgetEnv.find (genv : GadgetEnv) (n : String) : Option GadgetDef :=
  genv.find? (fun d => d.name == n)

/-- Inline every call ONE level, structurally. -/
def Circ.expand1 (genv : GadgetEnv) : Circ → Circ
  | .call n args =>
      match genv.find n with
      | some d => d.body.substE (d.params.zip args)
      | none   => .call n args
  | .ctrl c b    => .ctrl c (b.expand1 genv)
  | .embed o b   => .embed o (b.expand1 genv)
  | .ite p a b   => .ite p (a.expand1 genv) (b.expand1 genv)
  | .seq a b     => .seq (a.expand1 genv) (b.expand1 genv)
  | .forRange v lo hi b => .forRange v lo hi (b.expand1 genv)
  | .forRangeH v lo hi b => .forRangeH v lo hi (b.expand1 genv)
  | .forRangeDown v hi b => .forRangeDown v hi (b.expand1 genv)
  | c            => c

/-- Inline calls to depth `fuel` (the library is non-recursive; fuel bounds the nesting depth). -/
def Circ.expand (genv : GadgetEnv) : Nat → Circ → Circ
  | 0,      c => c
  | fuel+1, c => Circ.expand genv fuel (c.expand1 genv)

/-- Render at GADGET level: calls print with their parameter names, e.g.
    `cAddModN(bits=bits, q=off+2, N=N, c=…, ctrl=…, flag=off+1)`. -/
def Circ.renderG (genv : GadgetEnv) (ind : String) : Circ → List String
  | .skip        => []
  | .X q         => [ind ++ "X(" ++ q.pretty ++ ")"]
  | .CX a b      => [ind ++ "CX(" ++ a.pretty ++ ", " ++ b.pretty ++ ")"]
  | .CCX a b c   => [ind ++ "CCX(" ++ a.pretty ++ ", " ++ b.pretty ++ ", " ++ c.pretty ++ ")"]
  | .mz q        => [ind ++ "measure→reset(" ++ q.pretty ++ ")"]
  | .prim n args => [ind ++ n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"]
  | .call n args =>
      let shown := match genv.find n with
        | some d => String.intercalate ", "
            ((d.params.zip args).map (fun pa => pa.1 ++ "=" ++ pa.2.pretty))
        | none   => String.intercalate ", " (args.map GExpr.pretty)
      [ind ++ n ++ "(" ++ shown ++ ")"]
  | .ctrl c b      => (ind ++ "controlled by qubit " ++ c.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") b
  | .embed o b     => (ind ++ "at offset " ++ o.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") b
  | .ite p a .skip => (ind ++ "if " ++ p.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") a
  | .ite p .skip b => (ind ++ "unless " ++ p.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") b
  | .ite p a b     => ((ind ++ "if " ++ p.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") a)
                        ++ ((ind ++ "else:") :: Circ.renderG genv (ind ++ "  ") b)
  | .seq a b       => Circ.renderG genv ind a ++ Circ.renderG genv ind b
  | .forRangeH v lo hi b =>
      (ind ++ "for " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do")
        :: Circ.renderG genv (ind ++ "  ") b
  | .forRangeDown v hi b =>
      (ind ++ "for " ++ v ++ " = " ++ hi.pretty ++ "-1 down to 0 do")
        :: Circ.renderG genv (ind ++ "  ") b
  | .forRange v lo hi b =>
      (ind ++ "for " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do")
        :: Circ.renderG genv (ind ++ "  ") b

/-- Gadget-level rendering of a program. -/
def Circ.prettyG (genv : GadgetEnv) (c : Circ) : String :=
  String.intercalate "\n" (c.renderG genv "")

/-- True when no gadget call remains (i.e. the program is fully expanded to primitives). -/
def Circ.noCall : Circ → Bool
  | .call _ _         => false
  | .ctrl _ b         => b.noCall
  | .embed _ b        => b.noCall
  | .ite _ a b        => a.noCall && b.noCall
  | .seq a b          => a.noCall && b.noCall
  | .forRange _ _ _ b => b.noCall
  | .forRangeH _ _ _ b => b.noCall
  | .forRangeDown _ _ b => b.noCall
  | _                 => true

/-- Print the whole gadget library: each gadget's signature, doc, and body (bodies themselves
    render at gadget level, so the library reads as a layered set of definitions). -/
def GadgetEnv.pretty (genv : GadgetEnv) : String :=
  String.intercalate "\n\n" (genv.map (fun d =>
    "gadget " ++ d.name ++ "(" ++ String.intercalate ", " d.params ++ ")"
      ++ (if d.doc == "" then "" else "   -- " ++ d.doc) ++ "\n"
      ++ String.intercalate "\n" (Circ.renderG genv "  " d.body)))

end FormalRV.Shor.Program.GateLang
