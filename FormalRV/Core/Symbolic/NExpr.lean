/-
  FormalRV.Core.Symbolic.NExpr — **THE SHARED ℕ INDEX LANGUAGE BENEATH EVERY LAYER.**

  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.1.  This module has ZERO FormalRV imports, so
  every layer may import it: `FormalRV/QEC/**` (rule R2 forbids it from importing
  `FormalRV.Shor.*`, which is why `QParamQEC/IdxExpr.lean` could not reuse `GExpr`), the QParam
  circuit language, the readers of the generated stages and the audit lanes.

  `NExpr` is the UNION of the two existing ℕ index types — `GExpr` (`FormalRV/QParam/GateLang.lean:40`,
  minus `recBand`, which reads a runtime register and has no index image) and `IdxExpr`
  (`FormalRV/QParamQEC/IdxExpr.lean:56`) — plus the bounded sum the OCaml compiler writes into
  `.qppm` resource columns (`compiler/lib/gexpr.ml`'s `GSum`).  The normaliser (`Poly.lean`) is
  written against this one type; the existing types are NOT replaced, they are embedded by the
  bridges of plan §3.4.

  ⚠ SEMANTICS ARE ℕ'S, ARM FOR ARM WITH THE TWO EVALUATORS IT UNIFIES: `a - b` truncates,
  `a / 0 = 0`, `a % 0 = a`, an unbound name reads `0`, an unbound table reads `0`.  Nothing here
  is allowed to be cleverer than `Nat`, because the theorems of `Poly.lean` are stated against
  THIS evaluator and consumed through eval-agreement lemmas against the source evaluators.

  ⚠ EVERY FUNCTION IS STRUCTURAL.  The tactics of plan §3.5 evaluate the normaliser inside the
  kernel on concrete trees with thousands of nodes; a `termination_by` definition does not
  reduce there (memory: `wf-recursion-does-not-reduce-in-the-kernel`).

  ⚠ THE ORDER IS WRITTEN BY HAND, NOT DERIVED.  `NExpr.compare` is the total structural order
  that fixes canonical term order in the normal form, and the OCaml twin (`compiler/lib/nat_poly.ml`,
  plan §3.6) must reproduce it byte for byte: constructor order as declared below, then fields
  left to right, strings by code point, naturals numerically.  A derived instance would be an
  implementation detail the twin cannot see.
-/

namespace FormalRV.Symbolic

/-- The shared index language.  Constructor ORDER is part of the canonical form (see the module
    header); append, never insert. -/
inductive NExpr where
  /-- a `params` entry, a gadget formal or a loop variable -/
  | var (s : String)
  /-- a natural literal -/
  | lit (n : Nat)
  | add (a b : NExpr)
  /-- ℕ monus -/
  | sub (a b : NExpr)
  | mul (a b : NExpr)
  /-- floor division, `a / 0 = 0` -/
  | div (a b : NExpr)
  | pow (a b : NExpr)
  /-- remainder, `a % 0 = a` -/
  | mod (a b : NExpr)
  /-- a table entry `name[i]` — `GExpr.idx` and `IdxExpr.arr` -/
  | arr (name : String) (i : NExpr)
  /-- `if x < y then a else b` — `GExpr.ifLt`; the one conditional, and it does not fold at a
      symbolic comparison (`QParamSpec/Core/PlacementLimit.lean` §1) -/
  | ifLt (x y a b : NExpr)
  /-- the exact maximum of a table's entries below `bound` — `IdxExpr.tableMax` -/
  | tableMax (name : String) (bound : NExpr)
  /-- `Σ v < bound . body` — the OCaml `GSum` of a `.qppm` resource column -/
  | sum (v : String) (bound body : NExpr)
  deriving Repr, DecidableEq, Inhabited

/-- Scalar environment.  A total function, as `IdxExpr.eval` takes; `GExpr`'s association list
    is turned into one by its bridge, with the same `0` default. -/
abbrev Env := String → Nat

/-- Table environment — the shape `GExpr.ArrEnv` and `IdxExpr.IdxArrEnv` both have. -/
abbrev ArrEnv := List (String × (Nat → Nat))

/-- Bind one name. -/
def Env.update (env : Env) (v : String) (n : Nat) : Env :=
  fun s => if s = v then n else env s

/-- The table a name denotes; an unbound table reads `0` everywhere, as both source evaluators
    already decide. -/
def tableOf (aenv : ArrEnv) (name : String) : Nat → Nat :=
  match aenv.find? (fun p => p.1 == name) with
  | some p => p.2
  | none => fun _ => 0

/-- Maximum of the entries strictly below the bound — `IdxExpr.tableMaximum`, copied so that this
    module stays import-free; the bridge proves the two agree. -/
def tableMaximum (table : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (tableMaximum table n) (table n)

/-- `Σ k < n . f k`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

/-- ★ THE ONE EVALUATOR every theorem in `Poly.lean` is about. -/
def NExpr.eval (env : Env) (aenv : ArrEnv) : NExpr → Nat
  | .var s => env s
  | .lit n => n
  | .add a b => a.eval env aenv + b.eval env aenv
  | .sub a b => a.eval env aenv - b.eval env aenv
  | .mul a b => a.eval env aenv * b.eval env aenv
  | .div a b => a.eval env aenv / b.eval env aenv
  | .pow a b => a.eval env aenv ^ b.eval env aenv
  | .mod a b => a.eval env aenv % b.eval env aenv
  | .arr name i => tableOf aenv name (i.eval env aenv)
  | .ifLt x y a b =>
      if x.eval env aenv < y.eval env aenv then a.eval env aenv else b.eval env aenv
  | .tableMax name bound => tableMaximum (tableOf aenv name) (bound.eval env aenv)
  | .sum v bound body =>
      sumBelow (fun k => body.eval (env.update v k) aenv) (bound.eval env aenv)

/-! ## The total structural order

Constructor rank as declared, then fields left to right.  `Ordering.then` is lazy in its second
argument only through the `match`, so the comparison stops at the first difference. -/

/-- The declaration rank of a constructor. -/
def NExpr.rank : NExpr → Nat
  | .var _ => 0
  | .lit _ => 1
  | .add _ _ => 2
  | .sub _ _ => 3
  | .mul _ _ => 4
  | .div _ _ => 5
  | .pow _ _ => 6
  | .mod _ _ => 7
  | .arr _ _ => 8
  | .ifLt _ _ _ _ => 9
  | .tableMax _ _ => 10
  | .sum _ _ _ => 11

/-- Lexicographic continuation. -/
@[inline] def thenCmp (o : Ordering) (next : Unit → Ordering) : Ordering :=
  match o with
  | .eq => next ()
  | o => o

/-- The total structural order on `NExpr` (module header). -/
def NExpr.compare : NExpr → NExpr → Ordering
  | .var s, .var t => Ord.compare s t
  | .lit n, .lit m => Ord.compare n m
  | .add a b, .add c d => thenCmp (NExpr.compare a c) (fun _ => NExpr.compare b d)
  | .sub a b, .sub c d => thenCmp (NExpr.compare a c) (fun _ => NExpr.compare b d)
  | .mul a b, .mul c d => thenCmp (NExpr.compare a c) (fun _ => NExpr.compare b d)
  | .div a b, .div c d => thenCmp (NExpr.compare a c) (fun _ => NExpr.compare b d)
  | .pow a b, .pow c d => thenCmp (NExpr.compare a c) (fun _ => NExpr.compare b d)
  | .mod a b, .mod c d => thenCmp (NExpr.compare a c) (fun _ => NExpr.compare b d)
  | .arr n i, .arr m j => thenCmp (Ord.compare n m) (fun _ => NExpr.compare i j)
  | .ifLt x y a b, .ifLt x' y' a' b' =>
      thenCmp (NExpr.compare x x') (fun _ =>
        thenCmp (NExpr.compare y y') (fun _ =>
          thenCmp (NExpr.compare a a') (fun _ => NExpr.compare b b')))
  | .tableMax n b, .tableMax m c => thenCmp (Ord.compare n m) (fun _ => NExpr.compare b c)
  | .sum v b e, .sum w c f =>
      thenCmp (Ord.compare v w) (fun _ =>
        thenCmp (NExpr.compare b c) (fun _ => NExpr.compare e f))
  | e, f => Ord.compare e.rank f.rank

instance : Ord NExpr := ⟨NExpr.compare⟩

/-! ## Elementary facts the normaliser's proofs use -/

theorem sumBelow_congr {f g : Nat → Nat} (h : ∀ k, f k = g k) : ∀ n, sumBelow f n = sumBelow g n
  | 0 => rfl
  | n + 1 => by simp only [sumBelow, sumBelow_congr h n, h n]

theorem tableMaximum_congr {t u : Nat → Nat} (h : ∀ k, t k = u k) :
    ∀ n, tableMaximum t n = tableMaximum u n
  | 0 => rfl
  | n + 1 => by simp only [tableMaximum, tableMaximum_congr h n, h n]

end FormalRV.Symbolic
