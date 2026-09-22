/-
  FormalRV.Core.Symbolic.NExpr — **THE ONE ℕ INDEX LANGUAGE OF EVERY LAYER.**

  `docs/design/SYMBOLIC_ARITHMETIC_PLAN.md` §3.1 and §9.  This module has ZERO FormalRV imports,
  so every layer may import it: `FormalRV/QEC/**` (rule R2 forbids it from importing
  `FormalRV.Shor.*`), the QParam circuit language, the readers of the generated stages and the
  audit lanes.

  ★ `GExpr` (`FormalRV/QParam/GateLang.lean`) and `IdxExpr` (`FormalRV/QParamQEC/IdxExpr.lean`)
  ARE THIS TYPE — `abbrev`s of it, with their constructor names and methods re-exported in their
  own namespaces so that every existing proof, pattern and dot-notation keeps resolving.  There
  is one inductive, one evaluator and one normal form (`Poly.lean`).  The two former types differed
  in three ways, and each difference is settled here:
    - constructor names: `GExpr.idx` and `IdxExpr.arr` were the same table read; the constructor
      is `idx` and `arr` is a `@[match_pattern]` alias usable in patterns;
    - constructor sets: the union (`ifLt` and `recBand` from `GExpr`, `tableMax` from `IdxExpr`);
      a bounded sum is NOT a constructor — the OCaml compiler abstracts a `Σ` column as an opaque
      atom before asking the normaliser, which is what the normaliser did with it anyway, and a
      binder inside the program-layer carrier would make every substitution lemma over it
      capture-sensitive;
    - environments: `GExpr.eval` took an association list, `IdxExpr.eval` a function.  The one
      evaluator takes any `ScalarEnv`; both are instances (the list is the default instance, so
      the 200+ `e.eval []` call sites still elaborate), and the two `@[simp]` lemmas below give
      each its old `simp` shape back.

  ⚠ SEMANTICS ARE ℕ'S: `a - b` truncates, `a / 0 = 0`, `a % 0 = a`, an unbound name reads `0`, an
  unbound table reads `0`.  Nothing here is allowed to be cleverer than `Nat`, because the theorems
  of `Poly.lean` are stated against THIS evaluator.

  ⚠ EVERY FUNCTION IS STRUCTURAL.  The tactics of plan §3.5 evaluate the normaliser inside the
  kernel on concrete trees with thousands of nodes; a `termination_by` definition does not
  reduce there (memory: `wf-recursion-does-not-reduce-in-the-kernel`).

  ⚠ THE ORDER IS WRITTEN BY HAND, NOT DERIVED.  `NExpr.compare` is the total structural order
  that fixes canonical term order in the normal form: constructor order as declared below, then
  fields left to right, strings by code point, naturals numerically.  Append constructors, never
  insert: the rank is part of the canonical form.
-/

namespace FormalRV.Symbolic

/-- The one index language.  Constructor ORDER is part of the canonical form (see the module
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
  /-- a table entry `name[i]` — `GExpr.idx`, and `IdxExpr.arr` through the alias below.
      Array-valued parameters (`P[k]`, `w[j]`, `tSynth[e]`) have no closed form; they are DATA,
      supplied by an `ArrEnv`, and an unbound table reads `0`. -/
  | idx (name : String) (i : NExpr)
  /-- `if x < y then a else b` — the one conditional, and it exists for exactly one reason: a
      MULTI-BAND WIRE MAP `i ↦ if i < n then i else anc + (i - n)`.  It does not fold at a
      symbolic comparison (`QParamSpec/Core/PlacementLimit.lean` §1), which is the point. -/
  | ifLt (x y a b : NExpr)
  /-- the exact maximum of a table's entries strictly below `bound`; empty means zero -/
  | tableMax (name : String) (bound : NExpr)
  /-- ★★★ **A RECORD BAND, READ AS A VALUE** — `00_GRAMMAR.md` §7's `c[band]` in a `requires`.
      It denotes the LSB-first decoding of the record band (§6): bit `j` is the register content
      at slot `lo + stride*j`, for `j < ceil((hi - lo)/stride)`.  `c[lo,hi)` is `stride = lit 1`;
      `c[e]` is `lo = e`, `hi = e+1`, `stride = lit 1`.  The contents come from the RESERVED
      `ArrEnv` key `recRegsArr` below, because the evaluator's environments are all it has —
      which is why `GExpr.arrSyms` reports that key. -/
  | recBand (lo hi stride : NExpr)
  deriving Repr, DecidableEq, Inhabited

/-- `IdxExpr.arr`'s spelling of the table read.  A `@[match_pattern]` abbreviation resolves in
    patterns as well as in terms, so `| .arr nm i =>` keeps matching `idx`. -/
@[match_pattern] abbrev NExpr.arr (name : String) (i : NExpr) : NExpr := NExpr.idx name i

/-! ## Environments -/

/-- A scalar environment: anything that answers a name with a number.  `GExpr` reads an
    association list, `IdxExpr` a function; both are instances, and every theorem of the
    normaliser is stated for any instance. -/
class ScalarEnv (E : Type) where
  /-- the value of a name; an unbound name reads `0` -/
  get : E → String → Nat
  /-- bind one name -/
  update : E → String → Nat → E

/-- Function environments, as `IdxExpr.eval` always took. -/
abbrev Env := String → Nat

/-- Association-list environments: loop binders and scalar program parameters, as `GExpr.eval`
    always took.  ★ THE DEFAULT INSTANCE: `e.eval []` fixes the element type through it. -/
abbrev VarEnv : Type := List (String × Nat)

/-- Table environment — the shape `GExpr.ArrEnv` and `IdxExpr.IdxArrEnv` both had. -/
abbrev ArrEnv := List (String × (Nat → Nat))

/-- Bind one name in a function environment. -/
def Env.update (env : Env) (v : String) (n : Nat) : Env :=
  fun s => if s = v then n else env s

@[default_instance] instance instScalarEnvVarEnv : ScalarEnv VarEnv where
  get env s := ((env.find? (fun p => p.1 == s)).map (·.2)).getD 0
  update env v n := (v, n) :: env

@[default_instance] instance instScalarEnvFun : ScalarEnv Env where
  get env s := env s
  update := Env.update

/-- The association list's lookup, in the shape every `GExpr` proof was written against. -/
@[simp] theorem ScalarEnv.get_varEnv (env : VarEnv) (s : String) :
    ScalarEnv.get env s = ((env.find? (fun p => p.1 == s)).map (·.2)).getD 0 := rfl

/-- The function environment's lookup, in the shape every `IdxExpr` proof was written against. -/
@[simp] theorem ScalarEnv.get_fun (env : Env) (s : String) : ScalarEnv.get env s = env s := rfl

@[simp] theorem ScalarEnv.update_varEnv (env : VarEnv) (v : String) (n : Nat) :
    ScalarEnv.update env v n = (v, n) :: env := rfl

@[simp] theorem ScalarEnv.update_fun (env : Env) (v : String) (n : Nat) :
    ScalarEnv.update env v n = Env.update env v n := rfl

/-- The table a name denotes; an unbound table reads `0` everywhere, as both former evaluators
    already decided. -/
def tableOf (aenv : ArrEnv) (name : String) : Nat → Nat :=
  match aenv.find? (fun p => p.1 == name) with
  | some p => p.2
  | none => fun _ => 0

/-- Maximum of the entries strictly below the bound. -/
def tableMaximum (table : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (tableMaximum table n) (table n)

/-- `Σ k < n . f k` — used by the spec-side bridges, not by the carrier. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

/-! ### The reserved supplier of RECORD CONTENTS -/

/-- ★★★ **THE RESERVED `ArrEnv` KEY A `recBand` READS** — slot `j` ↦ its bit (`0`/nonzero).
⚠ **RECORD-INDEXED, NOT WIRE-INDEXED.**  `Ctx.regs` is indexed by WIRE and `Ctx.rbase` is the
record base — `c[j]` is wire `rbase + j` (`QParamAst.lean:72`).  The offset is applied ONCE, by
the supplier `recRegsEnv` below, at the one place that knows the base; the node itself is
0-based and private, exactly as a `c[k]` slot in a circuit is (`Parser.lean`'s `parseSlot`).
★ AN UNSUPPLIED KEY DECODES TO `0`, the same honest neutral `Ctx.regs` already declares for
itself.  ⚠ `#` cannot occur in a surface identifier, so `#regs` is unforgeable from program
text — the same guarantee `idxVar` and `recBaseVar` rely on. -/
def recRegsArr : String := "#regs"

/-- The `ArrEnv` entry a consumer supplies for `c[band]`, built from a wire-indexed register
    function and the record base.  ★ THIS is where `Ctx.rbase` enters: pass `recRegsEnv c.rbase
    c.regs` and slot `j` reads wire `rbase + j`. -/
def recRegsEnv (rbase : Nat) (regs : Nat → Bool) : String × (Nat → Nat) :=
  (recRegsArr, fun j => if regs (rbase + j) then 1 else 0)

/-- The record contents in force, `fun _ => 0` when the caller supplies none. -/
def recRegsOf (aenv : ArrEnv) : Nat → Nat :=
  ((aenv.find? (fun p => p.1 == recRegsArr)).map (·.2)).getD (fun _ => 0)

/-- ★ **THE LSB-FIRST DECODE, §6's rule and no other.**  Bit `j` sits at `lo + stride*j`, and the
    band holds `ceil((hi - lo)/stride)` slots.
⚠ `stride = 0` DECODES TO `0` rather than diverging or reading slot `lo` forever — the same guard
`Band.wires` and `SExpr.bandRead` already take on a zero stride. -/
def decodeRecBand (regs : Nat → Nat) (lo hi stride : Nat) : Nat :=
  if stride == 0 then 0
  else (List.range ((hi - lo + stride - 1) / stride)).foldl
         (fun acc j => acc + (if regs (lo + stride * j) != 0 then 2 ^ j else 0)) 0

/-! ## The one evaluator -/

/-- ★ THE ONE EVALUATOR every theorem in `Poly.lean` is about, and the one `GExpr.eval` and
    `IdxExpr.eval` abbreviate.  NOT `@[simp]`, for parity with the two evaluators it replaces:
    nothing unfolds unless a proof asks.  Each layer states this evaluator's equations in its
    own spelling and in the exact shapes its proofs were written against (`GExpr.eval_var …`,
    `IdxExpr.eval_var …`), so a `simp only [GExpr.eval_add, …]` leaves a goal spelled in
    `GExpr.eval`, and the layer's hypotheses still rewrite it.
⚠ `.idx` READS `aenv` THROUGH `aenv.find?` — the same match the former `GExpr.eval` wrote, so
the proofs about table reads see the shape they were written against; `tableOf` is its name. -/
def NExpr.eval {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv := []) : NExpr → Nat
  | .var s => ScalarEnv.get env s
  | .lit n => n
  | .add a b => a.eval env aenv + b.eval env aenv
  | .sub a b => a.eval env aenv - b.eval env aenv
  | .mul a b => a.eval env aenv * b.eval env aenv
  | .div a b => a.eval env aenv / b.eval env aenv
  | .pow a b => a.eval env aenv ^ b.eval env aenv
  | .mod a b => a.eval env aenv % b.eval env aenv
  | .idx n i =>
      match aenv.find? (fun p => p.1 == n) with
      | some p => p.2 (i.eval env aenv)
      | none   => 0
  | .ifLt x y a b =>
      if x.eval env aenv < y.eval env aenv then a.eval env aenv else b.eval env aenv
  | .tableMax name bound => tableMaximum (tableOf aenv name) (bound.eval env aenv)
  | .recBand lo hi st =>
      decodeRecBand (recRegsOf aenv) (lo.eval env aenv) (hi.eval env aenv) (st.eval env aenv)

/-- The table-read arm in `tableOf` form, for the proofs written against it. -/
theorem NExpr.eval_idx {E : Type} [ScalarEnv E] (env : E) (aenv : ArrEnv) (n : String) (i : NExpr) :
    NExpr.eval env aenv (.idx n i) = tableOf aenv n (i.eval env aenv) := by
  unfold tableOf
  simp only [NExpr.eval]
  cases aenv.find? (fun p => p.1 == n) <;> rfl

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
  | .idx _ _ => 8
  | .ifLt _ _ _ _ => 9
  | .tableMax _ _ => 10
  | .recBand _ _ _ => 11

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
  | .idx n i, .idx m j => thenCmp (Ord.compare n m) (fun _ => NExpr.compare i j)
  | .ifLt x y a b, .ifLt x' y' a' b' =>
      thenCmp (NExpr.compare x x') (fun _ =>
        thenCmp (NExpr.compare y y') (fun _ =>
          thenCmp (NExpr.compare a a') (fun _ => NExpr.compare b b')))
  | .tableMax n b, .tableMax m c => thenCmp (Ord.compare n m) (fun _ => NExpr.compare b c)
  | .recBand lo hi st, .recBand lo' hi' st' =>
      thenCmp (NExpr.compare lo lo') (fun _ =>
        thenCmp (NExpr.compare hi hi') (fun _ => NExpr.compare st st'))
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
