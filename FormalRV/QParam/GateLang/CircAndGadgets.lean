import FormalRV.QParam.GateLang.ExprsAndWireMaps

/-!
# The circuit syntax `Circ` and gadget definitions

The circuit language `Circ` with elementary reversible gates, measurement, named primitives,
controlled blocks, calls and loops; the derived gates (`Circ.Z`, `Circ.CZ`, `Circ.mz`,
`Circ.mzRecord`, `Circ.parBody`); the basis-state semantics `Circ.applyNat`; the translation
`Circ.toGate`; rendering; parameter substitution `Circ.substE` and placement `Circ.place`; gadget
definitions (`GadgetDef`, `GadgetEnv`) with reversal as a gadget name (`Circ.callRev`,
`Circ.reverse`); and call inlining and partial evaluation (`Circ.expand`, `Circ.pevalAt`).
-/

namespace FormalRV.Shor.Program.GateLang

/-- The general parametric quantum-circuit language. Directly recursive ⇒ `Repr` derives.

    Eighteen constructors. The reversible leaves (`X`/`CX`/`CCX`) mirror the repo's `Gate` IR
    exactly; `H`/`Rz` are the quantum extension; `measure`/`cif` are measurement and classical
    feed-forward (so Gidney's measured uncompute is expressible as what it physically is);
    `prim` is a named defined unitary; the rest is structure. -/
inductive Circ where
  /-- No-op. -/
  | skip
  /-- Pauli-X (NOT) on qubit `q`. -/
  | X (q : GExpr)
  /-- CNOT: control `a`, target `b`. -/
  | CX (a b : GExpr)
  /-- Toffoli: controls `a`,`b`, target `c`. -/
  | CCX (a b c : GExpr)
  /-- Hadamard. The only gate with no basis-state meaning (`basisDefined` rejects it). -/
  | H (q : GExpr)
  /-- Diagonal rotation: phase `exp(-i·π/2^k)` on `|1⟩`. `k = 0` is `Z`. -/
  | Rz (q : GExpr) (k : GExpr)
  /-- Measure qubit `q` into classical bit `c`. -/
  | measure (q c : GExpr)
  /-- Classical feedback: run `body` if classical bit `c` is set. -/
  | cif (c : GExpr) (body : Circ)
  /-- A named primitive unitary with parameters (e.g. `prim "QFTinv" [m]`). Auditable — it names a
      defined unitary; it is not an arbitrary-function escape hatch. Every guard
      (`basisDefined`, `reverseOk`, `cost?`, `toGate?`) refuses it, so it can never read as a
      silent identity or a silent zero cost. -/
  | prim (name : String) (args : List GExpr)
  /-- A call to a gadget defined in the gadget environment, with its placement
      (e.g. `call "cAddModN" [bits,q,N,c,…] MapExpr.idM`).  Keeps programs readable at gadget
      level; `expand` inlines it to elementary gates, applying `place` to the inlined body.

      `place` is mandatory and has no default.  A defaulted field or a `def`-shim would keep
      every existing `.call n args` pattern compiling while silently narrowing it to the identity
      placement — and the tree has catch-all arms (`Circ.noCall`'s `| _ => true`,
      `Circ.classicalOK`, `Circ.basisDefined`, `Circ.reverseOk`) that would then certify a placed
      call as "fully expanded to primitives".  With no default every stale site is a hard error.

      This is what lets an opaque call be placed at all.  A map is otherwise realised by
      substituting into the callee's body; an un-expanded call has no body here, so before this
      field the only placement an un-expanded call admitted was the identity. -/
  | call (name : String) (args : List GExpr) (place : MapExpr)
  /-- `body`, all controlled by qubit `control`. -/
  | ctrl (control : GExpr) (body : Circ)
  /-- **Register embedding**: run `body` with every qubit index shifted up by `off`. This is the
      first-class counterpart of the repo's `Gate.shift`, and is what lets a gadget be written once
      at base 0 and then placed anywhere — so gadgets need no `off` parameter. -/
  | embed (off : GExpr) (body : Circ)
  /-- Branch on a parameter predicate (structure depends on the constant, not on qubit values). -/
  | ite (cond : GPred) (thenB elseB : Circ)
  /-- Sequential composition. -/
  | seq (a b : Circ)
  /-- `for loopVar in lo ..< hi do body` — accumulate shape when translated to `Gate`:
      `((I ; cell₀) ; cell₁) ; …` (the repo's `aux (k+1) = seq (aux k) (cell k)` idiom). -/
  | forRange (loopVar : String) (lo hi : GExpr) (body : Circ)
  /-- Same loop, head-first shape when translated to `Gate`: `cell₀ ; (cell₁ ; (… ; I))`
      (the repo's `chain (n+1) q = seq (cell q) (chain n (q+2))` idiom). Identical in action. -/
  | forRangeH (loopVar : String) (lo hi : GExpr) (body : Circ)
  /-- `for loopVar = hi-1 down to 0 do body` — descending. Lets a descending chain keep an
      `hi`-independent body (`cell (q+2·k)`) instead of encoding the direction as `hi-1-k`
      arithmetic. Accumulate shape when translated. -/
  | forRangeDown (loopVar : String) (hi : GExpr) (body : Circ)
  /-- **Record-parity guard** — `when ⊕ v < n . (c[rec] ∧ cond): body`
      (`docs/design/RECORD_PARITY_GUARD.md`).  `v` is a binder over `rec`, `cond` and `body`.

      * **Meaning, per record.**  The body runs once for every `k < n` with `cond(k)` whose record
        `c[rec(k)]` reads 1 — exactly the lowering `forRange v 0 n (ite cond (cif rec body) skip)`,
        and every semantic arm below is that lowering written out.  For an involutive body that
        does not read `v` — the only bodies the surface parser admits — this is "run the body once
        iff `⊕_{k<n} (c[rec(k)] ∧ cond(k)) = 1`".
      * **Cost, once.**  `Circ.costN?` charges the body once: the parity is classical and free,
        which is what the compiler emits (one `parity` step and one `when`).  That is the whole
        reason this is a constructor and not the derived form above, whose cost counts the body
        once per selected record.
      * **Elaboration** (`Circ.instantiate`) unrolls it to that per-record `cif` chain, so the
        elaborated form is the one every `cif` lemma already covers. -/
  | cifPar (v : String) (n : GExpr) (rec : GExpr) (cond : GPred) (body : Circ)
deriving Repr, DecidableEq

/-! **There is no `inv` constructor, and its absence is the design.**

  There used to be one, carrying the docstring *"this must be a constructor, not a function:
  reversal has to happen after a gadget call is inlined, and the structural `Circ.reverse` cannot
  descend into an un-expanded `call`."*  The premise was true; the conclusion did not follow.
  Reversal does have to outlive inlining — but what has to survive is the direction of a call, and
  a call already has a field that survives inlining: its name.  `!rev!g` is `g` run backwards, and
  `Circ.instantiate` resolves the direction exactly where the body arrives.  So the ordering the
  constructor deferred is now fixed by construction, and 122 merged + 192 standalone match arms —
  every one of them a chance to erase, mis-order, or silently forward a reversal — are simply gone.

  What this bought, concretely: `Circ.denote` used to erase `inv`; `toBaseCom` refused it;
  `lowerReadyUC` refused it; `costN?`/`costSymN`/`opSupports` needed a `revCostOk` guard to refuse
  the one body (`Rz`) whose adjoint they could not express.  A reversed call needs none of that —
  it is a call, and every walk already handles calls.

  The mechanism is `revMark` / `isRev` / `flipRev` / `Circ.callRev` in §8a below. -/

@[inherit_doc] infixr:25 " ⨾ " => Circ.seq

/-! ### Derived gates — definitions, not constructors -/

/-- `Z q` = `Rz q 0`. -/
def Circ.Z (q : GExpr) : Circ := .Rz q (.lit 0)
/-- `CZ a b` = `ctrl a (Rz b 0)`. -/
def Circ.CZ (a b : GExpr) : Circ := .ctrl a (.Rz b (.lit 0))
/-- Coherent controlled phase `-π/2^k`. -/
def Circ.cphase (a b k : GExpr) : Circ := .ctrl a (.Rz b k)
/-- Classically controlled phase — the semi-classical QFT rung. -/
def Circ.cphaseC (c b k : GExpr) : Circ := .cif c (.Rz b k)
/-- Measure-and-reset: measure `q` into bit `c`, then flip `q` back if it read 1. Gidney's
    measured uncompute physically is this; the reset is a consequence, not a primitive. -/
def Circ.mz (q : GExpr) : Circ := .seq (.measure q q) (.cif q (.X q))

/-- **Measure `q`, record the outcome on `rec`, and reset `q`** — the recycling primitive.

    `Com` has no classical memory: `cif c` lowers to `Com.meas c …`, which measures wire `c`. So an
    outcome is readable later only if it is still on a wire. For a recycled wire it is not — the
    wire has been reset and reused — and a `cif` on a bare slot index then measures whatever data
    wire happens to sit at that index. Recording onto a fresh `rec` wire is what makes deferred
    feed-forward mean anything.

    Both branches are handled: on outcome 1, copy to `rec` and flip `q` back; on outcome 0, do
    nothing. Note the repo's own `recordResetBody` is `CNOT ; X` with no measurement wrapper, so
    its `X` fires unconditionally and *sets* a wire that read 0 — this is the corrected form. -/
def Circ.mzRecord (q rec : GExpr) : Circ :=
  .seq (.measure q q) (.cif q (.seq (.CX q rec) (.X q)))

/-- **Measure `q` into record `rec`, and reset `q`** — what `Circ.mzRecord` was trying to be.

    Compare:
      `mzRecord q rec` = `measure q q ⨾ cif q (CX q rec ⨾ X q)`   -- measure into itself, then copy
      `mzInto   q rec` = `measure q rec ⨾ cif rec (X q)`          -- measure into the record

    The `CX q rec` in the older form exists only because the record was aliased to the qubit: the
    outcome landed on `q`, so it had to be copied somewhere durable before `q` was reset.  Now that
    `Circ.measure`'s second index is honoured by the lowering, the measurement writes `rec`
    directly and the copy is redundant — one fewer Clifford per released qubit, and the
    `rec = 0` degeneracy where `mzRecord` emitted the self-controlled `CX(0,0)` cannot arise.

    The record must start at |0>, and must not be written twice: a write is
    `rec := rec XOR outcome` (`GateLangLower.lean`, `.measure` arm), so one write assigns and two
    cancel.  `FormalRV/QParamSpec/Parser.lean`'s `checkFile` refuses a double write. -/
def Circ.mzInto (q rec : GExpr) : Circ :=
  .seq (.measure q rec) (.cif rec (.X q))

/-- **The X-basis release into a record slot**: `H q`, measure `q` into `rec`, and when `rec`
    reads `1` run the classical fixup `body` and reset `q` — `H q ⨾ (measure q rec ⨾ cif rec
    (body ⨾ X q))`, with `X q` last at the top `seq` of the `cif` body.  `rec` is a parameter
    because nothing forces it to be `q`; at `rec = q` (the aliased form) the reset never fires on
    the right branch.  Its lowering is `measStep_toBaseCom` (`Shor/Program/GateLangLower.lean`). -/
def measStep (q rec : GExpr) (body : Circ) : Circ :=
  .seq (.H q) (.seq (.measure q rec) (.cif rec (.seq body (.X q))))

/-- **The bodies a record parity lowers over** — one `X`, `CX`, `Rz` or singly-controlled `Rz`,
    each of which `toBaseCom` emits as one unitary leaf at every environment.  `Circ.toBaseCom`
    lowers a `cifPar` only over such a body, so a lowered parity always carries its body's
    lowering and its cost (`LoweringDomain.costN?_isSome_of_lowers`).  The surface admits the
    involutive subset — `X`, `Z`, `CX`, `CZ` — which is what makes the per-record product the
    parity (RECORD_PARITY_GUARD.md §2).  Head shapes only, so substitution and reversal keep it. -/
def Circ.parBody : Circ → Bool
  | .X _ | .CX _ _ | .Rz _ _ => true
  | .ctrl _ (.Rz _ _) => true
  | _ => false

/-- **The ground selector of a record parity** — the literal table `v ↦ rs[v - i]` (`0` past the
    end), read at the binder `v` only.  An elaborated parity carries its selected records and its
    0/1 selection as two such tables, so the node stays one node (charged once) while every
    per-record value is a literal. -/
def GExpr.parTable (v : String) : Nat → List Nat → GExpr
  | _, [] => .lit 0
  | i, r :: rs => .ifLt (.var v) (.lit (i + 1)) (.lit r) (GExpr.parTable v (i + 1) rs)


/-- Update a basis state at one qubit (core-only; keeps this module Mathlib-free). -/
def setBit (f : Nat → Bool) (q : Nat) (b : Bool) : Nat → Bool := fun i => if i = q then b else f i

/-- **Basis-state semantics** (the reversible fragment): how a program acts on a computational
    basis state `f : Nat → Bool`. This is the denotation the arithmetic-gadget proofs use.

    It has no classical register and no array environment, so five constructors are outside its
    domain and act as identity here: `prim` (meaning lives in the superposition/matrix layer),
    `H` (not diagonal), `measure`/`cif` (need the classical bits — use `Circ.denote`), `inv`
    (no meaning until `instantiate`), and `call` (no meaning until inlined). `Rz` is diagonal,
    so identity on bit values is its genuine action. `Circ.applyNatDefined` is the guard that
    says all of that is vacuous for a given program; index expressions are evaluated with an
    empty `ArrEnv`, so `Circ.arrSyms c = []` is part of that guard. -/
def Circ.applyNat (env : List (String × Nat)) : Circ → (Nat → Bool) → (Nat → Bool)
  | .skip,       f => f
  | .X q,        f => setBit f (q.eval env) (!(f (q.eval env)))
  | .CX a b,     f => setBit f (b.eval env) (xor (f (b.eval env)) (f (a.eval env)))
  | .CCX a b c,  f => setBit f (c.eval env)
    (xor (f (c.eval env)) (f (a.eval env) && f (b.eval env)))
  | .H _,        f => f   -- Not diagonal: no bit-value meaning; `applyNatDefined` rejects it
  | .Rz _ _,     f => f   -- diagonal: genuinely the identity on bit values
  | .measure _ _, f => f  -- classical bits are not in this state space; use `denote`
  | .cif _ _,    f => f   -- ditto
  | .cifPar _ _ _ _ _, f => f   -- ditto: a record parity reads classical bits
  | .prim _ _,   f => f
  | .call _ _ _,   f => f   -- a call has no meaning until inlined: semantics = `applyNat ∘ expand`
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
    arithmetic layer, which this frozen module must not import — they are proved equal in
    `Equiv`). -/
def gateShift (off : Nat) : FormalRV.Framework.Gate → FormalRV.Framework.Gate
  | .I         => .I
  | .X q       => .X (off + q)
  | .CX a b    => .CX (off + a) (off + b)
  | .CCX a b c => .CCX (off + a) (off + b) (off + c)
  | .seq g h   => .seq (gateShift off g) (gateShift off h)

/-- Two shifts compose to one shift by the sum of the offsets. -/
theorem gateShift_gateShift (o p : Nat) : ∀ g : FormalRV.Framework.Gate,
    gateShift o (gateShift p g) = gateShift (o + p) g := by
  intro g; induction g with
  | I => rfl
  | X q => simp [gateShift, Nat.add_assoc]
  | CX a b => simp [gateShift, Nat.add_assoc]
  | CCX a b c => simp [gateShift, Nat.add_assoc]
  | seq g h ih1 ih2 => simp [gateShift, ih1, ih2]

/-- **Translation into the repo's `Gate` IR** (the reversible fragment), total and therefore
    lossy. `forRange` builds the accumulate shape `((I ; cell₀) ; cell₁) ; …`, which is exactly
    how the repo's loop gadgets recurse (`aux (k+1) = seq (aux k) (cell k)`, `aux 0 = I`).

    Constructors with no `Gate` counterpart (`H`, `Rz`, `measure`, `cif`, `prim`, `inv`, an
    un-inlined `call`) map to `I`, and `ctrl` drops its control. That makes this function a
    convenience for the array-free reversible programs `Equiv` reasons about — it evaluates
    index expressions with an empty `ArrEnv`, so it is only meaningful when `c.arrSyms = []`.
    **The sound path is `Circ.toGate?`**, which returns `none` on every one of those cases. -/
def Circ.toGate (env : List (String × Nat)) : Circ → FormalRV.Framework.Gate
  | .skip        => .I
  | .X q         => .X (q.eval env)
  | .CX a b      => .CX (a.eval env) (b.eval env)
  | .CCX a b c   => .CCX (a.eval env) (b.eval env) (c.eval env)
  | .H _         => .I
  | .Rz _ _      => .I
  | .measure _ _ => .I
  | .cif _ _     => .I
  | .prim _ _    => .I
  | .cifPar _ _ _ _ _ => .I
  | .call _ _ _    => .I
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
  | .H q         => [ind ++ "H(" ++ q.pretty ++ ")"]
  -- `k.prettyP true`, not `k.pretty`: a compound angle index printed bare gives `-π/2^i-t`,
  -- which reads as `(2^i)-t`.  Same ambiguity class as `GExpr.prettyP`'s right operand.
  | .Rz q k      => [ind ++ "Rz(" ++ q.pretty ++ ", -π/2^" ++ k.prettyP true ++ ")"]
  | .measure q c => [ind ++ "measure(" ++ q.pretty ++ ") → c[" ++ c.pretty ++ "]"]
  | .cif c b     => (ind ++ "if c[" ++ c.pretty ++ "]:") :: Circ.render (ind ++ "  ") b
  | .cifPar v n c q b =>
      (ind ++ "when ⊕ " ++ v ++ " < " ++ n.pretty ++ " . (c[" ++ c.pretty ++ "] ∧ " ++
        q.pretty ++ "):") :: Circ.render (ind ++ "  ") b
  | .prim n args => [ind ++ n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"]
  -- The placement prints.  `@ (i ↦ …)` is suppressed only for the identity, which is the
  -- absence of a placement; every other map is written out, because a printer that hides where a
  -- gadget was put is the same defect class as `GExpr.prettyP`'s dropped `+ 0`.
  | .call n args m =>
      [ind ++ n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"
        ++ (if m.isId then "" else " @ (" ++ m.pretty ++ ")")]
  | .ctrl c b    => (ind ++ "controlled by qubit " ++ c.pretty ++ ":") ::
    Circ.render (ind ++ "  ") b
  | .embed o b   => (ind ++ "at offset " ++ o.pretty ++ ":") :: Circ.render (ind ++ "  ") b
  | .ite p a .skip => (ind ++ "if " ++ p.pretty ++ ":") :: Circ.render (ind ++ "  ") a
  | .ite p .skip b => (ind ++ "unless " ++ p.pretty ++ ":") :: Circ.render (ind ++ "  ") b
  | .ite p a b   => ((ind ++ "if " ++ p.pretty ++ ":") :: Circ.render (ind ++ "  ") a)
                      ++ ((ind ++ "else:") :: Circ.render (ind ++ "  ") b)
  | .seq a b     => Circ.render ind a ++ Circ.render ind b
  -- `forH`, not `for`: `forRangeH` and `forRange` are different terms (head- vs tail-nested
  -- `seq`). They are semantically equal (same unitary, same cost — proved in
  -- `FormalRV/QParamSpec/`), but the printer distinguishes them so the text can be read back.
  | .forRangeH v lo hi b =>
      (ind ++ "forH " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do")
        :: Circ.render (ind ++ "  ") b
  | .forRangeDown v hi b =>
      (ind ++ "for " ++ v ++ " = " ++ hi.pretty ++ "-1 down to 0 do")
        :: Circ.render (ind ++ "  ") b
  | .forRange v lo hi b =>
      (ind ++ "for " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do")
        :: Circ.render (ind ++ "  ") b

/-- Human-auditable rendering. -/
def Circ.pretty (c : Circ) : String := String.intercalate "\n" (c.render "")

/-! ## Gadget definitions: named, reusable, precisely defined sub-circuits.

A program stays readable by calling gadgets (`call "cAddModN" [...]`) while every gadget is
*defined* in a `GadgetEnv`. `expand` inlines calls down to elementary gates, so the readable
program and the fully-expanded circuit are the same object by construction. -/

namespace GPred
/-- Substitute parameters in a predicate. -/
def subst (σ : List (String × GExpr)) : GPred → GPred
  | .testBit c n => .testBit (c.subst σ) (n.subst σ)
  | .isZero e    => .isZero (e.subst σ)
  | .nonzero e   => .nonzero (e.subst σ)
end GPred

/-- Substitute parameters throughout a circuit. Loop binders shadow parameters (the binder is
    removed from `σ` inside the body), so substitution is capture-avoiding on binders. -/
def Circ.substE (σ : List (String × GExpr)) : Circ → Circ
  | .skip        => .skip
  | .X q         => .X (q.subst σ)
  | .CX a b      => .CX (a.subst σ) (b.subst σ)
  | .CCX a b c   => .CCX (a.subst σ) (b.subst σ) (c.subst σ)
  | .H q         => .H (q.subst σ)
  | .Rz q k      => .Rz (q.subst σ) (k.subst σ)
  | .measure q c => .measure (q.subst σ) (c.subst σ)
  | .cif c b     => .cif (c.subst σ) (b.substE σ)
  | .cifPar v n c q b =>
      .cifPar v (n.subst σ) (c.subst (σ.filter (fun p => p.1 != v)))
        (q.subst (σ.filter (fun p => p.1 != v))) (b.substE (σ.filter (fun p => p.1 != v)))
  | .prim n args => .prim n (args.map (fun e => e.subst σ))
  -- The map is substituted too: a placement mentions the CALLER's parameters
  -- (`shift(m)`), so leaving it alone would freeze a stale `m` into the placed call.
  | .call n args m => .call n (args.map (fun e => e.subst σ)) (m.subst σ)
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

/-- **Place a circuit through a wire map** — the generalisation of `Circ.embed` from a contiguous
    offset to an arbitrary `MapExpr`, as a function rather than a constructor.

    This is not `Circ.substE`.  `substE` is slot-blind: it rewrites every `GExpr` field of every
    node with the same substitution, so it would remap `Rz q k`'s angle index and `forRange`'s
    bounds as if they were wires.  `place` touches wire slots only — `Rz`'s `k` and every loop
    bound and predicate are left alone — which is possible because `Circ` keeps them in separate
    fields even though it does not distinguish them by type.

    It is partial, and the two refusals are the honest ones:
      * `prim n args` — a primitive's arguments mix wires with parameters exactly as a call's do,
        and `prim` has no placement field, so there is nothing to compose into.  Refused rather
        than remapped (which would corrupt the parameters) or ignored (which would drop the
        placement — the defect this whole field exists to remove).
      * a `table` map met by a non-closed wire expression — `MapExpr.apply`'s own refusal.
    A `call` is not a refusal any more: its placement field takes the composition.

    `embed` is consumed, not preserved: `place m (embed o b)` is `place (m ∘ shift o) b`.  An
    `embed` under a map cannot be kept, because `m` acts on the outer wire space and `embed o` maps
    inner to outer — keeping both would need `m` to commute with the shift, which no map does in
    general. -/
def Circ.place : MapExpr → Circ → Option Circ
  | _, .skip        => some .skip
  | m, .X q         => (m.apply q).map Circ.X
  | m, .H q         => (m.apply q).map Circ.H
  | m, .CX a b      => match m.apply a, m.apply b with
                       | some a', some b' => some (.CX a' b')
                       | _,       _       => none
  | m, .CCX a b c   => match m.apply a, m.apply b, m.apply c with
                       | some a', some b', some c' => some (.CCX a' b' c')
                       | _,       _,       _       => none
  -- `k` is not a wire.  The rotation index is a parameter slot; mapping it is the
  -- `Rz 5 8`-instead-of-`Rz 5 3` corruption a slot-blind traversal produces.
  | m, .Rz q k      => (m.apply q).map (fun q' => .Rz q' k)
  -- A record slot is not a wire either, so `measure` and `cif` leave `c` unmapped, as the `Rz`
  -- arm leaves `k`.
  --
  -- A placement addresses qubits.  The record namespace is global, and a gadget's record base is
  -- supplied by the caller as an ordinary parameter (`Gidney2025.prog` §9.6), so it already
  -- arrives in the caller's absolute frame and is not shifted again.  For example,
  --   `gidneyModAddBackRec(ell, modulus, …)`, which measures and reads `when c[…]`, is placed
  --   under `@ shift(helpBase)`, and its records stay at the `cb + …` its unit's `c:` band
  --   declares.
  --
  -- This makes the four rails agree: `Circ.toBaseCom`, `Circ.runAt`, `Circ.denote` and
  --   `Circ.place` all leave the record unshifted (`EmbedIsAMap.lean`), so
  --   `embed o b ≡ place (shift o) b` needs no `RecordFree b` side condition.
  | m, .measure q c => (m.apply q).map (fun q' => .measure q' c)
  | m, .cif c b     => (Circ.place m b).map (fun b' => .cif c b')
  | m, .cifPar v n c q b => (Circ.place m b).map (Circ.cifPar v n c q)
  | m, .ctrl c b    => match m.apply c, Circ.place m b with
                       | some c', some b' => some (.ctrl c' b')
                       | _,       _       => none
  | _, .prim _ _    => none
  -- The point of the field: an opaque call is placed by composing maps.  No body is needed and
  -- nothing is dropped, which is what `Circ.embed` over a `call` could not do.
  | m, .call n args p => (m.comp p).map (fun p' => .call n args p')
  | m, .embed o b   => match m.comp (MapExpr.shift o) with
                       | some m' => Circ.place m' b
                       | none    => none
  | m, .ite p a b   => match Circ.place m a, Circ.place m b with
                       | some a', some b' => some (.ite p a' b')
                       | _,       _       => none
  | m, .seq a b     => match Circ.place m a, Circ.place m b with
                       | some a', some b' => some (.seq a' b')
                       | _,       _       => none
  -- Bounds are not wires; only the body is placed.
  | m, .forRange v lo hi b  => (Circ.place m b).map (Circ.forRange v lo hi)
  | m, .forRangeH v lo hi b => (Circ.place m b).map (Circ.forRangeH v lo hi)
  | m, .forRangeDown v hi b => (Circ.place m b).map (Circ.forRangeDown v hi)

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

/-! ### §7c. Reversal as a gadget name — the mechanism that lets `Circ.inv` be deleted

**The ordering problem, and why a constructor was the wrong answer to it.**
`Circ.reverse` cannot descend into an un-expanded `.call` — its `.call` arm returns the call
unchanged — so reversing before inlining silently yields the forward circuit.  `Circ.inv` existed
to defer reversal past inlining: keep a node, let `instantiate` inline first and reverse second.

That works, and it costs a constructor, 150 pattern arms across 97 files, and a permanent side
condition on every traversal.  It is also the wrong shape: **the reverse of a gadget is a gadget**,
not a wrapper around a call to one.  Naming it says so, and makes the ordering true by
construction — the direction travels with the call and is resolved where the body arrives, so
there is no window in which a reversal can be applied to something that has not been inlined yet.

The marker is unforgeable.  `!` is not admitted in a surface identifier
(`FormalRV/QParamSpec/Parser.lean`'s atom rule takes alphanumerics and `_` only), so `!rev!g` cannot
be written in a `.prog` file and can only arise from `Circ.reverse`. -/

/-- The prefix marking a gadget name as "run this gadget backwards", as a `List Char`.

    **`List Char`, not `String.startsWith`, and that is load-bearing rather than stylistic.**
    `String.startsWith` is the UTF-8 positional API and does not reduce in the kernel — measured:
    neither `rfl` nor `decide` closes `"andChain".startsWith "!rev!" = false`.  Branching
    `Circ.instantiate` on it would leave the guard stuck at every call, so every `rfl` about an
    elaborated program would break — far more than the direction hypothesis itself costs.
    `"abc".toList` does reduce and a structural `List Char` function reduces with it, so
    `isRev`/`dropRev` below close by `rfl` at any literal name.  (Same trap the repo already
    recorded for `String.splitOn`.) -/
def revMark : List Char := ['!', 'r', 'e', 'v', '!']

/-- The marker, as a `String`, for constructing names. -/
def revPrefix : String := String.ofList revMark

/-- Is this gadget name reversed?  Kernel-reducible — see `revMark`. -/
def isRev (n : String) : Bool := revMark.isPrefixOf n.toList

/-- Strip the marker.  Kernel-reducible. -/
def dropRev (n : String) : String := String.ofList (n.toList.drop revMark.length)

/-- Flip a gadget name's direction: `g ↔ !rev!g`.  An involution, which is what makes
    `reverse (reverse c) = c` on the call arm and is why a nested reversal needs no special
    case (the peel `Circ.reverse (.inv b) = b` that `revCostOk` had to refuse). -/
def flipRev (n : String) : String := if isRev n then dropRev n else revPrefix ++ n

/-- **A gadget call run backwards** — the replacement for the deleted `Circ.inv` node.  The
    direction rides on the name, so it survives `substE`, `place`, `peval` and fuel exhaustion:
    the four places an `inv` node could be separated from the body it was meant to reverse. -/
def Circ.callRev (n : String) (args : List GExpr) (m : MapExpr) : Circ :=
  .call (revPrefix ++ n) args m

/-- **Structural reverse — and there is exactly one of these.**  `X`/`CX`/`CCX`/`H` are
    self-inverse; `seq` reverses; a loop runs its cells in the opposite order.

    The `.call` arm flips the callee's direction (`callRev`) rather than returning the call
    unchanged, which would silently be the forward circuit.

    `Rz`, `measure` and `prim` are returned unchanged, and that is not their adjoint — `Rz q k`
    denotes `diag(1, e^{−iπ/2^k})` with a fixed sign.  `Circ.reverseOk` is the guard that says a
    term is genuinely reversible.

    The three loop forms mirror `toGate` exactly. An ascending loop needs the index mirrored
    (`v ↦ lo+hi-1-v`); a `forRangeDown` does not — its reverse is literally
    `forRange v 0 hi b.reverse`, which is the payoff of keeping the descending constructor. -/
def Circ.reverse : Circ → Circ
  | .skip        => .skip
  | .X q         => .X q
  | .CX a b      => .CX a b
  | .CCX a b c   => .CCX a b c
  | .H q         => .H q
  | .Rz q k      => .Rz q k
  | .measure q c => .measure q c
  | .prim n args => .prim n args
  -- The one arm that used to need a second function.
  | .call n args m => .call (flipRev n) args m
  | .cif c b     => .cif c b.reverse
  -- the body reverses; the record order does not need to.  The per-record factors are all the
  --   Same involution (the surface admits only a body that does not read `v`), so they commute,
  --   and mirroring the binder would only make the reversed body's cost depend on `v`.
  | .cifPar v n c q b => .cifPar v n c q b.reverse
  | .ctrl q b    => .ctrl q b.reverse
  | .embed o b   => .embed o b.reverse
  | .ite p a b   => .ite p a.reverse b.reverse
  | .seq a b     => .seq b.reverse a.reverse
  | .forRange v lo hi b =>
      .forRange v lo hi
        (b.reverse.substE
          [(v, GExpr.sub (GExpr.sub (GExpr.add lo hi) (GExpr.lit 1)) (GExpr.var v))])
  | .forRangeH v lo hi b =>
      -- reversing a head-first tree yields an accumulate tree
      .forRange v lo hi
        (b.reverse.substE
          [(v, GExpr.sub (GExpr.sub (GExpr.add lo hi) (GExpr.lit 1)) (GExpr.var v))])
  | .forRangeDown v hi b => .forRange v (.lit 0) hi b.reverse

/-! ### `Circ.parBody` survives the structural maps — it reads the head only -/

theorem Circ.parBody_substE (b : Circ) (σ : List (String × GExpr)) :
    Circ.parBody (b.substE σ) = Circ.parBody b := by
  cases b with
  | ctrl q body => cases body <;> rfl
  | _ => rfl

theorem Circ.parBody_reverse (b : Circ) : Circ.parBody b.reverse = Circ.parBody b := by
  cases b with
  | ctrl q body => cases body <;> rfl
  | _ => rfl

/-- A placement keeps an admitted body admitted (it maps wires and keeps every head; the only head
    it changes is an `embed`, which is not an admitted body). -/
theorem Circ.parBody_place {m : MapExpr} {b b' : Circ} (hp : Circ.place m b = some b')
    (hb : Circ.parBody b = true) : Circ.parBody b' = true := by
  match b, hb with
  | .X q, _ =>
      simp only [Circ.place, Option.map_eq_some_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp; rfl
  | .Rz q k, _ =>
      simp only [Circ.place, Option.map_eq_some_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp; rfl
  | .CX a c, _ =>
      simp only [Circ.place] at hp
      split at hp
      · cases hp; rfl
      · cases hp
  | .ctrl a (.Rz t k), _ =>
      simp only [Circ.place] at hp
      split at hp
      · rename_i heq
        simp only [Option.map_eq_some_iff] at heq
        obtain ⟨_, _, rfl⟩ := heq
        cases hp; rfl
      · cases hp

/-- Inline every call one level, structurally. -/
def Circ.expand1 (genv : GadgetEnv) : Circ → Circ
  | .call n args m =>
      -- One-level expansion of a reversed call pushes the direction into the body with
      -- `Circ.reverse`, which flips any nested calls so the next step carries it on.  This is not
      -- term-identical to full instantiation (see `Circ.instantiate`): reversing before unrolling
      -- puts the loop's `skip` seed at the other end.  `expand1` is a one-level view, not the
      -- elaboration path, so that is the right trade here.
      match genv.find (if isRev n then dropRev n else n) with
      | some d =>
          let body0 := d.body.substE (d.params.zip args)
          let body := if isRev n then body0.reverse else body0
          -- The placement is realised here, and only here — inlining is what turns a map on a
          -- call into wire indices.  At the identity the body is returned untouched, so every
          -- program written before `place` existed expands to exactly the term it always did.
          if m.isId then body else (Circ.place m body).getD
            (.call (if isRev n then dropRev n else n) args m)
      | none   => .call n args m
  | .ctrl c b    => .ctrl c (b.expand1 genv)
  | .cif c b     => .cif c (b.expand1 genv)
  | .cifPar v n c q b => .cifPar v n c q (b.expand1 genv)
  | .embed o b   => .embed o (b.expand1 genv)
  | .ite p a b   => .ite p (a.expand1 genv) (b.expand1 genv)
  | .seq a b     => .seq (a.expand1 genv) (b.expand1 genv)
  | .forRange v lo hi b => .forRange v lo hi (b.expand1 genv)
  | .forRangeH v lo hi b => .forRangeH v lo hi (b.expand1 genv)
  | .forRangeDown v hi b => .forRangeDown v hi (b.expand1 genv)
  | c            => c

/-- Inline calls to depth `fuel`.

    An earlier docstring said "the library is non-recursive; fuel bounds the nesting depth".
    That is false: `unaryQROM` recurses on its address width. Since `expand1` does not fold `ite`,
    the recursive branch is re-expanded forever and `expand` simply runs out of fuel mid-recursion,
    leaving `call`s behind. Use `expandAt` when the program contains a recursive gadget. -/
def Circ.expand (genv : GadgetEnv) : Nat → Circ → Circ
  | 0,      c => c
  | fuel+1, c => Circ.expand genv fuel (c.expand1 genv)

/-- Does an un-inlined `call` remain?  (`Circ.noCall` is defined further down this file; the
    partial evaluator needs the test earlier, to stop at its fixpoint.) -/
def Circ.hasCall : Circ → Bool
  | .call _ _ _        => true
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.hasCall
  | .ite _ a b | .seq a b => a.hasCall || b.hasCall
  | .forRange _ _ _ b | .forRangeH _ _ _ b => b.hasCall
  | .forRangeDown _ _ b => b.hasCall
  | _                => false

/-- One step of partial evaluation: inline calls, and fold `ite` whose predicate is decidable
    from `known` — while leaving loops intact.

    This is what parametric costing needs and `expand1` does not provide. A recursive gadget such
    as `unaryQROM` guards its recursion with `ite (nonzero d) …`; unless that guard is folded, the
    recursive branch expands forever. Folding it requires only that `d` be known — the loop bounds
    may stay symbolic, which is exactly the split the papers use (small constant window widths,
    parametric iteration counts).

    A predicate is folded only when `GPred.freeVars` says every variable it reads is in `known`;
    otherwise both branches are kept. Loop binders are not added to `known`, so a guard depending
    on the loop index is correctly left symbolic for `CostExpr.iteE` to defer. -/
def Circ.peval1 (genv : GadgetEnv) (aenv : ArrEnv) (known : VarEnv) : Circ → Circ
  -- The third inliner, and it must resolve the direction too.  Unlike `instantiate` this is
  -- a one-level step under a fuel loop, so the body it substitutes may still contain calls and
  -- `Circ.reverse` (which cannot descend into one) would silently hand back the forward circuit.
  -- `Circ.reverse` is the correct peel here: it flips any nested call's direction so the next step
  -- carries it on — the same trade `Circ.expand1` makes, for the same reason.
  | .call n args m =>
      match genv.find (if isRev n then dropRev n else n) with
      | some d =>
          -- Reverse first, then place — the order `Circ.expand1` uses.  Placing first would, on
          -- a refused placement, leave the fallback `.call n args m` carrying `!rev!n`, and the
          -- reversal would flip it back to the forward gadget: an un-reversed uncompute.
          -- Reversing the substituted body first leaves nothing for the fallback to cancel.
          let body0 := d.body.substE (d.params.zip args)
          let body := if isRev n then body0.reverse else body0
          if m.isId then body else (Circ.place m body).getD
            (.call (if isRev n then dropRev n else n) args m)
      | none   => .call n args m
  | .ite p a b   =>
      if (p.freeVars (known.map (·.1))).isEmpty then
        (if p.eval known aenv then a.peval1 genv aenv known else b.peval1 genv aenv known)
      else .ite p (a.peval1 genv aenv known) (b.peval1 genv aenv known)
  | .ctrl c b    => .ctrl c (b.peval1 genv aenv known)
  | .cif c b     => .cif c (b.peval1 genv aenv known)
  | .cifPar v n c q b => .cifPar v n c q (b.peval1 genv aenv known)
  | .embed o b   => .embed o (b.peval1 genv aenv known)
  | .seq a b     => .seq (a.peval1 genv aenv known) (b.peval1 genv aenv known)
  | .forRange v lo hi b  => .forRange v lo hi (b.peval1 genv aenv known)
  | .forRangeH v lo hi b => .forRangeH v lo hi (b.peval1 genv aenv known)
  | .forRangeDown v hi b => .forRangeDown v hi (b.peval1 genv aenv known)
  | c            => c

/-- **Partial evaluation to a fixpoint (bounded by `fuel`).**  Inlines every call and folds every
    `known`-decidable `ite`, keeping loops symbolic. The result is what `costSymN` consumes to
    produce a parametric resource expression.

    Stops as soon as the term is call-free rather than burning the remaining fuel: each pass walks
    the whole tree, and the tree grows as gadgets inline, so surplus passes over an 11k-node result
    dominate the runtime. -/
def Circ.pevalAt (genv : GadgetEnv) (aenv : ArrEnv) (known : VarEnv) : Nat → Circ → Circ
  | 0,      c => c
  | fuel+1, c => if !c.hasCall then c else Circ.pevalAt genv aenv known fuel
    (c.peval1 genv aenv known)

/-- Render at gadget level: calls print with their parameter names, e.g.
    `cAddModN(bits=bits, q=off+2, N=N, c=…, ctrl=…, flag=off+1)`. -/
def Circ.renderG (genv : GadgetEnv) (ind : String) : Circ → List String
  | .skip        => []
  | .X q         => [ind ++ "X(" ++ q.pretty ++ ")"]
  | .CX a b      => [ind ++ "CX(" ++ a.pretty ++ ", " ++ b.pretty ++ ")"]
  | .CCX a b c   => [ind ++ "CCX(" ++ a.pretty ++ ", " ++ b.pretty ++ ", " ++ c.pretty ++ ")"]
  | .H q         => [ind ++ "H(" ++ q.pretty ++ ")"]
  -- `k.prettyP true`, not `k.pretty`: a compound angle index printed bare gives `-π/2^i-t`,
  -- which reads as `(2^i)-t`.  Same ambiguity class as `GExpr.prettyP`'s right operand.
  | .Rz q k      => [ind ++ "Rz(" ++ q.pretty ++ ", -π/2^" ++ k.prettyP true ++ ")"]
  | .measure q c => [ind ++ "measure(" ++ q.pretty ++ ") → c[" ++ c.pretty ++ "]"]
  | .cif c b     => (ind ++ "if c[" ++ c.pretty ++ "]:") :: Circ.renderG genv (ind ++ "  ") b
  | .cifPar v n c q b =>
      (ind ++ "when ⊕ " ++ v ++ " < " ++ n.pretty ++ " . (c[" ++ c.pretty ++ "] ∧ " ++
        q.pretty ++ "):") :: Circ.renderG genv (ind ++ "  ") b
  | .prim n args => [ind ++ n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"]
  | .call n args m =>
      let shown := match genv.find (if isRev n then dropRev n else n) with
        | some d => String.intercalate ", "
            ((d.params.zip args).map (fun pa => pa.1 ++ "=" ++ pa.2.pretty))
        | none   => String.intercalate ", " (args.map GExpr.pretty)
      [ind ++ n ++ "(" ++ shown ++ ")" ++ (if m.isId then "" else " @ (" ++ m.pretty ++ ")")]
  | .ctrl c b      => (ind ++ "controlled by qubit " ++ c.pretty ++ ":") :: Circ.renderG genv
    (ind ++ "  ") b
  | .embed o b     => (ind ++ "at offset " ++ o.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") b
  | .ite p a .skip => (ind ++ "if " ++ p.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") a
  | .ite p .skip b => (ind ++ "unless " ++ p.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") b
  | .ite p a b     => ((ind ++ "if " ++ p.pretty ++ ":") :: Circ.renderG genv (ind ++ "  ") a)
                        ++ ((ind ++ "else:") :: Circ.renderG genv (ind ++ "  ") b)
  | .seq a b       => Circ.renderG genv ind a ++ Circ.renderG genv ind b
  -- `forH`, not `for`: `forRangeH` and `forRange` are different terms (head- vs tail-nested
  -- `seq`). They are semantically equal (same unitary, same cost — proved in
  -- `FormalRV/QParamSpec/`), but the printer distinguishes them so the text can be read back.
  | .forRangeH v lo hi b =>
      (ind ++ "forH " ++ v ++ " in " ++ lo.pretty ++ " ..< " ++ hi.pretty ++ " do")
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

/-- True when no gadget call and no un-resolved `inv` remains — i.e. the program is fully
    expanded to primitives. `prim` is a named unitary, not a call, so it does not block this
    (the guard that refuses `prim` is `basisDefined` / `cost?` / `toGate?`). -/
def Circ.noCall : Circ → Bool
  | .call _ _ _         => false
  | .ctrl _ b         => b.noCall
  | .cif _ b          => b.noCall
  | .cifPar _ _ _ _ b => b.noCall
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
