import FormalRV.QParam.GateLang.CircAndGadgets

/-!
# Decidable guards and bit-value semantics

The decidable guards that pair every partial entry point (`Circ.basisDefined`,
`Circ.reverseOk`, the groundness guard `Circ.groundIn`, `Circ.callsWellFormed`,
`Circ.classicalOK`), the wire footprints (`Circ.wires`, `Circ.footprint`,
`Circ.wellTypedWithin`), the executable and proof-facing bit-value semantics (`Circ.runOn`,
`Circ.denote`), and the sound lowering `Circ.toGate?` into the repo's `Gate` IR.
-/

namespace FormalRV.Shor.Program.GateLang

/-! ## §5. Decidable guards — no silent defaults

Every partial entry point below is paired with a decidable guard, so a program that leaves an
entry point's domain is refused rather than silently read as an identity or a zero cost.

**Argument convention.** Where both environments are fixed parameters they appear adjacent and
in the order `(env : VarEnv) (aenv : ArrEnv)`. `Circ.instantiate` is the one exception: its
`env` grows during the recursion, so it trails `fuel`, and the static configuration
(`genv`, `aenv`) leads. -/

/-- Fully inlined and lowerable to a `Gate`: no `call`, no `inv`, no `prim`, no quantum-only
    constructor. (`noCall` is the weaker "no `call`/`inv`" form.) -/
def Circ.basisDefined : Circ → Bool
  | .H _ | .call _ _ _ | .prim _ _ => false
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.basisDefined
  | .ite _ a b | .seq a b => a.basisDefined && b.basisDefined
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.basisDefined
  | _ => true

/-- No classical register is used: no `measure`, no `cif`. -/
def Circ.classicalFree : Circ → Bool
  | .measure _ _ | .cif _ _ | .cifPar _ _ _ _ _ => false
  | .ctrl _ b | .embed _ b => b.classicalFree
  | .ite _ a b | .seq a b => a.classicalFree && b.classicalFree
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.classicalFree
  | _ => true

/-- No quantum `ctrl` anywhere. -/
def Circ.ctrlFree : Circ → Bool
  | .ctrl _ _ => false
  | .cif _ b | .embed _ b | .cifPar _ _ _ _ b => b.ctrlFree
  | .ite _ a b | .seq a b => a.ctrlFree && b.ctrlFree
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.ctrlFree
  | _ => true

/-- `Circ.reverse` really is the inverse here: no `measure` (irreversible), no `Rz` (needs the
    conjugate phase), no un-expanded `call` (`reverse` cannot descend into one), and no `prim`
    (the inverse of a named unitary is a different named unitary, not the same one). -/
def Circ.reverseOk : Circ → Bool
  | .measure _ _ | .Rz _ _ | .call _ _ _ | .prim _ _ => false
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.reverseOk
  | .ite _ a b | .seq a b => a.reverseOk && b.reverseOk
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.reverseOk
  | _ => true

/-- **`Circ.reverse` really is the inverse here** — the `Circ.reverse` counterpart of
    `Circ.reverseOk`, differing in exactly one arm and for exactly one reason.

    These two guards are not a second rail, and the difference is not cosmetic.  They answer
    different questions, and the `.call` arm is where the questions diverge:

      `Circ.reverseOk`   — "is this term its own inverse as it stands, without inlining?"
                           Refuses `.call`: nothing here knows what the callee is.
      `Circ.reverseDOk`  — "is this term reversible once its calls are resolved?"
                           Admits `.call`, because `Circ.reverse` flips the direction on the name
                           and the reversal survives to the inlining site.

    ⇒ `reverseDOk` is the right guard for an `uncompute` at the surface (the checker can close over
    the callee transitively — `FormalRV/QParamSpec/Parser.lean`'s `reverseClosureOk`).  `reverseOk`
    is the right guard for a walk that must decide locally, and it is the conservative one: it
    refuses some terms it could now accept and nothing more.  Widening it would loosen a guard
    eleven consumer files rely on to exclude calls — the repo's permissive-constant vacuity shape.

    `Rz` is refused by both, and no mechanism changes that: `Rz q k` denotes
    `diag(1, e^{−iπ/2^k})` with a fixed sign and its conjugate is not an `Rz`. -/
def Circ.reverseDOk : Circ → Bool
  | .measure _ _ | .Rz _ _ | .prim _ _ => false
  | .call _ _ _ => true
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.reverseDOk
  | .ite _ a b | .seq a b => a.reverseDOk && b.reverseDOk
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.reverseDOk
  | _ => true

/-- Free variables of a circuit. -/
def Circ.freeVars (bound : List String) : Circ → List String
  | .skip            => []
  | .X q | .H q      => q.freeVars bound
  | .CX a b | .Rz a b | .measure a b => a.freeVars bound ++ b.freeVars bound
  | .CCX a b c       => a.freeVars bound ++ b.freeVars bound ++ c.freeVars bound
  | .cif c b | .ctrl c b | .embed c b => c.freeVars bound ++ b.freeVars bound
  | .ite p a b       => p.freeVars bound ++ a.freeVars bound ++ b.freeVars bound
  | .seq a b         => a.freeVars bound ++ b.freeVars bound
  | .prim _ args     => (args.map (fun e => e.freeVars bound)).flatten
  -- The map is part of the term: its free variables are the call's free variables.
  | .call _ args m   => (args.map (fun e => e.freeVars bound)).flatten ++ m.freeVars bound
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      lo.freeVars bound ++ hi.freeVars bound ++ b.freeVars (v :: bound)
  | .forRangeDown v hi b => hi.freeVars bound ++ b.freeVars (v :: bound)
  | .cifPar v n c q b =>
      n.freeVars bound ++ c.freeVars (v :: bound) ++ q.freeVars (v :: bound) ++
        b.freeVars (v :: bound)

/-- Array parameters a circuit references. -/
def Circ.arrSyms : Circ → List String
  | .skip            => []
  | .X q | .H q      => q.arrSyms
  | .CX a b | .Rz a b | .measure a b => a.arrSyms ++ b.arrSyms
  | .CCX a b c       => a.arrSyms ++ b.arrSyms ++ c.arrSyms
  | .cif c b | .ctrl c b | .embed c b => c.arrSyms ++ b.arrSyms
  | .ite p a b       => p.arrSyms ++ a.arrSyms ++ b.arrSyms
  | .seq a b         => a.arrSyms ++ b.arrSyms
  | .prim _ args     => (args.map GExpr.arrSyms).flatten
  | .call _ args m   => (args.map GExpr.arrSyms).flatten ++ m.arrSyms
  | .forRange _ lo hi b | .forRangeH _ lo hi b => lo.arrSyms ++ hi.arrSyms ++ b.arrSyms
  | .forRangeDown _ hi b => hi.arrSyms ++ b.arrSyms
  | .cifPar _ n c q b => n.arrSyms ++ c.arrSyms ++ q.arrSyms ++ b.arrSyms

/-! ### Groundness — and why `hasCall = false` is not it

`Circ.hasCall = false` is not a sufficient groundness guard.  On
`elabAt cxGadgets [] f [] (Circ.call "qclaCtrlInPlace" [4,2,0,1,5,1,9,14,18,22])`
(`CainXu2026.prog`), sweeping the fuel:

    fuel 21   hasCall = true    freeVars = ["r", "s"]
    fuel 22   hasCall = false   freeVars = ["r"]      ← the window
    fuel 23   hasCall = false   freeVars = ["r"]
    fuel 24   hasCall = false   freeVars = ["r"]
    fuel 25+  hasCall = false   freeVars = []         ← actually ground

The two floors differ (22 versus 25), so there is a three-fuel window in which a `hasCall` guard
passes on a term that is not ground.  `hasCall` peels `.call` nodes; it says nothing about a loop
variable left behind by a partially-peeled `forRange`, and neither `Circ.cost?` nor `Circ.wires`
refuses one.

A free variable fails in two different ways:

  * In a loop bound it prices as zero trips.
    `forRange "i" 0 (var "nope") (X 0)` has `hasCall = false` and
    `cost? [] [] = some { cliff := 0 }`; supply `nope ↦ 7` and it is `{ cliff := 7 }`.
  * In a wire index the cost is right and the wires are wrong: `X (var "nope")` costs
    `{ cliff := 1 }` but `wires [] [] = [0]` — the free name resolves to wire `0`.

The `qclaCtrlInPlace` term above is the second mode: its `cost?` at fuel 22/23/24 is
`{ t := 126, toff := 18, cliff := 25 }`, identical to fuel 48, because its free `r` sits in a wire
index.  The cost-corruption witness is the synthetic loop-bound one, so both are shipped below.

The guard is `groundIn`, not `freeVars` alone.  Demanding `freeVars [] = []` is too strong: an
unexpanded program carries its own parameters free (`shorProgram` mentions `m`, `bits`, `N`, …),
to be supplied by the `VarEnv` the cost walk runs under.  The predicate is therefore *call-free,
and every remaining free name is one the environment supplies* — which is what `known` is. -/

/-- **The groundness guard.**  Call-free and carrying no free name outside `known`.

    `known` is the list of variables the ambient `VarEnv` supplies, so `groundIn [] c` is full
    groundness and `groundIn (env.map Prod.fst) c` is "ready to be priced under `env`".

    This is strictly stronger than `hasCall = false` — see the fuel window above.  Anywhere a
    guard means *"the elaborate is finished"*, this is the predicate and `hasCall` is not. -/
def Circ.groundIn (known : List String) (c : Circ) : Bool :=
  !c.hasCall && (c.freeVars known).isEmpty

/-- Full groundness: no calls, no free names at all.  `groundIn []`.

    **The word "ground" is triple-booked in this tree, and two of the three mean the same
    thing while this one does not.**  Read this before writing `ground` anywhere:

    | name | means | accepts `forRange 0 3 (X (var "i"))`? |
    |---|---|---|
    | `FormalRV.QParam.isGround` (`FormalRV/QParam/Elab.lean`) | `elabAt`'s image: every index a `.lit`, no `call`/`ite`/loop | **no** |
    | `ProgramAdapters.CircGround.ground` (`FormalRV/Compile/Passes/QecSemantics.lean`) | `instantiate`'s image — the same predicate, second copy | **no** |
    | `Circ.groundClosed` (here) | call-free ∧ no free names | **yes** |

    The first two are a pre-existing duplicate — the same predicate arm for arm (the arms are
    written in a different order and with different binder names, so a textual diff does not show
    it; each also carries its own private `isLitE`).  Not deduplicated here — neither is mine and
    both have consumers — but recorded so the next reader does not make it three.

    This one is genuinely different and deliberately weaker: it accepts a loop whose bounds are
    closed, which is exactly the shape `elabAt`/`pevalAt` leave behind and exactly what `Circ.cost?`
    is built to price.  Demanding the other notion would refuse every term the cost walk exists for.
    So `isGround c = true → c.groundClosed = true`, and the converse is false.
    Verified, not asserted: on `forRange "i" 0 3 (X (var "i"))` — the positive control below —
    `(groundClosed, CircGround.ground) = (true, false)`. -/
def Circ.groundClosed (c : Circ) : Bool := c.groundIn []

theorem Circ.hasCall_false_of_groundIn {known : List String} {c : Circ}
    (h : c.groundIn known = true) : c.hasCall = false := by
  simp only [Circ.groundIn, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

theorem Circ.freeVars_isEmpty_of_groundIn {known : List String} {c : Circ}
    (h : c.groundIn known = true) : (c.freeVars known).isEmpty = true := by
  simp only [Circ.groundIn, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2

/-- Every `call` in `c` names a gadget that exists in `genv` and is applied to exactly as many
    arguments as it has parameters.

    This exists because a real bug got through without it.  `Circ.substE` zips a gadget's
    parameter list against the argument list, and `List.zip` truncates: calling an 8-parameter
    gadget with 7 arguments silently shifts every argument after the missing one by a position
    (`ctrl` takes `tOff`'s value, `tOff` takes `cb`'s, and the last parameter falls through to the
    ambient environment).  In `GE2021Paper` §3 exactly that happened, and the guard still passed
    because `ctrl`, `tOff` and `cb` were all `0` in the test environment -- the misalignment was
    invisible precisely where it was being checked.

    An arity mismatch is never intentional, so this is a well-formedness check, not a lint. -/
def Circ.callsWellFormed (genv : GadgetEnv) : Circ → Bool
  -- a reversed call is a call to the same gadget, so it is well-formed on the same terms.
  | .call n args _ => match genv.find (if isRev n then dropRev n else n) with
      | some d => d.params.length == args.length
      | none   => false
  | .prim _ _ => true
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.callsWellFormed genv
  | .ite _ a b | .seq a b => a.callsWellFormed genv && b.callsWellFormed genv
  | .forRange _ _ _ b | .forRangeH _ _ _ b => b.callsWellFormed genv
  | .forRangeDown _ _ b => b.callsWellFormed genv
  | _ => true

/-- The same check applied to every gadget body in an environment: an environment is well-formed
    when no gadget miscalls another.  Run this on a library once and every program built from it
    inherits the guarantee for its inlined bodies. -/
def GadgetEnv.wellFormed (genv : GadgetEnv) : Bool :=
  genv.all (fun d => d.body.callsWellFormed genv)

/-- The names of gadgets that `c` calls with the wrong number of arguments, or that do not exist,
    reported as `(name, given, expected)` -- `expected = none` means "no such gadget". -/
def Circ.badCalls (genv : GadgetEnv) : Circ → List (String × Nat × Option Nat)
  | .call n args _ => match genv.find (if isRev n then dropRev n else n) with
      | some d => if d.params.length ==
        args.length then [] else [(n, args.length, some d.params.length)]
      | none   => [(n, args.length, none)]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.badCalls genv
  | .ite _ a b | .seq a b => a.badCalls genv ++ b.badCalls genv
  | .forRange _ _ _ b | .forRangeH _ _ _ b => b.badCalls genv
  | .forRangeDown _ _ b => b.badCalls genv
  | _ => []

/-- Every bad call in an environment, tagged with the gadget whose body contains it. -/
def GadgetEnv.badCalls (genv : GadgetEnv) : List (String × String × Nat × Option Nat) :=
  genv.flatMap (fun d => (d.body.badCalls genv).map (fun b => (d.name, b.1, b.2.1, b.2.2)))

/-- Record slots a term writes.  A `measure q c` writes `c`; a loop body counts once, because a
    slot indexed by the loop variable is one site, not one write per trip. -/
def Circ.recWrites : Circ → List GExpr
  | .measure _ c => [c]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => b.recWrites
  | .ite _ a b | .seq a b => a.recWrites ++ b.recWrites
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => b.recWrites
  | _ => []

/-- **Is every `cif` reading a slot something already wrote?**  Walked in execution order, carrying
    the slots written so far.  A loop body sees its own writes, because a later trip may
    legitimately read what an earlier trip stored. -/
def Circ.recReadOK : List GExpr → Circ → Bool
  -- `.call` / `.prim` stay opaque and therefore false, exactly as the old `classicalOK` did.
  -- Returning `true` would make this vacuous on a program that is a sequence of calls — which
  -- `ge2021FullShor` is, so its guard would certify nothing.  Run it on the instantiated program.
  | _,  .call _ _ _ | _, .prim _ _ => false
  | _,  .measure _ _ => true
  | wr, .cif c b     => wr.contains c && Circ.recReadOK wr b
  | wr, .cifPar _ _ c _ b => wr.contains c && Circ.recReadOK wr b
  | wr, .ctrl _ b | wr, .embed _ b => Circ.recReadOK wr b
  | wr, .seq a b     => Circ.recReadOK wr a && Circ.recReadOK (wr ++ a.recWrites) b
  | wr, .ite _ a b   => Circ.recReadOK wr a && Circ.recReadOK wr b
  | wr, .forRange _ _ _ b | wr, .forRangeH _ _ _ b | wr, .forRangeDown _ _ b =>
      Circ.recReadOK (wr ++ b.recWrites) b
  | _,  _ => true

/-- **The classical-register discipline.**  Two clauses, and neither is the old one.

    This used to be `| .measure q c => q == c` — "every measurement records into its own wire".
    That was not a discipline, it was an alias, and it was forced: `Circ.toBaseCom` discarded the
    record index (`| .measure q _ => Com.meas (off + q) …`) and `cif c` re-measured wire `c`, so an
    outcome survived only while it sat on the qubit it came from.  A record at a genuinely
    different address conditioned the reset on an unrelated wire — hence the alias.

    The lowering now honours the second index (measure the qubit, flip the record wire), so a
    record is a real, separate location and the question changes from "is the record the qubit?"
    to the two things that can actually go wrong with a register that starts at 0 and has no
    clear instruction:

      Write-once   a write is `rec := rec XOR outcome`, so one write assigns and two cancel;
      read-after-write  records start at 0, so a `when` on an unwritten slot is a dead branch.

    Both are properties the alias could not even express — with `c = q` every read trivially
    "followed" its write, and a second measurement of the same qubit was invisible. -/
def Circ.classicalOK (c : Circ) : Bool :=
  c.recWrites.eraseDups.length == c.recWrites.length && Circ.recReadOK [] c

/-- **Every qubit wire a circuit touches**, as a list (duplicates kept; callers dedupe).

    Requires an instantiated circuit — indices are evaluated, so a `call` contributes nothing and
    is reported by `noCall` instead. This exists so connectivity can be checked rather than
    assumed: a lookup that writes wires no adder ever reads is a circuit-shaped object, not a
    circuit, and nothing in the language noticed that until now. -/
def Circ.wires (env : VarEnv) (aenv : ArrEnv) : Circ → List Nat
  | .X q         => [q.eval env aenv]
  | .CX a b      => [a.eval env aenv, b.eval env aenv]
  | .CCX a b c   => [a.eval env aenv, b.eval env aenv, c.eval env aenv]
  | .H q         => [q.eval env aenv]
  | .Rz q _      => [q.eval env aenv]
  | .measure q c => [q.eval env aenv, c.eval env aenv]
  | .cif c b     => c.eval env aenv :: b.wires env aenv
  | .ctrl q b    => q.eval env aenv :: b.wires env aenv
  | .embed o b   => (b.wires env aenv).map (fun w => o.eval env aenv + w)
  | .ite p a b   => if p.eval env aenv then a.wires env aenv else b.wires env aenv
  | .seq a b     => a.wires env aenv ++ b.wires env aenv
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc ++ b.wires ((v, lo.eval env aenv + k) :: env) aenv) []
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => acc ++ b.wires ((v, k) :: env) aenv) []
  -- the body counts once at the binder value `costN?` and `opSupports` charge it at (`v = 0`),
  --   selected record or not, and again at every selected record with that record's slot.
  | .cifPar v n c q b =>
      (List.range (n.eval env aenv)).foldl
        (fun acc k => acc ++ (if q.eval ((v, k) :: env) aenv
            then c.eval ((v, k) :: env) aenv :: b.wires ((v, k) :: env) aenv else []))
        (b.wires ((v, 0) :: env) aenv)
  | _ => []

/-- The wires a circuit writes to (CX/CCX targets, X, and measured wires) — the subset that must
    be consumed downstream for the circuit to be connected. -/
def Circ.writeWires (env : VarEnv) (aenv : ArrEnv) : Circ → List Nat
  | .X q         => [q.eval env aenv]
  | .CX _ b      => [b.eval env aenv]
  | .CCX _ _ c   => [c.eval env aenv]
  | .measure q _ => [q.eval env aenv]
  | .cif _ b     => b.writeWires env aenv
  | .ctrl _ b    => b.writeWires env aenv
  | .embed o b   => (b.writeWires env aenv).map (fun w => o.eval env aenv + w)
  | .ite p a b   => if p.eval env aenv then a.writeWires env aenv else b.writeWires env aenv
  | .seq a b     => a.writeWires env aenv ++ b.writeWires env aenv
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => acc ++ b.writeWires ((v, lo.eval env aenv + k) :: env) aenv) []
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => acc ++ b.writeWires ((v, k) :: env) aenv) []
  | .cifPar v n _ q b =>
      (List.range (n.eval env aenv)).foldl
        (fun acc k => acc ++ (if q.eval ((v, k) :: env) aenv
            then b.writeWires ((v, k) :: env) aenv else [])) []
  | _ => []

/-- `a` feeds `b` within `[lo, hi)`: every wire `a` writes inside that window is touched by `b`,
    and at least one is.

    The window matters. A lookup legitimately writes its own AND-ancillas, which it then cleans up
    itself; those are internal scratch, not outputs, and demanding the consumer touch them would
    make every correct circuit fail. So connectivity is asked on the consumer's footprint: of the
    wires the producer writes there, all must be read. The non-emptiness clause is what stops the
    predicate from passing vacuously when the two sit on disjoint registers — which is exactly the
    failure mode it was written to catch. -/
def Circ.feedsWithin (env : VarEnv) (aenv : ArrEnv) (lo hi : Nat) (a b : Circ) : Bool :=
  let ws := (a.writeWires env aenv).filter (fun w => lo ≤ w && w < hi)
  !ws.isEmpty && ws.all (fun w => (b.wires env aenv).contains w)

/-- `a` feeds `b`: every wire `a` writes is touched by `b`. Strict form — use `feedsWithin` when
    `a` has internal scratch outside `b`'s footprint. -/
def Circ.feeds (env : VarEnv) (aenv : ArrEnv) (a b : Circ) : Bool :=
  (a.writeWires env aenv).all (fun w => (b.wires env aenv).contains w)

/-- The number of wires the circuit needs: one more than the largest index it touches.

    Like `classicalOK`, this is blind to `call` — `Circ.wires` has no arm for it, so an
    un-inlined gadget contributes nothing and the bound comes out far too small. `wellTypedWithin`
    below therefore refuses a circuit containing a call rather than reporting a bound for it. -/
def Circ.wireBound (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Nat :=
  (c.wires env aenv).foldl (fun a w => max a (w + 1)) 0

/-- **Well-typed within `n` wires**: the circuit is call-free and every index it touches is `< n`.
    This is the DSL-side mirror of the repo's `Gate.WellTyped n`, which is exactly the condition
    `n`-qubit denotation requires. -/
def Circ.wellTypedWithin (n : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Bool :=
  !c.hasCall && decide (c.wireBound env aenv ≤ n)

/-- Wires the circuit touches that lie outside `[lo, hi)` — the witness list for a footprint
    violation, so a failing guard can say which wire escaped rather than just that one did. -/
def Circ.wiresOutside (lo hi : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Circ) : List Nat :=
  (c.wires env aenv).filter (fun w => w < lo || hi ≤ w) |>.eraseDups

/-- Wires the circuit touches, deduplicated and sorted — the footprint.

    This counts classical slots as wires.  `Circ.wires` returns both indices of `.measure q c`
    and the condition index of `.cif c b` (`:711-712`), but `St` holds `q` and `c` in disjoint
    arrays (`:855-858`).  Over-approximating is the safe direction for a bound, which is why
    `wireBound`/`wellTypedWithin` are built on it — but it means a program that records to a high
    classical slot reports a footprint far above its true qubit count.  Use `qubitFootprint` when
    the question is "how many qubits", and `slotIndices` when it is "which classical slots". -/
def Circ.footprint (env : VarEnv) (aenv : ArrEnv) (c : Circ) : List Nat :=
  (c.wires env aenv).eraseDups.mergeSort (· ≤ ·)

/-- The qubit indices a circuit touches — `wires` minus the classical slots.  `.measure q c`
    contributes only `q`; `.cif c b` contributes only `b`'s qubits. -/
def Circ.qubitWires (env : VarEnv) (aenv : ArrEnv) : Circ → List Nat
  | .skip => []
  | .X q => [q.eval env aenv]
  | .H q => [q.eval env aenv]
  | .Rz q _ => [q.eval env aenv]
  | .CX a b => [a.eval env aenv, b.eval env aenv]
  | .CCX a b c => [a.eval env aenv, b.eval env aenv, c.eval env aenv]
  | .measure q _ => [q.eval env aenv]
  | .cif _ b => b.qubitWires env aenv
  | .seq a b => a.qubitWires env aenv ++ b.qubitWires env aenv
  | .ite _ a b => a.qubitWires env aenv ++ b.qubitWires env aenv
  | .ctrl q b => q.eval env aenv :: b.qubitWires env aenv
  | .embed off b => (b.qubitWires env aenv).map (fun w => off.eval env aenv + w)
  | .forRange x lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => b.qubitWires ((x, lo.eval env aenv + k) :: env) aenv)
  | .forRangeH x lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).flatMap
        (fun k => b.qubitWires ((x, lo.eval env aenv + k) :: env) aenv)
  | .forRangeDown x hi b =>
      (List.range (hi.eval env aenv)).flatMap
        (fun k => b.qubitWires ((x, hi.eval env aenv - 1 - k) :: env) aenv)
  | .cifPar x n _ _ b =>
      (List.range (n.eval env aenv)).flatMap (fun k => b.qubitWires ((x, k) :: env) aenv)
  | .prim _ args => args.map (fun a => a.eval env aenv)
  | .call _ _ _ => []

/-- …deduplicated and sorted. -/
def Circ.qubitFootprint (env : VarEnv) (aenv : ArrEnv) (c : Circ) : List Nat :=
  (c.qubitWires env aenv).eraseDups.mergeSort (· ≤ ·)

/-- **Well-scoped**: every variable read is a declared parameter (or loop-bound), and every
    array parameter is supplied. A frozen program must satisfy this — otherwise a typo reads
    as qubit 0 and the digest faithfully records the typo. -/
def Circ.wellScoped (params : List String) (arrNames : List String) (c : Circ) : Bool :=
  (c.freeVars params).all (fun s => params.contains s) &&
  (c.arrSyms).all (fun s => arrNames.contains s)

/-- `Circ.applyNat`'s domain: the reversible fragment, with no classical register and no array
    parameters (`applyNat` evaluates index expressions at the empty `ArrEnv`). -/
def Circ.applyNatDefined (c : Circ) : Bool :=
  c.basisDefined && c.classicalFree && c.arrSyms.isEmpty

/-! ## §7. Executable and proof-facing bit-value semantics

Two denotations over one syntax:

* `runAt`/`runOn` — executable, over `Array Bool` for the qubits and `Array Bool` for the
  classical bits. O(gates). Use this for every test.
* `denote` — proof-facing, over `Nat → Bool` function pairs (qubits, classical bits).
  **Do not `#eval` it**: `seq` composes unshared closures, so evaluating an `n`-gate chain
  costs `2^n` (10 gates instant, 100 gates non-terminating — measured).

Both are bit-value semantics: they track computational-basis bits, not phases. `Rz` is
diagonal, so it is genuinely the identity on bit values. `H` is not diagonal and has no
bit-value meaning at all — `basisDefined` rejects it, and the guarded entry points refuse
rather than silently returning the input.

`Circ.applyNat` (§2 above) is the third view of the same syntax, kept because the arithmetic
gadget proofs are stated on it; `applyNatDefined` is its guard. -/

/-- Machine state: qubit register and classical-bit register. -/
structure St where
  q : Array Bool := #[]
  c : Array Bool := #[]
deriving Repr

/-- Read a wire (out of range reads `false`). -/
def rd (s : Array Bool) (i : Nat) : Bool := s.getD i false

/-- Grow to at least `n` entries. -/
def growTo (s : Array Bool) (n : Nat) : Array Bool :=
  (List.range (n - s.size)).foldl (fun a _ => a.push false) s

/-- Write, growing the register if needed. -/
def wr (s : Array Bool) (i : Nat) (b : Bool) : Array Bool := (growTo s (i + 1)).set! i b

/-- **Executable bit-value semantics.** `off` accumulates `embed` shifts. -/
def Circ.runAt (env : VarEnv) (aenv : ArrEnv) (off : Nat) : Circ → St → St
  | .skip,      s => s
  | .X q,       s => let i := off + q.eval env aenv; { s with q := wr s.q i (!(rd s.q i)) }
  | .CX a b,    s =>
      let ia := off + a.eval env aenv; let ib := off + b.eval env aenv
      { s with q := wr s.q ib (xor (rd s.q ib) (rd s.q ia)) }
  | .CCX a b c, s =>
      let ia := off + a.eval env aenv; let ib := off + b.eval env aenv
      let ic := off + c.eval env aenv
      { s with q := wr s.q ic (xor (rd s.q ic) (rd s.q ia && rd s.q ib)) }
  | .H _,       s => s          -- no bit-value meaning; guarded by `basisDefined`
  | .Rz _ _,    s => s          -- diagonal: genuinely identity on bit values
  | .measure q c, s =>
      let iq := off + q.eval env aenv
      { s with c := wr s.c (c.eval env aenv) (rd s.q iq) }
  | .cif c b,   s => if rd s.c (c.eval env aenv) then b.runAt env aenv off s else s
  | .cifPar v n c q b, s =>
      (List.range (n.eval env aenv)).foldl
        (fun acc k =>
          if q.eval ((v, k) :: env) aenv then
            (if rd acc.c (c.eval ((v, k) :: env) aenv) then b.runAt ((v, k) :: env) aenv off
              acc else acc)
          else acc) s
  | .ctrl q b,  s => if rd s.q (off + q.eval env aenv) then b.runAt env aenv off s else s
  | .embed o b, s => b.runAt env aenv (off + o.eval env aenv) s
  | .ite p a b, s => if p.eval env aenv then a.runAt env aenv off s else b.runAt env aenv off s
  | .seq a b,   s => b.runAt env aenv off (a.runAt env aenv off s)
  | .forRange v lo hi b, s =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => b.runAt ((v, lo.eval env aenv + k) :: env) aenv off acc) s
  | .forRangeH v lo hi b, s =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => b.runAt ((v, lo.eval env aenv + k) :: env) aenv off acc) s
  | .forRangeDown v hi b, s =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => b.runAt ((v, k) :: env) aenv off acc) s
  | .prim _ _,  s => s          -- named unitary: no bit-value meaning (`basisDefined` refuses)
  | .call _ _ _,  s => s          -- a call has no meaning until inlined

/-- Run on an `nq`-wire register loaded from bit-pattern `x`; returns the qubit wires. -/
def Circ.runOn (env : VarEnv) (aenv : ArrEnv) (nq x : Nat) (c : Circ) : List Bool :=
  let s0 : St := { q := (List.range nq).foldl (fun a i => a.push (Nat.testBit x i)) #[], c := #[] }
  let s1 := c.runAt env aenv 0 s0
  (List.range nq).map (fun i => rd s1.q i)

/-- **Run, returning the classical register too.**  `runOn` reports only the qubit array, so a
    measurement outcome — which `Circ.mz` writes to `s.c` and then clears from the wire — is
    invisible to it.  Any check about what a readout measured needs this variant. -/
def Circ.runOnC (env : VarEnv) (aenv : ArrEnv) (nq nc x : Nat) (c : Circ) :
    List Bool × List Bool :=
  let s0 : St := { q := (List.range nq).foldl (fun a i => a.push (Nat.testBit x i)) #[], c := #[] }
  let s1 := c.runAt env aenv 0 s0
  ( (List.range nq).map (fun i => rd s1.q i)
  , (List.range nc).map (fun i => rd s1.c i) )

/-- Guarded run: `none` exactly when the circuit has no bit-value meaning. -/
def Circ.runOn? (env : VarEnv) (aenv : ArrEnv) (nq x : Nat) (c : Circ) : Option (List Bool) :=
  if c.basisDefined then some (c.runOn env aenv nq x) else none

/-- **Proof-facing bit-value semantics** over function-pair states `(qubits, classical bits)`.
    Do not `#eval` (see §7). -/
def Circ.denote (env : VarEnv) (aenv : ArrEnv) :
    Circ → (Nat → Bool) × (Nat → Bool) → (Nat → Bool) × (Nat → Bool)
  | .skip,      s => s
  | .X q,       s => let i := q.eval env aenv
                     (fun j => if j = i then !(s.1 i) else s.1 j, s.2)
  | .CX a b,    s => let ia := a.eval env aenv; let ib := b.eval env aenv
                     (fun j => if j = ib then xor (s.1 ib) (s.1 ia) else s.1 j, s.2)
  | .CCX a b c, s => let ia := a.eval env aenv; let ib := b.eval env aenv
                     let ic := c.eval env aenv
                     (fun j => if j = ic then xor (s.1 ic) (s.1 ia && s.1 ib) else s.1 j, s.2)
  | .H _,       s => s
  | .Rz _ _,    s => s
  | .measure q c, s => let iq := q.eval env aenv; let ic := c.eval env aenv
                       (s.1, fun j => if j = ic then s.1 iq else s.2 j)
  | .cif c b,   s => if s.2 (c.eval env aenv) then b.denote env aenv s else s
  | .cifPar v n c q b, s =>
      (List.range (n.eval env aenv)).foldl
        (fun acc k =>
          if q.eval ((v, k) :: env) aenv then
            (if acc.2 (c.eval ((v, k) :: env) aenv) then b.denote ((v, k) :: env) aenv acc else acc)
          else acc) s
  | .ctrl q b,  s => if s.1 (q.eval env aenv) then b.denote env aenv s else s
  | .embed o b, s =>
      let d := o.eval env aenv
      let inner := b.denote env aenv (fun j => s.1 (j + d), s.2)
      (fun i => if d ≤ i then inner.1 (i - d) else s.1 i, inner.2)
  | .ite p a b, s => if p.eval env aenv then a.denote env aenv s else b.denote env aenv s
  | .seq a b,   s => b.denote env aenv (a.denote env aenv s)
  | .forRange v lo hi b, s =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => b.denote ((v, lo.eval env aenv + k) :: env) aenv acc) s
  | .forRangeH v lo hi b, s =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k => b.denote ((v, lo.eval env aenv + k) :: env) aenv acc) s
  | .forRangeDown v hi b, s =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k => b.denote ((v, k) :: env) aenv acc) s
  | .prim _ _,  s => s
  | .call _ _ _,  s => s

/-! ## §8. Sound lowering into the repo's `Gate` IR -/

/-- Adding one control raises `X → CX → CCX`; a `CCX` would need a 3-control gate, which
    `Gate` does not have, so the lowering fails rather than dropping the control. -/
def Gate.ctrlBy (c : Nat) : FormalRV.Framework.Gate → Option FormalRV.Framework.Gate
  | .I         => some .I
  | .X q       => some (.CX c q)
  | .CX a b    => some (.CCX c a b)
  | .CCX _ _ _ => none
  | .seq g h   =>
      match Gate.ctrlBy c g, Gate.ctrlBy c h with
      | some g', some h' => some (.seq g' h')
      | _, _ => none

/-- **Lowering to the repo's `Gate`**; `none` exactly when the program leaves the reversible
    fragment (`H`, `Rz`, `measure`, `cif`, `prim`, an un-expanded `call`, an `inv` that
    `instantiate` has not yet resolved, or an unlowerable control).

    The three loop forms build exactly the three `Gate.seq` association shapes `Circ.toGate`
    builds: `forRange` accumulates left, `forRangeH` nests head-first, `forRangeDown`
    accumulates left over the reversed range. -/
def Circ.toGate? (env : VarEnv) (aenv : ArrEnv) : Circ → Option FormalRV.Framework.Gate
  | .skip        => some .I
  | .X q         => some (.X (q.eval env aenv))
  | .CX a b      => some (.CX (a.eval env aenv) (b.eval env aenv))
  | .CCX a b c   => some (.CCX (a.eval env aenv) (b.eval env aenv) (c.eval env aenv))
  | .H _ | .Rz _ _ | .measure _ _ | .cif _ _ | .call _ _ _ | .prim _ _ | .cifPar _ _ _ _ _ => none
  | .ctrl c b    =>
      match b.toGate? env aenv with
      | some g => Gate.ctrlBy (c.eval env aenv) g
      | none   => none
  | .embed o b   =>
      match b.toGate? env aenv with
      | some g => some (gateShift (o.eval env aenv) g)
      | none   => none
  | .ite p a b   => if p.eval env aenv then a.toGate? env aenv else b.toGate? env aenv
  | .seq a b     =>
      match a.toGate? env aenv, b.toGate? env aenv with
      | some g, some h => some (.seq g h)
      | _, _ => none
  | .forRange v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, b.toGate? ((v, lo.eval env aenv + k) :: env) aenv with
          | some g, some h => some (FormalRV.Framework.Gate.seq g h)
          | _, _ => none)
        (some .I)
  | .forRangeH v lo hi b =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc =>
          match b.toGate? ((v, lo.eval env aenv + k) :: env) aenv, acc with
          | some g, some h => some (FormalRV.Framework.Gate.seq g h)
          | _, _ => none)
        (some .I)
  | .forRangeDown v hi b =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k =>
          match acc, b.toGate? ((v, k) :: env) aenv with
          | some g, some h => some (FormalRV.Framework.Gate.seq g h)
          | _, _ => none)
        (some .I)

end FormalRV.Shor.Program.GateLang
