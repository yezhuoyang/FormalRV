import FormalRV.QParam.GateLang
import FormalRV.Verifier.ProofGate

/-!
# Elaboration semantics of `Circ`

This module defines the elaboration of the parametric circuit language `Circ` as a map `elabAt` from
`Circ` to ground `Circ`, equal to `Circ.instantiate` (`elabAt_eq_instantiate`): loops unroll, calls
inline and are placed, `ite` resolves and index expressions become literals. It proves one equation
per constructor (`elab_X`, `elab_seq`, `elab_call_placed`, `elab_forRange`, ...), the loop peel
rules, and groundness facts: ground circuits are fixed points (`elab_id_of_ground`), elaboration is
idempotent (`elab_idem`) and saturates in its fuel (`elab_saturates`, `elab_ge_of_groundAfter`). It
states no quantum fact; what an elaborated circuit does to a state is the subject of
`Circ.toBaseCom` and the exercise files.

## Two layers

Elaboration (layer 1) answers which circuit a parametric term denotes, a `Circ → Circ` question;
every declaration here has type `Circ → …` or `… → Circ`. What that circuit does to a state is
answered on the target IR by `Circ.toBaseCom` and `uc_eval` (layer 2). A gadget-correctness
theorem composes a layer-1 rule from this module with a layer-2 fact about the target.

The elaborated form is a ground `Circ`, not the target IR, so the rules are equations between
`Circ`s that compose with each other and mention no target, and layer 2 is the existing functions
on the ground fragment (`Circ.toBaseCom`, `Circ.runAt`, `Circ.cost?`). Producing `BaseCom` directly
would make every rule carry a `dim`, an offset and an `Option`, and the loop rule a statement about
`Option (BaseCom dim)` folds. "Ground" is `isGround` (§6): every index expression is a `.lit` and
no `call`, `ite` or `forRange*` node survives; `ground_of_elab` shows elaboration reaches that form
and `elab_id_of_ground` that it is a fixed point. Since `elabAt` is definitionally
`Circ.instantiate`, every rule is a theorem about `instantiate` itself, usable by its callers.

## Fuel

`Circ.instantiate` recurses on a `fuel : Nat` and at `fuel + 1` calls itself at `fuel` for every
subterm, so one syntactic level costs one fuel level: in `a ⨾ (b ⨾ (c ⨾ d))` the leaves sit at
fuels `f-1`, `f-2`, `f-3`, `f-3`, no rule is a homomorphism at a fixed fuel, and `elab_seq` reads
`(f+1) ↦ f`. At fuel 0 elaboration is the identity (`elab_fuel_zero`): it does not fail but
returns the term unelaborated, so under-fuelling is invisible here and `isGround` on the result is
the only detector. Saturation is proved for the call-free fragment, with `depth` as the bound
(`elab_saturates`, `elab_idem`, §7). No fuel bound computed from `c` alone exists in general,
because a recursive gadget (the unary QROM recursing on its address width) keeps its recursion
depth in the `GadgetEnv`; but fuel monotonicity holds for the whole language, calls and recursion
included, by induction on the fuel (§7b), given the witness that elaboration has already finished
at some fuel, which is what `isGround` provides.
-/

-- This package does not disable `autoImplicit` globally, and an auto-bound implicit is a
-- vacuity hazard: a mistyped identifier in a theorem statement silently becomes a fresh universal
-- variable, and the theorem then says nothing about the object it appears to name. Off, here.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam

open FormalRV.Shor.Program.GateLang

/-! ## §1. The elaboration semantics -/

/-- **The Layer-1 semantics of `Circ`**: elaborate a parametric term to the ground circuit it
    denotes, under a gadget environment `genv`, an array-parameter environment `aenv`, and a
    parameter/binder environment `env`.

    This is `Circ.instantiate` under its proper name. It is `Circ → Circ`: nothing quantum. -/
def elabAt (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (c : Circ) : Circ :=
  Circ.instantiate genv aenv fuel env c

theorem elabAt_eq_instantiate (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (c : Circ) : elabAt genv aenv fuel env c = Circ.instantiate genv aenv fuel env c := rfl

variable (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)

/-- **The fuel floor.** At zero fuel elaboration is the identity — not a failure, not an `Option`.
    An under-fuelled elaboration is silently un-elaborated. -/
theorem elab_fuel_zero (c : Circ) : elabAt genv aenv 0 env c = c := rfl

/-! ## §2. Leaves — elaboration literalises every index expression

Each of these is a one-constructor step, so each is `rfl` at an abstract index expression: the
proof never evaluates a `GExpr`, it only records where `GExpr.eval` is applied. -/

theorem elab_skip : elabAt genv aenv (f + 1) env .skip = .skip := rfl

theorem elab_X (q : GExpr) :
    elabAt genv aenv (f + 1) env (.X q) = .X (.lit (q.eval env aenv)) := rfl

theorem elab_CX (a b : GExpr) :
    elabAt genv aenv (f + 1) env (.CX a b)
      = .CX (.lit (a.eval env aenv)) (.lit (b.eval env aenv)) := rfl

theorem elab_CCX (a b c : GExpr) :
    elabAt genv aenv (f + 1) env (.CCX a b c)
      = .CCX (.lit (a.eval env aenv)) (.lit (b.eval env aenv)) (.lit (c.eval env aenv)) := rfl

theorem elab_H (q : GExpr) :
    elabAt genv aenv (f + 1) env (.H q) = .H (.lit (q.eval env aenv)) := rfl

theorem elab_Rz (q k : GExpr) :
    elabAt genv aenv (f + 1) env (.Rz q k)
      = .Rz (.lit (q.eval env aenv)) (.lit (k.eval env aenv)) := rfl

theorem elab_measure (q c : GExpr) :
    elabAt genv aenv (f + 1) env (.measure q c)
      = .measure (.lit (q.eval env aenv)) (.lit (c.eval env aenv)) := rfl

/-- A named primitive survives elaboration: only its arguments are literalised. So the elaborated
    form is ground but not gate-level — `prim` is an opaque leaf of the ground language. -/
theorem elab_prim (n : String) (args : List GExpr) :
    elabAt genv aenv (f + 1) env (.prim n args)
      = .prim n (args.map (fun e => GExpr.lit (e.eval env aenv))) := rfl

/-! ## §3. Structural rules — the homomorphisms

`elab_seq` is the one everything else composes through. Note the shape forced by the fuel
discipline: it is a homomorphism from fuel `f+1` to fuel `f`, never at a fixed fuel. -/

/-- **The sequential homomorphism.** Stated at abstract `a`, `b`. -/
theorem elab_seq (a b : Circ) :
    elabAt genv aenv (f + 1) env (a ⨾ b)
      = (elabAt genv aenv f env a ⨾ elabAt genv aenv f env b) := rfl

/-- **The embedding rule — and a defect.** Elaboration does not push the offset into the body: it
    only literalises it, leaving an `.embed` node in the "ground" term. The actual index shift is
    performed by each Layer-2 interpreter separately, in its own `off` accumulator
    (`toBaseCom`:119, `runAt`:927). See the defect list in §8. -/
theorem elab_embed (o : GExpr) (b : Circ) :
    elabAt genv aenv (f + 1) env (.embed o b)
      = .embed (.lit (o.eval env aenv)) (elabAt genv aenv f env b) := rfl

/-- **The offset defect, witnessed.** Elaborating `embed off (X q)` leaves both an `.embed` node
    and a leaf whose index is the local `q` evaluated without the offset. So the "ground" circuit is
    not offset-flat, and the wire a leaf acts on is not a function of the leaf alone — it depends on
    the `.embed` nodes above it, which each Layer-2 interpreter must re-accumulate for itself. -/
theorem elab_embed_is_not_flattened (o q : GExpr) :
    elabAt genv aenv (f + 2) env (.embed o (.X q))
      = .embed (.lit (o.eval env aenv)) (.X (.lit (q.eval env aenv))) := rfl

theorem elab_ctrl (q : GExpr) (b : Circ) :
    elabAt genv aenv (f + 1) env (.ctrl q b)
      = .ctrl (.lit (q.eval env aenv)) (elabAt genv aenv f env b) := rfl

theorem elab_cif (c : GExpr) (b : Circ) :
    elabAt genv aenv (f + 1) env (.cif c b)
      = .cif (.lit (c.eval env aenv)) (elabAt genv aenv f env b) := rfl

/-- **Compile-time branch.** The predicate reads parameters only, so the branch is resolved during
    elaboration and never reaches the circuit. -/
theorem elab_ite (p : GPred) (a b : Circ) :
    elabAt genv aenv (f + 1) env (.ite p a b)
      = (if p.eval env aenv then elabAt genv aenv f env a else elabAt genv aenv f env b) := rfl

theorem elab_ite_true {p : GPred} (hp : p.eval env aenv = true) (a b : Circ) :
    elabAt genv aenv (f + 1) env (.ite p a b) = elabAt genv aenv f env a := by
  rw [elab_ite, hp, ite_eq_left rfl]

theorem elab_ite_false {p : GPred} (hp : p.eval env aenv = false) (a b : Circ) :
    elabAt genv aenv (f + 1) env (.ite p a b) = elabAt genv aenv f env b := by
  rw [elab_ite, hp]; rfl

/-! ## §4. Calls — inline, substitute, then place

Call arguments are literalised before substitution, which is what makes elaboration capture-safe:
no free variable can cross into a callee that rebinds the same name.

**A call carries a placement (`Circ` in `FormalRV/QParam/GateLang/CircAndGadgets.lean`), and the
placement is realised here.** The arm `Circ.instantiate` actually runs
(`FormalRV/QParam/GateLang/CostAndInstantiation.lean`) is a three-way split, not one rule: identity
placement, successful placement, and *refused* placement. The third branch is a `.getD` that
silently hands back the un-inlined call, so it gets its own theorem below rather than hiding inside
a general statement. -/

/-- **The call rule, in full.** Arguments are evaluated to literals in the CALLER's environment,
    zipped onto the callee's formals, substituted into the callee body; the body is then placed
    through the call's map, and the result elaborated at one less fuel in the same `env`.

    Stated with the `if` visible, because that `if` is where a placement can be lost. The three
    corollaries below are the readable forms. -/
theorem elab_call {n : String} {d : GadgetDef}
    (h : genv.find n = some d)
    (args : List GExpr) (m : MapExpr)
    -- Auto-param, and last, on purpose.  The direction guard is new; making it a trailing
    -- `:= by rfl` keeps every existing positional call site compiling unchanged, because
    -- `isRev` is kernel-reducible at a literal gadget name (that is what the `List Char`
    -- marker buys — `String.startsWith` does not reduce).  A caller with a symbolic name
    -- still has to supply it, which is correct: the theorem is about forward calls.
    (hr : isRev n = false := by rfl) :
    elabAt genv aenv (f + 1) env (.call n args m)
      = elabAt genv aenv f env
          (if m.isId then d.body.substE
          (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))
           else (Circ.place (m.freeze env aenv)
           (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv)))))).getD
           (.call n args m)) := by
  simp only [elabAt, Circ.instantiate, hr, Bool.false_eq_true, ite_false, h]

/-- **The reversed-call step** — the replacement for the deleted `elab_inv`, and a strictly
    better one.

    `elab_inv` said `elabAt (.inv b) = (elabAt b).reverse`: the node was elaborated, then the whole
    result reversed.  This says the same thing about a call whose name points backwards — with the
    difference that the reversal is now attached to the thing being reversed, so it cannot be
    separated from it by `substE`, `place`, `peval` or fuel exhaustion.

    The order is inline-then-`reverse`, not reverse-then-inline.  Both give the same circuit;
    only this one gives the same term as the old `.inv` node did, which is what let ~1900 `rfl`s
    downstream survive the migration untouched.  `Circ.reverse` is safe here precisely because
    `elabAt` has already run: no un-expanded call remains for it to silently forward.

    Stated as a one-step peel — `elabAt` of the reversed call is `reverse` of `elabAt` of the
    forward call, at the same fuel.  That is deliberately the exact shape `elab_inv` had, so a
    consumer that did `rw [elab_inv]` and then reasoned about `elabAt (.call "g" …)` needs the
    rewrite swapped and nothing else.

    **And it is stated at the identity placement, which is not a convenience.**  At a general
    `m` the peel is false, and the counterexample is one line of the definition: when `Circ.place m`
    refuses, `instantiate` falls back to the un-inlined call `.call n args m` — carrying whichever
    name it was given.  The reversed side keeps `!rev!g`, the forward side keeps `g`, and after
    `Circ.reverse` those are different terms.  So the two sides agree exactly when the fallback
    cannot be reached, i.e. when the placement is the identity.

    That is a limit of the peel, not of the mechanism: a placed reversed call still elaborates
    correctly (`instantiate` inlines it and reverses the result); it just cannot be rewritten to a
    statement about the forward call without also knowing `place` succeeded. -/
theorem elab_call_rev {n : String} {d : GadgetDef}
    (h : genv.find (dropRev n) = some d)
    (args : List GExpr)
    (hr : isRev n = true := by rfl) (hd : isRev (dropRev n) = false := by rfl) :
    elabAt genv aenv (f + 1) env (.call n args MapExpr.idM)
      = Circ.reverse (elabAt genv aenv (f + 1) env (.call (dropRev n) args MapExpr.idM)) := by
  -- closes outright now: with the place-refusal fallback stripping the marker
  -- (`GateLang.lean` §9), both sides carry the same fallback term, so nothing is left to align.
  simp only [elabAt, Circ.instantiate, hr, hd, ite_true, Bool.false_eq_true, ite_false, h]

/-- **The form consumers actually rewrite with** — `elab_call_rev` phrased on `Circ.callRev`,
    which is how a reversed call is written.  Without this the rewrite cannot fire: the goal carries
    `Circ.callRev "g" …` and `rw` matches syntactically, so a lemma stated about `.call n …` with
    `isRev n = true` never sees it.

    The hypothesis is on the forward name (`genv.find n`), which is the one a reader can check
    against the gadget list — `rfl` discharges it at any literal name.  Result shape is exactly the
    deleted `elab_inv`'s: `reverse` of the forward elaborate. -/
theorem elab_callRev {n : String} {d : GadgetDef}
    (h : genv.find n = some d) (args : List GExpr)
    (h1 : isRev (revPrefix ++ n) = true := by rfl)
    (h2 : dropRev (revPrefix ++ n) = n := by rfl)
    (hd : isRev n = false := by rfl) :
    elabAt genv aenv (f + 1) env (Circ.callRev n args MapExpr.idM)
      = Circ.reverse (elabAt genv aenv (f + 1) env (.call n args MapExpr.idM)) := by
  show elabAt genv aenv (f + 1) env (.call (revPrefix ++ n) args MapExpr.idM) = _
  rw [elab_call_rev (genv := genv) (aenv := aenv) (f := f) (env := env) (args := args)
        (h := by rw [h2]; exact h) (hr := h1) (hd := by rw [h2]; exact hd), h2]

/-- **At the identity placement** the rule is the one the language had before `place` existed: no
    map is applied, the body is elaborated as written. Every program predating the placement field
    elaborates to exactly the term it always did. -/
theorem elab_call_idM {n : String} {d : GadgetDef}
    (h : genv.find n = some d)
    (args : List GExpr) {m : MapExpr} (hm : m.isId = true)
    (hr : isRev n = false := by rfl) :
    elabAt genv aenv (f + 1) env (.call n args m)
      = elabAt genv aenv f env
      (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))) := by
  simp only [elabAt, Circ.instantiate, hr, Bool.false_eq_true, ite_false, h, hm, ite_true]

/-- **A placed call inlines its placed body.** When the map is non-trivial and `Circ.place`
    succeeds, elaboration continues on the placed term — the placement has been realised as wire
    indices and does not exist as a field. -/
theorem elab_call_placed {n : String} {d : GadgetDef}
    (h : genv.find n = some d)
    (args : List GExpr) {m : MapExpr} (hm : m.isId = false) {b : Circ}
    (hp : Circ.place (m.freeze env aenv)
    (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))) = some b)
    (hr : isRev n = false := by rfl) :
    elabAt genv aenv (f + 1) env (.call n args m) = elabAt genv aenv f env b := by
  simp only [elabAt, Circ.instantiate, hr, Bool.false_eq_true, ite_false, h, hm] at hp ⊢
  simp only [hp, Option.getD_some]

/-- **The placement-refusal defect, stated rather than silent.**

    `Circ.instantiate` in `FormalRV/QParam/GateLang/CostAndInstantiation.lean` reads
    `(Circ.place m body).getD (.call n args m)`. When `place` refuses — which it does on a `prim`
    under the map, and on a `table` map met by a symbolic wire (`Circ.place` in
    `FormalRV/QParam/GateLang/CircAndGadgets.lean`) — elaboration does not fail and does not report
    anything: it hands back the **un-inlined call**, and then loops on it until the fuel runs out.
    So the result is the original call term, at every fuel.

    Proved by induction on the fuel, so it is a statement about the real recursion, not about one
    step of it. This is the theorem that makes the `.getD` fallback auditable; the anti-vacuity
    companion `elab_call_place_refuses_is_not_ground` says the failure is detectable. -/
theorem elab_call_place_refuses_is_the_identity {n : String} {d : GadgetDef}
    (h : genv.find n = some d) (args : List GExpr) {m : MapExpr} (hm : m.isId = false)
    (hp : Circ.place (m.freeze env aenv)
    (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))) = none)
    (hr : isRev n = false := by rfl) :
    ∀ (f : Nat), elabAt genv aenv f env (.call n args m) = .call n args m := by
  intro f
  induction f with
  | zero => rfl
  | succ f ih =>
      simp only [elabAt, Circ.instantiate, hr, Bool.false_eq_true, ite_false, h, hm, hp,
        Option.getD_none]
      exact ih

/-- **The missing-gadget defect.** An unknown gadget name elaborates to itself — silently, and with
    its arguments left un-literalised and its placement un-realised. Elaboration reports no error;
    only `isGround`/`hasCall` on the result can detect it.

    No direction hypothesis, and that is the point: on an unresolvable name
    `Circ.instantiate`'s `none` branch hands back the call whichever way it was pointing, so this
    defect is direction-blind.  The hypothesis is stated on the name the lookup actually uses. -/
theorem elab_call_unknown {n : String}
    (h : genv.find (if isRev n then dropRev n else n) = none) (args : List GExpr) (m : MapExpr) :
    elabAt genv aenv (f + 1) env (.call n args m) = .call n args m := by
  simp only [elabAt, Circ.instantiate, h]

/-! ## §5. The loop rule

This is the rule everything parametric rests on. `instantiate` compiles the three loop
constructors to three different folds, so we name the three unrolled shapes and prove each loop
constructor equal to its shape at an abstract body, then prove the peel rule for each shape — the
peel rules are what parametric induction on the loop bound actually uses. -/

/-- Accumulate (left-nested) unrolling: `((skip ⨾ g 0) ⨾ g 1) ⨾ …`. This is `forRange`. -/
def unrollAsc (g : Nat → Circ) (n : Nat) : Circ :=
  (List.range n).foldl (fun acc k => acc ⨾ g k) .skip

/-- Head-first (right-nested) unrolling: `g 0 ⨾ (g 1 ⨾ (… ⨾ skip))`. This is `forRangeH`. -/
def unrollHead (g : Nat → Circ) (n : Nat) : Circ :=
  (List.range n).foldr (fun k acc => g k ⨾ acc) .skip

/-- Descending unrolling from an explicit seed: `((seed ⨾ g (n-1)) ⨾ g (n-2)) ⨾ …`. The seed has
    to be explicit — see `unrollDown_succ`. -/
def downFrom (g : Nat → Circ) (seed : Circ) (n : Nat) : Circ :=
  ((List.range n).reverse).foldl (fun acc k => acc ⨾ g k) seed

/-- Descending unrolling. This is `forRangeDown`. -/
def unrollDown (g : Nat → Circ) (n : Nat) : Circ := downFrom g .skip n

/-- **The loop rule (ascending).** Elaborating a `forRange` is the accumulate composition of the
    bodies elaborated at each index, with the binder bound to `lo + k` in the body's environment.
    Stated at an abstract body and abstract bounds. -/
theorem elab_forRange (v : String) (lo hi : GExpr) (b : Circ) :
    elabAt genv aenv (f + 1) env (.forRange v lo hi b)
      = unrollAsc (fun k => elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b)
          (hi.eval env aenv - lo.eval env aenv) := rfl

/-- **The loop rule (head-first).** Same cells, right-nested. -/
theorem elab_forRangeH (v : String) (lo hi : GExpr) (b : Circ) :
    elabAt genv aenv (f + 1) env (.forRangeH v lo hi b)
      = unrollHead (fun k => elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b)
          (hi.eval env aenv - lo.eval env aenv) := rfl

/-- **The loop rule (descending).** -/
theorem elab_forRangeDown (v : String) (hi : GExpr) (b : Circ) :
    elabAt genv aenv (f + 1) env (.forRangeDown v hi b)
      = unrollDown (fun k => elabAt genv aenv f ((v, k) :: env) b) (hi.eval env aenv) := rfl

/-- When an elaborated record parity stays one node: its body is a parity leaf (`Circ.parBody`)
    that does not read the binder — exactly the bodies the surface admits. -/
abbrev parKeeps (v : String) (b : Circ) : Bool :=
  Circ.parBody b && !((Circ.freeVars [] b).contains v)

/-- **A record parity elaborates to one ground node** when `parKeeps` holds: the count becomes a
    literal, the per-record record index and the 0/1 selection become literal tables over the
    binder (`GExpr.parTable`), and the body is elaborated once — so `costN?` charges it once.
    Otherwise it elaborates to its per-record `cif` chain, the ascending unrolling (§5) of one cell
    per `k < n` with the body elaborated at the binder's value. -/
theorem elab_cifPar (v : String) (n c : GExpr) (q : GPred) (b : Circ) :
    elabAt genv aenv (f + 1) env (.cifPar v n c q b)
      = if parKeeps v b then
          .cifPar v (.lit (n.eval env aenv))
            (GExpr.parTable v 0 ((List.range (n.eval env aenv)).map fun k => c.eval
            ((v, k) :: env) aenv))
            (.nonzero (GExpr.parTable v 0 ((List.range (n.eval env aenv)).map fun k =>
              if q.eval ((v, k) :: env) aenv then 1 else 0)))
            (elabAt genv aenv f env b)
        else unrollAsc (fun k => if q.eval ((v, k) :: env) aenv
             then .cif (.lit (c.eval ((v, k) :: env) aenv)) (elabAt genv aenv f ((v, k) :: env) b)
             else .skip) (n.eval env aenv) := rfl

theorem elab_cifPar_keep {v : String} {n c : GExpr} {q : GPred} {b : Circ}
    (h : parKeeps v b = true) :
    elabAt genv aenv (f + 1) env (.cifPar v n c q b)
      = .cifPar v (.lit (n.eval env aenv))
          (GExpr.parTable v 0 ((List.range (n.eval env aenv)).map fun k => c.eval
          ((v, k) :: env) aenv))
          (.nonzero (GExpr.parTable v 0 ((List.range (n.eval env aenv)).map fun k =>
            if q.eval ((v, k) :: env) aenv then 1 else 0)))
          (elabAt genv aenv f env b) := by
  rw [elab_cifPar, ite_eq_left h]

theorem elab_cifPar_unroll {v : String} {n c : GExpr} {q : GPred} {b : Circ}
    (h : parKeeps v b = false) :
    elabAt genv aenv (f + 1) env (.cifPar v n c q b)
      = unrollAsc (fun k => if q.eval ((v, k) :: env) aenv
             then .cif (.lit (c.eval ((v, k) :: env) aenv)) (elabAt genv aenv f ((v, k) :: env) b)
             else .skip) (n.eval env aenv) := by
  rw [elab_cifPar, ite_eq_right (by simp [h])]

/-! ### The peel rules — what induction on a loop bound uses -/

theorem unrollAsc_zero (g : Nat → Circ) : unrollAsc g 0 = .skip := rfl

/-- **Tail peel, seed-independent.** The ascending shape is the good one: one more trip appends one
    more cell at the end, and the rest of the unrolling is unchanged. Induction on the loop bound
    works directly. -/
theorem unrollAsc_succ (g : Nat → Circ) (n : Nat) :
    unrollAsc g (n + 1) = (unrollAsc g n ⨾ g n) := by
  simp only [unrollAsc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem unrollHead_zero (g : Nat → Circ) : unrollHead g 0 = .skip := rfl

/-- **Head peel.** The head-first shape peels at the front, and the residual loop is over a shifted
    body. That is a different induction from `unrollAsc_succ` — see the defect list. -/
theorem unrollHead_succ (g : Nat → Circ) (n : Nat) :
    unrollHead g (n + 1) = (g 0 ⨾ unrollHead (fun k => g (k + 1)) n) := by
  simp only [unrollHead, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]

theorem unrollDown_zero (g : Nat → Circ) : unrollDown g 0 = .skip := rfl

/-- **Seed peel — the descending shape has no seed-independent peel rule.** `forRangeDown`
    elaborates to a left fold over a reversed list, so one more trip changes the seed, not the
    tail. Any induction over a descending loop must generalise the accumulator. -/
theorem downFrom_succ (g : Nat → Circ) (seed : Circ) (n : Nat) :
    downFrom g seed (n + 1) = downFrom g (seed ⨾ g n) n := by
  simp only [downFrom, List.range_succ, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons]

theorem unrollDown_succ (g : Nat → Circ) (n : Nat) :
    unrollDown g (n + 1) = downFrom g (.skip ⨾ g n) n := downFrom_succ g .skip n

/-- **Worked example — the rules compose, parametrically.** At an abstract body `b`, abstract
    bounds, an abstract trip count `n` and an abstract fuel `f`: one more trip of an ascending loop
    appends exactly one more elaborated cell, and the rest of the elaboration is untouched. This is
    `elab_forRange` composed with `unrollAsc_succ`, and it is the induction step every "for all
    widths" argument over a `forRange` needs. Nothing is instantiated; no `GExpr` is evaluated. -/
theorem elab_forRange_peel (v : String) (lo hi hi' : GExpr) (b : Circ) (n : Nat)
    (hn  : hi.eval  env aenv - lo.eval env aenv = n)
    (hn' : hi'.eval env aenv - lo.eval env aenv = n + 1) :
    elabAt genv aenv (f + 1) env (.forRange v lo hi' b)
      = (elabAt genv aenv (f + 1) env (.forRange v lo hi b)
         ⨾ elabAt genv aenv f ((v, lo.eval env aenv + n) :: env) b) := by
  rw [elab_forRange, elab_forRange, hn, hn', unrollAsc_succ]

/-- Both ascending shapes are folds of the same cell list — this is the `List.foldl_map` fusion
    that lets a loop rule be re-expressed over `(List.range n).map g` when a caller prefers that
    form. -/
theorem unrollAsc_map (g : Nat → Circ) (n : Nat) :
    unrollAsc g n = ((List.range n).map g).foldl Circ.seq .skip := by
  simp only [unrollAsc, List.foldl_map]

/-- **Negative control — the two ascending loop constructors do not elaborate to the same circuit.**
    `forRange` and `forRangeH` are documented as "identical in action" (`Circ` in
    `FormalRV/QParam/GateLang/CircAndGadgets.lean`), and they are, on any Layer-2 interpretation —
    but Layer 1 distinguishes them, so no Layer-1 theorem transfers between them. Witnessed at the
    emptiest possible body, so the difference is purely associativity, not content. (Small, closed,
    and deliberately so: this is a refutation, not a claim.) -/
theorem unrollAsc_ne_unrollHead :
    unrollAsc (fun _ => Circ.skip) 2 ≠ unrollHead (fun _ => Circ.skip) 2 := by
  intro h
  have h' : ((Circ.skip ⨾ Circ.skip) ⨾ Circ.skip) = (Circ.skip ⨾ (Circ.skip ⨾ Circ.skip)) := h
  injection h' with h1 _
  exact Circ.noConfusion h1

/-! ## §6. Groundness — what "elaborated" means -/

/-- An index expression is already a literal. -/
def isLitE : GExpr → Bool
  | .lit _ => true
  | _      => false

/-- **The elaborated form.** Every index expression is a literal, and no `call`, `ite`,
    `forRange*` or `inv` node survives. `prim` does survive (it is an opaque ground leaf). -/
def isGround : Circ → Bool
  | .skip                => true
  | .X q                 => isLitE q
  | .CX a b              => isLitE a && isLitE b
  | .CCX a b c           => isLitE a && isLitE b && isLitE c
  | .H q                 => isLitE q
  | .Rz q k              => isLitE q && isLitE k
  | .measure q c         => isLitE q && isLitE c
  | .prim _ args         => args.all isLitE
  -- A call is not ground at any placement — including the identity. The placement field is
  -- deliberately ignored here: `place` is realised by inlining, so an un-inlined call is
  -- un-elaborated whatever map it carries. This is the arm that detects `Circ.place`'s silent
  -- refusal (`elab_call_place_refuses_is_the_identity`).
  | .call _ _ _          => false
  | .cif c b             => isLitE c && isGround b
  -- the ground record parity is the node `elab_cifPar` builds: a literal count, the record
  --   index and the 0/1 selection as literal tables over the binder, a ground parity-leaf body.
  --   The tables are checked by rebuilding them from their own values, so exactly that form passes.
  | .cifPar v n c q b    =>
      isLitE n &&
      c == GExpr.parTable v 0 ((List.range (n.eval [] [])).map fun k => c.eval [(v, k)] []) &&
      q == .nonzero (GExpr.parTable v 0 ((List.range (n.eval [] [])).map fun k =>
        if q.eval [(v, k)] [] then 1 else 0)) &&
      parKeeps v b && isGround b
  | .ctrl q b            => isLitE q && isGround b
  | .embed o b           => isLitE o && isGround b
  | .ite _ _ _           => false
  | .seq a b             => isGround a && isGround b
  | .forRange _ _ _ _    => false
  | .forRangeH _ _ _ _   => false
  | .forRangeDown _ _ _  => false

/-! ### The ground record parity

`elab_cifPar` keeps an admitted parity as one node whose record index and selection are literal
tables over the binder (`GExpr.parTable`).  These lemmas read the tables back and show the node is
ground, stable under elaboration, reversal and substitution. -/

theorem isLitE_eq_lit {e : GExpr} (h : isLitE e = true) : ∃ N, e = .lit N := by
  cases e <;> simp_all [isLitE]

theorem subst_of_isLitE {e : GExpr} (h : isLitE e = true) (σ : List (String × GExpr)) :
    e.subst σ = e := by
  obtain ⟨N, rfl⟩ := isLitE_eq_lit h
  rfl

/-- A table reads only its binder. -/
theorem parTable_eval_env (v : String) :
    ∀ (rs : List Nat) (i k : Nat) (e : VarEnv) (a : ArrEnv),
      (GExpr.parTable v i rs).eval ((v, k) :: e) a = (GExpr.parTable v i rs).eval [(v, k)] []
  | [], _, _, _, _ => rfl
  | r :: rs, i, k, e, a => by
      have ih := parTable_eval_env v rs (i + 1) k e a
      simp only [GExpr.parTable, nexpr_eval] at ih ⊢
      simp [ih]

/-- A table reads back its entries. -/
theorem parTable_eval_at (v : String) (ae : ArrEnv) (env : VarEnv) :
    ∀ (rs : List Nat) (i k : Nat), k < rs.length →
      (GExpr.parTable v i rs).eval ((v, i + k) :: env) ae = rs.getD k 0
  | [], _, _, h => absurd h (by simp)
  | r :: rs, i, k, h => by
      cases k with
      | zero => simp [GExpr.parTable, nexpr_eval]
      | succ k =>
          have ih := parTable_eval_at v ae env rs (i + 1) k (by simpa using h)
          rw [show i + 1 + k = i + (k + 1) by omega] at ih
          have hlt : ¬ (i + (k + 1) < i + 1) := by omega
          simp only [GExpr.parTable, nexpr_eval] at ih ⊢
          simp [hlt, ih]

/-- Rebuilding a table from its own values gives the same list. -/
theorem parTable_map_self (v : String) :
    ∀ (N : Nat) (L : List Nat), L.length = N →
      (List.range N).map (fun k => (GExpr.parTable v 0 L).eval [(v, k)] []) = L := by
  intro N L hL
  subst hL
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have := parTable_eval_at v [] [] L 0 k (by simpa using h1)
  simp only [Nat.zero_add] at this
  simp [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Rebuilding a 0/1 selection table through `nonzero` gives the same list. -/
theorem parTable_map_sel (v : String) (N : Nat) (fq : Nat → Bool) :
    (List.range N).map (fun k =>
        if (GPred.nonzero (GExpr.parTable v 0
        ((List.range N).map fun j => if fq j then 1 else 0))).eval [(v, k)] [] then 1 else 0)
      = (List.range N).map fun j => if fq j then 1 else 0 := by
  apply List.map_congr_left
  intro k hk
  have hk' : k < ((List.range N).map fun j => if fq j then 1 else 0).length := by
    simpa using List.mem_range.mp hk
  have := parTable_eval_at v [] [] ((List.range N).map fun j => if fq j then 1 else 0) 0 k hk'
  simp only [Nat.zero_add] at this
  have hval : ((List.range N).map fun j => if fq j then 1 else 0).getD k 0
      = if fq k then 1 else 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (List.mem_range.mp hk)]
    rfl
  simp only [GPred.eval, this, hval]
  cases fq k <;> rfl

/-- A table over `range N` reads back its `j`-th entry at any environment binding the binder
    to `j`. -/
theorem parTable_read (v : String) {N j : Nat} (fc : Nat → Nat) (hj : j < N) (r : VarEnv)
    (a : ArrEnv) :
    (GExpr.parTable v 0 ((List.range N).map fc)).eval ((v, j) :: r) a = fc j := by
  rw [parTable_eval_env]
  have := parTable_eval_at v [] [] ((List.range N).map fc) 0 j (by simpa using hj)
  rw [Nat.zero_add] at this
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- A 0/1 selection table read through `nonzero` gives back the selection. -/
theorem parSel_read (v : String) {N j : Nat} (fq : Nat → Bool) (hj : j < N) (r : VarEnv)
    (a : ArrEnv) :
    (GPred.nonzero (GExpr.parTable v 0 ((List.range N).map fun k => if fq k then 1 else 0))).eval
      ((v, j) :: r) a = fq j := by
  simp only [GPred.eval]
  rw [parTable_read v _ hj]
  cases fq j <;> rfl

/-- Substitution that does not bind the binder leaves a table alone. -/
theorem parTable_subst_filter (v : String) (σ : List (String × GExpr)) :
    ∀ (i : Nat) (rs : List Nat),
      (GExpr.parTable v i rs).subst (σ.filter (fun p => p.1 != v)) = GExpr.parTable v i rs
  | _, [] => rfl
  | i, r :: rs => by
      have ih := parTable_subst_filter v σ (i + 1) rs
      simp only [GExpr.parTable, FormalRV.Symbolic.NExpr.subst] at ih ⊢
      rw [show (σ.filter (fun p => p.1 != v)).find? (fun p => p.1 == v) = none from by simp, ih]

/-- The node `elab_cifPar` builds is ground whenever its body is. -/
theorem isGround_parNode (v : String) (N : Nat) (fc : Nat → Nat) (fq : Nat → Bool) (B : Circ)
    (hk : parKeeps v B = true) (hB : isGround B = true) :
    isGround (.cifPar v (.lit N) (GExpr.parTable v 0 ((List.range N).map fc))
      (.nonzero (GExpr.parTable v 0 ((List.range N).map fun k => if fq k then 1 else 0))) B) =
      true := by
  have hc := parTable_map_self v N ((List.range N).map fc) (by simp)
  have hq := parTable_map_sel v N fq
  simp only [isGround, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨rfl, ?_⟩, ?_⟩, by simpa [parKeeps, Bool.and_eq_true] using hk⟩, hB⟩
  · show _ = GExpr.parTable v 0 ((List.range N).map fun k =>
        (GExpr.parTable v 0 ((List.range N).map fc)).eval [(v, k)] [])
    rw [hc]
  · show _ = GPred.nonzero (GExpr.parTable v 0 ((List.range N).map fun k =>
        if (GPred.nonzero (GExpr.parTable v 0
          ((List.range N).map fun j => if fq j then 1 else 0))).eval [(v, k)] [] then 1 else 0))
    rw [hq]

/-- A parity leaf is its own reversal. -/
theorem parLeaf_reverse : ∀ (b : Circ), Circ.parBody b = true → b.reverse = b
  | .X _, _ | .CX _ _, _ | .Rz _ _, _ => rfl
  | .ctrl _ (.Rz _ _), _ => rfl

/-- A ground parity leaf touches the same wires at every environment. -/
theorem parLeaf_wires_env (aenv : ArrEnv) (e1 e2 : VarEnv) :
    ∀ (b : Circ), Circ.parBody b = true → isGround b = true → b.wires e1 aenv = b.wires e2 aenv
  | .X q, _, h => by
      simp only [isGround] at h
      obtain ⟨N, rfl⟩ := isLitE_eq_lit h
      rfl
  | .CX a c, _, h => by
      simp only [isGround, Bool.and_eq_true] at h
      obtain ⟨A, rfl⟩ := isLitE_eq_lit h.1
      obtain ⟨C, rfl⟩ := isLitE_eq_lit h.2
      rfl
  | .Rz a c, _, h => by
      simp only [isGround, Bool.and_eq_true] at h
      obtain ⟨A, rfl⟩ := isLitE_eq_lit h.1
      rfl
  | .ctrl a (.Rz t c), _, h => by
      simp only [isGround, Bool.and_eq_true] at h
      obtain ⟨A, rfl⟩ := isLitE_eq_lit h.1
      obtain ⟨T, rfl⟩ := isLitE_eq_lit h.2.1
      rfl

/-- A ground parity leaf is fixed by substitution. -/
theorem parLeaf_substE_ground (σ : List (String × GExpr)) :
    ∀ (b : Circ), Circ.parBody b = true → isGround b = true → b.substE σ = b
  | .X q, _, h => by
      simp only [isGround] at h; simp only [Circ.substE, subst_of_isLitE h]
  | .CX a b, _, h => by
      simp only [isGround, Bool.and_eq_true] at h
      simp only [Circ.substE, subst_of_isLitE h.1, subst_of_isLitE h.2]
  | .Rz q k, _, h => by
      simp only [isGround, Bool.and_eq_true] at h
      simp only [Circ.substE, subst_of_isLitE h.1, subst_of_isLitE h.2]
  | .ctrl q (.Rz t k), _, h => by
      simp only [isGround, Bool.and_eq_true] at h
      simp only [Circ.substE, subst_of_isLitE h.1, subst_of_isLitE h.2.1, subst_of_isLitE h.2.2]

/-- Elaboration keeps a parity leaf a parity leaf that does not read the binder. -/
theorem parKeeps_elab (genv : GadgetEnv) (aenv : ArrEnv) (v : String) :
    ∀ (m : Nat) (env : VarEnv) (b : Circ), parKeeps v b = true →
      parKeeps v (elabAt genv aenv m env b) = true := by
  intro m env b h
  cases m with
  | zero => exact h
  | succ m =>
      have hpb : Circ.parBody b = true := by simp only [parKeeps, Bool.and_eq_true] at h; exact h.1
      match b, hpb with
      | .X _, _ => rfl
      | .CX _ _, _ => rfl
      | .Rz _ _, _ => rfl
      | .ctrl q (.Rz t k), _ =>
          cases m with
          | zero =>
              simp only [parKeeps, Circ.parBody, Bool.true_and, Bool.not_eq_true',
                List.contains_eq_mem, decide_eq_false_iff_not] at h ⊢
              simp only [elabAt, Circ.instantiate, Circ.freeVars] at h ⊢
              simp_all [FormalRV.Symbolic.NExpr.freeVars]
          | succ m => rfl

/-- **What a ground record parity is made of**: a literal count, a record index and a selection
    that read only the binder (whatever the rest of the environment), and a ground parity-leaf body
    that does not read the binder. -/
theorem isGround_cifPar_parts {v : String} {n c : GExpr} {q : GPred} {b : Circ}
    (h : isGround (.cifPar v n c q b) = true) :
    isLitE n = true ∧
    (∀ (k : Nat) (e : VarEnv) (a : ArrEnv), c.eval ((v, k) :: e) a = c.eval [(v, k)] []) ∧
    (∀ (k : Nat) (e : VarEnv) (a : ArrEnv), q.eval ((v, k) :: e) a = q.eval [(v, k)] []) ∧
    parKeeps v b = true ∧ isGround b = true := by
  simp only [isGround, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn, hc⟩, hq⟩, hk⟩, hb⟩ := h
  refine ⟨hn, fun k e a ↦ ?_, fun k e a ↦ ?_, by simpa [parKeeps, Bool.and_eq_true] using hk, hb⟩
  · rw [hc]; exact parTable_eval_env v _ 0 k e a
  · rw [hq]; simp only [GPred.eval]; rw [parTable_eval_env]

/-- A name that a substitution neither binds nor introduces is free after it exactly when it was
    free before. -/
theorem mem_freeVars_subst_iff (v : String) (σ : List (String × GExpr))
    (hk : ∀ p ∈ σ, p.1 ≠ v) (hv : ∀ p ∈ σ, v ∉ p.2.freeVars []) :
    ∀ e : GExpr, v ∈ (e.subst σ).freeVars [] ↔ v ∈ e.freeVars [] := by
  intro e
  induction e with
  | var s =>
      simp only [FormalRV.Symbolic.NExpr.subst]
      cases hf : σ.find? (fun p => p.1 == s) with
      | none => rfl
      | some p =>
          have hp := List.mem_of_find?_eq_some hf
          have hps : p.1 = s := by simpa using List.find?_some hf
          simp only [FormalRV.Symbolic.NExpr.freeVars, List.contains_nil, Bool.false_eq_true,
            ite_false, List.mem_singleton]
          exact ⟨fun h ↦ absurd h (hv p hp), fun h ↦ absurd (hps.trans h.symm) (hk p hp)⟩
  | lit _ => rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | pow a b iha ihb
  | mod a b iha ihb =>
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars, List.mem_append,
        iha, ihb]
  | idx _ i ih => simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars, ih]
  | tableMax _ b ih =>
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars, ih]
  | ifLt x y a b ihx ihy iha ihb =>
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars, List.mem_append,
        ihx, ihy, iha, ihb]
  | recBand lo hi st ihlo ihhi ihst =>
      simp only [FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.freeVars, List.mem_append,
        ihlo, ihhi, ihst]

/-- A substitution that neither binds the binder nor introduces it keeps `parKeeps`: whether a
    record parity stays one node does not depend on which parameters were substituted first. -/
theorem parKeeps_substE (v : String) (σ : List (String × GExpr))
    (hk : ∀ p ∈ σ, p.1 ≠ v) (hv : ∀ p ∈ σ, v ∉ p.2.freeVars []) (b : Circ) :
    parKeeps v (b.substE σ) = parKeeps v b := by
  have hi := mem_freeVars_subst_iff v σ hk hv
  cases hpb : Circ.parBody b with
  | false => simp [parKeeps, Circ.parBody_substE, hpb]
  | true =>
      match b, hpb with
      | .X _, _ => simp [parKeeps, Circ.parBody, Circ.substE, Circ.freeVars, hi]
      | .CX _ _, _ => simp [parKeeps, Circ.parBody, Circ.substE, Circ.freeVars, hi]
      | .Rz _ _, _ => simp [parKeeps, Circ.parBody, Circ.substE, Circ.freeVars, hi]
      | .ctrl _ (.Rz _ _), _ => simp [parKeeps, Circ.parBody, Circ.substE, Circ.freeVars, hi]

/-- A ground record parity is fixed by substitution: its count is a literal, its tables read only
    the binder (which `substE` filters out), and its body is a ground parity leaf. -/
theorem substE_of_isGround_cifPar {v : String} {n c : GExpr} {q : GPred} {b : Circ}
    (σ : List (String × GExpr)) (h : isGround (.cifPar v n c q b) = true) :
    (Circ.cifPar v n c q b).substE σ = .cifPar v n c q b := by
  have h' := h
  simp only [isGround, parKeeps, Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨⟨⟨⟨hn, hc⟩, hq⟩, ⟨hpb, _⟩⟩, hb⟩ := h'
  have hcs : c.subst (σ.filter (fun p => p.1 != v)) = c := by
    rw [hc]; exact parTable_subst_filter v σ 0 _
  have hqs : q.subst (σ.filter (fun p => p.1 != v)) = q := by
    rw [hq]; simp only [GPred.subst]; rw [parTable_subst_filter v σ 0 _]
  simp only [Circ.substE, subst_of_isLitE hn, hcs, hqs, parLeaf_substE_ground _ b hpb hb]

/-- **The placement refusal is detectable.** The un-inlined call that
    `elab_call_place_refuses_is_the_identity` (§4) produces fails `isGround`, so the ground
    guarantee (`ground_of_elab`, below) is not weakened by `Circ.instantiate` in
    `FormalRV/QParam/GateLang/CostAndInstantiation.lean`'s `.getD` — a dropped placement can never
    be mistaken for a fully elaborated program. `isGround`'s `call` arm ignores the placement field
    precisely so that this holds at every map, identity included. -/
theorem elab_call_place_refuses_is_not_ground {n : String} {d : GadgetDef}
    (h : genv.find n = some d) (args : List GExpr) {m : MapExpr} (hm : m.isId = false)
    (hp : Circ.place (m.freeze env aenv)
    (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))) = none)
    (f : Nat) (hr : isRev n = false := by rfl) :
    isGround (elabAt genv aenv f env (.call n args m)) = false := by
  rw [elab_call_place_refuses_is_the_identity genv aenv env h args hm hp hr f]
  rfl

/-- **Syntactic nesting depth** — the fuel a call-free program needs. -/
def depth : Circ → Nat
  | .skip | .X _ | .CX _ _ | .CCX _ _ _ | .H _ | .Rz _ _ | .measure _ _
  | .prim _ _ | .call _ _ _ => 1
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => depth b + 1
  | .ite _ a b | .seq a b => max (depth a) (depth b) + 1
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => depth b + 1

theorem depth_pos (c : Circ) : 1 ≤ depth c := by
  cases c <;> simp [depth]

/-- **Substitution is shape-preserving.** `substE` never changes the nesting depth, so the fuel a
    `call` costs is `1 + depth (callee body)` — independent of the arguments it is applied to. This
    is what would make `depth` extend to a non-recursive gadget library; it is also exactly the
    fact a recursive library defeats, since there the callee body reintroduces the call. -/
theorem depth_substE : ∀ (c : Circ) (σ : List (String × GExpr)), depth (c.substE σ) = depth c := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ =>
      intro σ; rfl
  | cif _ b ih => intro σ; simp only [Circ.substE, depth, ih]
  | ctrl _ b ih => intro σ; simp only [Circ.substE, depth, ih]
  | embed _ b ih => intro σ; simp only [Circ.substE, depth, ih]
  | ite _ a b iha ihb => intro σ; simp only [Circ.substE, depth, iha, ihb]
  | seq a b iha ihb => intro σ; simp only [Circ.substE, depth, iha, ihb]
  | forRange _ _ _ b ih => intro σ; simp only [Circ.substE, depth, ih]
  | forRangeH _ _ _ b ih => intro σ; simp only [Circ.substE, depth, ih]
  | forRangeDown _ _ b ih => intro σ; simp only [Circ.substE, depth, ih]
  | cifPar _ _ _ _ b ih => intro σ; simp only [Circ.substE, depth, ih]

private theorem succ_of_depth_le {c : Circ} {n : Nat} (h : depth c ≤ n) : ∃ m, n = m + 1 := by
  have := depth_pos c
  exact ⟨n - 1, by omega⟩

/-- Literalising an index expression that is already a literal is the identity. -/
theorem lit_eval_of_isLitE {e : GExpr} (h : isLitE e = true) :
    GExpr.lit (e.eval env aenv) = e := by
  cases e <;> simp [isLitE] at h ⊢
  rfl

theorem map_lit_eval_of_all {args : List GExpr} (h : args.all isLitE = true) :
    args.map (fun e => GExpr.lit (e.eval env aenv)) = args := by
  induction args with
  | nil => rfl
  | cons a t ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.map_cons, lit_eval_of_isLitE aenv env h.1, ih h.2]

/-! ### Ground circuits are fixed points of elaboration -/

/-- **The fixed-point theorem.** A ground circuit elaborates to itself, at every fuel — including
    fuel `0`. This is one half of fuel saturation. -/
theorem elab_id_of_ground :
    ∀ (c : Circ), isGround c = true → ∀ (n : Nat) (env : VarEnv),
      elabAt genv aenv n env c = c := by
  intro c
  induction c with
  | skip => intro _ n _; cases n <;> rfl
  | X q => intro h n env; cases n with
    | zero => rfl
    | succ n => rw [elab_X, lit_eval_of_isLitE aenv env h]
  | CX a b => intro h n env; cases n with
    | zero => rfl
    | succ n =>
        simp only [isGround, Bool.and_eq_true] at h
        rw [elab_CX, lit_eval_of_isLitE aenv env h.1, lit_eval_of_isLitE aenv env h.2]
  | CCX a b c => intro h n env; cases n with
    | zero => rfl
    | succ n =>
        simp only [isGround, Bool.and_eq_true] at h
        rw [elab_CCX, lit_eval_of_isLitE aenv env h.1.1, lit_eval_of_isLitE aenv env h.1.2,
          lit_eval_of_isLitE aenv env h.2]
  | H q => intro h n env; cases n with
    | zero => rfl
    | succ n => rw [elab_H, lit_eval_of_isLitE aenv env h]
  | Rz q k => intro h n env; cases n with
    | zero => rfl
    | succ n =>
        simp only [isGround, Bool.and_eq_true] at h
        rw [elab_Rz, lit_eval_of_isLitE aenv env h.1, lit_eval_of_isLitE aenv env h.2]
  | measure q c => intro h n env; cases n with
    | zero => rfl
    | succ n =>
        simp only [isGround, Bool.and_eq_true] at h
        rw [elab_measure, lit_eval_of_isLitE aenv env h.1, lit_eval_of_isLitE aenv env h.2]
  | cif c b ih => intro h n env; cases n with
    | zero => rfl
    | succ n =>
        simp only [isGround, Bool.and_eq_true] at h
        rw [elab_cif, lit_eval_of_isLitE aenv env h.1, ih h.2 n env]
  | prim nm args => intro h n env; cases n with
    | zero => rfl
    | succ n => rw [elab_prim, map_lit_eval_of_all aenv env h]
  | call nm args => intro h; simp [isGround] at h
  | ctrl q b ih => intro h n env; cases n with
    | zero => rfl
    | succ n =>
        simp only [isGround, Bool.and_eq_true] at h
        rw [elab_ctrl, lit_eval_of_isLitE aenv env h.1, ih h.2 n env]
  | embed o b ih => intro h n env; cases n with
    | zero => rfl
    | succ n =>
        simp only [isGround, Bool.and_eq_true] at h
        rw [elab_embed, lit_eval_of_isLitE aenv env h.1, ih h.2 n env]
  | ite p a b _ _ => intro h; simp [isGround] at h
  | seq a b iha ihb => intro h n env; cases n with
    | zero => rfl
    | succ n =>
        simp only [isGround, Bool.and_eq_true] at h
        rw [elab_seq, iha h.1 n env, ihb h.2 n env]
  | forRange v lo hi b _ => intro h; simp [isGround] at h
  | forRangeH v lo hi b _ => intro h; simp [isGround] at h
  | forRangeDown v hi b _ => intro h; simp [isGround] at h
  | cifPar v n0 c q b ih => intro h m env; cases m with
    | zero => rfl
    | succ m =>
        simp only [isGround, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨hn, hc⟩, hq⟩, hk⟩, hb⟩ := h
        have hk' : parKeeps v b = true := by simpa [parKeeps, Bool.and_eq_true] using hk
        obtain ⟨N, rfl⟩ := isLitE_eq_lit hn
        rw [elab_cifPar_keep _ _ _ _ hk', ih hb m env]
        have hN : ∀ (e : VarEnv) (a : ArrEnv), (GExpr.lit N).eval e a = N := fun _ _ => rfl
        simp only [hN] at hc hq ⊢
        have hce : ∀ k, c.eval ((v, k) :: env) aenv = c.eval [(v, k)] [] := by
          intro k; rw [hc]; exact parTable_eval_env v _ 0 k env aenv
        have hqe : ∀ k, q.eval ((v, k) :: env) aenv = q.eval [(v, k)] [] := by
          intro k; rw [hq]; simp only [GPred.eval]; rw [parTable_eval_env v _ 0 k env aenv]
        simp only [hce, hqe]
        rw [← hc, ← hq]

/-! ### Elaboration reaches the ground form -/

/-- Groundness is preserved by the ascending unrolling. -/
theorem isGround_unrollAsc {g : Nat → Circ} (hg : ∀ k, isGround (g k) = true) (n : Nat) :
    isGround (unrollAsc g n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unrollAsc_succ]; simp only [isGround, Bool.and_eq_true]; exact ⟨ih, hg n⟩

theorem isGround_unrollHead {g : Nat → Circ} (hg : ∀ k, isGround (g k) = true) (n : Nat) :
    isGround (unrollHead g n) = true := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
      rw [unrollHead_succ]
      simp only [isGround, Bool.and_eq_true]
      exact ⟨hg 0, ih (fun k => hg (k + 1))⟩

theorem isGround_downFrom {g : Nat → Circ} (hg : ∀ k, isGround (g k) = true) (n : Nat) :
    ∀ seed, isGround seed = true → isGround (downFrom g seed n) = true := by
  induction n with
  | zero => intro seed hs; exact hs
  | succ n ih =>
      intro seed hs
      rw [downFrom_succ]
      exact ih _ (by simp only [isGround, Bool.and_eq_true]; exact ⟨hs, hg n⟩)

theorem isGround_unrollDown {g : Nat → Circ} (hg : ∀ k, isGround (g k) = true) (n : Nat) :
    isGround (unrollDown g n) = true := isGround_downFrom hg n .skip rfl

/-- `Circ.reverse` keeps a ground circuit ground: on the ground fragment its three loop arms — the
    only arms that call `substE` — are unreachable. -/
theorem isGround_reverse : ∀ (c : Circ), isGround c = true → isGround c.reverse = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => intro h; exact h
  | call _ _ => intro h; simp [isGround] at h
  | cif c b ih => intro h
                  simp only [Circ.reverse, isGround, Bool.and_eq_true] at h ⊢
                  exact ⟨h.1, ih h.2⟩
  | ctrl q b ih => intro h
                   simp only [Circ.reverse, isGround, Bool.and_eq_true] at h ⊢
                   exact ⟨h.1, ih h.2⟩
  | embed o b ih => intro h
                    simp only [Circ.reverse, isGround, Bool.and_eq_true] at h ⊢
                    exact ⟨h.1, ih h.2⟩
  | ite _ _ _ _ _ => intro h; simp [isGround] at h
  | seq a b iha ihb => intro h
                       simp only [Circ.reverse, isGround, Bool.and_eq_true] at h ⊢
                       exact ⟨ihb h.2, iha h.1⟩
  | forRange _ _ _ _ _ => intro h; simp [isGround] at h
  | forRangeH _ _ _ _ _ => intro h; simp [isGround] at h
  | forRangeDown _ _ _ _ => intro h; simp [isGround] at h
  | cifPar v n c q b _ => intro h
                          have hb : Circ.parBody b = true := by
                            simp only [isGround, parKeeps, Bool.and_eq_true] at h; exact h.1.2.1
                          simp only [Circ.reverse, parLeaf_reverse b hb]; exact h

theorem isLitE_lit (n : Nat) : isLitE (.lit n) = true := rfl

/-- **The groundness theorem.** A call-free program, elaborated with at least `depth` fuel, is
    Ground: every index a literal, no loops, no branches, no `inv`. This is what makes the choice
    of "elaborated form = ground `Circ`" a real statement rather than a naming convention. -/
theorem ground_of_elab :
    ∀ (c : Circ), c.hasCall = false → ∀ (n : Nat), depth c ≤ n → ∀ (env : VarEnv),
      isGround (elabAt genv aenv n env c) = true := by
  intro c
  induction c with
  | skip => intro _ n hn _; obtain ⟨m, rfl⟩ := succ_of_depth_le hn; rw [elab_skip]; rfl
  | X q => intro _ n hn env; obtain ⟨m, rfl⟩ := succ_of_depth_le hn; rw [elab_X]; rfl
  | CX a b => intro _ n hn env; obtain ⟨m, rfl⟩ := succ_of_depth_le hn; rw [elab_CX]; rfl
  | CCX a b c => intro _ n hn env; obtain ⟨m, rfl⟩ := succ_of_depth_le hn; rw [elab_CCX]; rfl
  | H q => intro _ n hn env; obtain ⟨m, rfl⟩ := succ_of_depth_le hn; rw [elab_H]; rfl
  | Rz q k => intro _ n hn env; obtain ⟨m, rfl⟩ := succ_of_depth_le hn; rw [elab_Rz]; rfl
  | measure q c => intro _ n hn env; obtain ⟨m, rfl⟩ := succ_of_depth_le hn; rw [elab_measure]; rfl
  | prim nm args =>
      intro _ n hn env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      rw [elab_prim]
      simp only [isGround, List.all_eq_true, List.mem_map]
      rintro x ⟨y, _, rfl⟩
      rfl
  | call nm args => intro h; simp [Circ.hasCall] at h
  | cif c b ih =>
      intro h n hn env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_cif]
      simp only [isGround, Bool.and_eq_true]
      exact ⟨isLitE_lit _, ih h m hn env⟩
  | ctrl q b ih =>
      intro h n hn env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_ctrl]
      simp only [isGround, Bool.and_eq_true]
      exact ⟨isLitE_lit _, ih h m hn env⟩
  | embed o b ih =>
      intro h n hn env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_embed]
      simp only [isGround, Bool.and_eq_true]
      exact ⟨isLitE_lit _, ih h m hn env⟩
  | ite p a b iha ihb =>
      intro h n hn env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      simp only [Circ.hasCall, Bool.or_eq_false_iff] at h
      simp only [depth] at hn
      rw [elab_ite]
      cases hp : p.eval env aenv
      · simp only [Bool.false_eq_true, ite_false]
        exact ihb h.2 m (by omega) env
      · simp only [ite_true]
        exact iha h.1 m (by omega) env
  | seq a b iha ihb =>
      intro h n hn env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      simp only [Circ.hasCall, Bool.or_eq_false_iff] at h
      simp only [depth] at hn
      rw [elab_seq]
      simp only [isGround, Bool.and_eq_true]
      exact ⟨iha h.1 m (by omega) env, ihb h.2 m (by omega) env⟩
  | forRange v lo hi b ih =>
      intro h n hn env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_forRange]
      exact isGround_unrollAsc (fun k => ih h m hn _) _
  | forRangeH v lo hi b ih =>
      intro h n hn env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_forRangeH]
      exact isGround_unrollHead (fun k => ih h m hn _) _
  | forRangeDown v hi b ih =>
      intro h n hn env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_forRangeDown]
      exact isGround_unrollDown (fun k => ih h m hn _) _
  | cifPar v n0 c q b ih =>
      intro h n hn env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      simp only [depth, Nat.add_le_add_iff_right] at hn
      cases hk : parKeeps v b
      · rw [elab_cifPar_unroll _ _ _ _ hk]
        refine isGround_unrollAsc (g := fun k => if q.eval ((v, k) :: env) aenv
            then .cif (.lit (c.eval ((v, k) :: env) aenv)) (elabAt genv aenv m ((v, k) :: env) b)
            else .skip) (fun k => ?_) _
        cases hq : q.eval ((v, k) :: env) aenv
        · simp [isGround]
        · simp only [ite_true, isGround, Bool.and_eq_true]
          exact ⟨isLitE_lit _, ih h m hn _⟩
      · rw [elab_cifPar_keep _ _ _ _ hk]
        exact isGround_parNode v _ _ (fun k => q.eval ((v, k) :: env) aenv) _
          (parKeeps_elab genv aenv v m env b hk) (ih h m hn env)

/-! ## §7. Fuel saturation

The question the language forces: *is there such a thing as "enough fuel"?* On the call-free
fragment, yes — and `depth` is the bound. -/

/-- **Idempotence.** Once a call-free program has been elaborated with enough fuel, elaborating the
    result again — at any fuel whatsoever, in any environment — changes nothing. -/
theorem elab_idem (c : Circ) (h : c.hasCall = false) (n : Nat) (hn : depth c ≤ n)
    (env : VarEnv) (n' : Nat) (env' : VarEnv) :
    elabAt genv aenv n' env' (elabAt genv aenv n env c) = elabAt genv aenv n env c :=
  elab_id_of_ground genv aenv _ (ground_of_elab genv aenv c h n hn env) n' env'

/-- **Fuel saturation.** For a call-free program, any two fuels at or above `depth c` give the
    literally identical elaborated circuit. Raising the fuel past `depth` is a no-op.

    This is the strongest form the language admits: it cannot be extended to programs containing
    `call`, because a gadget environment may be recursive and no measure of `c` alone bounds the
    unfolding (`Circ.expand` in `FormalRV/QParam/GateLang/CircAndGadgets.lean`). -/
theorem elab_saturates :
    ∀ (c : Circ), c.hasCall = false → ∀ (n n' : Nat), depth c ≤ n → n ≤ n' → ∀ (env : VarEnv),
      elabAt genv aenv n' env c = elabAt genv aenv n env c := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ =>
      intro _ n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      rfl
  | call nm args => intro h; simp [Circ.hasCall] at h
  | cif c b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_cif, elab_cif, ih h m m' hn (by omega) env]
  | ctrl q b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_ctrl, elab_ctrl, ih h m m' hn (by omega) env]
  | embed o b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_embed, elab_embed, ih h m m' hn (by omega) env]
  | ite p a b iha ihb =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [Circ.hasCall, Bool.or_eq_false_iff] at h
      simp only [depth] at hn
      rw [elab_ite, elab_ite]
      cases hp : p.eval env aenv
      · simp only [Bool.false_eq_true, ite_false]
        exact ihb h.2 m m' (by omega) (by omega) env
      · simp only [ite_true]
        exact iha h.1 m m' (by omega) (by omega) env
  | seq a b iha ihb =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [Circ.hasCall, Bool.or_eq_false_iff] at h
      simp only [depth] at hn
      rw [elab_seq, elab_seq, iha h.1 m m' (by omega) (by omega) env,
        ihb h.2 m m' (by omega) (by omega) env]
  | forRange v lo hi b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_forRange, elab_forRange]
      have : (fun k => elabAt genv aenv m' ((v, lo.eval env aenv + k) :: env) b)
           = (fun k => elabAt genv aenv m ((v, lo.eval env aenv + k) :: env) b) :=
        funext fun k => ih h m m' hn (by omega) _
      rw [this]
  | forRangeH v lo hi b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_forRangeH, elab_forRangeH]
      have : (fun k => elabAt genv aenv m' ((v, lo.eval env aenv + k) :: env) b)
           = (fun k => elabAt genv aenv m ((v, lo.eval env aenv + k) :: env) b) :=
        funext fun k => ih h m m' hn (by omega) _
      rw [this]
  | forRangeDown v hi b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_forRangeDown, elab_forRangeDown]
      have : (fun k => elabAt genv aenv m' ((v, k) :: env) b)
           = (fun k => elabAt genv aenv m ((v, k) :: env) b) :=
        funext fun k => ih h m m' hn (by omega) _
      rw [this]
  | cifPar v n0 c q b ih =>
      intro h n n' hn hnn' env
      obtain ⟨m, rfl⟩ := succ_of_depth_le hn
      obtain ⟨m', rfl⟩ := succ_of_depth_le (Nat.le_trans hn hnn')
      simp only [depth, Nat.add_le_add_iff_right] at hn
      rw [elab_cifPar, elab_cifPar]
      simp only [ih h m m' hn (by omega)]

/-! ## §7b. Fuel monotonicity past a call

§7 answers *"is there such a thing as enough fuel?"* only on the call-free fragment, because
it inducts on the term — and at a `call` the term elaboration continues on is the callee's
substituted body, which is not a subterm of `c`. This section answers the same question for the
whole language by inducting on the **fuel**: the induction hypothesis is then available at every
circuit, so the `call` arm can use it on the inlined body. Recursion in the `GadgetEnv` costs
nothing, because no measure of `c` is ever taken.

**The hypothesis is the witness, not a measure.** `isGround (elabAt … f env c) = true` says
elaboration has already finished at fuel `f`. That is what replaces `depth c ≤ f`, and it is why
recursive gadgets are not an obstacle.

**Three weaker hypotheses are all refuted, with witnesses below.** They are recorded as theorems
rather than prose precisely so that a later session cannot lift them from a commit log and "rescue"
them:

  1. `hasCall = false` — `elab_callFree_is_not_fuel_stable`. At fuel `0` elaboration is the identity
     (`elab_fuel_zero`), so `.X (.var "q")` is call-free and stable at `0`, yet fuel `1`
     literalises its index. Call-freedom does not imply elaborated.
  2. a fixed point at one fuel — `elab_fixedPoint_is_not_fuel_stable`. `elab_seq` spends fuel per
     depth, so `.X q ⨾ .X q` is a genuine fixed point at fuel `1` *because its subterms received
     fuel `0`* — and fuel `2` changes it.
  3. Agreement at two consecutive fuels — `elab_oneStep_stability_is_not_stability`, found while
     checking whether a cheaper certificate would do. `(.X q ⨾ .X q) ⨾ (.X q ⨾ .X q)` is unchanged
     at fuel `1` and at fuel `2`, and changes at `3`. So "it stopped moving" is not a criterion at
     any finite number of steps.

All three share one root cause: a term can be a fixed point at fuel `f` *because its subterms
received fuel `0`*. "Elaborated" is not a property any single fuel level, or any pair of them, can
witness — it has to be read off the term, which is what `isGround` does. -/

/-- `Circ.reverse` neither creates nor destroys groundness — it maps every constructor to the same
    constructor, so the `isGround` arms line up (`.seq` commutes its two conjuncts). Needed because
    a reversed call elaborates to `Circ.reverse` of the forward elaboration. -/
theorem isGround_reverse_eq : ∀ (c : Circ), isGround c.reverse = isGround c := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => rfl
  | call _ _ => rfl
  | cif c b ih => simp only [Circ.reverse, isGround, ih]
  | ctrl q b ih => simp only [Circ.reverse, isGround, ih]
  | embed o b ih => simp only [Circ.reverse, isGround, ih]
  | ite _ _ _ _ _ => rfl
  | seq a b iha ihb =>
      simp only [Circ.reverse, isGround, iha, ihb]
      exact Bool.and_comm _ _
  | forRange _ _ _ _ _ => rfl
  | forRangeH _ _ _ _ _ => rfl
  | forRangeDown _ _ _ _ => rfl
  | cifPar v n c q b ih =>
      simp only [Circ.reverse, isGround, ih]
      cases hpb : Circ.parBody b
      · have : Circ.parBody b.reverse = false := by rw [Circ.parBody_reverse]; exact hpb
        simp [parKeeps, hpb, this]
      · rw [parLeaf_reverse b hpb]

/-! ### The loop arms need cell congruence, and the converse of §6's `isGround_unroll*`

An unrolling is a fold over a function, so raising the fuel changes the function — but only at the
cells the fold actually visits. Hence `∀ k, k < n → …`: cells at or above the trip count are
unconstrained, and must be, since `unrollAsc g 0` says nothing about any `g k`. -/

theorem unrollAsc_congr : ∀ (n : Nat) {g h : Nat → Circ}, (∀ k, k < n → g k = h k) →
    unrollAsc g n = unrollAsc h n := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro g h hgh
      rw [unrollAsc_succ, unrollAsc_succ, ih (fun k hk => hgh k (by omega)), hgh n (by omega)]

theorem unrollHead_congr : ∀ (n : Nat) {g h : Nat → Circ}, (∀ k, k < n → g k = h k) →
    unrollHead g n = unrollHead h n := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro g h hgh
      rw [unrollHead_succ, unrollHead_succ, hgh 0 (by omega),
        ih (g := fun k => g (k + 1)) (h := fun k => h (k + 1))
          (fun k hk => hgh (k + 1) (by omega))]

theorem downFrom_congr : ∀ (n : Nat) {g h : Nat → Circ} (seed : Circ), (∀ k, k < n → g k = h k) →
    downFrom g seed n = downFrom h seed n := by
  intro n
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
      intro g h seed hgh
      rw [downFrom_succ, downFrom_succ, hgh n (by omega),
        ih (seed ⨾ h n) (fun k hk => hgh k (by omega))]

theorem isGround_unrollAsc_cell : ∀ (n : Nat) {g : Nat → Circ},
    isGround (unrollAsc g n) = true → ∀ k, k < n → isGround (g k) = true := by
  intro n
  induction n with
  | zero => intro _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      intro g h k hk
      rw [unrollAsc_succ] at h
      simp only [isGround, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hk'
      · exact h.2
      · exact ih h.1 k hk'

theorem isGround_unrollHead_cell : ∀ (n : Nat) {g : Nat → Circ},
    isGround (unrollHead g n) = true → ∀ k, k < n → isGround (g k) = true := by
  intro n
  induction n with
  | zero => intro _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      intro g h k hk
      rw [unrollHead_succ] at h
      simp only [isGround, Bool.and_eq_true] at h
      -- the head peel exposes cell `0`, not cell `n` — the split is on `k = 0`, not `k = n`.
      cases k with
      | zero => exact h.1
      | succ j => exact ih (g := fun j => g (j + 1)) h.2 j (by omega)

/-- The descending fold has no seed-independent peel (§5 `downFrom_succ`), so the seed has to be
    generalised and read back out. -/
theorem isGround_seed_of_downFrom : ∀ (n : Nat) {g : Nat → Circ} (seed : Circ),
    isGround (downFrom g seed n) = true → isGround seed = true := by
  intro n
  induction n with
  | zero => intro _ seed h; exact h
  | succ n ih =>
      intro g seed h
      rw [downFrom_succ] at h
      have h2 := ih (g := g) (seed ⨾ g n) h
      simp only [isGround, Bool.and_eq_true] at h2
      exact h2.1

theorem isGround_downFrom_cell : ∀ (n : Nat) {g : Nat → Circ} (seed : Circ),
    isGround (downFrom g seed n) = true → ∀ k, k < n → isGround (g k) = true := by
  intro n
  induction n with
  | zero => intro _ _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      intro g seed h k hk
      rw [downFrom_succ] at h
      by_cases hkn : k = n
      · subst hkn
        have h2 := isGround_seed_of_downFrom (g := g) _ _ h
        simp only [isGround, Bool.and_eq_true] at h2
        exact h2.2
      · exact ih (seed ⨾ g n) h k (by omega)

/-- **Fuel monotonicity, for the whole language.** If elaboration has reached the ground form
    at fuel `f`, then every larger fuel gives the literally identical circuit — with no hypothesis
    on `c` whatsoever: calls, recursive gadget environments, non-identity placements and reversed
    calls are all in scope.

    **The induction is on the fuel, and that is the whole trick.** At `.call` the elaboration
    continues on `d.body.substE …`, which is not a subterm of `c`; a term induction has no
    hypothesis for it, while a fuel induction has one for every circuit. The three-way placement
    split of `Circ.instantiate` (`FormalRV/QParam/GateLang/CostAndInstantiation.lean`) needs no case
    analysis beyond `genv.find`, because all three branches recurse at the same fuel on a term that
    does not mention the fuel — so the two sides differ only in the fuel handed to the recursion.

    The `fuel = 0` case is where the refuted shapes die: there `elabAt` is the identity, so the
    hypothesis reads `isGround c` and the conclusion is §6's `elab_id_of_ground` — exactly the step
    that "call-free" could not supply. -/
theorem elab_ge_of_ground (genv : GadgetEnv) (aenv : ArrEnv) :
    ∀ (f : Nat) (c : Circ) (env : VarEnv),
      isGround (elabAt genv aenv f env c) = true →
      ∀ (g : Nat), f ≤ g → elabAt genv aenv g env c = elabAt genv aenv f env c := by
  intro f
  induction f with
  | zero =>
      intro c env h g _
      rw [elab_fuel_zero] at h ⊢
      exact elab_id_of_ground genv aenv c h g env
  | succ f ih =>
      intro c env h g hg
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      have hfg : f ≤ g' := by omega
      cases c with
      | skip => rfl
      | X q => rfl
      | CX a b => rfl
      | CCX a b c => rfl
      | H q => rfl
      | Rz q k => rfl
      | measure q c => rfl
      | prim nm args => rfl
      | call n args m =>
          simp only [elabAt, Circ.instantiate] at h ⊢
          cases hfind : genv.find (if isRev n then dropRev n else n) with
          | none => rfl
          | some d =>
              simp only [hfind] at h ⊢
              cases hrev : isRev n with
              | false =>
                  simp only [hrev, Bool.false_eq_true, ite_false] at h ⊢
                  exact ih _ env h g' hfg
              | true =>
                  simp only [hrev, ite_true] at h ⊢
                  rw [isGround_reverse_eq] at h
                  exact congrArg Circ.reverse (ih _ env h g' hfg)
      | cif c b =>
          rw [elab_cif, elab_cif] at *
          simp only [isGround, Bool.and_eq_true] at h
          rw [ih b env h.2 g' hfg]
      | ctrl q b =>
          rw [elab_ctrl, elab_ctrl] at *
          simp only [isGround, Bool.and_eq_true] at h
          rw [ih b env h.2 g' hfg]
      | embed o b =>
          rw [elab_embed, elab_embed] at *
          simp only [isGround, Bool.and_eq_true] at h
          rw [ih b env h.2 g' hfg]
      | ite p a b =>
          rw [elab_ite, elab_ite] at *
          cases hp : p.eval env aenv with
          | false =>
              simp only [hp, Bool.false_eq_true, ite_false] at h ⊢
              exact ih b env h g' hfg
          | true =>
              simp only [hp, ite_true] at h ⊢
              exact ih a env h g' hfg
      | seq a b =>
          rw [elab_seq, elab_seq] at *
          simp only [isGround, Bool.and_eq_true] at h
          rw [ih a env h.1 g' hfg, ih b env h.2 g' hfg]
      | forRange v lo hi b =>
          rw [elab_forRange, elab_forRange] at *
          exact unrollAsc_congr _ (fun k hk =>
            ih b _ (isGround_unrollAsc_cell _ h k hk) g' hfg)
      | forRangeH v lo hi b =>
          rw [elab_forRangeH, elab_forRangeH] at *
          exact unrollHead_congr _ (fun k hk =>
            ih b _ (isGround_unrollHead_cell _ h k hk) g' hfg)
      | forRangeDown v hi b =>
          rw [elab_forRangeDown, elab_forRangeDown, unrollDown, unrollDown] at *
          exact downFrom_congr _ _ (fun k hk =>
            ih b _ (isGround_downFrom_cell _ _ h k hk) g' hfg)
      | cifPar v n0 c q b =>
          cases hkp : parKeeps v b
          · rw [elab_cifPar_unroll _ _ _ _ hkp, elab_cifPar_unroll _ _ _ _ hkp] at *
            refine unrollAsc_congr _ (fun k hk => ?_)
            have hc := isGround_unrollAsc_cell _ h k hk
            cases hq : q.eval ((v, k) :: env) aenv
            · simp only [Bool.false_eq_true, ite_false]
            · simp only [hq, ite_true, isGround, Bool.and_eq_true] at hc ⊢
              rw [ih b _ hc.2 g' hfg]
          · rw [elab_cifPar_keep _ _ _ _ hkp, elab_cifPar_keep _ _ _ _ hkp] at *
            simp only [isGround, Bool.and_eq_true] at h
            rw [ih b env h.2 g' hfg]

theorem elab_add_of_ground (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv) (c : Circ)
    (h : isGround (elabAt genv aenv f env c) = true) (k : Nat) :
    elabAt genv aenv (f + k) env c = elabAt genv aenv f env c :=
  elab_ge_of_ground genv aenv f c env h (f + k) (Nat.le_add_right f k)

/-- **The form a lowering consumes.** A corpus lowering is pinned to a numeral fuel (a leaf body
    must fully reduce, and `*_env_agrees_at<N>` is `rfl` only at a concrete fuel). This lifts such a
    pin to whatever fuel a CALLER's parse puts the callee at, so the numeral-vs-`F+k` distinction
    stops multiplying lemmas by call depth. -/
theorem elab_lower_ge (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv) (c t : Circ)
    (hf : elabAt genv aenv f env c = t) (ht : isGround t = true) {g : Nat} (hfg : f ≤ g) :
    elabAt genv aenv g env c = t := by
  rw [elab_ge_of_ground genv aenv f c env (by rw [hf]; exact ht) g hfg, hf]

/-- **§7b subsumes §7.** `elab_saturates` is this theorem composed with `ground_of_elab`. Recorded
    so the relationship is explicit: §7 is kept because it is the cheaper rewrite on the call-free
    fragment (no groundness witness to produce) and has live consumers — `Unitary.lean`'s
    `circUnitary?_fuel_saturates` among them — not because it proves anything §7b does not. -/
theorem elab_saturates_via_ground (genv : GadgetEnv) (aenv : ArrEnv) (c : Circ)
    (hc : c.hasCall = false) (n n' : Nat) (hn : depth c ≤ n) (hnn' : n ≤ n') (env : VarEnv) :
    elabAt genv aenv n' env c = elabAt genv aenv n env c :=
  elab_ge_of_ground genv aenv n c env (ground_of_elab genv aenv c hc n hn env) n' hnn'

/-! ### §7b′. A decidable groundness certificate

The problem `isGround` leaves. `isGround (elabAt … f env c) = true` is `rfl` at concrete
parameters, but a corpus lowering is stated at symbolic ones — and then `elabAt` produces
`unrollAsc … (bits - 0)`, a fold over `List.range` of a stuck term, which no kernel reduction can
finish. So the witness §7b needs is not directly computable where it is needed.

The fix: a certificate that mirrors `instantiate`'s recursion but **never evaluates an index
expression, a loop bound or a branch predicate**. Loop trip counts and branch directions cannot
affect groundness — a loop is ground iff its body is, at every binder value, and an `ite` is ground
iff both arms are — so ignoring them is sound, and it makes the certificate a function of the
gadget graph alone. It therefore decides by `rfl` at a concrete gadget library **whatever the
numeric parameters are**.

It is sound, not complete, and the gap is deliberate: `groundAfter` is blind to substitution, so
it cannot see that a leaf gadget called with literal arguments is ground the moment it is inlined
(`substE` puts the literals in). Measured: `mmQubitSwap`'s elaboration is ground at fuel 1, and the
certificate first says `true` at 6. For such a leaf, prove `isGround` directly and feed §7b's
`elab_ge_of_ground`; the certificate is for the composites, where it is tight. -/

theorem isLitE_subst {e : GExpr} (σ : List (String × GExpr)) (h : isLitE e = true) :
    isLitE (e.subst σ) = true := by
  cases e <;> first | rfl | simp [isLitE] at h

theorem isGround_substE : ∀ (c : Circ) (σ : List (String × GExpr)),
    isGround c = true → isGround (c.substE σ) = true := by
  intro c
  induction c with
  | skip => intro _ _; rfl
  | X q => intro σ h; exact isLitE_subst σ h
  | CX a b => intro σ h
              simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
              exact ⟨isLitE_subst σ h.1, isLitE_subst σ h.2⟩
  | CCX a b c => intro σ h
                 simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
                 exact ⟨⟨isLitE_subst σ h.1.1, isLitE_subst σ h.1.2⟩, isLitE_subst σ h.2⟩
  | H q => intro σ h; exact isLitE_subst σ h
  | Rz q k => intro σ h
              simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
              exact ⟨isLitE_subst σ h.1, isLitE_subst σ h.2⟩
  | measure q c => intro σ h
                   simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
                   exact ⟨isLitE_subst σ h.1, isLitE_subst σ h.2⟩
  | prim n args => intro σ h
                   simp only [Circ.substE, isGround, List.all_eq_true] at h ⊢
                   intro x hx
                   simp only [List.mem_map] at hx
                   obtain ⟨y, hy, rfl⟩ := hx
                   exact isLitE_subst σ (h y hy)
  | call _ _ => intro _ h; simp [isGround] at h
  | cif c b ih => intro σ h
                  simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
                  exact ⟨isLitE_subst σ h.1, ih σ h.2⟩
  | ctrl q b ih => intro σ h
                   simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
                   exact ⟨isLitE_subst σ h.1, ih σ h.2⟩
  | embed o b ih => intro σ h
                    simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
                    exact ⟨isLitE_subst σ h.1, ih σ h.2⟩
  | ite _ _ _ _ _ => intro _ h; simp [isGround] at h
  | seq a b iha ihb => intro σ h
                       simp only [Circ.substE, isGround, Bool.and_eq_true] at h ⊢
                       exact ⟨iha σ h.1, ihb σ h.2⟩
  | forRange _ _ _ _ _ => intro _ h; simp [isGround] at h
  | forRangeH _ _ _ _ _ => intro _ h; simp [isGround] at h
  | forRangeDown _ _ _ _ => intro _ h; simp [isGround] at h
  | cifPar _ _ _ _ _ _ => intro σ h; rw [substE_of_isGround_cifPar σ h]; exact h

private theorem subst_idxVar_filter (σ : List (String × GExpr)) :
    (GExpr.var idxVar).subst (σ.filter (fun p => p.1 != idxVar)) = GExpr.var idxVar := by
  simp only [FormalRV.Symbolic.NExpr.subst]
  rw [show (σ.filter (fun p => p.1 != idxVar)).find? (fun p => p.1 == idxVar) = none from by simp]

/-- `Circ.substE` substitutes the placement too (`FormalRV/QParam/GateLang/CircAndGadgets.lean`), so
    a certificate that requires `m.isId` has to know `isId` survives it. It does: `MapExpr.subst`
    filters `#i` out of the substitution before applying it, exactly so the binder cannot be
    captured. -/
theorem MapExpr_isId_subst (m : MapExpr) (σ : List (String × GExpr)) (h : m.isId = true) :
    (m.subst σ).isId = true := by
  cases m with
  | table _ => simp [MapExpr.isId] at h
  | gen e =>
      cases e with
      | var s =>
          have hs : s = idxVar := by simpa [MapExpr.isId] using h
          subst hs
          simp only [MapExpr.subst, subst_idxVar_filter, MapExpr.isId]
          rfl
      | lit _ | add _ _ | sub _ _ | mul _ _ | div _ _ | mod _ _ | pow _ _ | idx _ _
      | ifLt _ _ _ _ | tableMax _ _ => simp [MapExpr.isId] at h
      | recBand _ _ _ => simp [MapExpr.isId] at h

/-- **The certificate.** The `call` arm demands `m.isId`: at a non-identity map `Circ.place` may
    refuse and hand back the un-inlined call (`elab_call_place_refuses_is_the_identity`), which is
    not ground at any fuel. Refusing to certify a placed call is the conservative direction. -/
def groundAfter (genv : GadgetEnv) : Nat → Circ → Bool
  | 0,   c => isGround c
  | _+1, .skip => true
  | _+1, .X _ => true
  | _+1, .CX _ _ => true
  | _+1, .CCX _ _ _ => true
  | _+1, .H _ => true
  | _+1, .Rz _ _ => true
  | _+1, .measure _ _ => true
  | _+1, .prim _ _ => true
  | f+1, .seq a b => groundAfter genv f a && groundAfter genv f b
  | f+1, .ite _ a b => groundAfter genv f a && groundAfter genv f b
  | f+1, .cif _ b => groundAfter genv f b
  | f+1, .ctrl _ b => groundAfter genv f b
  | f+1, .embed _ b => groundAfter genv f b
  | f+1, .forRange _ _ _ b => groundAfter genv f b
  | f+1, .forRangeH _ _ _ b => groundAfter genv f b
  | f+1, .forRangeDown _ _ b => groundAfter genv f b
  | f+1, .cifPar _ _ _ _ b => groundAfter genv f b
  | f+1, .call n _ m =>
      match genv.find (if isRev n then dropRev n else n) with
      | some d => m.isId && groundAfter genv f d.body
      | none   => false

theorem groundAfter_substE (genv : GadgetEnv) :
    ∀ (f : Nat) (c : Circ) (σ : List (String × GExpr)),
      groundAfter genv f c = true → groundAfter genv f (c.substE σ) = true := by
  intro f
  induction f with
  | zero => intro c σ h; exact isGround_substE c σ h
  | succ f ih =>
      intro c σ h
      cases c with
      | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ => rfl
      | seq a b =>
          simp only [Circ.substE, groundAfter, Bool.and_eq_true] at h ⊢
          exact ⟨ih a σ h.1, ih b σ h.2⟩
      | ite p a b =>
          simp only [Circ.substE, groundAfter, Bool.and_eq_true] at h ⊢
          exact ⟨ih a σ h.1, ih b σ h.2⟩
      | cif c b => exact ih b σ h
      | ctrl q b => exact ih b σ h
      | embed o b => exact ih b σ h
      | forRange v lo hi b => exact ih b _ h
      | forRangeH v lo hi b => exact ih b _ h
      | forRangeDown v hi b => exact ih b _ h
      | cifPar v n c q b => exact ih b _ h
      | call n args m =>
          simp only [Circ.substE, groundAfter] at h ⊢
          cases hfind : genv.find (if isRev n then dropRev n else n) with
          | none => simp only [hfind] at h; simp at h
          | some d =>
              simp only [hfind, Bool.and_eq_true] at h ⊢
              exact ⟨MapExpr_isId_subst m σ h.1, h.2⟩

/-- **The certificate is sound** — same fuel induction as `elab_ge_of_ground`. -/
theorem isGround_of_groundAfter (genv : GadgetEnv) (aenv : ArrEnv) :
    ∀ (f : Nat) (c : Circ), groundAfter genv f c = true → ∀ (env : VarEnv),
      isGround (elabAt genv aenv f env c) = true := by
  intro f
  induction f with
  | zero => intro c h env; rw [elab_fuel_zero]; exact h
  | succ f ih =>
      intro c h env
      cases c with
      | skip => rfl
      | X q => rfl
      | CX a b => rfl
      | CCX a b c => rfl
      | H q => rfl
      | Rz q k => rfl
      | measure q c => rfl
      | prim nm args =>
          rw [elab_prim]
          simp only [isGround, List.all_eq_true, List.mem_map]
          rintro x ⟨y, _, rfl⟩
          rfl
      | seq a b =>
          simp only [groundAfter, Bool.and_eq_true] at h
          rw [elab_seq]
          simp only [isGround, Bool.and_eq_true]
          exact ⟨ih a h.1 env, ih b h.2 env⟩
      | ite p a b =>
          simp only [groundAfter, Bool.and_eq_true] at h
          rw [elab_ite]
          cases hp : p.eval env aenv
          · simp only [Bool.false_eq_true, ite_false]; exact ih b h.2 env
          · simp only [ite_true]; exact ih a h.1 env
      | cif c b =>
          rw [elab_cif]
          simp only [isGround, Bool.and_eq_true]
          exact ⟨isLitE_lit _, ih b h env⟩
      | ctrl q b =>
          rw [elab_ctrl]
          simp only [isGround, Bool.and_eq_true]
          exact ⟨isLitE_lit _, ih b h env⟩
      | embed o b =>
          rw [elab_embed]
          simp only [isGround, Bool.and_eq_true]
          exact ⟨isLitE_lit _, ih b h env⟩
      | forRange v lo hi b =>
          rw [elab_forRange]
          exact isGround_unrollAsc (fun k => ih b h _) _
      | forRangeH v lo hi b =>
          rw [elab_forRangeH]
          exact isGround_unrollHead (fun k => ih b h _) _
      | forRangeDown v hi b =>
          rw [elab_forRangeDown]
          exact isGround_unrollDown (fun k => ih b h _) _
      | cifPar v n0 c q b =>
          cases hkp : parKeeps v b
          · rw [elab_cifPar_unroll _ _ _ _ hkp]
            refine isGround_unrollAsc (g := fun k => if q.eval ((v, k) :: env) aenv
                then .cif (.lit (c.eval ((v, k) :: env) aenv))
                (elabAt genv aenv f ((v, k) :: env) b) else .skip) (fun k => ?_) _
            cases hq : q.eval ((v, k) :: env) aenv
            · simp [isGround]
            · simp only [ite_true, isGround, Bool.and_eq_true]
              exact ⟨isLitE_lit _, ih b h _⟩
          · rw [elab_cifPar_keep _ _ _ _ hkp]
            exact isGround_parNode v _ _ (fun k => q.eval ((v, k) :: env) aenv) _
              (parKeeps_elab genv aenv v f env b hkp) (ih b h env)
      | call n args m =>
          simp only [groundAfter] at h
          simp only [elabAt, Circ.instantiate]
          cases hfind : genv.find (if isRev n then dropRev n else n) with
          | none => rw [hfind] at h; simp at h
          | some d =>
              rw [hfind] at h
              simp only [Bool.and_eq_true] at h
              simp only [h.1, ite_true]
              have hb : isGround (elabAt genv aenv f env
                  (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))))
                  = true := ih _ (groundAfter_substE genv f d.body _ h.2) env
              cases hrev : isRev n with
              | false => simp only [Bool.false_eq_true, ite_false]; exact hb
              | true =>
                  simp only [ite_true]
                  rw [isGround_reverse_eq]
                  exact hb

/-- **The turnkey form.** Both side conditions are `rfl` at a concrete gadget library, at
    symbolic numeric parameters. This is the one a corpus row should reach for. -/
theorem elab_ge_of_groundAfter (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (c : Circ) (h : groundAfter genv f c = true) {g : Nat} (hfg : f ≤ g) :
    elabAt genv aenv g env c = elabAt genv aenv f env c :=
  elab_ge_of_ground genv aenv f c env (isGround_of_groundAfter genv aenv f c h env) g hfg

/-! ### §7b″. The refuted shapes, as theorems -/

/-- **Refutation 1 — call-freedom is not enough.** So §7b's hypothesis cannot be weakened to
    `hasCall = false`; `isGround` is load-bearing. -/
theorem elab_callFree_is_not_fuel_stable :
    (Circ.X (GExpr.var "q")).hasCall = false
    ∧ isGround (Circ.X (GExpr.var "q")) = false
    ∧ ∀ (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv),
        elabAt genv aenv 1 env (Circ.X (GExpr.var "q"))
          ≠ elabAt genv aenv 0 env (Circ.X (GExpr.var "q")) := by
  refine ⟨rfl, rfl, ?_⟩
  intro genv aenv env h
  have h' : Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv)) = Circ.X (GExpr.var "q") := h
  injection h' with h1
  exact GExpr.noConfusion h1

/-- **Refutation 2 — a fixed point at one fuel is not stability.** `isGround` is `false` here, which
    is exactly why §7b survives the counterexample. -/
theorem elab_fixedPoint_is_not_fuel_stable :
    isGround (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")) = false
    ∧ ∀ (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv),
        elabAt genv aenv 1 env (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            = (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
        ∧ elabAt genv aenv 2 env (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ≠ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")) := by
  refine ⟨rfl, ?_⟩
  intro genv aenv env
  refine ⟨rfl, ?_⟩
  intro h
  have h' : (Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv))
             ⨾ Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv)))
          = (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")) := h
  injection h' with h1 _
  injection h1 with h2
  exact GExpr.noConfusion h2

/-- **Refutation 3 — agreement at two consecutive fuels is not stability either.** The natural
    third guess, and the cheapest imaginable certificate: "elaborate at `f` and `f+1`; if they
    agree, stop". Nesting the previous counterexample one level deeper defeats it — this term is
    unchanged at fuel `1` and `2`, and changes at `3`. Stacking `k` levels defeats any fixed number
    of steps, so no finite agreement test can replace reading the term. -/
theorem elab_oneStep_stability_is_not_stability :
    ∀ (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv),
      elabAt genv aenv 1 env
          ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")))
        = ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")))
      ∧ elabAt genv aenv 2 env
          ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")))
        = ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")))
      ∧ elabAt genv aenv 3 env
          ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q")))
        ≠ ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
            ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))) := by
  intro genv aenv env
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have h' : ((Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv))
              ⨾ Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv)))
             ⨾ (Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv))
              ⨾ Circ.X (GExpr.lit ((GExpr.var "q").eval env aenv))))
          = ((Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))
             ⨾ (Circ.X (GExpr.var "q") ⨾ Circ.X (GExpr.var "q"))) := h
  injection h' with h1 _
  injection h1 with h2 _
  injection h2 with h3
  exact GExpr.noConfusion h3

/-! ### §7b‴. Anti-vacuity — the hypothesis is satisfiable on a program with a call -/

private def demoGenv : GadgetEnv :=
  [{ name := "g", params := ["i"], body := Circ.X (GExpr.var "i") }]

/-- **The point of §7b, witnessed.** `elab_saturates` cannot be applied to this program at all
    (`hasCall = true` is its excluded case), and §7b lifts its fuel-2 elaboration to every larger
    fuel. Without a witness like this the whole section could be about the empty set. -/
theorem elab_ge_of_ground_is_satisfiable_with_a_call :
    (Circ.call "g" [GExpr.lit 3] MapExpr.idM).hasCall = true
    ∧ isGround (elabAt demoGenv [] 2 [] (Circ.call "g" [GExpr.lit 3] MapExpr.idM)) = true
    ∧ ∀ (F : Nat), 2 ≤ F →
        elabAt demoGenv [] F [] (Circ.call "g" [GExpr.lit 3] MapExpr.idM)
          = Circ.X (GExpr.lit 3) := by
  refine ⟨rfl, rfl, ?_⟩
  intro F hF
  exact elab_lower_ge demoGenv [] 2 [] _ _ rfl rfl hF

/-- And the certificate is not vacuous either — it says `true` where it should and `false` where
    it should, on the same program. A certificate that never fired would pass every gate. -/
theorem groundAfter_is_not_vacuous :
    groundAfter demoGenv 2 (Circ.call "g" [GExpr.lit 3] MapExpr.idM) = true
    ∧ groundAfter demoGenv 0 (Circ.call "g" [GExpr.lit 3] MapExpr.idM) = false := ⟨rfl, rfl⟩

end FormalRV.QParam

#verify_clean FormalRV.QParam.elabAt_eq_instantiate
#verify_clean FormalRV.QParam.elab_fuel_zero
#verify_clean FormalRV.QParam.elab_skip
#verify_clean FormalRV.QParam.elab_X
#verify_clean FormalRV.QParam.elab_CX
#verify_clean FormalRV.QParam.elab_CCX
#verify_clean FormalRV.QParam.elab_H
#verify_clean FormalRV.QParam.elab_Rz
#verify_clean FormalRV.QParam.elab_measure
#verify_clean FormalRV.QParam.elab_prim
#verify_clean FormalRV.QParam.elab_seq
#verify_clean FormalRV.QParam.elab_embed
#verify_clean FormalRV.QParam.elab_ctrl
#verify_clean FormalRV.QParam.elab_cif
#verify_clean FormalRV.QParam.elab_ite
#verify_clean FormalRV.QParam.elab_ite_true
#verify_clean FormalRV.QParam.elab_ite_false
#verify_clean FormalRV.QParam.elab_call
#verify_clean FormalRV.QParam.elab_call_idM
#verify_clean FormalRV.QParam.elab_call_placed
#verify_clean FormalRV.QParam.elab_call_place_refuses_is_the_identity
#verify_clean FormalRV.QParam.elab_call_place_refuses_is_not_ground
#verify_clean FormalRV.QParam.elab_call_unknown
#verify_clean FormalRV.QParam.elab_embed_is_not_flattened
#verify_clean FormalRV.QParam.depth_substE
#verify_clean FormalRV.QParam.elab_forRange_peel
#verify_clean FormalRV.QParam.elab_forRange
#verify_clean FormalRV.QParam.elab_forRangeH
#verify_clean FormalRV.QParam.elab_forRangeDown
#verify_clean FormalRV.QParam.unrollAsc_zero
#verify_clean FormalRV.QParam.unrollHead_zero
#verify_clean FormalRV.QParam.unrollDown_zero
#verify_clean FormalRV.QParam.unrollAsc_succ
#verify_clean FormalRV.QParam.unrollHead_succ
#verify_clean FormalRV.QParam.downFrom_succ
#verify_clean FormalRV.QParam.unrollDown_succ
#verify_clean FormalRV.QParam.unrollAsc_map
#verify_clean FormalRV.QParam.unrollAsc_ne_unrollHead
#verify_clean FormalRV.QParam.depth_pos
#verify_clean FormalRV.QParam.isLitE_lit
#verify_clean FormalRV.QParam.lit_eval_of_isLitE
#verify_clean FormalRV.QParam.map_lit_eval_of_all
#verify_clean FormalRV.QParam.elab_id_of_ground
#verify_clean FormalRV.QParam.isGround_unrollAsc
#verify_clean FormalRV.QParam.isGround_unrollHead
#verify_clean FormalRV.QParam.isGround_downFrom
#verify_clean FormalRV.QParam.isGround_unrollDown
#verify_clean FormalRV.QParam.isGround_reverse
#verify_clean FormalRV.QParam.ground_of_elab
#verify_clean FormalRV.QParam.elab_idem
#verify_clean FormalRV.QParam.elab_saturates

-- §7b — fuel monotonicity past a call
#verify_clean FormalRV.QParam.isGround_reverse_eq
#verify_clean FormalRV.QParam.unrollAsc_congr
#verify_clean FormalRV.QParam.unrollHead_congr
#verify_clean FormalRV.QParam.downFrom_congr
#verify_clean FormalRV.QParam.isGround_unrollAsc_cell
#verify_clean FormalRV.QParam.isGround_unrollHead_cell
#verify_clean FormalRV.QParam.isGround_seed_of_downFrom
#verify_clean FormalRV.QParam.isGround_downFrom_cell
#verify_clean FormalRV.QParam.elab_ge_of_ground
#verify_clean FormalRV.QParam.elab_add_of_ground
#verify_clean FormalRV.QParam.elab_lower_ge
#verify_clean FormalRV.QParam.elab_saturates_via_ground
#verify_clean FormalRV.QParam.isLitE_subst
#verify_clean FormalRV.QParam.isGround_substE
#verify_clean FormalRV.QParam.MapExpr_isId_subst
#verify_clean FormalRV.QParam.groundAfter_substE
#verify_clean FormalRV.QParam.isGround_of_groundAfter
#verify_clean FormalRV.QParam.elab_ge_of_groundAfter
#verify_clean FormalRV.QParam.elab_callFree_is_not_fuel_stable
#verify_clean FormalRV.QParam.elab_fixedPoint_is_not_fuel_stable
#verify_clean FormalRV.QParam.elab_oneStep_stability_is_not_stability
#verify_clean FormalRV.QParam.elab_ge_of_ground_is_satisfiable_with_a_call
#verify_clean FormalRV.QParam.groundAfter_is_not_vacuous
