import FormalRV.QParam.GateLang
import FormalRV.Verifier.ProofGate

/-!
# Elaboration of `Circ`: the rules and ground circuits

`elabAt`, the elaboration of the circuit language, with one equation per constructor (`elab_X`,
`elab_seq`, `elab_call_placed`, `elab_forRange`), the loop peel rules, and groundness: elaboration
reaches a ground circuit and leaves a ground circuit unchanged (`elab_id_of_ground`). Fuel
saturation is in `FormalRV.QParam.Elab`, which imports this module.
-/

-- This package does not disable `autoImplicit` globally, and an auto-bound implicit is a
-- vacuity hazard: a mistyped identifier in a theorem statement silently becomes a fresh universal
-- variable, and the theorem then says nothing about the object it appears to name. Off, here.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam

open FormalRV.QParam.GateLang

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

/-- The embedding rule. Elaboration does not push the offset into the body: it makes it a literal
and leaves an `.embed` node in the ground term. Each interpreter performs the index shift in its own
`off` accumulator (`toBaseCom`, `runAt`). -/
theorem elab_embed (o : GExpr) (b : Circ) :
    elabAt genv aenv (f + 1) env (.embed o b)
      = .embed (.lit (o.eval env aenv)) (elabAt genv aenv f env b) := rfl

/-- Elaborating `embed off (X q)` leaves an `.embed` node and a leaf whose index is the local `q`,
evaluated without the offset. So the wire that a leaf acts on depends on the `.embed` nodes above
it, and each interpreter accumulates them. -/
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

/-- The reversed-call step. At the identity placement, elaborating a call whose name is marked as
reversed gives `Circ.reverse` of the elaborated forward call at the same fuel.

The body is inlined first and reversed second. The other order gives the same circuit but a
different term, with the `skip` seed of a loop at the other end. -/
theorem elab_call_rev {n : String} {d : GadgetDef}
    (h : genv.find (dropRev n) = some d)
    (args : List GExpr)
    (hr : isRev n = true := by rfl) (hd : isRev (dropRev n) = false := by rfl) :
    elabAt genv aenv (f + 1) env (.call n args MapExpr.idM)
      = Circ.reverse (elabAt genv aenv (f + 1) env (.call (dropRev n) args MapExpr.idM)) := by
  -- A refused placement falls back to the forward call on both sides (`GateLang.lean` §9), so the
  -- two sides are the same term after unfolding.
  simp only [elabAt, Circ.instantiate, hr, hd, ite_true, Bool.false_eq_true, ite_false, h]

/-- `elab_call_rev` stated on `Circ.callRev`, the form in which a reversed call is written, so that
`rw` can use it. The hypothesis is on the forward name `n`; `rfl` proves the three side conditions
at a literal name. -/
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

/-- What elaboration does when a placement is refused. `Circ.instantiate` in
    `FormalRV/QParam/GateLang/CostAndInstantiation.lean` reads
    `(Circ.place m body).getD (.call n args m)`. When `place` refuses — which it does on a `prim`
    under the map, and on a `table` map met by a symbolic wire (`Circ.place` in
    `FormalRV/QParam/GateLang/CircAndGadgets.lean`) — elaboration does not fail and does not report
    anything: it hands back the **un-inlined call**, and then loops on it until the fuel runs out.
    So the result is the original call term, at every fuel.

    The companion `elab_call_place_refuses_is_not_ground` shows that `isGround` detects this. -/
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

/-- An unknown gadget name elaborates to itself: its arguments are not evaluated, its placement is
not applied, and no error is reported. Only `isGround` or `hasCall` on the result detects it. The
hypothesis is on the name that the lookup uses, so the theorem covers forward and reversed calls. -/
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

/-- The head-first shape peels at the front, and the residual loop is over a shifted body. The
induction differs from that of `unrollAsc_succ`. -/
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
      simp only [GExpr.parTable, FormalRV.Core.Symbolic.NExpr.subst] at ih ⊢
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
              simp_all [FormalRV.Core.Symbolic.NExpr.freeVars]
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
      simp only [FormalRV.Core.Symbolic.NExpr.subst]
      cases hf : σ.find? (fun p => p.1 == s) with
      | none => rfl
      | some p =>
          have hp := List.mem_of_find?_eq_some hf
          have hps : p.1 = s := by simpa using List.find?_some hf
          simp only [FormalRV.Core.Symbolic.NExpr.freeVars, List.contains_nil, Bool.false_eq_true,
            ite_false, List.mem_singleton]
          exact ⟨fun h ↦ absurd h (hv p hp), fun h ↦ absurd (hps.trans h.symm) (hk p hp)⟩
  | lit _ => rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | pow a b iha ihb
  | mod a b iha ihb =>
      simp only [Core.Symbolic.NExpr.subst, FormalRV.Core.Symbolic.NExpr.freeVars, List.mem_append,
        iha, ihb]
  | idx _ i ih => simp only [Core.Symbolic.NExpr.subst, FormalRV.Core.Symbolic.NExpr.freeVars, ih]
  | tableMax _ b ih =>
      simp only [FormalRV.Core.Symbolic.NExpr.subst, FormalRV.Core.Symbolic.NExpr.freeVars, ih]
  | ifLt x y a b ihx ihy iha ihb =>
      simp only [Core.Symbolic.NExpr.subst, FormalRV.Core.Symbolic.NExpr.freeVars, List.mem_append,
        ihx, ihy, iha, ihb]
  | recBand lo hi st ihlo ihhi ihst =>
      simp only [Core.Symbolic.NExpr.subst, FormalRV.Core.Symbolic.NExpr.freeVars, List.mem_append,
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

/-- A bound on the depth of a circuit is positive. -/
theorem succ_of_depth_le {c : Circ} {n : Nat} (h : depth c ≤ n) : ∃ m, n = m + 1 := by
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

end FormalRV.QParam
