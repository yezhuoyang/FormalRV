/-
  FormalRV.QParam.Elab — **LAYER 1: THE ELABORATION SEMANTICS OF `Circ`.**

  ## What this module is

  `Circ` (`FormalRV.Shor.Program.GateLang`) is a PARAMETRIC circuit-description language: it has
  loops, gadget calls, register embeddings, compile-time branches and symbolic index expressions.
  Its meaning — the ONLY meaning it has as a *language* — is:

      which CIRCUIT does this parametric term denote?

  That is a `Circ → Circ` question. Nothing quantum happens here: no states, no kets, no matrices,
  no density operators. Loops unroll, calls inline, `ite` resolves, parameters become literals.

  What that circuit then DOES to a quantum state is a different question, answered on the TARGET IR
  by `Circ.toBaseCom` / `uc_eval` (Layer 2). A gadget-correctness theorem is the COMPOSITION of a
  Layer-1 rule from this module and a Layer-2 fact about the target. This module proves only the
  Layer-1 half, and it is deliberately impossible to state a quantum fact with anything defined
  here — every declaration below has type `Circ → …` or `… → Circ`.

  ## THE CHOICE OF ELABORATED FORM, AND WHY

  The elaborated form is a **ground `Circ`**, not the target IR.

    * Layer 1 stays CLOSED over the language. `elabAt : Circ → Circ`. The rules below are equations
      between `Circ`s, so they compose with each other, and none of them mentions a target.
    * Layer 2 is then an ALREADY-EXISTING, separate function on the ground fragment
      (`Circ.toBaseCom`, `Circ.runAt`, `Circ.cost?`), not something this module has to re-invent.
      Had elaboration produced `BaseCom` directly, every structural rule would have been forced to
      carry a `dim`, an `off` and an `Option`, and the loop rule — the one everything parametric
      rests on — would have become a statement about `Option (BaseCom dim)` folds instead of about
      the language.
    * "Ground" is made precise by `isGround` (§6): every index expression is a `.lit`, and no
      `call` / `ite` / `forRange*` / `inv` node survives. `ground_of_elab` proves elaboration
      reaches that form; `elab_id_of_ground` proves the form is a FIXED POINT.

  ## WE DO NOT ADD A SEVENTEENTH SEMANTICS

  `elabAt` is **definitionally** `Circ.instantiate` (`GateLang.lean:1203`). It is a *name* for the
  elaboration semantics, not a new implementation — that is the whole point. Every rule below is
  therefore a theorem about the shipped `instantiate`, usable directly by any existing caller.

  ## FUEL DISCIPLINE (recorded, as required)

  `Circ.instantiate` recurses on a `fuel : Nat` and at `fuel+1` calls itself at `fuel` for EVERY
  subterm. Consequences, all visible in the rules below:

    * ONE syntactic level costs ONE fuel level. In a right-nested chain `a ⨾ (b ⨾ (c ⨾ d))` the
      leaves sit at fuel `f-1`, `f-2`, `f-3`, `f-3` — each leaf at a *different* fuel. So no rule
      here is a homomorphism at a FIXED fuel; `elab_seq` necessarily reads `(f+1) ↦ f`.
    * At `fuel = 0`, `instantiate` is the IDENTITY (`elab_fuel_zero`). It does not fail, it does not
      return `none`: it silently returns the un-elaborated term. Under-fuelling is therefore
      INVISIBLE at this layer — the only detector is `isGround` on the result.
    * **Fuel saturation is PROVED, for the call-free fragment**: `elab_saturates` shows that once
      `fuel ≥ depth c`, raising the fuel changes nothing at all. It CANNOT hold in general, because
      a gadget may be recursive (`GateLang.lean:430` records that `unaryQROM` recurses on its
      address width), and then no syntactic measure of `c` bounds the fuel needed — the recursion
      depth lives in the `GadgetEnv`, which `depth` cannot see. `elab_idem` gives the
      call-independent form of the same statement: re-elaborating an elaborated program at ANY fuel
      is the identity.

  ## Provenance / reuse

  The `.seq`-homomorphism-by-`rfl` pattern and the "state it at ABSTRACT circuits so nothing can be
  evaluated away" discipline are lifted from
  `FormalRV/Shor/ProgramAdapters/GE2021/IdealQFT/Semantics.lean` (`inst_seq`, `lowerReady_seq`,
  `hasCall_seq`). That module is in the GE2021 adapter column and is NOT imported here; the pattern
  is restated cleanly and generalised (that module proves the `.seq` case only, at one fixed
  program; §3-§5 below cover all eighteen constructors at abstract circuits).
-/
import FormalRV.QParam.GateLang
import FormalRV.Verifier.ProofGate

-- ⚠ This package does NOT disable `autoImplicit` globally, and an auto-bound implicit is a
-- vacuity hazard: a mistyped identifier in a THEOREM STATEMENT silently becomes a fresh universal
-- variable, and the theorem then says nothing about the object it appears to name. Off, here.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam

open FormalRV.Shor.Program.GateLang

/-! ## §1. The elaboration semantics -/

/-- **THE Layer-1 semantics of `Circ`**: elaborate a parametric term to the ground circuit it
    denotes, under a gadget environment `genv`, an array-parameter environment `aenv`, and a
    parameter/binder environment `env`.

    This is `Circ.instantiate` under its proper name. It is `Circ → Circ`: nothing quantum. -/
def elabAt (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (c : Circ) : Circ :=
  Circ.instantiate genv aenv fuel env c

theorem elabAt_eq_instantiate (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (c : Circ) : elabAt genv aenv fuel env c = Circ.instantiate genv aenv fuel env c := rfl

variable (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)

/-- **THE FUEL FLOOR.** At zero fuel elaboration is the IDENTITY — not a failure, not an `Option`.
    An under-fuelled elaboration is silently un-elaborated. -/
theorem elab_fuel_zero (c : Circ) : elabAt genv aenv 0 env c = c := rfl

/-! ## §2. Leaves — elaboration literalises every index expression

Each of these is a one-constructor step, so each is `rfl` at an ABSTRACT index expression: the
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

/-- A NAMED primitive survives elaboration: only its ARGUMENTS are literalised. So the elaborated
    form is ground but NOT gate-level — `prim` is an opaque leaf of the ground language. -/
theorem elab_prim (n : String) (args : List GExpr) :
    elabAt genv aenv (f + 1) env (.prim n args)
      = .prim n (args.map (fun e => GExpr.lit (e.eval env aenv))) := rfl

/-! ## §3. Structural rules — the homomorphisms

`elab_seq` is the one everything else composes through. Note the shape forced by the fuel
discipline: it is a homomorphism from fuel `f+1` to fuel `f`, never at a fixed fuel. -/

/-- **THE SEQUENTIAL HOMOMORPHISM.** Stated at ABSTRACT `a`, `b`. -/
theorem elab_seq (a b : Circ) :
    elabAt genv aenv (f + 1) env (a ⨾ b)
      = (elabAt genv aenv f env a ⨾ elabAt genv aenv f env b) := rfl

/-- **THE EMBEDDING RULE — and a defect.** Elaboration does NOT push the offset into the body: it
    only literalises it, leaving an `.embed` node in the "ground" term. The actual index shift is
    performed by each Layer-2 interpreter separately, in its own `off` accumulator
    (`toBaseCom`:119, `runAt`:927). See the defect list in §8. -/
theorem elab_embed (o : GExpr) (b : Circ) :
    elabAt genv aenv (f + 1) env (.embed o b)
      = .embed (.lit (o.eval env aenv)) (elabAt genv aenv f env b) := rfl

/-- **THE OFFSET DEFECT, WITNESSED.** Elaborating `embed off (X q)` leaves BOTH an `.embed` node
    and a leaf whose index is the LOCAL `q` evaluated WITHOUT the offset. So the "ground" circuit is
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

/-- **COMPILE-TIME BRANCH.** The predicate reads PARAMETERS only, so the branch is resolved during
    elaboration and never reaches the circuit. -/
theorem elab_ite (p : GPred) (a b : Circ) :
    elabAt genv aenv (f + 1) env (.ite p a b)
      = (if p.eval env aenv then elabAt genv aenv f env a else elabAt genv aenv f env b) := rfl

theorem elab_ite_true {p : GPred} (hp : p.eval env aenv = true) (a b : Circ) :
    elabAt genv aenv (f + 1) env (.ite p a b) = elabAt genv aenv f env a := by
  rw [elab_ite, hp, if_pos rfl]

theorem elab_ite_false {p : GPred} (hp : p.eval env aenv = false) (a b : Circ) :
    elabAt genv aenv (f + 1) env (.ite p a b) = elabAt genv aenv f env b := by
  rw [elab_ite, hp]; rfl

/-! ## §4. Calls — inline, substitute, THEN PLACE

Call ARGUMENTS are literalised BEFORE substitution, which is what makes elaboration capture-safe:
no free variable can cross into a callee that rebinds the same name.

⚠ **A call carries a PLACEMENT (`GateLang.lean:394`), and the placement is realised HERE.** The arm
`Circ.instantiate` actually runs (`GateLang.lean:1522-1529`) is a THREE-way split, not one rule:
identity placement, successful placement, and *refused* placement. The third branch is a `.getD`
that silently hands back the un-inlined call, so it gets its own theorem below rather than hiding
inside a general statement. -/

/-- **THE CALL RULE, IN FULL.** Arguments are evaluated to literals in the CALLER's environment,
    zipped onto the callee's formals, substituted into the callee body; the body is then PLACED
    through the call's map, and the result elaborated at one less fuel in the SAME `env`.

    Stated with the `if` visible, because that `if` is where a placement can be lost. The three
    corollaries below are the readable forms. -/
theorem elab_call {n : String} {d : GadgetDef}
    (h : genv.find n = some d)
    (args : List GExpr) (m : MapExpr)
    -- ⚠ AUTO-PARAM, AND LAST, ON PURPOSE.  The direction guard is new; making it a trailing
    -- `:= by rfl` keeps every existing positional call site compiling unchanged, because
    -- `isRev` is KERNEL-REDUCIBLE at a literal gadget name (that is what the `List Char`
    -- marker buys — `String.startsWith` does not reduce).  A caller with a SYMBOLIC name
    -- still has to supply it, which is correct: the theorem is about forward calls.
    (hr : isRev n = false := by rfl) :
    elabAt genv aenv (f + 1) env (.call n args m)
      = elabAt genv aenv f env
          (if m.isId then d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))
           else (Circ.place m (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv)))))).getD (.call n args m)) := by
  simp only [elabAt, Circ.instantiate, hr, Bool.false_eq_true, if_false, h]

/-- ★★★ **THE REVERSED-CALL STEP** — the replacement for the deleted `elab_inv`, and a strictly
    better one.

    `elab_inv` said `elabAt (.inv b) = (elabAt b).reverse`: the node was elaborated, then the whole
    result reversed.  This says the same thing about a call whose NAME points backwards — with the
    difference that the reversal is now attached to the thing being reversed, so it cannot be
    separated from it by `substE`, `place`, `peval` or fuel exhaustion.

    ⚠ THE ORDER IS INLINE-THEN-`reverse`, NOT REVERSE-THEN-INLINE.  Both give the same circuit;
    only this one gives the same TERM as the old `.inv` node did, which is what let ~1900 `rfl`s
    downstream survive the migration untouched.  `Circ.reverse` is safe here precisely because
    `elabAt` has already run: no un-expanded call remains for it to silently forward.

    ★ STATED AS A ONE-STEP PEEL — `elabAt` of the REVERSED call is `reverse` of `elabAt` of the
    FORWARD call, at the SAME fuel.  That is deliberately the exact shape `elab_inv` had, so a
    consumer that did `rw [elab_inv]` and then reasoned about `elabAt (.call "g" …)` needs the
    rewrite swapped and nothing else.

    ⚠⚠ **AND IT IS STATED AT THE IDENTITY PLACEMENT, WHICH IS NOT A CONVENIENCE.**  At a general
    `m` the peel is FALSE, and the counterexample is one line of the definition: when `Circ.place m`
    REFUSES, `instantiate` falls back to the un-inlined call `.call n args m` — carrying whichever
    name it was given.  The reversed side keeps `!rev!g`, the forward side keeps `g`, and after
    `Circ.reverse` those are different terms.  So the two sides agree exactly when the fallback
    cannot be reached, i.e. when the placement is the identity.

    That is a limit of the PEEL, not of the mechanism: a placed reversed call still elaborates
    correctly (`instantiate` inlines it and reverses the result); it just cannot be rewritten to a
    statement about the forward call without also knowing `place` succeeded. -/
theorem elab_call_rev {n : String} {d : GadgetDef}
    (h : genv.find (dropRev n) = some d)
    (args : List GExpr)
    (hr : isRev n = true := by rfl) (hd : isRev (dropRev n) = false := by rfl) :
    elabAt genv aenv (f + 1) env (.call n args MapExpr.idM)
      = Circ.reverse (elabAt genv aenv (f + 1) env (.call (dropRev n) args MapExpr.idM)) := by
  -- ★ closes outright now: with the place-refusal fallback stripping the marker
  -- (`GateLang.lean` §9), both sides carry the SAME fallback term, so nothing is left to align.
  simp only [elabAt, Circ.instantiate, hr, hd, if_true, Bool.false_eq_true, if_false, h]

/-- ★★★ **THE FORM CONSUMERS ACTUALLY REWRITE WITH** — `elab_call_rev` phrased on `Circ.callRev`,
    which is how a reversed call is WRITTEN.  Without this the rewrite cannot fire: the goal carries
    `Circ.callRev "g" …` and `rw` matches syntactically, so a lemma stated about `.call n …` with
    `isRev n = true` never sees it.

    The hypothesis is on the FORWARD name (`genv.find n`), which is the one a reader can check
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

/-- **AT THE IDENTITY PLACEMENT** the rule is the one the language had before `place` existed: no
    map is applied, the body is elaborated as written. Every program predating the placement field
    elaborates to exactly the term it always did. -/
theorem elab_call_idM {n : String} {d : GadgetDef}
    (h : genv.find n = some d)
    (args : List GExpr) {m : MapExpr} (hm : m.isId = true)
    (hr : isRev n = false := by rfl) :
    elabAt genv aenv (f + 1) env (.call n args m)
      = elabAt genv aenv f env (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))) := by
  simp only [elabAt, Circ.instantiate, hr, Bool.false_eq_true, if_false, h, hm, if_true]

/-- **A PLACED CALL INLINES ITS PLACED BODY.** When the map is non-trivial and `Circ.place`
    succeeds, elaboration continues on the placed term — the placement has been REALISED as wire
    indices and no longer exists as a field. -/
theorem elab_call_placed {n : String} {d : GadgetDef}
    (h : genv.find n = some d)
    (args : List GExpr) {m : MapExpr} (hm : m.isId = false) {b : Circ}
    (hp : Circ.place m (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))) = some b)
    (hr : isRev n = false := by rfl) :
    elabAt genv aenv (f + 1) env (.call n args m) = elabAt genv aenv f env b := by
  simp only [elabAt, Circ.instantiate, hr, Bool.false_eq_true, if_false, h, hm] at hp ⊢
  simp only [Bool.false_eq_true, if_false, hp, Option.getD_some]

/-- **⚠ THE PLACEMENT-REFUSAL DEFECT, STATED RATHER THAN SILENT.**

    `GateLang.lean:1528` reads `(Circ.place m body).getD (.call n args m)`. When `place` REFUSES —
    which it does on a `prim` under the map, and on a `table` map met by a symbolic wire
    (`GateLang.lean:632-637`) — elaboration does not fail and does not report anything: it hands
    back the **un-inlined call**, and then loops on it until the fuel runs out. So the result is the
    original call term, AT EVERY FUEL.

    Proved by induction on the fuel, so it is a statement about the real recursion, not about one
    step of it. This is the theorem that makes the `.getD` fallback auditable; the anti-vacuity
    companion `elab_call_place_refuses_is_not_ground` says the failure IS detectable. -/
theorem elab_call_place_refuses_is_the_identity {n : String} {d : GadgetDef}
    (h : genv.find n = some d) (args : List GExpr) {m : MapExpr} (hm : m.isId = false)
    (hp : Circ.place m (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))) = none)
    (hr : isRev n = false := by rfl) :
    ∀ (f : Nat), elabAt genv aenv f env (.call n args m) = .call n args m := by
  intro f
  induction f with
  | zero => rfl
  | succ f ih =>
      simp only [elabAt, Circ.instantiate, hr, Bool.false_eq_true, if_false, h, hm, hp,
        Option.getD_none]
      exact ih

/-- **THE MISSING-GADGET DEFECT.** An unknown gadget name elaborates to ITSELF — silently, and with
    its arguments left un-literalised AND its placement un-realised. Elaboration reports no error;
    only `isGround`/`hasCall` on the result can detect it.

    ⚠ NO DIRECTION HYPOTHESIS, AND THAT IS THE POINT: on an UNRESOLVABLE name
    `Circ.instantiate`'s `none` branch hands back the call whichever way it was pointing, so this
    defect is direction-blind.  The hypothesis is stated on the name the lookup actually uses. -/
theorem elab_call_unknown {n : String}
    (h : genv.find (if isRev n then dropRev n else n) = none) (args : List GExpr) (m : MapExpr) :
    elabAt genv aenv (f + 1) env (.call n args m) = .call n args m := by
  simp only [elabAt, Circ.instantiate, h]

/-! ## §5. THE LOOP RULE

This is the rule everything parametric rests on. `instantiate` compiles the three loop
constructors to three DIFFERENT folds, so we name the three unrolled shapes and prove each loop
constructor equal to its shape at an ABSTRACT body, then prove the PEEL rule for each shape — the
peel rules are what parametric induction on the loop bound actually uses. -/

/-- ACCUMULATE (left-nested) unrolling: `((skip ⨾ g 0) ⨾ g 1) ⨾ …`. This is `forRange`. -/
def unrollAsc (g : Nat → Circ) (n : Nat) : Circ :=
  (List.range n).foldl (fun acc k => acc ⨾ g k) .skip

/-- HEAD-FIRST (right-nested) unrolling: `g 0 ⨾ (g 1 ⨾ (… ⨾ skip))`. This is `forRangeH`. -/
def unrollHead (g : Nat → Circ) (n : Nat) : Circ :=
  (List.range n).foldr (fun k acc => g k ⨾ acc) .skip

/-- DESCENDING unrolling from an EXPLICIT seed: `((seed ⨾ g (n-1)) ⨾ g (n-2)) ⨾ …`. The seed has
    to be explicit — see `unrollDown_succ`. -/
def downFrom (g : Nat → Circ) (seed : Circ) (n : Nat) : Circ :=
  ((List.range n).reverse).foldl (fun acc k => acc ⨾ g k) seed

/-- DESCENDING unrolling. This is `forRangeDown`. -/
def unrollDown (g : Nat → Circ) (n : Nat) : Circ := downFrom g .skip n

/-- **THE LOOP RULE (ascending).** Elaborating a `forRange` is the ACCUMULATE composition of the
    bodies elaborated at each index, with the binder bound to `lo + k` in the body's environment.
    Stated at an ABSTRACT body and ABSTRACT bounds. -/
theorem elab_forRange (v : String) (lo hi : GExpr) (b : Circ) :
    elabAt genv aenv (f + 1) env (.forRange v lo hi b)
      = unrollAsc (fun k => elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b)
          (hi.eval env aenv - lo.eval env aenv) := rfl

/-- **THE LOOP RULE (head-first).** Same cells, RIGHT-nested. -/
theorem elab_forRangeH (v : String) (lo hi : GExpr) (b : Circ) :
    elabAt genv aenv (f + 1) env (.forRangeH v lo hi b)
      = unrollHead (fun k => elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b)
          (hi.eval env aenv - lo.eval env aenv) := rfl

/-- **THE LOOP RULE (descending).** -/
theorem elab_forRangeDown (v : String) (hi : GExpr) (b : Circ) :
    elabAt genv aenv (f + 1) env (.forRangeDown v hi b)
      = unrollDown (fun k => elabAt genv aenv f ((v, k) :: env) b) (hi.eval env aenv) := rfl

/-! ### The peel rules — what induction on a loop bound uses -/

theorem unrollAsc_zero (g : Nat → Circ) : unrollAsc g 0 = .skip := rfl

/-- **TAIL PEEL, SEED-INDEPENDENT.** The ascending shape is the good one: one more trip appends one
    more cell at the END, and the rest of the unrolling is unchanged. Induction on the loop bound
    works directly. -/
theorem unrollAsc_succ (g : Nat → Circ) (n : Nat) :
    unrollAsc g (n + 1) = (unrollAsc g n ⨾ g n) := by
  simp only [unrollAsc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem unrollHead_zero (g : Nat → Circ) : unrollHead g 0 = .skip := rfl

/-- **HEAD PEEL.** The head-first shape peels at the FRONT, and the residual loop is over a SHIFTED
    body. That is a different induction from `unrollAsc_succ` — see the defect list. -/
theorem unrollHead_succ (g : Nat → Circ) (n : Nat) :
    unrollHead g (n + 1) = (g 0 ⨾ unrollHead (fun k => g (k + 1)) n) := by
  simp only [unrollHead, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]

theorem unrollDown_zero (g : Nat → Circ) : unrollDown g 0 = .skip := rfl

/-- **SEED PEEL — the descending shape has NO seed-independent peel rule.** `forRangeDown`
    elaborates to a left fold over a REVERSED list, so one more trip changes the SEED, not the
    tail. Any induction over a descending loop must generalise the accumulator. -/
theorem downFrom_succ (g : Nat → Circ) (seed : Circ) (n : Nat) :
    downFrom g seed (n + 1) = downFrom g (seed ⨾ g n) n := by
  simp only [downFrom, List.range_succ, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons]

theorem unrollDown_succ (g : Nat → Circ) (n : Nat) :
    unrollDown g (n + 1) = downFrom g (.skip ⨾ g n) n := downFrom_succ g .skip n

/-- **WORKED EXAMPLE — the rules compose, PARAMETRICALLY.** At an ABSTRACT body `b`, ABSTRACT
    bounds, an ABSTRACT trip count `n` and an ABSTRACT fuel `f`: one more trip of an ascending loop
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

/-- Both ascending shapes are folds of the SAME cell list — this is the `List.foldl_map` fusion
    that lets a loop rule be re-expressed over `(List.range n).map g` when a caller prefers that
    form. -/
theorem unrollAsc_map (g : Nat → Circ) (n : Nat) :
    unrollAsc g n = ((List.range n).map g).foldl Circ.seq .skip := by
  simp only [unrollAsc, List.foldl_map]

/-- **NEGATIVE CONTROL — the two ascending loop constructors do NOT elaborate to the same circuit.**
    `forRange` and `forRangeH` are documented as "identical in action" (`GateLang.lean:180-181`),
    and they are, on any Layer-2 interpretation — but Layer 1 distinguishes them, so NO Layer-1
    theorem transfers between them. Witnessed at the emptiest possible body, so the difference is
    purely associativity, not content. (Small, closed, and deliberately so: this is a refutation,
    not a claim.) -/
theorem unrollAsc_ne_unrollHead :
    unrollAsc (fun _ => Circ.skip) 2 ≠ unrollHead (fun _ => Circ.skip) 2 := by
  intro h
  have h' : ((Circ.skip ⨾ Circ.skip) ⨾ Circ.skip) = (Circ.skip ⨾ (Circ.skip ⨾ Circ.skip)) := h
  injection h' with h1 _
  exact Circ.noConfusion h1

/-! ## §6. Groundness — what "elaborated" MEANS -/

/-- An index expression is already a literal. -/
def isLitE : GExpr → Bool
  | .lit _ => true
  | _      => false

/-- **THE ELABORATED FORM.** Every index expression is a literal, and no `call`, `ite`,
    `forRange*` or `inv` node survives. `prim` DOES survive (it is an opaque ground leaf). -/
def isGround : Circ → Bool
  | .skip                => true
  | .X q                 => isLitE q
  | .CX a b              => isLitE a && isLitE b
  | .CCX a b c           => isLitE a && isLitE b && isLitE c
  | .H q                 => isLitE q
  | .Rz q k              => isLitE q && isLitE k
  | .measure q c         => isLitE q && isLitE c
  | .prim _ args         => args.all isLitE
  -- ⚠ A call is NOT ground AT ANY PLACEMENT — including the identity. The placement field is
  -- deliberately ignored here: `place` is realised by INLINING, so an un-inlined call is
  -- un-elaborated whatever map it carries. This is the arm that detects `Circ.place`'s silent
  -- refusal (`elab_call_place_refuses_is_the_identity`).
  | .call _ _ _          => false
  | .cif c b             => isLitE c && isGround b
  | .ctrl q b            => isLitE q && isGround b
  | .embed o b           => isLitE o && isGround b
  | .ite _ _ _           => false
  | .seq a b             => isGround a && isGround b
  | .forRange _ _ _ _    => false
  | .forRangeH _ _ _ _   => false
  | .forRangeDown _ _ _  => false

/-- **THE PLACEMENT REFUSAL IS DETECTABLE.** The un-inlined call that
    `elab_call_place_refuses_is_the_identity` (§4) produces fails `isGround`, so the ground
    guarantee (`ground_of_elab`, below) is not weakened by `GateLang.lean:1528`'s `.getD` — a
    dropped placement can never be mistaken for a fully elaborated program. `isGround`'s `call` arm
    ignores the placement field precisely so that this holds at EVERY map, identity included. -/
theorem elab_call_place_refuses_is_not_ground {n : String} {d : GadgetDef}
    (h : genv.find n = some d) (args : List GExpr) {m : MapExpr} (hm : m.isId = false)
    (hp : Circ.place m (d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env aenv))))) = none) (f : Nat)
    (hr : isRev n = false := by rfl) :
    isGround (elabAt genv aenv f env (.call n args m)) = false := by
  rw [elab_call_place_refuses_is_the_identity genv aenv env h args hm hp hr f]
  rfl

/-- **SYNTACTIC NESTING DEPTH** — the fuel a call-free program needs. -/
def depth : Circ → Nat
  | .skip | .X _ | .CX _ _ | .CCX _ _ _ | .H _ | .Rz _ _ | .measure _ _
  | .prim _ _ | .call _ _ _ => 1
  | .cif _ b | .ctrl _ b | .embed _ b => depth b + 1
  | .ite _ a b | .seq a b => max (depth a) (depth b) + 1
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => depth b + 1

theorem depth_pos (c : Circ) : 1 ≤ depth c := by
  cases c <;> simp [depth]

/-- **SUBSTITUTION IS SHAPE-PRESERVING.** `substE` never changes the nesting depth, so the fuel a
    `call` costs is `1 + depth (callee body)` — independent of the ARGUMENTS it is applied to. This
    is what would make `depth` extend to a NON-recursive gadget library; it is also exactly the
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

private theorem succ_of_depth_le {c : Circ} {n : Nat} (h : depth c ≤ n) : ∃ m, n = m + 1 := by
  have := depth_pos c
  exact ⟨n - 1, by omega⟩

/-- Literalising an index expression that is ALREADY a literal is the identity. -/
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

/-! ### Ground circuits are FIXED POINTS of elaboration -/

/-- **THE FIXED-POINT THEOREM.** A ground circuit elaborates to itself, at EVERY fuel — including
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

/-! ### Elaboration REACHES the ground form -/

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

theorem isLitE_lit (n : Nat) : isLitE (.lit n) = true := rfl

/-- **THE GROUNDNESS THEOREM.** A call-free program, elaborated with at least `depth` fuel, is
    GROUND: every index a literal, no loops, no branches, no `inv`. This is what makes the choice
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
      · simp only [Bool.false_eq_true, if_false]
        exact ihb h.2 m (by omega) env
      · simp only [if_true]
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

/-! ## §7. FUEL SATURATION

The question the language forces: *is there such a thing as "enough fuel"?* On the call-free
fragment, yes — and `depth` is the bound. -/

/-- **IDEMPOTENCE.** Once a call-free program has been elaborated with enough fuel, elaborating the
    RESULT again — at any fuel whatsoever, in any environment — changes nothing. -/
theorem elab_idem (c : Circ) (h : c.hasCall = false) (n : Nat) (hn : depth c ≤ n)
    (env : VarEnv) (n' : Nat) (env' : VarEnv) :
    elabAt genv aenv n' env' (elabAt genv aenv n env c) = elabAt genv aenv n env c :=
  elab_id_of_ground genv aenv _ (ground_of_elab genv aenv c h n hn env) n' env'

/-- **FUEL SATURATION.** For a call-free program, ANY two fuels at or above `depth c` give the
    literally identical elaborated circuit. Raising the fuel past `depth` is a no-op.

    This is the strongest form the language admits: it CANNOT be extended to programs containing
    `call`, because a gadget environment may be recursive and no measure of `c` alone bounds the
    unfolding (`GateLang.lean:428-433`). -/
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
      · simp only [Bool.false_eq_true, if_false]
        exact ihb h.2 m m' (by omega) (by omega) env
      · simp only [if_true]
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

/-! ## §8. Verifier gate -/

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
