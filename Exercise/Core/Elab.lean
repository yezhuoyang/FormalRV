/-
  Exercise.Core.Elab — THE ELABORATOR: surface ⟶ the EXISTING `Circ`, and the WELL-FORMEDNESS
  CHECKER that reports what it could not discharge.
  ═══════════════════════════════════════════════════════════════════════════════════════════════
  NO NEW SEMANTICS.  The only output type is `FormalRV.Shor.Program.GateLang.Circ`; the proof path
  stays `Circ --instantiate--> Circ --toBaseCom--> BaseCom --c_eval-->`.  Everything here is either
  a TRANSFORMATION (result `Circ` / `SCirc`) or a STATIC ANALYSIS (result `Bool` / `List _`), which
  is exactly what `scripts/check_semantics_rails.py` permits.

  TWO PASSES.
    1. `inline` : SCirc ⟶ SCirc.  Resolves gadget calls, APPLIES THE WIRE MAPS, α-renames the
       callee's loop binders, substitutes parameters, and COLLECTS OBLIGATIONS.  Output is
       call-free and its wire indices are global.
    2. `elabCore` : call-free SCirc ⟶ Circ.  Structural; resolves classical slot names.

  ⚠ WHY `Circ.substE` IS NOT THE FUNCTION THAT APPLIES A WIRE MAP (task item 3).
  `Circ.substE` (GateLang.lean:396) is SLOT-BLIND: it rewrites EVERY `GExpr` field of every node
  with the same substitution.  A wire map must touch WIRE fields only.  Concretely, remapping
  `Rz q k` by `shift(5)` with a slot-blind traversal gives `Rz 5 8` instead of `Rz 5 3` (the
  rotation index is not a wire), and `for i < 2` becomes `for i < 5+2` (a loop bound is not a
  wire).  `Exercise/Core/Smoke.lean` pins both as theorems rather than asserting them here.
  What IS reused, verbatim, is the function `Circ.substE` is built from: `GExpr.subst` performs
  BOTH the parameter substitution and the map application (`MapExpr.apply` on a `gen` map is
  literally `e.subst [(#i, wire)]`).  The surface AST is what makes this possible: it keeps wire
  slots and parameter slots in different fields (`gate (Rz k) q`), which `Circ` does not.

  ⚠ WHICH SUBSTITUTION DISCIPLINE.  The repo records that `Circ.expand` is NOT capture-safe while
  `Circ.instantiate` LITERALISES its arguments (evaluating them to `.lit`) to buy safety.  Neither
  fits: this elaborator must keep everything SYMBOLIC (widths and maps are `n/2`, `n-1-i`), so it
  cannot literalise, and it must be capture-safe, so it cannot be `expand`.  The third discipline
  used here is α-RENAMING BY INLINE DEPTH: at depth `d` a callee's binder `i` becomes `i@d`.
  `@` cannot occur in a surface identifier (`Exercise/Parser.lean:128`) and the substitution in
  force at depth `d` has a range built at depth `d-1`, so `i@d` cannot appear in it — capture is
  impossible, and at depth 0 (the top-level program) no renaming happens at all.

  ⚠ CLASSICAL SLOTS.  `measure q -> s` binds the NAME `s`; the elaborator chooses the slot INDEX,
  and it chooses the measured wire itself.  That makes `Circ.classicalOK` — "every `measure q c`
  stores into the slot named by its own wire", the invariant GateLang.lean:702 says EVERY
  measurement site in the shipped library violated — true BY CONSTRUCTION.  `elabCore_classicalOK`
  proves it for every surface program.  It also removes the three-rail `.embed` slot divergence
  ([[embed-slot-convention-splits-three-rails]]): with no `.embed` in the output there is no offset
  left for `runAt`, `toBaseCom` and `flatC` to disagree about.
-/
import Exercise.Core.Syntax

namespace Exercise.Core

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §1. Failures, reported as DATA -/

/-- What can go wrong.  Every one of these is RETURNED, never thrown: a checker that crashes is a
    checker that gets commented out. -/
inductive ElabErr where
  /-- Inlining exceeded its fuel — LOUD, unlike `Circ.instantiate`, which returns the term
      unchanged at fuel 0 and so reports success for an unfinished job. -/
  | outOfFuel (site : String)
  | unknownGadget (name : String)
  | unknownMap (name : String)
  | mapArity (name : String) (expected got : Nat)
  | gadgetArity (name : String) (expected got : Nat)
  /-- A `table` map met a wire expression that is not closed, so the entry cannot be selected. -/
  | tableNeedsClosedWire (gadget : String) (wire : String)
  /-- A classical name was used by `when` without a `measure` binding it. -/
  | unboundSlot (name : String)
  /-- ★ A `measure`/`when` named a classical slot the enclosing DECLARATION does not provide.
      This is what makes the classical width DECLARED rather than INFERRED: the body is checked
      against `SGadgetDef.cwidth`, instead of the width being read back off the body.
      ATTRIBUTABLE (`Core/WF.lean:22`): carries the gadget, the offending slot, the declared width
      and the slots that width does provide. -/
  | slotUndeclared (gadget : String) (slot : String) (cwidth : Nat) (provides : List String)
  /-- Pass 2 met a `callG` — only possible if pass 1 was skipped. -/
  | callSurvived (name : String)
  /-- `inv g` where `g`'s inlined body is not reversible (`Rz`, `measure`).  ENFORCED, not
      advisory: `Circ.reverseOk` is advisory and the repo records advisory guards being ignored. -/
  | notReversible (gadget : String)
  /-- A `table` map could not be COMPOSED through an enclosing map — the same closedness
      failure `tableNeedsClosedWire` reports at a leaf, raised at a call site instead.

      ⚠ THIS IS NOT THE OLD `heldNeedsIdentityMap`.  That error said an opaque call admits ONLY the
      identity placement, and it is DELETED: `Circ.call` now carries a `MapExpr` field, so an
      un-expanded call is placed by composing maps and needs no body to substitute into.  What
      survives is strictly narrower and is not about opacity at all — a `table` map has no value at
      a symbolic index, exactly as at a leaf wire. -/
  | mapNotComposable (gadget : String) (outer inner : String)
deriving Repr, DecidableEq

/-- Render. -/
def ElabErr.pretty : ElabErr → String
  | .outOfFuel s => "out of fuel at " ++ s
  | .unknownGadget n => "unknown gadget `" ++ n ++ "`"
  | .unknownMap n => "unknown map `" ++ n ++ "`"
  | .mapArity n e g => "map `" ++ n ++ "` expects " ++ toString e ++ " argument(s), got " ++ toString g
  | .gadgetArity n e g => "gadget `" ++ n ++ "` expects " ++ toString e ++ " parameter(s), got " ++ toString g
  | .tableNeedsClosedWire g w => "gadget `" ++ g ++ "`: a table map needs a closed wire, got " ++ w
  | .unboundSlot s => "`when " ++ s ++ "` has no `measure` binding it"
  | .slotUndeclared g s k prov =>
      "gadget `" ++ g ++ "`: slot `" ++ s ++ "` is not declared — `c:" ++ toString k ++
      "` provides " ++ (if prov.isEmpty then "no slots" else String.intercalate ", " prov)
  | .callSurvived n => "un-inlined call to `" ++ n ++ "` reached the Circ elaborator"
  | .notReversible g => "inv of `" ++ g ++ "`: its body is not reversible (Rz / measure)"
  | .mapNotComposable g o i =>
      "gadget `" ++ g ++ "`: the placement (" ++ i ++ ") cannot be composed through (" ++ o ++
      ") — a table map has no entry at a symbolic index"

/-! ## §2. Obligations — what the checker could NOT discharge

Silently assuming injectivity would reintroduce exactly the defect the design exists to catch, so
every condition the checker cannot settle syntactically is RETURNED as a value, and every value
carries the `Prop` it stands for (`Obligation.holds`).  A discharged obligation is not deleted
either — `CheckReport.discharged` keeps it with the reason. -/

/-- A residual well-formedness condition. -/
inductive Obligation where
  /-- `m` is injective on `[0, w)` — the wire-DISJOINTNESS condition that is unstatable today. -/
  | injective (gadget : String) (w : GExpr) (m : MapExpr)
  /-- `m` maps `[0, w)` inside the caller's `[0, outer)`. -/
  | fits (gadget : String) (w : GExpr) (m : MapExpr) (outer : GExpr)
  /-- A gadget body mentioned a local wire that is not visibly `< w`.  `binders` lists the loop
      binders in scope, OUTERMOST FIRST, with their bounds. -/
  | localWire (gadget : String) (binders : List (String × GExpr)) (wire : GExpr) (w : GExpr)
deriving Repr, DecidableEq

/-- `∀ x₀ < n₀, ∀ x₁ < n₁, …, wire < w` — the meaning of a `localWire` obligation under its
    binders.  Written out rather than hand-waved: an obligation whose statement is not a `Prop`
    cannot be discharged by anyone later. -/
def inRangeProp (aenv : ArrEnv) : VarEnv → List (String × GExpr) → GExpr → GExpr → Prop
  | env, [],           wire, w => wire.eval env aenv < w.eval env aenv
  | env, (v, n) :: bs, wire, w =>
      ∀ x, x < n.eval env aenv → inRangeProp aenv ((v, x) :: env) bs wire w

/-- **What an obligation MEANS.**  `Obligation.holds` is the proof a residual obligation asks for. -/
def Obligation.holds (env : VarEnv) (aenv : ArrEnv) : Obligation → Prop
  | .injective _ w m =>
      ∀ i j, i < w.eval env aenv → j < w.eval env aenv →
        m.evalAt env aenv i = m.evalAt env aenv j → i = j
  | .fits _ w m outer =>
      ∀ i, i < w.eval env aenv → m.evalAt env aenv i < outer.eval env aenv
  | .localWire _ bs wire w => inRangeProp aenv env bs wire w

/-- Render an obligation for the report. -/
def Obligation.pretty : Obligation → String
  | .injective g w m =>
      "INJECTIVE  " ++ g ++ "[" ++ w.pretty ++ "] @ (" ++ m.pretty ++ ")"
  | .fits g w m outer =>
      "FITS       " ++ g ++ "[" ++ w.pretty ++ "] @ (" ++ m.pretty ++ ") ⊆ [0," ++ outer.pretty ++ ")"
  | .localWire g bs wire w =>
      "LOCALWIRE  " ++ g ++ ": " ++ wire.pretty ++ " < " ++ w.pretty ++
        (if bs.isEmpty then "" else
          "  [" ++ String.intercalate ", " (bs.map (fun p => p.1 ++ "<" ++ p.2.pretty)) ++ "]")

/-! ## §3. The syntactic discharges

Only two shapes are discharged, and both are PROVED sound in `§7`: a `gen` map whose `affineOf`
coefficient is a nonzero literal (identity, `shift`, `interleave`, any `c·i + k` with `c ≥ 1`), and
a `table` of pairwise-distinct closed entries.  Everything else becomes a residual obligation —
including `pair(i, n-1-i)`, which really is injective, but only under the loop bound, exactly as
LANGUAGE.md §3 says. -/

/-- The first `w` entries of a table, as values, if they are all closed. -/
def tableVals (es : List GExpr) (w : Nat) : Option (List Nat) :=
  if es.length < w then none
  else ((es.take w).map (fun e => if closedE e then some (e.eval [] []) else none)).foldr
    (fun o acc => match o, acc with
      | some v, some vs => some (v :: vs)
      | _, _ => none) (some [])

/-- **Discharge injectivity syntactically**, or fail (⟹ residual obligation).  Never claims a
    non-injective map is injective: both branches are proved in §7. -/
def injectiveDischarge (w : GExpr) : MapExpr → Option String
  | .gen e =>
      match affineOf e with
      | some (c, _) => if c != 0 then some ("affine, coefficient " ++ toString c ++ " ≥ 1") else none
      | none        => none
  | .table es =>
      match litWidth w with
      | none   => none
      | some n =>
          match tableVals es n with
          | none    => none
          | some vs => if vs.eraseDups.length == vs.length then some "table, entries distinct"
                       else none

/-- **Discharge the image bound syntactically**, or fail. -/
def fitsDischarge (w : GExpr) (m : MapExpr) (outer : GExpr) : Option String :=
  match litWidth w, litWidth outer with
  | some n, some o =>
      match m with
      | .gen e =>
          match affineOf e with
          | some (c, k) =>
              if closedE k && ltB (c * (n - 1) + k.eval [] []) o && ltB 0 n then
                some ("affine image max " ++ toString (c * (n - 1) + k.eval [] []) ++ " < " ++ toString o)
              else none
          | none => none
      | .table es =>
          match tableVals es n with
          | none    => none
          | some vs => if vs.all (fun v => ltB v o) then some "table entries all in range" else none
  | _, _ => none

/-! ## §4. The elaboration context -/

/-- What the inliner carries.  `maps` is a STACK, innermost first: a gadget three levels deep has
    its local wire pushed through three maps in order, and composing them eagerly is unnecessary —
    `MapExpr.apply` folds the stack at each leaf. -/
structure Ctx where
  genv    : SGadgetEnv
  menv    : SMapEnv
  /-- The gadget being elaborated (`""` at top level) — for error and obligation reporting. -/
  gname   : String
  /-- Wire maps in force, INNERMOST FIRST. -/
  maps    : List MapExpr
  /-- Parameter substitution in force (callee parameters, and renamed loop binders). -/
  sub     : List (String × GExpr)
  /-- The width of the gadget being elaborated. -/
  width   : GExpr
  /-- ★ The DECLARED CLASSICAL WIDTH of the gadget being elaborated.
      `none` = UNDECLARED, and then slots are not checked — that is the back-compatible default for
      a top-level program (`Ctx.top`), whose declaration is supplied by the caller of `elabCirc`.
      `some e` = declared: a `measure`/`when` may name only `declaredSlots` of it.
      ⚠ A gadget ALWAYS carries `some`, because `SGadgetDef.cwidth` is a defaulted field — so
      "declared" is the rule inside gadgets and "undeclared" is only reachable at the top. -/
  cwidth  : Option GExpr
  /-- Loop binders of the CURRENT gadget, OUTERMOST FIRST, with bounds. -/
  binders : List (String × GExpr)
  /-- Inline depth — the α-renaming suffix. -/
  depth   : Nat

/-- The α-renaming suffix for inline depth `d`: `d` copies of `@`, so a callee's `i` becomes
    `i@` at depth 1 and `i@@` at depth 2.

    ⚠ NOT `toString d`: `Nat.repr` does not reduce under `rfl`, and `Core/Smoke.lean` closes every
    expected-circuit theorem by `rfl`.  Structural recursion on `Nat` does reduce.  `@` cannot
    occur in a surface identifier, so `i@…` is unforgeable, and distinct depths give distinct
    suffixes — which is all the capture argument needs. -/
def depthTag : Nat → String
  | 0     => ""
  | n + 1 => depthTag n ++ depthSep

/-- The initial context for a top-level program of width `w`, and optionally a declared classical
    width `cw`.  ⚠ `cw := none` leaves the top level UNCHECKED — pass `some k` to bring the
    program's own records under the declaration discipline (the five programs do; see
    `Core/Programs3.lean` §12). -/
def Ctx.top (genv : SGadgetEnv) (menv : SMapEnv) (w : GExpr) (cw : Option GExpr := none) : Ctx :=
  { genv := genv, menv := menv, gname := "", maps := [], sub := [], width := w,
    cwidth := cw, binders := [], depth := 0 }

/-- ★ THE DECLARATION CHECK.  `none` means "this slot is allowed here"; `some e` is the
    attributable refusal.  An UNDECLARED context (top level) admits everything; a declared one
    admits exactly `declaredSlots`.  A SYMBOLIC `cwidth` is not refused — it is simply not decided
    here, the same conservative stance `Ctx.localOK` takes on a symbolic wire bound. -/
def Ctx.slotErr (ctx : Ctx) (s : String) : Option ElabErr :=
  match ctx.cwidth with
  | none   => none
  | some e =>
      match litWidth e with
      | none   => none
      | some k =>
          if (declaredSlots k).contains s then none
          else some (.slotUndeclared ctx.gname s k (declaredSlots k))

/-- Push a local wire through the whole map stack.  `GExpr.subst` does all the work. -/
def Ctx.wireOf (ctx : Ctx) (q : GExpr) : Except ElabErr GExpr :=
  let ql := q.subst ctx.sub
  match ctx.maps.foldlM (fun acc m => m.apply acc) ql with
  | some r => .ok r
  | none   => .error (.tableNeedsClosedWire ctx.gname ql.pretty)

/-- Is a LOCAL wire visibly inside `[0, width)`?  Two shapes: a literal below a literal width, and
    a bare loop binder whose bound IS the width.  Anything else becomes an obligation. -/
def Ctx.localOK (ctx : Ctx) (ql : GExpr) : Bool :=
  match ql with
  | .lit k => match litWidth ctx.width with
              | some w => ltB k w
              | none   => false
  | .var v => match ctx.binders.find? (fun p => p.1 == v) with
              | some p => p.2 == ctx.width
              | none   => false
  | _      => false

/-- The `localWire` obligations a leaf wire raises (none when discharged). -/
def Ctx.localObs (ctx : Ctx) (q : GExpr) : List Obligation :=
  let ql := q.subst ctx.sub
  if ctx.localOK ql then [] else [.localWire ctx.gname ctx.binders ql ctx.width]

/-- Resolve a map USE to a map BODY in the caller's wire space. -/
def resolveMap (ctx : Ctx) : SMap → Except ElabErr MapExpr
  | .inline m => .ok (m.subst ctx.sub)
  | .named nm args =>
      match ctx.menv.find nm with
      | none => .error (.unknownMap nm)
      | some d =>
          if d.params.length != args.length then
            .error (.mapArity nm d.params.length args.length)
          else
            .ok (d.body.subst (d.params.zip (args.map (fun e => e.subst ctx.sub))))

/-- **Fold the ambient map stack onto a call-site map.**  `maps` is INNERMOST FIRST, so `m1` is
    applied to a callee wire before `m2`, and composing outward reproduces exactly what
    `Ctx.wireOf` does to a leaf wire (`maps.foldlM (fun acc m => m.apply acc)`).

    ★ THIS IS WHAT REPLACES THE IDENTITY RESTRICTION.  Before `Circ.call` carried a placement, a
    HELD call could only be emitted when this whole stack and the site's own map were the identity,
    because there was nowhere to record anything else.  Now the composite rides on the node. -/
def composeStack : List MapExpr → MapExpr → Option MapExpr
  | [],      m => some m
  | o :: os, m => match o.comp m with
                  | some m' => composeStack os m'
                  | none    => none

/-- The obligations a call site raises, with the discharged ones kept and labelled. -/
def callObligations (g : String) (w : GExpr) (m : MapExpr) (outer : GExpr) :
    List Obligation × List (Obligation × String) :=
  let oi : Obligation := .injective g w m
  let of : Obligation := .fits g w m outer
  let ri := match injectiveDischarge w m with
            | some why => (([] : List Obligation), [(oi, why)])
            | none     => ([oi], ([] : List (Obligation × String)))
  let rf := match fitsDischarge w m outer with
            | some why => (([] : List Obligation), [(of, why)])
            | none     => ([of], ([] : List (Obligation × String)))
  (ri.1 ++ rf.1, ri.2 ++ rf.2)

/-! ## §5. PASS 1 — inline calls, apply the maps, collect obligations

⚠ FUEL DECREASES ON EVERY RECURSIVE CALL, so this is STRUCTURAL recursion on `Nat` (the same
shape as `Circ.instantiate`).  That is not a stylistic choice: a well-founded definition does not
reduce definitionally, and every smoke test in `Smoke.lean` is closed by `rfl`. -/

/-- The result of pass 1: a call-free surface term, residual obligations, discharged obligations. -/
structure InlineOut where
  circ       : SCirc
  residual   : List Obligation
  discharged : List (Obligation × String)
deriving Repr

/-- Append two pass-1 results. -/
def InlineOut.seqWith (a b : InlineOut) (f : SCirc → SCirc → SCirc) : InlineOut :=
  { circ := f a.circ b.circ, residual := a.residual ++ b.residual,
    discharged := a.discharged ++ b.discharged }

/-- **Pass 1.**  Resolves every `callG`, applies the wire maps, α-renames callee binders, and
    collects the obligations.  Output is call-free with global wire indices. -/
def inlineS (ctx : Ctx) : Nat → SCirc → Except ElabErr InlineOut
  | 0, _ => .error (.outOfFuel "inlineS")
  | fuel + 1, c =>
    match c with
    | .skip => .ok ⟨.skip, [], []⟩
    | .seq a b => do
        let ra ← inlineS ctx fuel a
        let rb ← inlineS ctx fuel b
        .ok (ra.seqWith rb .seq)
    | .gate g q => do
        let q' ← ctx.wireOf q
        .ok ⟨.gate (g.subst ctx.sub) q', ctx.localObs q, []⟩
    | .ctrl cq b => do
        let cq' ← ctx.wireOf cq
        let rb ← inlineS ctx fuel b
        .ok ⟨.ctrl cq' rb.circ, ctx.localObs cq ++ rb.residual, rb.discharged⟩
    -- ★★ THE CLASSICAL NAME IS α-RENAMED BY INLINE DEPTH, exactly as a loop binder is (`:360`).
    --
    -- ⚠ WITHOUT THIS A CALLEE'S SLOT CAPTURES A CALLER'S LIVE SLOT, and nothing downstream
    -- catches it.  With `innerMz`'s body `mz 9`, the caller
    --   `measure 0 -> #m ⨟ innerMz[] ⨟ when #m: X 1`
    -- elaborated to `… ⨟ cif 9 (X 1)` — the read landed on the CALLEE's wire 9, not the caller's
    -- wire 0 — because `elabCore`'s slot table is keyed by the bare name and `find?` returns the
    -- INNERMOST binding.  `Circ.classicalOK` is `true` on the captured term, so the existing
    -- invariant does not see it.  `Core/Smoke.lean`'s `classical_name_capture_is_fixed` is the
    -- compiled witness, with the un-tagged spelling kept beside it as the negative control.
    --
    -- ★ SIBLINGS NEED NO TAG OF THEIR OWN.  Two calls at the SAME depth share a suffix, and that
    -- is sound: `elabCore` threads `slots` left-to-right through `seq` and conses, so a later
    -- sibling's `measure` shadows an earlier one only AFTER the earlier one's `when` has already
    -- resolved.  The hazard is strictly caller-vs-callee, which is a DEPTH difference.
    --
    -- ★★ AND THE SLOT MUST BE ONE THE DECLARATION PROVIDES.  This is the half that makes the
    -- classical width DECLARED rather than INFERRED: `Ctx.slotErr` checks the name against
    -- `SGadgetDef.cwidth`, so a gadget declaring `c:1` cannot reach `s[1]`.  Refusing here rather
    -- than after the fact is the point — a census taken over the body can only ever report what
    -- the body did, never that it exceeded what it was entitled to.
    | .measure q s => do
        let q' ← ctx.wireOf q
        match ctx.slotErr s with
        | some e => .error e
        | none   => .ok ⟨.measure q' (s ++ depthTag ctx.depth), ctx.localObs q, []⟩
    | .when_ s b => do
        let rb ← inlineS ctx fuel b
        match ctx.slotErr s with
        | some e => .error e
        | none   => .ok ⟨.when_ (s ++ depthTag ctx.depth) rb.circ, rb.residual, rb.discharged⟩
    -- ⚠ FIX 2 — THE COMPILE-TIME `if` IS ACTUALLY RESOLVED.  The predicate is evaluated against
    -- the parameter substitution in force; if that makes it closed, ONLY the taken branch is
    -- elaborated and the untaken one contributes neither circuit nor obligations (it is not part
    -- of the program).  If it does not — the predicate still mentions an unresolved parameter, e.g.
    -- a loop binder — the `ite` is KEPT and NO branch is guessed.  `SPred.decide?_eval` proves the
    -- branch named is the branch taken at every instantiation.
    | .ite p a b =>
        let p' := p.subst ctx.sub
        match p'.decide? with
        | some true  => inlineS ctx fuel a
        | some false => inlineS ctx fuel b
        | none => do
            let ra ← inlineS ctx fuel a
            let rb ← inlineS ctx fuel b
            .ok (ra.seqWith rb (fun x y => .ite p' x y))
    -- FIX 1 — BOTH bounds carried through.  ⚠ `binders` records only the UPPER bound: it is read by
    -- `Ctx.localOK` and by `inRangeProp`, whose meaning is `∀ x < hi`.  On a loop that really runs
    -- `lo ≤ x < hi` that is a STRONGER demand than the program needs, so an obligation left
    -- residual here is conservative and an obligation discharged here is still sound.  Recording
    -- `lo` too would need a third field on `Ctx.binders`, which `Core/WF.lean` also reads.
    | .for_ v lo hi b => do
        let lo' := lo.subst ctx.sub
        let hi' := hi.subst ctx.sub
        let v' := v ++ depthTag ctx.depth
        let ctx' : Ctx :=
          { ctx with sub := (v, .var v') :: ctx.sub.filter (fun p => p.1 != v),
                     binders := ctx.binders ++ [(v', hi')] }
        let rb ← inlineS ctx' fuel b
        .ok ⟨.for_ v' lo' hi' rb.circ, rb.residual, rb.discharged⟩
    | .callG g args m => do
        -- Markers are stripped OUTERMOST FIRST: `revC` wraps `!rev!` around whatever is there.
        let g1 := match SCirc.stripRev g with | some g0 => g0 | none => g
        let wantRev := (SCirc.stripRev g).isSome
        let gname := match SCirc.stripHold g1 with | some g0 => g0 | none => g1
        let wantHold := (SCirc.stripHold g1).isSome
        match ctx.genv.find gname with
        | none => .error (.unknownGadget gname)
        | some d =>
            if d.params.length != args.length then
              .error (.gadgetArity gname d.params.length args.length)
            else
              let args' := args.map (fun e => e.subst ctx.sub)
              let σ' := d.params.zip args'
              let w := d.width.subst σ'
              do
                let mres ← resolveMap ctx m
                let obs := callObligations gname w mres ctx.width
                if wantHold then
                  -- FIX 3 — THE OPAQUE CALL.  The gadget is looked up (so an unknown name or a
                  -- wrong arity is still refused) but its body is NOT visited.  ⚠ THE PRICE, STATED:
                  -- the callee's `localWire` obligations are therefore NOT collected at this site —
                  -- they belong to the callee's own definition and must be discharged by
                  -- elaborating that gadget standalone.  What IS collected is the placement pair
                  -- (`injective`, `fits`), which is exactly the caller's half of the contract.
                  if wantRev then
                    -- Reversing an un-expanded call is the silent-identity defect `Circ.inv` had to
                    -- be a constructor to avoid.  REFUSED, not deferred.
                    .error (.notReversible gname)
                  else
                    -- ★★ THE PLACEMENT IS KEPT, NOT REFUSED.  The site's own map is composed
                    -- through the ambient stack (innermost first, so an outer map is applied
                    -- LAST), and the result rides on the `Circ.call` node.  ⚠ `args'` is NOT
                    -- touched: arguments are PARAMETERS, and mapping them is what would corrupt a
                    -- width or a modulus.
                    match composeStack ctx.maps mres with
                    | some total =>
                        .ok ⟨.callG (opaquePrefix ++ gname) args' (.inline total), obs.1, obs.2⟩
                    | none =>
                        .error (.mapNotComposable gname
                                 (String.intercalate " ∘ " (ctx.maps.map MapExpr.pretty))
                                 mres.pretty)
                else
                  let ctx' : Ctx :=
                    { ctx with gname := gname, maps := mres :: ctx.maps, sub := σ', width := w,
                               -- ★ the CALLEE's own declaration takes over, instantiated at the
                               --   call's arguments exactly as `width` is.
                               cwidth := some (d.cwidth.subst σ'),
                               binders := [], depth := ctx.depth + 1 }
                  let rb ← inlineS ctx' fuel d.body
                  if wantRev && !rb.circ.revOk then
                    .error (.notReversible gname)
                  else
                    .ok ⟨if wantRev then rb.circ.revC else rb.circ,
                         obs.1 ++ rb.residual, obs.2 ++ rb.discharged⟩

/-! ## §6. PASS 2 — call-free surface ⟶ `Circ`

Structural, and the ONLY place a `Circ` is built.  The classical slot chosen for `measure q -> s`
is the wire `q` itself; `elabCore_classicalOK` (§7) proves that makes `Circ.classicalOK` hold for
every elaborated program. -/

/-- **Pass 2.**  `slots` maps surface classical NAMES to slot indices; it is threaded left-to-right
    through `seq` so a `when` sees the binding a preceding `measure` made. -/
def elabCore : List (String × GExpr) → SCirc → Except ElabErr (Circ × List (String × GExpr))
  | slots, .skip => .ok (.skip, slots)
  | slots, .seq a b => do
      let (a', s1) ← elabCore slots a
      let (b', s2) ← elabCore s1 b
      .ok (.seq a' b', s2)
  | slots, .gate .X q => .ok (.X q, slots)
  | slots, .gate .H q => .ok (.H q, slots)
  | slots, .gate (.Rz k) q => .ok (.Rz q k, slots)
  | slots, .ctrl c b => do
      let (b', _) ← elabCore slots b
      .ok (.ctrl c b', slots)
  | slots, .measure q s => .ok (.measure q q, (s, q) :: slots)
  | slots, .when_ s b =>
      match slots.find? (fun p => p.1 == s) with
      | none   => .error (.unboundSlot s)
      | some p => do
          let (b', _) ← elabCore slots b
          .ok (.cif p.2 b', slots)
  | slots, .ite p a b => do
      let (a', _) ← elabCore slots a
      let (b', _) ← elabCore slots b
      let r := p.toG
      .ok (.ite r.1 (if r.2 then b' else a') (if r.2 then a' else b'), slots)
  -- FIX 1 — the surface's `lo` IS the target's `lo`.  No `.lit 0` is invented here any more; the
  -- Grover shape `for 1 <= j < n-2` comes out as `Circ.forRange "j" 1 (n-2)`.
  | slots, .for_ v lo hi b => do
      let (b', _) ← elabCore slots b
      .ok (.forRange v lo hi b', slots)
  -- ★★ A HELD call emits `Circ.call` WITH ITS PLACEMENT.  This arm used to read
  -- `| slots, .callG g args _ => .ok (.call g0 args, slots)` — the map was DISCARDED, because the
  -- target constructor had no field to put it in.  It has one now, so nothing is dropped.
  -- A `.named` map here means pass 1 was skipped (pass 1 always resolves to `.inline`), and an
  -- un-held survivor still means the same; both are refused rather than defaulted.
  | slots, .callG g args m =>
      match SCirc.stripHold g, m with
      | some g0, .inline me => .ok (.call g0 args me, slots)
      | some _,  .named n _ => .error (.unknownMap n)
      | none,    _          => .error (.callSurvived g)

/-! ## §7. THE TWO STRUCTURAL GUARANTEES -/

/-- `Except`'s bind on `error`, as a rewrite rule.  Both of these are `rfl`; they exist because the
    proofs below need to REWRITE inside a `do` block, and `simp` has no `Except.bind_ok`. -/
private theorem excBindError {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

/-- `Except`'s bind on `ok`, as a rewrite rule. -/
private theorem excBindOk {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl


/-- **Every elaborated program satisfies `Circ.classicalOK`.**

    GateLang.lean:702 records that this invariant — "every `measure q c` stores into the slot named
    by its own wire" — was violated by EVERY measurement site in the shipped library, and that the
    breach is not cosmetic (`cif c` lowers to `Com.meas c`, which MEASURES WIRE `c`; with `c ≠ q`
    the reset conditions on an unrelated wire).  In this surface the breach is not expressible:
    `measure q -> s` binds a NAME and the elaborator picks the slot.

    ⚠ RESTATED BY FIX 3, AND THE HYPOTHESIS IS FORCED — `SCirc.holdFree c` is now required.
    `Circ.classicalOK` returns **false** on `.call` BY DESIGN (GateLang.lean:717-721: returning
    `true` made the check VACUOUS on any program that is a sequence of calls, which
    `ge2021FullShor` is).  So once the opaque call puts `.call` back in the image, the unconditional
    statement is FALSE — `elab_hold_is_not_classicalOK` in `Core/Smoke.lean` is the witness — and
    weakening `classicalOK` to accept `.call` would reintroduce exactly the vacuity the frozen
    definition exists to prevent.  The honest split is: hold-free programs get the guarantee here,
    and a HELD gadget gets it by being elaborated standalone (`elab_held_body_is_classicalOK`).

    ⚠ Note what is NOT weakened: nothing about MEASUREMENT changed.  Every `measure` this
    elaborator emits still stores into its own wire; the hypothesis only excludes the nodes
    `classicalOK` refuses to look inside. -/
theorem elabCore_classicalOK :
    ∀ (c : SCirc) (slots : List (String × GExpr)) (out : Circ) (s' : List (String × GExpr)),
      elabCore slots c = .ok (out, s') → c.holdFree = true → out.classicalOK = true := by
  intro c
  induction c with
  | skip =>
      intro slots out s' h _
      simp only [elabCore, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [Circ.classicalOK]
  | seq a b iha ihb =>
      intro slots out s' h hf
      simp only [SCirc.holdFree, Bool.and_eq_true] at hf
      simp only [elabCore] at h
      cases ha : elabCore slots a with
      | error e => rw [ha, excBindError] at h; exact absurd h (by simp)
      | ok pa =>
        cases hb : elabCore pa.2 b with
        | error e => rw [ha, excBindOk, hb, excBindError] at h; exact absurd h (by simp)
        | ok pb =>
          rw [ha, excBindOk, hb, excBindOk] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp only [Circ.classicalOK, Bool.and_eq_true]
          exact ⟨iha slots pa.1 pa.2 ha hf.1, ihb pa.2 pb.1 pb.2 hb hf.2⟩
  | gate g q =>
      intro slots out s' h _
      cases g <;>
        (simp only [elabCore, Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, -⟩ := h
         simp [Circ.classicalOK])
  | ctrl cq b ihb =>
      intro slots out s' h hf
      simp only [SCirc.holdFree] at hf
      simp only [elabCore] at h
      cases hb : elabCore slots b with
      | error e => rw [hb, excBindError] at h; exact absurd h (by simp)
      | ok pb =>
        rw [hb, excBindOk] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simpa [Circ.classicalOK] using ihb slots pb.1 pb.2 hb hf
  | measure q s =>
      intro slots out s' h _
      simp only [elabCore, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [Circ.classicalOK]
  | when_ s b ihb =>
      intro slots out s' h hf
      simp only [SCirc.holdFree] at hf
      simp only [elabCore] at h
      cases hfd : slots.find? (fun p => p.1 == s) with
      | none => rw [hfd] at h; exact absurd h (by simp)
      | some p =>
        rw [hfd] at h
        dsimp only at h
        cases hb : elabCore slots b with
        | error e => rw [hb, excBindError] at h; exact absurd h (by simp)
        | ok pb =>
          rw [hb, excBindOk] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simpa [Circ.classicalOK] using ihb slots pb.1 pb.2 hb hf
  | ite p a b iha ihb =>
      intro slots out s' h hf
      simp only [SCirc.holdFree, Bool.and_eq_true] at hf
      simp only [elabCore] at h
      cases ha : elabCore slots a with
      | error e => rw [ha, excBindError] at h; exact absurd h (by simp)
      | ok pa =>
        cases hb : elabCore slots b with
        | error e => rw [ha, excBindOk, hb, excBindError] at h; exact absurd h (by simp)
        | ok pb =>
          rw [ha, excBindOk, hb, excBindOk] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hA := iha slots pa.1 pa.2 ha hf.1
          have hB := ihb slots pb.1 pb.2 hb hf.2
          cases hs : p.toG.2 with
          | true => simp [Circ.classicalOK, hA, hB]
          | false => simp [Circ.classicalOK, hA, hB]
  | for_ v lo hi b ihb =>
      intro slots out s' h hf
      simp only [SCirc.holdFree] at hf
      simp only [elabCore] at h
      cases hb : elabCore slots b with
      | error e => rw [hb, excBindError] at h; exact absurd h (by simp)
      | ok pb =>
        rw [hb, excBindOk] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simpa [Circ.classicalOK] using ihb slots pb.1 pb.2 hb hf
  | callG g args m =>
      intro slots out s' h hf
      simp only [SCirc.holdFree, Option.isNone_iff_eq_none] at hf
      simp only [elabCore, hf] at h
      exact absurd h (by simp)

/-- **The image fragment**: the ELEVEN `Circ` constructors a surface program can produce.

    ⚠ RESTATED BY FIX 3 — IT WAS TEN.  `call` used to be excluded, and `elabCore_inFragment` proved
    it: pass 1 inlined every `callG` and pass 2 refused a survivor.  The opaque call puts `.call`
    back in the image ON PURPOSE, because holding a gadget un-expanded is what `Circ.call` is FOR
    and what `Exercise.Programs.shor`'s middle stage does.  The theorem is restated, not deleted:
    the claim it now makes is that the image is these eleven and no more.

    `Circ` has eighteen.  The seven this still returns `false` on are the ones LANGUAGE.md §2
    deletes or derives: `CX`/`CCX` (derived — the surface's `CX` is `ctrl`+`X`), `prim` (every
    oracle is defined), `embed` (subsumed by the wire map — and the reason a held call is restricted
    to the identity map), `forRangeH` and `forRangeDown` (one loop), and `inv` (a transformation,
    resolved at elaboration).  `elabCore_inFragment` proves the deletion is real rather than a
    convention. -/
def inFragment : Circ → Bool
  | .skip => true
  | .X _ | .H _ => true
  | .Rz _ _ => true
  | .measure _ _ => true
  | .call _ _ _ => true
  | .cif _ b | .ctrl _ b => inFragment b
  | .ite _ a b | .seq a b => inFragment a && inFragment b
  | .forRange _ _ _ b => inFragment b
  | .CX _ _ | .CCX _ _ _ | .prim _ _ | .embed _ _ | .inv _
  | .forRangeH _ _ _ _ | .forRangeDown _ _ _ => false

/-- **The image fragment BEFORE `FIX 3`** — the ten constructors, `call` excluded.

    Kept because it is the sharper statement wherever it still applies: a hold-free program lands
    in the TEN, and `elabCore_inFragmentNoCall` proves exactly that.  Without this, "the opaque
    call is the only way a `.call` enters the image" would be a comment rather than a theorem. -/
def inFragmentNoCall : Circ → Bool
  | .skip => true
  | .X _ | .H _ => true
  | .Rz _ _ => true
  | .measure _ _ => true
  | .cif _ b | .ctrl _ b => inFragmentNoCall b
  | .ite _ a b | .seq a b => inFragmentNoCall a && inFragmentNoCall b
  | .forRange _ _ _ b => inFragmentNoCall b
  | .CX _ _ | .CCX _ _ _ | .prim _ _ | .call _ _ _ | .embed _ _ | .inv _
  | .forRangeH _ _ _ _ | .forRangeDown _ _ _ => false

/-- **Every elaborated program lies in the eleven-constructor fragment** — see `inFragment`. -/
theorem elabCore_inFragment :
    ∀ (c : SCirc) (slots : List (String × GExpr)) (out : Circ) (s' : List (String × GExpr)),
      elabCore slots c = .ok (out, s') → inFragment out = true := by
  intro c
  induction c with
  | skip =>
      intro slots out s' h
      simp only [elabCore, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [inFragment]
  | seq a b iha ihb =>
      intro slots out s' h
      simp only [elabCore] at h
      cases ha : elabCore slots a with
      | error e => rw [ha, excBindError] at h; exact absurd h (by simp)
      | ok pa =>
        cases hb : elabCore pa.2 b with
        | error e => rw [ha, excBindOk, hb, excBindError] at h; exact absurd h (by simp)
        | ok pb =>
          rw [ha, excBindOk, hb, excBindOk] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp only [inFragment, Bool.and_eq_true]
          exact ⟨iha slots pa.1 pa.2 ha, ihb pa.2 pb.1 pb.2 hb⟩
  | gate g q =>
      intro slots out s' h
      cases g <;>
        (simp only [elabCore, Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, -⟩ := h
         simp [inFragment])
  | ctrl cq b ihb =>
      intro slots out s' h
      simp only [elabCore] at h
      cases hb : elabCore slots b with
      | error e => rw [hb, excBindError] at h; exact absurd h (by simp)
      | ok pb =>
        rw [hb, excBindOk] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simpa [inFragment] using ihb slots pb.1 pb.2 hb
  | measure q s =>
      intro slots out s' h
      simp only [elabCore, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [inFragment]
  | when_ s b ihb =>
      intro slots out s' h
      simp only [elabCore] at h
      cases hf : slots.find? (fun p => p.1 == s) with
      | none => rw [hf] at h; exact absurd h (by simp)
      | some p =>
        rw [hf] at h
        dsimp only at h
        cases hb : elabCore slots b with
        | error e => rw [hb, excBindError] at h; exact absurd h (by simp)
        | ok pb =>
          rw [hb, excBindOk] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simpa [inFragment] using ihb slots pb.1 pb.2 hb
  | ite p a b iha ihb =>
      intro slots out s' h
      simp only [elabCore] at h
      cases ha : elabCore slots a with
      | error e => rw [ha, excBindError] at h; exact absurd h (by simp)
      | ok pa =>
        cases hb : elabCore slots b with
        | error e => rw [ha, excBindOk, hb, excBindError] at h; exact absurd h (by simp)
        | ok pb =>
          rw [ha, excBindOk, hb, excBindOk] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hA := iha slots pa.1 pa.2 ha
          have hB := ihb slots pb.1 pb.2 hb
          cases hs : p.toG.2 with
          | true => simp [inFragment, hA, hB]
          | false => simp [inFragment, hA, hB]
  | for_ v lo hi b ihb =>
      intro slots out s' h
      simp only [elabCore] at h
      cases hb : elabCore slots b with
      | error e => rw [hb, excBindError] at h; exact absurd h (by simp)
      | ok pb =>
        rw [hb, excBindOk] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simpa [inFragment] using ihb slots pb.1 pb.2 hb
  | callG g args m =>
      intro slots out s' h
      simp only [elabCore] at h
      cases hs : SCirc.stripHold g with
      | none => rw [hs] at h; cases m <;> exact absurd h (by simp)
      | some g0 =>
        cases hm : m with
        | named n as => rw [hs, hm] at h; exact absurd h (by simp)
        | inline me =>
          rw [hs, hm] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp [inFragment]

/-- **A HOLD-FREE surface program lands in the TEN-constructor fragment** — i.e. the opaque call is
    the ONLY way a `.call` enters the image.  Without this, `inFragment`'s new `.call => true` arm
    would be a hole of unknown size; with it, the enlargement is exactly one constructor and exactly
    one surface form. -/
theorem elabCore_inFragmentNoCall :
    ∀ (c : SCirc) (slots : List (String × GExpr)) (out : Circ) (s' : List (String × GExpr)),
      elabCore slots c = .ok (out, s') → c.holdFree = true → inFragmentNoCall out = true := by
  intro c
  induction c with
  | skip =>
      intro slots out s' h _
      simp only [elabCore, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [inFragmentNoCall]
  | seq a b iha ihb =>
      intro slots out s' h hf
      simp only [SCirc.holdFree, Bool.and_eq_true] at hf
      simp only [elabCore] at h
      cases ha : elabCore slots a with
      | error e => rw [ha, excBindError] at h; exact absurd h (by simp)
      | ok pa =>
        cases hb : elabCore pa.2 b with
        | error e => rw [ha, excBindOk, hb, excBindError] at h; exact absurd h (by simp)
        | ok pb =>
          rw [ha, excBindOk, hb, excBindOk] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp only [inFragmentNoCall, Bool.and_eq_true]
          exact ⟨iha slots pa.1 pa.2 ha hf.1, ihb pa.2 pb.1 pb.2 hb hf.2⟩
  | gate g q =>
      intro slots out s' h _
      cases g <;>
        (simp only [elabCore, Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, -⟩ := h
         simp [inFragmentNoCall])
  | ctrl cq b ihb =>
      intro slots out s' h hf
      simp only [SCirc.holdFree] at hf
      simp only [elabCore] at h
      cases hb : elabCore slots b with
      | error e => rw [hb, excBindError] at h; exact absurd h (by simp)
      | ok pb =>
        rw [hb, excBindOk] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simpa [inFragmentNoCall] using ihb slots pb.1 pb.2 hb hf
  | measure q s =>
      intro slots out s' h _
      simp only [elabCore, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [inFragmentNoCall]
  | when_ s b ihb =>
      intro slots out s' h hf
      simp only [SCirc.holdFree] at hf
      simp only [elabCore] at h
      cases hfd : slots.find? (fun p => p.1 == s) with
      | none => rw [hfd] at h; exact absurd h (by simp)
      | some p =>
        rw [hfd] at h
        dsimp only at h
        cases hb : elabCore slots b with
        | error e => rw [hb, excBindError] at h; exact absurd h (by simp)
        | ok pb =>
          rw [hb, excBindOk] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simpa [inFragmentNoCall] using ihb slots pb.1 pb.2 hb hf
  | ite p a b iha ihb =>
      intro slots out s' h hf
      simp only [SCirc.holdFree, Bool.and_eq_true] at hf
      simp only [elabCore] at h
      cases ha : elabCore slots a with
      | error e => rw [ha, excBindError] at h; exact absurd h (by simp)
      | ok pa =>
        cases hb : elabCore slots b with
        | error e => rw [ha, excBindOk, hb, excBindError] at h; exact absurd h (by simp)
        | ok pb =>
          rw [ha, excBindOk, hb, excBindOk] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hA := iha slots pa.1 pa.2 ha hf.1
          have hB := ihb slots pb.1 pb.2 hb hf.2
          cases hs : p.toG.2 with
          | true => simp [inFragmentNoCall, hA, hB]
          | false => simp [inFragmentNoCall, hA, hB]
  | for_ v lo hi b ihb =>
      intro slots out s' h hf
      simp only [SCirc.holdFree] at hf
      simp only [elabCore] at h
      cases hb : elabCore slots b with
      | error e => rw [hb, excBindError] at h; exact absurd h (by simp)
      | ok pb =>
        rw [hb, excBindOk] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simpa [inFragmentNoCall] using ihb slots pb.1 pb.2 hb hf
  | callG g args m =>
      intro slots out s' h hf
      simp only [SCirc.holdFree, Option.isNone_iff_eq_none] at hf
      simp only [elabCore, hf] at h
      exact absurd h (by simp)

/-- **The injectivity discharge is SOUND for the affine case.**  `injectiveDischarge` returning
    `some _` on a `gen` map is not a promise — this is the proof that the map really is injective
    on every prefix, hence on `[0, w)` at every instantiation. -/
theorem injectiveDischarge_gen_sound
    (g : String) (w e : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (h : (injectiveDischarge w (.gen e)).isSome = true) :
    (Obligation.injective g w (.gen e)).holds env aenv := by
  intro i j _ _ hij
  simp only [injectiveDischarge] at h
  cases hc : affineOf e with
  | none => rw [hc] at h; simp at h
  | some p =>
    obtain ⟨c, k⟩ := p
    rw [hc] at h
    by_cases hz : c = 0
    · subst hz; simp at h
    · have hcpos : 1 ≤ c := by omega
      have ei := affineOf_eval e c k hc env aenv i
      have ej := affineOf_eval e c k hc env aenv j
      simp only [MapExpr.evalAt] at hij
      rw [ei, ej] at hij
      exact affine_injective hcpos hij

/-- **The image-bound discharge is SOUND for the affine case.** -/
theorem fitsDischarge_gen_sound
    (g : String) (w e outer : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (h : (fitsDischarge w (.gen e) outer).isSome = true) :
    (Obligation.fits g w (.gen e) outer).holds env aenv := by
  intro i hi
  simp only [fitsDischarge] at h
  cases hw : litWidth w with
  | none => rw [hw] at h; simp at h
  | some n =>
  cases ho : litWidth outer with
  | none => rw [hw, ho] at h; simp at h
  | some o =>
    rw [hw, ho] at h
    dsimp only at h
    cases hc : affineOf e with
    | none => rw [hc] at h; simp at h
    | some p =>
      obtain ⟨c, k⟩ := p
      rw [hc] at h
      dsimp only at h
      cases hk : closedE k with
      | false => rw [hk] at h; simp at h
      | true =>
        have hlt : ltB (c * (n - 1) + k.eval [] []) o = true := by
          cases hb : ltB (c * (n - 1) + k.eval [] []) o with
          | true => rfl
          | false => rw [hk, hb] at h; simp at h
        have hkv : k.eval env aenv = k.eval [] [] := closedE_eval k hk env aenv
        have hwv : w.eval env aenv = n := litWidth_eval hw env aenv
        have hov : outer.eval env aenv = o := litWidth_eval ho env aenv
        have hlt' : c * (w.eval env aenv - 1) + k.eval env aenv < outer.eval env aenv := by
          rw [hkv, hwv, hov]; exact ltB_lt hlt
        simp only [MapExpr.evalAt]
        rw [affineOf_eval e c k hc env aenv i]
        exact affine_image_lt hi hlt'

/-! ## §8. The entry point and the report -/

/-- Every gadget a term still HOLDS at gadget level, with the arguments it was held at.  FIX 3
    makes this part of the report on purpose: a held call's body is not visited, so its own
    `localWire` obligations are not collected, and the honest report has to say which bodies were
    skipped rather than leaving the residual list looking shorter than it is. -/
def heldCalls : SCirc → List (String × List GExpr)
  | .skip | .gate _ _ | .measure _ _ => []
  | .seq a b | .ite _ a b => heldCalls a ++ heldCalls b
  | .ctrl _ b | .when_ _ b | .for_ _ _ _ b => heldCalls b
  | .callG g as _ => match SCirc.stripHold g with
                     | some g0 => [(g0, as)]
                     | none    => []

/-- The full result of elaborating a program. -/
structure CheckReport where
  circ       : Circ
  residual   : List Obligation
  discharged : List (Obligation × String)
  /-- FIX 3 — the gadgets left OPAQUE, and therefore NOT checked at this site. -/
  held       : List (String × List GExpr) := []

/-- **Elaborate a surface program of width `w` into `Circ`.** -/
def elabProgram (genv : SGadgetEnv) (menv : SMapEnv) (w : GExpr) (c : SCirc)
    (fuel : Nat := 64) (cw : Option GExpr := none) : Except ElabErr CheckReport := do
  let r ← inlineS (Ctx.top genv menv w cw) fuel c
  let (out, _) ← elabCore [] r.circ
  .ok ⟨out, r.residual, r.discharged, heldCalls r.circ⟩

/-- Just the circuit. -/
def elabCirc (genv : SGadgetEnv) (menv : SMapEnv) (w : GExpr) (c : SCirc)
    (fuel : Nat := 64) (cw : Option GExpr := none) : Except ElabErr Circ :=
  (elabProgram genv menv w c fuel cw).map (fun r => r.circ)

/-- **The `ctrl q (X q)` check.**  Width + maps prevent aliasing introduced by PLACEMENT; they do
    NOT prevent a gadget body from naming the same wire twice (`ctrl 0 (X 0)` is a perfectly
    well-typed body at width 1).  This is the syntactic complement: on the INLINED term, report
    every `ctrl c` whose body touches a wire syntactically equal to `c`.  Conservative — it
    compares `GExpr`s structurally, so `a+0` and `a` are treated as different. -/
def aliasViolations : SCirc → List String
  | .skip => []
  | .seq a b => aliasViolations a ++ aliasViolations b
  | .gate _ _ => []
  | .measure _ _ => []
  | .when_ _ b => aliasViolations b
  | .ite _ a b => aliasViolations a ++ aliasViolations b
  | .for_ _ _ _ b => aliasViolations b
  | .callG _ _ _ => []
  | .ctrl c b =>
      (if (touchedWires b).contains c then ["ctrl " ++ c.pretty ++ " over a body touching " ++ c.pretty]
       else []) ++ aliasViolations b
where
  /-- Wire expressions a term touches (syntactically). -/
  touchedWires : SCirc → List GExpr
    | .skip | .callG _ _ _ => []
    | .gate _ q => [q]
    | .measure q _ => [q]
    | .seq a b | .ite _ a b => touchedWires a ++ touchedWires b
    | .when_ _ b | .for_ _ _ _ b => touchedWires b
    | .ctrl c b => c :: touchedWires b

/-- Human-readable report. -/
def CheckReport.pretty (r : CheckReport) : String :=
  "elaborated:\n" ++ r.circ.pretty ++ "\n" ++
  "discharged (" ++ toString r.discharged.length ++ "):\n" ++
    String.intercalate "\n" (r.discharged.map (fun p => "  ✓ " ++ p.1.pretty ++ "   — " ++ p.2)) ++
  "\nRESIDUAL OBLIGATIONS (" ++ toString r.residual.length ++ "):\n" ++
    String.intercalate "\n" (r.residual.map (fun o => "  ? " ++ o.pretty)) ++
  "\nHELD OPAQUE — body NOT checked here (" ++ toString r.held.length ++ "):\n" ++
    String.intercalate "\n" (r.held.map (fun p =>
      "  ! " ++ p.1 ++ "[" ++ String.intercalate ", " (p.2.map GExpr.pretty) ++ "]"))

end Exercise.Core
