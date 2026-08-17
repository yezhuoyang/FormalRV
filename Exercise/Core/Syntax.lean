/-
  Exercise.Core.Syntax — THE MINIMAL SURFACE: nine core forms, wire maps, widths.
  ═══════════════════════════════════════════════════════════════════════════════
  Implements `Exercise/LANGUAGE.md` §1–§4 (owner-approved, 2026-08-14).

  ★ CONSTRUCTOR COUNT: `SCirc` has EXACTLY NINE constructors — one per row of LANGUAGE.md §1.
    skip | seq | gate | ctrl | measure | when_ | ite | for_ | callG
  Row 3 of the design table ("`X q` · `H q` · `Rz q k`") is ONE row covering THREE gates, so the
  one-qubit alphabet is factored into a separate 3-case enum `SGate` and appears in `SCirc` as the
  single `gate (g : SGate) (q : GExpr)`.  No other auxiliary inductive carries circuit structure.

  ★ DERIVED, NOT CONSTRUCTORS (§2).  `X`/`H`/`Rz`/`Z`/`CX`/`CCX`/`CZ`/`cphase`/`mz`/`mzRecord`/
    `unless_`/`forDown`/`revC` are all *definitions below* that build core terms.  Each one is
    `rfl`-checked against its expansion in `Exercise/Core/Smoke.lean`, so "derived" is a fact about
    this file rather than a claim in a table.

  ★ `not` ON PREDICATES (§4, and task item 2).  `SPred` adds the `not` case that `GPred`
    (GateLang.lean:122) lacks — `GPred` has `isZero`/`nonzero` as duals but `testBit` has NO dual,
    so `unless bit i of s` (the shipped Grover oracle needs it) is unstatable today.  `GPred` in the
    frozen tree is NOT touched: `SPred.toG` elaborates `not` AWAY by pushing it to a BRANCH SWAP at
    the single site where a predicate can occur (`ite`).  `SPred.toG_eval` PROVES that rewriting
    correct, so `not` costs the target language nothing.

  ★ RESERVED NAMES.  `Exercise/Parser.lean:128` accepts an identifier iff every character is
    alphanumeric or `_`.  So `#`, `!` and `@` cannot occur in a surface identifier, and the five
    reserved names below are unforgeable from surface text.  That is what makes the hygiene
    arguments in `Elab.lean` (binder renaming at inline depth `d`, the `mz` slot name, the deferred
    reversal marker, the opaque-call marker) sound rather than conventional.

  ★★ 2026-08-14, LANE FIX — THREE CORRECTIONS, each of which the PORT lane had refuted by theorem.

  FIX 1 — EXPLICIT LOOP BOUNDS.  `for_` used to hard-code its lower bound to `.lit 0`, which made
    `Exercise.Oracles.andChain` (`forRange "j" 1 (n-2)`, i.e. LOWER BOUND 1) — and therefore all of
    Grover — unexpressible.  The constructor now carries BOTH bounds and the canonical surface form
    is `for lo <= i < hi:`, matching `Circ.forRange lo hi` exactly.  `for lo < i < hi:` is SUGAR for
    `(lo+1) <= i < hi` (`SCirc.forLt`).  No `..<` occurs in this file, in `Elab.lean`, or in
    `SCirc.pretty` (§8 below, which is the surface's own printer).

    ⚠ WHY THE TWO SIDES DIFFER (`<=` admitted on the left, only `<` on the right).  A reader will
    ask.  The upper side is HALF-OPEN because that is what `Circ.forRange v lo hi` MEANS — the trip
    count is `hi - lo` and the last index is `hi-1` (GateLang.lean:196).  Admitting `i <= hi` would
    make the surface bound and the target bound differ by one, and every elaboration theorem would
    have to carry a `+1` that the reader must trust; a printed `hi` that is not the term's `hi` is
    exactly the silent off-by-one class this development exists to catch.  The LOWER side has no
    such constraint — `lo` appears verbatim in the target — so both spellings are offered and the
    strict one is DEFINED in terms of the canonical one rather than given its own constructor.

  FIX 3 — AN OPAQUE CALL, and it is a DERIVED FORM (`revPrefix`'s mechanism reused).
    `hold g[args] @ m` emits a `Circ.call` and leaves the gadget UNEXPANDED, which is what
    `Circ.call` is for and what `Exercise.Programs.shor`'s middle stage needs.  Syntax: the
    RESERVED-NAME MARKER `!hold!` on the callee's name, exactly as `!rev!` already marks deferred
    reversal — justification in one line: a marker keeps the language at NINE constructors and adds
    no field that every existing `callG` pattern in the tree would have to be rewritten for, and
    `!` is unforgeable from surface text so `hold` cannot be spelled by accident.

    ★ 2026-08-14 — AN OPAQUE CALL TAKES AN ARBITRARY MAP.  This paragraph used to say the opposite,
    and the reasoning was sound at the time: a wire map is realised by SUBSTITUTING into the
    callee's body, an opaque call has no body, and the only `Circ` node that could carry the
    placement instead was `.embed`, which this surface excludes.  `Circ.call` now carries a
    `MapExpr` FIELD (GateLang.lean), so the site's map is COMPOSED with the ambient stack and rides
    on the node — no body required, no `.embed`, and no offset.  `ElabErr.heldNeedsIdentityMap` is
    deleted; `Core/Smoke.elab_hold_under_shift_is_placed` is the theorem that replaced its pin.
-/
import FormalRV.Shor.Program.GateLang

namespace Exercise.Core

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §0. Reserved names — unforgeable from surface text (see header) -/

/-! ★ `idxVar`, `closedE`, `closedE_eval` and `MapExpr` (with `subst`/`freeVars`/`apply`/
`evalAt`/`pretty`/`comp`) now live in `FormalRV.Shor.Program.GateLang`, because `Circ.call`
carries a `MapExpr` FIELD and `Circ.place` needs them.  They are OPENED here, not copied: there is
one wire-map language, not a surface one and a target one. -/

/-! ### THE CLASSICAL REGISTER'S SLOT NAMES

A gadget DECLARES a classical width (`SGadgetDef.cwidth`, §6) and its body may then refer to slots
`s[0] … s[cwidth-1]` of its OWN register.  `slotAt k` is the canonical key for `s[k]`.

★ **DECLARED, NOT INFERRED.**  `Elab.lean`'s `inlineS` REFUSES a slot the enclosing declaration does
not provide (`ElabErr.slotUndeclared`), so the size is a fact about the DECLARATION and the body is
checked against it — not a number read back off whatever the body happened to write.

⚠ `natTag` is structural recursion on `Nat`, NOT `toString`: `Nat.repr` does not reduce under `rfl`
and every acceptance theorem in `Core/Programs2` / `Core/Programs3` is closed by `rfl`.  Same
reason `depthTag` (`Elab.lean:224`) is spelled this way. -/

/-- `0 ↦ ""`, `1 ↦ "'"`, `2 ↦ "''"`, … — a `rfl`-reducible unary index tag. -/
def natTag : Nat → String
  | 0     => ""
  | n + 1 => natTag n ++ "'"

/-- The classical register's name.  `#` and `'` are unforgeable from surface text
    (`Exercise/Parser.lean` accepts only alphanumerics and `_`), so a surface program cannot
    collide with an elaborator-generated slot key. -/
def cregVar : String := "#s"

/-- The canonical key for slot `k` of a gadget's declared classical register. -/
def slotAt (k : Nat) : String := cregVar ++ natTag k

/-- The slots a declaration of width `k` PROVIDES — `s[0] … s[k-1]`.  This is the set `inlineS`
    checks a body's `measure` / `when` against. -/
def declaredSlots (k : Nat) : List String := (List.range k).map slotAt

/-- Slot `0` — what the derived `mz` / `mzRecord` bind, and therefore what a gadget using them
    must declare (`cwidth := .lit 1`). -/
def slotVar : String := slotAt 0

/-- DEFERRED-REVERSAL MARKER on a gadget name.  `revC` cannot reverse an un-inlined call (the
    structural reverse would silently return the FORWARD circuit — the exact reason `Circ.inv`
    had to be a CONSTRUCTOR in the frozen tree, GateLang.lean:204-209).  Here the marker rides on
    the existing `callG` node, so the surface keeps nine constructors and the inliner performs
    `reverse ∘ inline` in the only correct order. -/
def revPrefix : String := "!rev!"

/-- OPAQUE-CALL MARKER on a gadget name (FIX 3).  `hold g[args] @ id` carries this prefix; pass 1
    of the elaborator leaves the call un-inlined and pass 2 emits `Circ.call g args`.  Riding on the
    existing `callG` node keeps the surface at nine constructors and leaves every `callG` pattern in
    the tree untouched; `!` is unforgeable from surface text, so `hold` cannot be spelled by
    accident.  ⚠ `!rev!` and `!hold!` are mutually exclusive: reversing an un-expanded call is the
    silent-identity defect `Circ.inv` had to be a constructor to avoid, so the elaborator REFUSES
    the combination rather than emitting a `Circ.call` to a nonexistent `!rev!g`. -/
def opaquePrefix : String := "!hold!"

/-- Separator for α-renaming a callee's loop binders at inline depth `d` (`i` ↦ `i@1`). -/
def depthSep : String := "@"

/-! ## §1. The one-qubit gate alphabet (row 3 of §1) -/

/-- `X q` · `H q` · `Rz q k`.  `Rz` carries the angle index `k` (phase `exp(-i·π/2^k)`), matching
    `Circ.Rz`; `k` is a PARAMETER slot, not a wire — the distinction the elaborator depends on. -/
inductive SGate where
  | X
  | H
  | Rz (k : GExpr)
deriving Repr, DecidableEq, Inhabited

/-! ## §2. Surface predicates — `GPred` + `not` -/

/-- Compile-time predicates over PARAMETERS, with the negation `GPred` lacks. -/
inductive SPred where
  | testBit (c n : GExpr)
  | isZero (e : GExpr)
  | nonzero (e : GExpr)
  | not (p : SPred)
deriving Repr, DecidableEq

/-- Reference meaning of a surface predicate. -/
def SPred.eval (env : VarEnv) (aenv : ArrEnv) : SPred → Bool
  | .testBit c n => (c.eval env aenv).testBit (n.eval env aenv)
  | .isZero e    => e.eval env aenv == 0
  | .nonzero e   => e.eval env aenv != 0
  | .not p       => !(p.eval env aenv)

/-- **Elaborate `not` away.**  Returns a `GPred` and a flag saying whether the two branches of the
    `ite` that carries this predicate must be SWAPPED.  `ite` is the only place a predicate can
    occur, so this is total: no `not` survives into `Circ`. -/
def SPred.toG : SPred → GPred × Bool
  | .testBit c n => (.testBit c n, false)
  | .isZero e    => (.isZero e, false)
  | .nonzero e   => (.nonzero e, false)
  | .not p       => let r := p.toG; (r.1, !r.2)

/-- **The elaboration of `not` is meaning-preserving.**  Without this the branch swap is a claim;
    with it, adding `not` to the surface provably costs the target language nothing. -/
theorem SPred.toG_eval (p : SPred) (env : VarEnv) (aenv : ArrEnv) :
    p.eval env aenv = xor p.toG.2 (p.toG.1.eval env aenv) := by
  induction p with
  | testBit c n => simp [SPred.eval, SPred.toG, GPred.eval]
  | isZero e => simp [SPred.eval, SPred.toG, GPred.eval]
  | nonzero e => simp [SPred.eval, SPred.toG, GPred.eval]
  | not q ih => simp [SPred.eval, SPred.toG, ih]

/-- Substitute parameters in a surface predicate. -/
def SPred.subst (σ : List (String × GExpr)) : SPred → SPred
  | .testBit c n => .testBit (c.subst σ) (n.subst σ)
  | .isZero e    => .isZero (e.subst σ)
  | .nonzero e   => .nonzero (e.subst σ)
  | .not p       => .not (p.subst σ)

/-! ## §3. Wire maps (§3 of LANGUAGE.md) -/

/-- `map name(params)(i) = body`. -/
structure MapDef where
  name   : String
  params : List String
  body   : MapExpr
  doc    : String := ""
deriving Repr

/-- The map environment. -/
abbrev SMapEnv := List MapDef

/-- A map USE at a call site: a named map applied to arguments, or an anonymous inline body. -/
inductive SMap where
  | named (name : String) (args : List GExpr)
  | inline (m : MapExpr)
deriving Repr, DecidableEq

/-! ### Closedness — when an index expression has a value independent of any environment -/


/-- A width/bound that is a KNOWN NUMBER. -/
def litWidth (w : GExpr) : Option Nat := if closedE w then some (w.eval [] []) else none

/-- …and it is that number in every environment. -/
theorem litWidth_eval {w : GExpr} {n : Nat} (h : litWidth w = some n)
    (env : VarEnv) (aenv : ArrEnv) : w.eval env aenv = n := by
  unfold litWidth at h
  by_cases hc : closedE w = true
  · rw [if_pos hc] at h
    injection h with h
    rw [closedE_eval w hc env aenv, h]
  · rw [if_neg hc] at h; exact absurd h (by simp)

/-- Boolean `<`.  The checkers are `Bool`-valued and there is no `decide` anywhere in this
    development, so the comparison is spelled out and bridged by `ltB_lt`. -/
def ltB (a b : Nat) : Bool := Nat.ble (a + 1) b

/-- …and it means what it says. -/
theorem ltB_lt {a b : Nat} (h : ltB a b = true) : a < b := Nat.le_of_ble_eq_true h

/-! ### FIX 2 — WHEN IS A COMPILE-TIME PREDICATE DECIDABLE AT ELABORATION?

`LANGUAGE.md` §1 row 7 says the compile-time `if` is "resolved during elaboration".  It was not:
`Elab.inlineS` elaborated BOTH branches unconditionally, so a gadget that guards its own recursion
with `ite` (`unaryQROMSeg`, `grayWalkOneHot`, and the minimal `recG` the port lane pinned) had no
base case and the inliner ran out of fuel even at a LITERAL depth.

The predicate is decidable exactly when every expression in it is CLOSED after the parameter
substitution in force — no `var`, no `idx`.  That is `closedE`, already proved environment-blind by
`closedE_eval`, so `decide?` needs no new analysis and its soundness is one induction. -/

/-- Is every expression in this predicate structurally closed? -/
def SPred.closed : SPred → Bool
  | .testBit c n => closedE c && closedE n
  | .isZero e    => closedE e
  | .nonzero e   => closedE e
  | .not p       => p.closed

/-- **A closed predicate means the same thing in every environment.** -/
theorem SPred.closed_eval : ∀ (p : SPred), p.closed = true →
    ∀ (env : VarEnv) (aenv : ArrEnv), p.eval env aenv = p.eval [] [] := by
  intro p
  induction p with
  | testBit c n =>
      intro h env aenv
      simp only [SPred.closed, Bool.and_eq_true] at h
      simp only [SPred.eval, closedE_eval c h.1 env aenv, closedE_eval n h.2 env aenv]
  | isZero e =>
      intro h env aenv
      simp only [SPred.closed] at h
      simp only [SPred.eval, closedE_eval e h env aenv]
  | nonzero e =>
      intro h env aenv
      simp only [SPred.closed] at h
      simp only [SPred.eval, closedE_eval e h env aenv]
  | not q ih =>
      intro h env aenv
      simp only [SPred.closed] at h
      simp only [SPred.eval, ih h env aenv]

/-- **Resolve a compile-time predicate, or say you cannot.**  `none` means the predicate still
    mentions an unresolved parameter — the elaborator then KEEPS the `ite` rather than guessing a
    branch, which is the honest half of FIX 2. -/
def SPred.decide? (p : SPred) : Option Bool :=
  if p.closed then some (p.eval [] []) else none

/-- **…and the branch it names is the branch that is taken, in every environment.**  This is what
    turns "resolved during elaboration" from a claim in a table into a fact about the elaborator:
    dropping the untaken arm cannot change the program's meaning at any instantiation. -/
theorem SPred.decide?_eval {p : SPred} {v : Bool} (h : p.decide? = some v)
    (env : VarEnv) (aenv : ArrEnv) : p.eval env aenv = v := by
  unfold SPred.decide? at h
  by_cases hc : p.closed = true
  · rw [if_pos hc] at h
    injection h with h
    rw [SPred.closed_eval p hc env aenv, h]
  · rw [if_neg hc] at h; exact absurd h (by simp)


/-! ### The standard maps of LANGUAGE.md §3 -/

/-- `map shift(a)(i) = a + i`. -/
def shiftMap (a : GExpr) : MapExpr := .gen (.add a (.var idxVar))
/-- The identity map — `shift(0)` with the `+ 0` kept (the printer keeps it too; GateLang.lean:89). -/
def idMap : MapExpr := shiftMap (.lit 0)
/-- `map pair(x,y)(i) = if i = 0: x else: y`. -/
def pairMap (x y : GExpr) : MapExpr := .table [x, y]
/-- `map interleave(k)(i) = 3·i + k` — the MeasAdder layout. -/
def interleaveMap (k : GExpr) : MapExpr := .gen (.add (.mul (.lit 3) (.var idxVar)) k)
/-- `map stride(s,a)(i) = s·i + a` — `interleave` generalised. -/
def strideMap (s a : GExpr) : MapExpr := .gen (.add (.mul s (.var idxVar)) a)

/-! ## §4. THE CORE — nine constructors -/

/-- **The surface language.**  Nine constructors, one per row of LANGUAGE.md §1.

    ⚠ WIRE SLOTS AND PARAMETER SLOTS ARE DISTINGUISHED BY CONSTRUCTION.  `gate (Rz k) q` keeps the
    wire `q` and the angle index `k` in different fields; `for_`'s bound and `ite`'s predicate are
    not wires.  This is exactly what `Circ` cannot do — `Circ.substE` rewrites every `GExpr` field
    uniformly — and it is why a wire map can be applied here without a slot-blind traversal.
    `Exercise/Core/Smoke.lean` pins two concrete circuits that a slot-blind remap corrupts. -/
inductive SCirc where
  /-- 1. `skip` -/
  | skip
  /-- 2. `a ; b` -/
  | seq (a b : SCirc)
  /-- 3. `X q` · `H q` · `Rz q k` -/
  | gate (g : SGate) (q : GExpr)
  /-- 4. `ctrl c: b` — quantum control. -/
  | ctrl (c : GExpr) (b : SCirc)
  /-- 5. `measure q -> s` — binds the classical NAME `s` (the slot INDEX is chosen by the
      elaborator, and it is the measured wire itself: that is what makes `Circ.classicalOK`
      true by construction — see `Elab.lean`). -/
  | measure (q : GExpr) (s : String)
  /-- 6. `when s: b` — RUNTIME conditional on a measurement outcome. -/
  | when_ (s : String) (b : SCirc)
  /-- 7. `if p: a else: b` — COMPILE-TIME conditional on a parameter. -/
  | ite (p : SPred) (a b : SCirc)
  /-- 8. `for lo <= i < hi: b` — THE ONE LOOP, with BOTH bounds written explicitly (FIX 1).
      Matches `Circ.forRange v lo hi` exactly.  `for lo < i < hi:` is the sugar `SCirc.forLt`,
      which is `(lo+1) <= i < hi`.  `..<` appears nowhere in this language or its printer; the
      upper side stays half-open because that is what `Circ.forRange` means — see the header. -/
  | for_ (v : String) (lo hi : GExpr) (b : SCirc)
  /-- 9. `g[w] @ m` — gadget call with an explicit wire map.  `args` supplies the callee's
      parameters (the width among them); `m` is the map.

      TWO CALL FORMS, ONE CONSTRUCTOR (FIX 3): the name may carry the reserved `!hold!` marker
      (`SCirc.hold`), in which case the callee is NOT inlined and pass 2 emits `Circ.call`.  A held
      call is restricted to the identity map — see `opaquePrefix`. -/
  | callG (g : String) (args : List GExpr) (m : SMap)
deriving Repr, DecidableEq

@[inherit_doc] infixr:25 " ⨟ " => SCirc.seq

/-! ### Parameter substitution on the surface (mirrors `Circ.substE`; binders shadow) -/

/-- Substitute parameters in a gate's non-wire slot. -/
def SGate.subst (σ : List (String × GExpr)) : SGate → SGate
  | .X => .X
  | .H => .H
  | .Rz k => .Rz (k.subst σ)

/-- Substitute parameters in a map USE. -/
def SMap.subst (σ : List (String × GExpr)) : SMap → SMap
  | .named n args => .named n (args.map (fun e => e.subst σ))
  | .inline m     => .inline (m.subst σ)

/-- Substitute parameters throughout a surface circuit.  Loop binders SHADOW, exactly as
    `Circ.substE` (GateLang.lean:394) does. -/
def SCirc.substE (σ : List (String × GExpr)) : SCirc → SCirc
  | .skip          => .skip
  | .seq a b       => .seq (a.substE σ) (b.substE σ)
  | .gate g q      => .gate (g.subst σ) (q.subst σ)
  | .ctrl c b      => .ctrl (c.subst σ) (b.substE σ)
  | .measure q s   => .measure (q.subst σ) s
  | .when_ s b     => .when_ s (b.substE σ)
  | .ite p a b     => .ite (p.subst σ) (a.substE σ) (b.substE σ)
  | .for_ v lo hi b =>
      -- ⚠ BOTH bounds are substituted; NEITHER is under the binder (`for v` binds `v` in the BODY
      -- only, exactly as `Circ.substE` treats `forRange`, GateLang.lean:412-413).
      .for_ v (lo.subst σ) (hi.subst σ) (b.substE (σ.filter (fun p => p.1 != v)))
  | .callG g as m  => .callG g (as.map (fun e => e.subst σ)) (m.subst σ)

/-! ## §5. DERIVED FORMS — definitions, not constructors (LANGUAGE.md §2) -/

namespace SCirc

/-- `X q`. -/
def X (q : GExpr) : SCirc := .gate .X q
/-- `H q`. -/
def H (q : GExpr) : SCirc := .gate .H q
/-- `Rz q k`. -/
def Rz (q k : GExpr) : SCirc := .gate (.Rz k) q
/-- `Z q` = `Rz q 0`. -/
def Z (q : GExpr) : SCirc := .gate (.Rz (.lit 0)) q
/-- `CX a b` = `ctrl a (X b)`. -/
def CX (a b : GExpr) : SCirc := .ctrl a (X b)
/-- `CCX a b c` = `ctrl a (ctrl b (X c))`. -/
def CCX (a b c : GExpr) : SCirc := .ctrl a (.ctrl b (X c))
/-- `CZ a b` = `ctrl a (Rz b 0)`. -/
def CZ (a b : GExpr) : SCirc := .ctrl a (Z b)
/-- `cphase a b k` = `ctrl a (Rz b k)`. -/
def cphase (a b k : GExpr) : SCirc := .ctrl a (Rz b k)
/-- `mzAt k q` = `measure q -> s[k] ; when s[k]: X q` — measure-and-reset THROUGH SLOT `k` of the
    gadget's declared classical register.  A gadget using this must declare `cwidth ≥ k+1`; the
    elaborator refuses otherwise (`ElabErr.slotUndeclared`). -/
def mzAt (k : Nat) (q : GExpr) : SCirc := .seq (.measure q (slotAt k)) (.when_ (slotAt k) (X q))
/-- `mz q` — measure-and-reset through slot `0`.  ★ The slot-indexed form is the general one; this
    is the `c:1` special case, which is what all five shipped programs use. -/
def mz (q : GExpr) : SCirc := mzAt 0 q
/-- `mzRecordAt k q r` = `measure q -> s[k] ; when s[k]: (CX q r ; X q)`. -/
def mzRecordAt (k : Nat) (q r : GExpr) : SCirc :=
  .seq (.measure q (slotAt k)) (.when_ (slotAt k) (.seq (CX q r) (X q)))
/-- `mzRecord q r` — through slot `0`. -/
def mzRecord (q r : GExpr) : SCirc := mzRecordAt 0 q r
/-- `unless p: b` = `if (not p): b else: skip` — the reason `SPred` needs `not`. -/
def unless_ (p : SPred) (b : SCirc) : SCirc := .ite (.not p) b .skip

/-! ### FIX 1 — the two loop spellings.  `for_` IS the `<=` form; `<` is a DEFINITION. -/

/-- `for lo <= i < hi: b` — the canonical form, and literally the constructor. -/
def forLe (v : String) (lo hi : GExpr) (b : SCirc) : SCirc := .for_ v lo hi b

/-- `for lo < i < hi: b` — SUGAR for `(lo+1) <= i < hi`.  A definition, not a constructor: the
    surface offers both lower-bound spellings and the strict one is DERIVED, so there is exactly
    one loop in the language and exactly one elaboration rule to trust. -/
def forLt (v : String) (lo hi : GExpr) (b : SCirc) : SCirc := .for_ v (.add lo (.lit 1)) hi b

/-- `forDown lo <= i < hi: b` = `for lo <= i < hi: b[i ↦ (lo+hi)-1-i]` — index reversal, NOT a
    constructor.  The binder keeps its name; `substE` shadows correctly on any inner binder of the
    same name.

    ⚠ THE MIRROR IS `(lo + hi) - 1 - i`, NOT `hi - 1 - i`.  That is `Circ.reverse`'s own loop-index
    mirror (GateLang.lean:893-899), and at `lo = 0` the two agree as NUMBERS but are different
    TERMS — so a surface loop reversed here and a `Circ` loop reversed there would not be joined by
    `rfl`.  With explicit bounds there is no reason to keep the `lo = 0` special case. -/
def forDown (v : String) (lo hi : GExpr) (b : SCirc) : SCirc :=
  .for_ v lo hi (b.substE [(v, .sub (.sub (.add lo hi) (.lit 1)) (.var v))])

/-- Strip a literal prefix, on `List Char`.

    ⚠ NOT `String.drop`: in this Lean it returns a `String.Slice`, and neither the slice
    machinery nor `String.startsWith`'s `String.Pos` arithmetic reduces under `rfl` — which every
    smoke test in `Core/Smoke.lean` needs.  Structural recursion on the character list does. -/
def dropPrefixL : List Char → List Char → Option (List Char)
  | [],      s      => some s
  | _ :: _,  []     => none
  | p :: ps, c :: cs => if p == c then dropPrefixL ps cs else none

/-- Strip the deferred-reversal marker, if present. -/
def stripRev (g : String) : Option String :=
  (dropPrefixL revPrefix.toList g.toList).map String.ofList

/-- Toggle the deferred-reversal marker on a gadget name. -/
def toggleRev (g : String) : String :=
  match stripRev g with
  | some g0 => g0
  | none    => revPrefix ++ g

/-! ### FIX 3 — the OPAQUE call, as a derived form -/

/-- Strip the opaque-call marker, if present. -/
def stripHold (g : String) : Option String :=
  (dropPrefixL opaquePrefix.toList g.toList).map String.ofList

/-- **`hold g[args] @ m` — the OPAQUE call.**  Emits `Circ.call g args`; the gadget body is NOT
    expanded, which is exactly what the frozen `Exercise.Programs.shor` does with `modMulMCP`.
    Restricted to the identity map (see `opaquePrefix`), which `Elab.inlineS` enforces. -/
def hold (g : String) (args : List GExpr) (m : SMap) : SCirc :=
  .callG (opaquePrefix ++ g) args m

/-- Does this term contain NO held call?  `Circ.classicalOK` returns `false` on `.call` BY DESIGN
    (GateLang.lean:717-721: returning `true` made the check vacuous on any program that is a
    sequence of calls), so the classical-slot guarantee is stated for hold-free programs and the
    held case is reported rather than papered over. -/
def holdFree : SCirc → Bool
  | .skip           => true
  | .gate _ _       => true
  | .measure _ _    => true
  | .seq a b        => a.holdFree && b.holdFree
  | .ite _ a b      => a.holdFree && b.holdFree
  | .ctrl _ b       => b.holdFree
  | .when_ _ b      => b.holdFree
  | .for_ _ _ _ b   => b.holdFree
  | .callG g _ _    => (stripHold g).isNone

/-- **`inv b` — structural reverse, TOTAL, at elaboration time** (LANGUAGE.md §2: a program
    TRANSFORMATION, not a term former).

    At a `callG` it cannot reverse anything yet — the body is not inlined — so instead of returning
    the FORWARD call (the silent-identity defect `Circ.inv`'s constructor exists to avoid) it flips
    the deferred-reversal marker on the callee's name.  The inliner then does `reverse ∘ inline`,
    which is the only correct order.  `toggleRev` is an involution, so `revC (revC c) = c` on calls.

    `Rz`, `measure` and `when_` are returned UNCHANGED, exactly as `Circ.reverse` does;
    `revOk` is the guard that says the result really is the inverse. -/
def revC : SCirc → SCirc
  | .skip          => .skip
  | .seq a b       => .seq b.revC a.revC
  | .gate g q      => .gate g q
  | .ctrl c b      => .ctrl c b.revC
  | .measure q s   => .measure q s
  | .when_ s b     => .when_ s b.revC
  | .ite p a b     => .ite p a.revC b.revC
  | .for_ v lo hi b =>
      -- ⚠ `(lo + hi) - 1 - v` — `Circ.reverse`'s own mirror (GateLang.lean:893-899).  With FIX 1's
      -- explicit `lo` the surface can now state it; before, only the `lo = 0` special case existed.
      .for_ v lo hi (b.revC.substE [(v, .sub (.sub (.add lo hi) (.lit 1)) (.var v))])
  | .callG g as m  => .callG (toggleRev g) as m

/-- `revC` really is the inverse here — mirrors `Circ.reverseOk` (GateLang.lean:621).  A `callG`
    is ACCEPTED (unlike `Circ`'s `.call`) because the surface's marker survives inlining; the
    inliner checks the callee's body instead. -/
def revOk : SCirc → Bool
  | .gate (.Rz _) _ => false
  | .measure _ _    => false
  | .when_ _ b      => b.revOk
  | .ctrl _ b       => b.revOk
  | .ite _ a b      => a.revOk && b.revOk
  | .seq a b        => a.revOk && b.revOk
  | .for_ _ _ _ b   => b.revOk
  | _               => true

/-! ### FIX 1 — the surface's OWN printer.  No `..<` occurs in it; `for lo <= i < hi:` is the
canonical rendering and the sugar prints in its DESUGARED form, because a printer that hides the
elaborated term is the defect `GExpr.prettyP`'s header records (a wire index silently off, and
invisible in the printed circuit). -/

end SCirc

/-- Indent by `d` levels. -/
def indent : Nat → String
  | 0     => ""
  | n + 1 => indent n ++ "  "

/-- Render a surface predicate (`SPred`'s `not` is printed, not elaborated away). -/
def SPred.pretty : SPred → String
  | .testBit c n => "bit " ++ n.pretty ++ " of " ++ c.pretty
  | .isZero e    => e.pretty ++ " = 0"
  | .nonzero e   => e.pretty ++ " ≠ 0"
  | .not p       => "not (" ++ p.pretty ++ ")"

/-- Render a map use. -/
def SMap.pretty : SMap → String
  | .named n args => n ++ "(" ++ String.intercalate ", " (args.map GExpr.pretty) ++ ")"
  | .inline m     => "(" ++ m.pretty ++ ")"

/-- Render a gate. -/
def SGate.pretty (q : GExpr) : SGate → String
  | .X    => "X " ++ q.pretty
  | .H    => "H " ++ q.pretty
  | .Rz k => "Rz " ++ q.pretty ++ " " ++ k.pretty

namespace SCirc

/-- **The surface printer.**  `d` is the indentation depth. -/
def prettyAt (d : Nat) : SCirc → String
  | .skip          => indent d ++ "skip"
  | .seq a b       => prettyAt d a ++ "\n" ++ prettyAt d b
  | .gate g q      => indent d ++ g.pretty q
  | .ctrl c b      => indent d ++ "ctrl " ++ c.pretty ++ ":\n" ++ prettyAt (d+1) b
  | .measure q s   => indent d ++ "measure " ++ q.pretty ++ " -> " ++ s
  | .when_ s b     => indent d ++ "when " ++ s ++ ":\n" ++ prettyAt (d+1) b
  | .ite p a b     => indent d ++ "if " ++ p.pretty ++ ":\n" ++ prettyAt (d+1) a ++
                      "\n" ++ indent d ++ "else:\n" ++ prettyAt (d+1) b
  | .for_ v lo hi b =>
      -- ⚠ `lo <= v < hi`, never `lo ..< hi`.  BOTH bounds always printed.
      indent d ++ "for " ++ lo.pretty ++ " <= " ++ v ++ " < " ++ hi.pretty ++ ":\n" ++
        prettyAt (d+1) b
  | .callG g as m  =>
      match stripHold g with
      | some g0 => indent d ++ "hold " ++ g0 ++ "[" ++
                     String.intercalate ", " (as.map GExpr.pretty) ++ "] @ " ++ m.pretty
      | none    => indent d ++ g ++ "[" ++
                     String.intercalate ", " (as.map GExpr.pretty) ++ "] @ " ++ m.pretty

/-- Render a surface circuit. -/
def pretty (c : SCirc) : String := prettyAt 0 c

end SCirc

/-! ## §6. Gadgets — a WIDTH plus a body over local wires `0 … w-1` -/

/-- `gadget name[width](params): body`.  The body may mention only local wires `0 … width-1`;
    `Elab.lean`'s checker emits that as an obligation where it cannot discharge it. -/
structure SGadgetDef where
  name   : String
  params : List String
  /-- The QUBIT width, an expression over `params` (`swap[2]` is `lit 2`; `qftInv[n]` is
      `var "n"`). -/
  width  : GExpr
  /-- The CLASSICAL width — `gadget release[q: 3, c: 1]` is `cwidth := .lit 1`: how many distinct
      records the body may bind.  DEFAULTED to `0`, so a gadget that never measures declares
      nothing and every existing literal is unchanged.  Checked by `cwidthViolations` (§6b), which
      is where the scope of this field — and what it deliberately does NOT do — is written down. -/
  cwidth : GExpr := .lit 0
  body   : SCirc
  doc    : String := ""
deriving Repr

/-- The gadget environment. -/
abbrev SGadgetEnv := List SGadgetDef

/-- Look a gadget up by name. -/
def SGadgetEnv.find (genv : SGadgetEnv) (n : String) : Option SGadgetDef :=
  genv.find? (fun d => d.name == n)

/-- Look a map up by name. -/
def SMapEnv.find (menv : SMapEnv) (n : String) : Option MapDef :=
  menv.find? (fun d => d.name == n)

/-! ## §6b. THE DECLARED CLASSICAL REGISTER

`SGadgetDef.width` declares the QUBIT width.  `cwidth` declares the CLASSICAL one: how many
records the gadget's body is entitled to bind.  Both are expressions over `params`.

★ **WHAT THIS DOES AND DOES NOT DO — the honest scope, because the proposal that asked for it
over-promised on one half.**

  * It DOES make the register a DECLARATION the checker reads, with an attributable refusal
    (`cwidthViolations` names the gadget, the number, and the records).
  * It DOES pair with the α-renaming in `Elab.lean` to close read-without-bind: a `when s:` whose
    `s` no gadget binds used to resolve against whatever the CALLER had live
    (`Core/Smoke.lean` §4b is the compiled witness).
  * It does NOT reach the emitted `Circ`, and MUST NOT.  `Circ.classicalOK`
    (`GateLang.lean:1012`) is `.measure q c => q == c`, and `cif c` lowers to `Com.meas c` —
    a record index that is not the measured qubit would condition the reset on an UNRELATED
    WIRE.  So `elabCore`'s choice of the measured wire as the slot is not an aliasing accident
    to be removed; it is the invariant.  ⇒ "`mz`'s aliasing becomes unrepresentable" is not
    achievable and not desirable; what is achievable is that the SURFACE never names a wire as
    a destination, which `SCirc.measure : GExpr → String → SCirc` already guarantees by type.
  * It does NOT split `Circ.wires` into a qubit column and a record column.  That does not need
    a language change either — `Circ.qubitWires`/`qubitFootprint` (`GateLang.lean:1115`/`:1142`)
    and `Circ.measSlots` (`Elaborate.lean:62`) already exist for exactly that question. -/

/-- The classical records this body BINDS, in program order, DUPLICATES KEPT — a record bound
    twice is itself a defect shape, the same convention `Circ.measSlots` uses. -/
def SCirc.boundSlots : SCirc → List String
  | .skip | .gate _ _ | .callG _ _ _ => []
  | .measure _ s          => [s]
  | .seq a b | .ite _ a b => a.boundSlots ++ b.boundSlots
  | .ctrl _ b | .when_ _ b | .for_ _ _ _ b => b.boundSlots

/-- The classical records this body READS. -/
def SCirc.readSlots : SCirc → List String
  | .skip | .gate _ _ | .measure _ _ | .callG _ _ _ => []
  | .seq a b | .ite _ a b => a.readSlots ++ b.readSlots
  | .ctrl _ b | .for_ _ _ _ b => b.readSlots
  | .when_ s b            => s :: b.readSlots

/-- The DISTINCT records a gadget binds. -/
def SGadgetDef.records (d : SGadgetDef) : List String := d.body.boundSlots.eraseDups

/-- ★ **THE ATTRIBUTABLE REFUSAL.**  `[]` means the declaration is honest.  A non-empty result
    names the gadget AND the witness, never merely "failed" — `Core/WF.lean:22` is explicit that
    a refusal which cannot say WHY is indistinguishable from a bug.

    Two independent checks:
      * the gadget binds more distinct records than it declared (only checked when `cwidth` is a
        closed literal — a symbolic `cwidth` is not refused, it is simply not decided here);
      * the gadget READS a record it does not BIND. -/
def SGadgetDef.cwidthViolations (d : SGadgetDef) : List String :=
  let recs := d.records
  let unbound := d.body.readSlots.eraseDups.filter (fun s => !recs.contains s)
  (match litWidth d.cwidth with
   | some k =>
       if Nat.ble recs.length k then []
       else [d.name ++ ": declares c:" ++ toString k ++ " but binds " ++
               toString recs.length ++ " record(s): " ++ String.intercalate ", " recs]
   | none => [])
  ++ unbound.map (fun s => d.name ++ ": reads record `" ++ s ++ "` that it does not bind")

/-- …over a whole gadget environment. -/
def SGadgetEnv.cwidthViolations (genv : SGadgetEnv) : List String :=
  genv.flatMap SGadgetDef.cwidthViolations

/-! ## §7. THE INJECTIVITY ANALYSIS — what lets the checker DISCHARGE rather than assume

`LANGUAGE.md` §3 is explicit that injectivity is not decidable in general (`pair(i, n-1-i)` is
injective only under the loop bound).  What IS decidable is the affine shape, and this section
proves it: `affineOf` extracts `(c, k)` with `eval e[#i ↦ n] = c·n + eval k`, and a map with
`c ≥ 1` is injective.  Everything else becomes a residual obligation in `Elab.lean`. -/

/-- Extract a syntactic literal. -/
private def litOf : GExpr → Option Nat
  | .lit n => some n
  | _      => none

/-- The `#i`-FREE combination rule: an operator that is not affine-compatible (`sub`, `div`, `pow`,
    `mod`, and the general `mul`) is analysable only when BOTH operands are constant in `#i`. -/
private def constOnly : Option (Nat × GExpr) → Option (Nat × GExpr) →
    (GExpr → GExpr → GExpr) → Option (Nat × GExpr)
  | some (0, ka), some (0, kb), mk => some (0, mk ka kb)
  | _,            _,            _  => none

/-- **Affine analysis in `#i`.**  `affineOf e = some (c, k)` ⟹ `e` evaluates to `c·n + k` when
    `#i = n` (`affineOf_eval` proves it).  `none` means "not recognised" — never "not injective".

    ⚠ `sub` is accepted ONLY when BOTH sides are `#i`-free.  `#i - 1` is deliberately NOT
    recognised: `Nat` subtraction truncates, so `(c·n + ka) - kb ≠ c·n + (ka - kb)` in general
    (at `c=1, n=5, ka=0, kb=3` the two sides are 2 and 5).  That is the same truncation trap the
    printer bug at GateLang.lean:77-85 was: a wire index silently off, invisible in the output. -/
def affineOf : GExpr → Option (Nat × GExpr)
  | .var s   => if s = idxVar then some (1, .lit 0) else some (0, .var s)
  | .lit n   => some (0, .lit n)
  | .add a b =>
      match affineOf a, affineOf b with
      | some (ca, ka), some (cb, kb) => some (ca + cb, .add ka kb)
      | _, _ => none
  | .mul a b =>
      match affineOf a, affineOf b with
      | some (ca, ka), some (cb, kb) =>
          match litOf ka, litOf kb with
          | some m, _    => if ca = 0 then some (m * cb, .mul (.lit m) kb) else none
          | none, some m => if cb = 0 then some (ca * m, .mul ka (.lit m)) else none
          | none, none   => constOnly (some (ca, ka)) (some (cb, kb)) .mul
      | _, _ => none
  | .sub a b => constOnly (affineOf a) (affineOf b) .sub
  | .div a b => constOnly (affineOf a) (affineOf b) .div
  | .pow a b => constOnly (affineOf a) (affineOf b) .pow
  | .mod a b => constOnly (affineOf a) (affineOf b) .mod
  | .idx n i =>
      match affineOf i with
      | some (0, ki) => some (0, .idx n ki)
      | _            => none

/-! ## §7b. ★★★ THE WIRE-EXPRESSION NORMALISER — what unblocks `@map` placement

⚠⚠ **THIS IS THE BLOCKER SYNTAX_PROPOSAL §2 RAN INTO, AND IT IS NOT WHERE IT LOOKS.**
A two-band placement `i ↦ i + [i ≥ n]·(anc − n)` — with `[i ≥ n] = (i − (n−1)) − (i − n)` over ℕ —
IS expressible today: `MapExpr.gen` takes an arbitrary `GExpr` and ℕ-`sub` truncates, so the
indicator is a closed form.  What fails is that `MapExpr.apply` is `GExpr.subst`, which does **no
arithmetic**: at local wire `0` the elaborated index is the unreduced
`0 + ((0 - (n-1)) - (0 - n))·(anc - n)` where the frozen circuit has `0`.  The VALUES agree; the
SYNTAX does not, so the ports-exactly `rfl` fails.

⇒ The fix is a NORMALISER, not a new `MapExpr` constructor and not named bands (named bands hit the
SAME wall: substituting `#i ↦ b + i` at a literal gives `b + 0`, not `b`).

`normE` folds closed sub-expressions to literals and applies the unit/zero laws.  It is deliberately
SYNTACTIC and total — no environment, no evaluation of anything open — so it can run inside the
elaborator, and `normE_eval` proves it changes no value in any environment. -/

/-- Constant-fold and apply unit/zero laws to a wire expression.

    ⚠ EVERY RULE HERE IS ℕ-SOUND, and `sub` is where that matters: `0 - b = 0` and `a - 0 = a` both
    hold in ℕ, but `a - b + b = a` does NOT, so no such rule appears.  ℕ truncation is the same trap
    `affineOf` refuses `sub` for. -/
def normE : GExpr → GExpr
  | .var s   => .var s
  | .lit n   => .lit n
  | .add a b =>
      match normE a, normE b with
      | .lit 0, b' => b'
      | a', .lit 0 => a'
      | .lit x, .lit y => .lit (x + y)
      | a', b' => .add a' b'
  | .sub a b =>
      match normE a, normE b with
      | .lit 0, _ => .lit 0            -- ℕ: `0 - b = 0`
      | a', .lit 0 => a'
      | .lit x, .lit y => .lit (x - y)
      | a', b' => .sub a' b'
  | .mul a b =>
      match normE a, normE b with
      | .lit 0, _ => .lit 0
      | _, .lit 0 => .lit 0
      | .lit 1, b' => b'
      | a', .lit 1 => a'
      | .lit x, .lit y => .lit (x * y)
      | a', b' => .mul a' b'
  | .div a b =>
      match normE a, normE b with
      | a', .lit 1 => a'
      | .lit x, .lit y => .lit (x / y)
      | a', b' => .div a' b'
  | .pow a b =>
      match normE a, normE b with
      | _, .lit 0 => .lit 1
      | a', .lit 1 => a'
      | .lit x, .lit y => .lit (x ^ y)
      | a', b' => .pow a' b'
  | .mod a b =>
      match normE a, normE b with
      | .lit x, .lit y => .lit (x % y)
      | a', b' => .mod a' b'
  | .idx n i => .idx n (normE i)

/-- ★★★ **SOUNDNESS — `normE` CHANGES NO VALUE, IN ANY ENVIRONMENT.**  This is what lets the
    elaborator normalise a placed wire without changing what the circuit means. -/
theorem normE_eval : ∀ (e : GExpr) (env : VarEnv) (aenv : ArrEnv),
    (normE e).eval env aenv = e.eval env aenv := by
  intro e
  induction e with
  | var s => intro _ _; rfl
  | lit n => intro _ _; rfl
  | idx n i ih => intro env aenv; simp [normE, GExpr.eval, ih]
  | add a b iha ihb =>
      intro env aenv
      show (normE (a.add b)).eval env aenv = a.eval env aenv + b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [GExpr.eval]
  | sub a b iha ihb =>
      intro env aenv
      show (normE (a.sub b)).eval env aenv = a.eval env aenv - b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [GExpr.eval]
  | mul a b iha ihb =>
      intro env aenv
      show (normE (a.mul b)).eval env aenv = a.eval env aenv * b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [GExpr.eval]
  | div a b iha ihb =>
      intro env aenv
      show (normE (a.div b)).eval env aenv = a.eval env aenv / b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [GExpr.eval]
  | pow a b iha ihb =>
      intro env aenv
      show (normE (a.pow b)).eval env aenv = a.eval env aenv ^ b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [GExpr.eval]
  | mod a b iha ihb =>
      intro env aenv
      show (normE (a.mod b)).eval env aenv = a.eval env aenv % b.eval env aenv
      rw [← iha env aenv, ← ihb env aenv]
      simp only [normE]
      split <;> simp_all [GExpr.eval]

/-! ### Soundness of the analysis

`affineOf_eval` is what turns "the checker DISCHARGES injectivity" from a claim into a fact: the
extracted `(c, k)` really does describe the map's meaning, so `affine_injective` applies to the
map itself and not merely to a pair of numbers someone hoped described it. -/

private theorem litOf_eval {e : GExpr} {m : Nat} (h : litOf e = some m)
    (env : VarEnv) (aenv : ArrEnv) : e.eval env aenv = m := by
  cases e <;> simp [litOf] at h
  subst h; simp [GExpr.eval]

private theorem constOnly_eval {oa ob : Option (Nat × GExpr)} {mk : GExpr → GExpr → GExpr}
    {c : Nat} {k : GExpr} (h : constOnly oa ob mk = some (c, k)) :
    ∃ ka kb, oa = some (0, ka) ∧ ob = some (0, kb) ∧ c = 0 ∧ k = mk ka kb := by
  unfold constOnly at h
  split at h
  · rename_i ka kb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨ka, kb, rfl, rfl, h.1.symm, h.2.symm⟩
  · simp at h

/-- **Soundness of the affine analysis** — see the section header. -/
theorem affineOf_eval : ∀ (e : GExpr) (c : Nat) (k : GExpr),
    affineOf e = some (c, k) →
    ∀ (env : VarEnv) (aenv : ArrEnv) (n : Nat),
      e.eval ((idxVar, n) :: env) aenv = c * n + k.eval env aenv := by
  intro e
  induction e with
  | var s =>
      intro c k h env aenv n
      by_cases hs : s = idxVar
      · subst hs
        have hA : affineOf (GExpr.var idxVar) = some (1, GExpr.lit 0) := by simp [affineOf]
        rw [hA] at h
        injection h with h1
        injection h1 with h1 h2
        subst h1; subst h2
        simp [GExpr.eval]
      · have hA : affineOf (GExpr.var s) = some (0, GExpr.var s) := by simp [affineOf, hs]
        rw [hA] at h
        injection h with h1
        injection h1 with h1 h2
        subst h1; subst h2
        have hne : ¬ ((idxVar == s) = true) := by
          simp only [beq_iff_eq]; intro hc; exact hs hc.symm
        simp [GExpr.eval, hne]
  | lit m =>
      intro c k h env aenv n
      simp only [affineOf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      simp [GExpr.eval]
  | add a b iha ihb =>
      intro c k h env aenv n
      simp only [affineOf] at h
      cases ha : affineOf a with
      | none => rw [ha] at h; simp at h
      | some pa =>
        cases hb : affineOf b with
        | none => rw [ha, hb] at h; simp at h
        | some pb =>
          obtain ⟨ca, ka⟩ := pa
          obtain ⟨cb, kb⟩ := pb
          rw [ha, hb] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          subst h1; subst h2
          simp only [GExpr.eval, iha ca ka ha env aenv n, ihb cb kb hb env aenv n]
          rw [Nat.add_mul]
          simp [Nat.add_assoc, Nat.add_left_comm]
  | mul a b iha ihb =>
      intro c k h env aenv n
      simp only [affineOf] at h
      cases ha : affineOf a with
      | none => rw [ha] at h; simp at h
      | some pa =>
        cases hb : affineOf b with
        | none => rw [ha, hb] at h; simp at h
        | some pb =>
          obtain ⟨ca, ka⟩ := pa
          obtain ⟨cb, kb⟩ := pb
          rw [ha, hb] at h
          dsimp only at h
          have ea := iha ca ka ha env aenv n
          have eb := ihb cb kb hb env aenv n
          simp only [GExpr.eval, ea, eb]
          cases hka : litOf ka with
          | some m =>
              rw [hka] at h
              dsimp only at h
              by_cases hc0 : ca = 0
              · rw [if_pos hc0] at h
                injection h with h1
                injection h1 with h1 h2
                subst h1; subst h2; subst hc0
                rw [litOf_eval hka env aenv]
                simp only [GExpr.eval, Nat.zero_mul, Nat.zero_add, Nat.mul_add]
                rw [← Nat.mul_assoc]
              · rw [if_neg hc0] at h; exact absurd h (by simp)
          | none =>
              rw [hka] at h
              cases hkb : litOf kb with
              | some m =>
                  rw [hkb] at h
                  dsimp only at h
                  by_cases hc0 : cb = 0
                  · rw [if_pos hc0] at h
                    injection h with h1
                    injection h1 with h1 h2
                    subst h1; subst h2; subst hc0
                    rw [litOf_eval hkb env aenv]
                    simp only [GExpr.eval, Nat.zero_mul, Nat.zero_add, Nat.add_mul]
                    rw [Nat.mul_assoc, Nat.mul_comm n m, ← Nat.mul_assoc]
                  · rw [if_neg hc0] at h; exact absurd h (by simp)
              | none =>
                  rw [hkb] at h
                  dsimp only at h
                  obtain ⟨ka2, kb2, h1, h2, h3, h4⟩ := constOnly_eval h
                  injection h1 with e1
                  injection h2 with e2
                  injection e1 with e1a e1b
                  injection e2 with e2a e2b
                  subst e1a; subst e1b; subst e2a; subst e2b; subst h3; subst h4
                  simp [GExpr.eval]
  | sub a b iha ihb =>
      intro c k h env aenv n
      simp only [affineOf] at h
      obtain ⟨ka, kb, ha, hb, h3, h4⟩ := constOnly_eval h
      subst h3; subst h4
      simp only [GExpr.eval, iha 0 ka ha env aenv n, ihb 0 kb hb env aenv n]
      simp
  | div a b iha ihb =>
      intro c k h env aenv n
      simp only [affineOf] at h
      obtain ⟨ka, kb, ha, hb, h3, h4⟩ := constOnly_eval h
      subst h3; subst h4
      simp only [GExpr.eval, iha 0 ka ha env aenv n, ihb 0 kb hb env aenv n]
      simp
  | pow a b iha ihb =>
      intro c k h env aenv n
      simp only [affineOf] at h
      obtain ⟨ka, kb, ha, hb, h3, h4⟩ := constOnly_eval h
      subst h3; subst h4
      simp only [GExpr.eval, iha 0 ka ha env aenv n, ihb 0 kb hb env aenv n]
      simp
  | mod a b iha ihb =>
      intro c k h env aenv n
      simp only [affineOf] at h
      obtain ⟨ka, kb, ha, hb, h3, h4⟩ := constOnly_eval h
      subst h3; subst h4
      simp only [GExpr.eval, iha 0 ka ha env aenv n, ihb 0 kb hb env aenv n]
      simp
  | idx nm i ih =>
      intro c k h env aenv n
      simp only [affineOf] at h
      cases hi : affineOf i with
      | none => rw [hi] at h; simp at h
      | some pi =>
        obtain ⟨ci, ki⟩ := pi
        cases ci with
        | succ _ => rw [hi] at h; simp at h
        | zero =>
          rw [hi] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          subst h2
          simp only [GExpr.eval, ih 0 ki hi env aenv n, Nat.zero_mul, Nat.zero_add, ← h1]

/-- **A strictly-monotone affine map is injective.**  `shift(a)` is `c = 1`; `interleave(k)` is
    `c = 3`; the identity is `c = 1, k = 0`. -/
theorem affine_injective {c k i j : Nat} (hc : 1 ≤ c) (h : c * i + k = c * j + k) : i = j := by
  have h' : c * i = c * j := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) h'

/-- **A strictly-monotone affine map with `c·(w-1) + k < W` lands inside `[0, W)`.** -/
theorem affine_image_lt {c k w W i : Nat} (hi : i < w) (h : c * (w - 1) + k < W) :
    c * i + k < W := by
  have h1 : i ≤ w - 1 := by omega
  have h2 : c * i ≤ c * (w - 1) := Nat.mul_le_mul_left c h1
  omega

/-! ### FIX 3 — recognising the IDENTITY map, which is the only placement an opaque call admits

`MapExpr.apply` places a gadget by SUBSTITUTING into its body.  An opaque call has no body here, so
there is nothing to substitute into and no `Circ` node left in this fragment that could carry the
offset instead (`.embed` is excluded — `Elab.lean`'s header says why).  `Elab.inlineS` therefore
refuses a held call under anything but the identity, and this is the decision procedure. -/

/-- Is this map the identity on every index?  Recognised through the SAME affine analysis the
    injectivity discharge uses — `c = 1`, `k` closed and zero — so `id`, `shift(0)` and any other
    spelling of `i ↦ i` are all accepted, and nothing else is. -/
def isIdentityMap : MapExpr → Bool
  | .gen e =>
      match affineOf e with
      | some (c, k) => (c == 1) && closedE k && (k.eval [] [] == 0)
      | none        => false
  | .table _ => false

/-- **…and a map it accepts really is the identity**, at every index and in every environment.
    Without this the restriction would be a naming convention; with it, `hold g @ id` provably
    places `g` where an un-expanded `Circ.call` puts it. -/
theorem isIdentityMap_evalAt : ∀ (m : MapExpr), isIdentityMap m = true →
    ∀ (env : VarEnv) (aenv : ArrEnv) (i : Nat), m.evalAt env aenv i = i := by
  intro m h env aenv i
  cases m with
  | table es => simp [isIdentityMap] at h
  | gen e =>
    simp only [isIdentityMap] at h
    cases hc : affineOf e with
    | none => rw [hc] at h; simp at h
    | some p =>
      obtain ⟨c, k⟩ := p
      rw [hc] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hc1, hk⟩, hk0⟩ := h
      subst hc1
      simp only [MapExpr.evalAt, affineOf_eval e 1 k hc env aenv i]
      rw [closedE_eval k hk env aenv, hk0]
      simp

end Exercise.Core
