/-
  Exercise.Core.Linear — LANE LIN: LEVEL 3 (LINEARITY), A MINIMAL DEMO AND ITS HONEST CEILING.
  ═══════════════════════════════════════════════════════════════════════════════════════════════
  The claim under test (owner question, level L3):

    "with linear qubit resources, `ctrl q (X q)` HAS NO TYPING DERIVATION, and ancilla cleanliness
     becomes a typing rule rather than an obligation no value proof can detect."

  ★ WHAT THIS FILE ESTABLISHES (each one is a theorem or a `#guard_msgs`-checked rejection below):

    1. §1  A linear DRAW relation `Take Γ q Δ` — "wire `q` is available in `Γ`; taking it leaves
           `Δ`".  Two SEQUENTIAL draws are distinct: `Take.draws_distinct`.  This is the whole
           mechanism.  No decision procedure, no `≠` hypothesis at the gate — distinctness is a
           THEOREM about the syntax.
    2. §1  ⚠ …but only relative to a duplicate-free context.  `Take.dup_defeats_linearity`
           exhibits `Γ = [0,0]` where two draws BOTH return wire 0.  So "one token per physical
           qubit" is itself an ambient obligation that linearity assumes rather than supplies.
    3. §2  `LinC Γ` — a circuit over the available set `Γ`, whose `ctrl` is LANGUAGE.md's CORE
           CONSTRUCTOR 4 (`ctrl c b` with `b` an ARBITRARY circuit, not a two-qubit gate): the body
           is typed at `Δ`, the context after the control has been drawn out.  Three
           `#guard_msgs`-checked rejections in §2.4 — `ctrl 0 (X 0)` itself, the derived `CX 0 0`,
           and a `CCX` aliasing at DEPTH TWO.  All three are elaboration failures, not obligations.
    4. §2  `touchedW_eraseAt` (confinement: an erased circuit reaches only its OWN context) and
           `linear_no_self_ctrl` — EVERY `LinC Γ` over a duplicate-free `Γ` erases to a `Circ`
           with no self-controlled node, at EVERY nesting depth and EVERY placement offset.
           Compare `shipped_pathology_is_rejected`: the term the five shipped guards accept.
           `aliasC_breaks_it` attributes the guarantee to ONE index (`body : LinC Δ`).
    5. §3  ⚠ THE CEILING.  At SYMBOLIC width the context is `List.range n` and `Take` must be
           CONSTRUCTED rather than searched.  `drawTwo` is that constructor — and it takes
           `a ≠ b` as an EXPLICIT ARGUMENT.  The obligation returns verbatim.
    6. §3  The one shape that does survive: a CELL-STRUCTURED register (`cellsAt`).  Within-cell
           distinctness is structural at symbolic `k`, and `cells_no_self_ctrl` holds for ALL `n`
           and ALL `k` — no obligation.  That is the L2 "affine strided" hypothesis obtained
           structurally rather than by a decision procedure.

  ★ WHAT THIS FILE DOES **NOT** ESTABLISH — stated here so no reader has to discover it:

    · ANCILLA CLEANLINESS IS NOT HERE, AND NO LINEAR TYPE SYSTEM DELIVERS IT.  Linearity forces
      an ancilla to be explicitly CONSUMED; it says nothing about the STATE it is consumed in.
      That is not a limitation of this demo — it is the published position of the strongest system
      in the field.  Proto-Quipper-D (Fu–Kishida–Ross–Selinger, linear DEPENDENT types,
      arXiv:2005.08396) says so in as many words:

        "it could happen that a qubit that is supposed to be returned in state |0⟩ is returned in
         some other state.  Since semantic correctness is in general undecidable, Proto-Quipper-D
         makes no attempt to prove it."

      QWIRE needed a second paper for the same gap (ReQWIRE, QPL 2018, arXiv:1901.10118: "existing
      languages do not provide the tools to verify these assertions").  Silq's automatic
      uncomputation covers only `qfree` values — which EXCLUDES the measurement-based uncomputation
      that Gidney-2025 and GE2021 are built on.  §3.4 records the mechanism that does work.
    · NO SEMANTIC BRIDGE.  `noSelfCtrl` is a SYNTACTIC predicate (it compares `GExpr`s
      structurally, so `a+0` and `a` read as different wires) — deliberately, because the
      shipped `Circ.toGate` DROPS `ctrl` (GateLang.lean:313: `| .ctrl _ b => b.toGate env`), so
      there is no sound denotational bridge available for an aliasing property.
    · `LinC` IS A FRONT END, NOT A SEMANTICS.  It ERASES into the existing `Circ`.  Nothing here
      adds a second proof path; that is the point.

  DEPENDS ON: `Exercise.Core.Syntax` (for `SGate` and `Circ`) and the axiom gate.  §4 is the
  ledger and the `#verify_clean` roll-call.  Nothing in `FormalRV/` moves; nothing depends on this
  module.
-/
import Exercise.Core.Syntax
import FormalRV.Verifier.ProofGate

namespace Exercise.Core.Linear

open FormalRV.Shor.Program.GateLang
open Exercise.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §1. THE LINEAR CONTEXT — one draw relation, and the theorem that makes it work -/

/-- The set of wires still AVAILABLE.  A list, not a `Finset`, because the linear discipline is
    about *positions*: `Take` walks it. -/
abbrev Ctx := List Nat

/-- **The linear draw.**  `Take Γ q Δ` : wire `q` is available in `Γ`, and removing it leaves `Δ`.

    This is `List.erase` reified as DATA rather than computed as a function, and that is the whole
    trick: a term of type `Take Γ q Δ` is a *derivation*, so "there is no way to take `q` twice"
    becomes "there is no closed term of the second type", which the elaborator reports. -/
inductive Take : Ctx → Nat → Ctx → Type where
  /-- Take the head. -/
  | here  {q : Nat} {Γ : Ctx} : Take (q :: Γ) q Γ
  /-- Skip the head and take from the tail. -/
  | there {p q : Nat} {Γ Δ : Ctx} (t : Take Γ q Δ) : Take (p :: Γ) q (p :: Δ)

/-- Instance-search wrapper, so a program can name wires (`linCX 0 1`) and let the elaborator find
    the derivation.  `Δ` is an `outParam`: the REMAINING context is *computed by search*, which is
    what makes the aliasing rejection a plain synthesis failure rather than a proof burden. -/
class HasTake (Γ : Ctx) (q : Nat) (Δ : outParam Ctx) where
  take : Take Γ q Δ

instance instTakeHere (q : Nat) (Γ : Ctx) : HasTake (q :: Γ) q Γ := ⟨.here⟩

instance instTakeThere (p q : Nat) (Γ Δ : Ctx) [h : HasTake Γ q Δ] :
    HasTake (p :: Γ) q (p :: Δ) := ⟨.there h.take⟩

/-! ### §1.1 The mechanism theorems -/

/-- A draw witnesses membership. -/
theorem Take.mem {Γ Δ : Ctx} {q : Nat} : Take Γ q Δ → q ∈ Γ := by
  intro t; induction t with
  | here => exact List.mem_cons_self
  | there _ ih => exact List.mem_cons_of_mem _ ih

/-- What remains was already there. -/
theorem Take.subset {Γ Δ : Ctx} {q x : Nat} : Take Γ q Δ → x ∈ Δ → x ∈ Γ := by
  intro t; induction t with
  | here => intro h; exact List.mem_cons_of_mem _ h
  | there _ ih =>
      intro h
      rcases List.mem_cons.1 h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- Drawing preserves duplicate-freeness. -/
theorem Take.nodup {Γ Δ : Ctx} {q : Nat} (t : Take Γ q Δ) : Γ.Nodup → Δ.Nodup := by
  induction t with
  | here => intro h; exact (List.nodup_cons.1 h).2
  | there t ih =>
      intro h
      rcases List.nodup_cons.1 h with ⟨hp, hΓ⟩
      exact List.nodup_cons.2 ⟨fun hm => hp (t.subset hm), ih hΓ⟩

/-- **A drawn wire is GONE.**  This is the step that duplicate-freeness pays for. -/
theorem Take.not_mem {Γ Δ : Ctx} {q : Nat} (t : Take Γ q Δ) : Γ.Nodup → q ∉ Δ := by
  induction t with
  | here => intro h; exact (List.nodup_cons.1 h).1
  | there t ih =>
      intro h hm
      rcases List.nodup_cons.1 h with ⟨hp, hΓ⟩
      rcases List.mem_cons.1 hm with h1 | h1
      · exact hp (h1 ▸ t.mem)
      · exact ih hΓ h1

/-- ★ **THE MECHANISM.**  Two draws in SEQUENCE return DISTINCT wires.

    No `≠` hypothesis is written at the gate, no index arithmetic is decided, no map is checked
    for injectivity: the second draw ranges over a context from which the first wire has already
    been removed.  This is precisely what widths-and-maps (L2) cannot do, because `ctrl 0 (X 0)`
    is a well-typed body at width 1 *before any placement*. -/
theorem Take.draws_distinct {Γ Δ Θ : Ctx} {a b : Nat}
    (hΓ : Γ.Nodup) (ta : Take Γ a Δ) (tb : Take Δ b Θ) : a ≠ b := by
  intro h; exact ta.not_mem hΓ (h ▸ tb.mem)

/-- ⚠ **AND ITS PRICE — the hypothesis is load-bearing, with a witness.**

    `Γ = [0, 0]` is a context that hands out wire `0` twice.  Both draws succeed and both return
    `0`, so `Take.draws_distinct` is FALSE without `Nodup`.  The consequence for a real system:
    "one token per physical qubit" is an invariant of the ALLOCATOR, and a linear type system
    assumes it rather than establishing it.  A duplicated token is a cloning bug that linearity
    does not see. -/
theorem Take.dup_defeats_linearity :
    ∃ (Γ Δ Θ : Ctx) (a b : Nat), Nonempty (Take Γ a Δ) ∧ Nonempty (Take Δ b Θ) ∧ a = b :=
  ⟨[0, 0], [0], [], 0, 0, ⟨.here⟩, ⟨.here⟩, rfl⟩

/-! ## §2. A LINEAR CIRCUIT LANGUAGE, AND THE REJECTION -/

/-- Place a one-qubit gate of the surface alphabet on a concrete wire.
    (A free function, not `SGate.onWire`: dot notation would demand the `Exercise.Core` namespace
    and this module must not extend it.) -/
def place (g : SGate) (q : Nat) : Circ :=
  match g with
  | .X    => .X (.lit q)
  | .H    => .H (.lit q)
  | .Rz k => .Rz (.lit q) k

/-- **A linear circuit over the available set `Γ`.**

    ★ THE `ctrl` RULE IS THE POINT, AND IT IS LANGUAGE.md's CORE CONSTRUCTOR 4 — `ctrl c b` with
    an ARBITRARY body, not a two-qubit gate.  Compare `SCirc.ctrl (c : GExpr) (b : SCirc)`
    (Syntax.lean:277): there the body may name any wire, `c` included.  Here the body is typed in
    `Δ`, the context AFTER the control has been drawn out, so the body cannot name the control —
    at any depth, through any nesting.  This is QWIRE's context split and Silq's
    "the body of a quantum `if` may not modify its condition", in one index. -/
inductive LinC : Ctx → Type where
  /-- End of the block; all remaining wires are returned to the caller. -/
  | done {Γ : Ctx} : LinC Γ
  /-- One-qubit gate: draw `q`, act, and RETURN it to the context (the QWIRE `gate g p → p'`
      shape — a one-qubit gate consumes and rebinds, it does not retire a wire). -/
  | one  {Γ Δ : Ctx} {q : Nat} (g : SGate) (t : Take Γ q Δ) (k : LinC (q :: Δ)) : LinC Γ
  /-- ★ Quantum control.  `t` draws the control `c` out of `Γ`, leaving `Δ`; `body` is a WHOLE
      circuit over `Δ`.  `k` continues with `c` returned. -/
  | ctrl {Γ Δ : Ctx} {c : Nat} (t : Take Γ c Δ) (body : LinC Δ) (k : LinC (c :: Δ)) : LinC Γ

/-! ### §2.1 Surface sugar — write wire NAMES, let search find the derivation -/

/-- `lin1 g q k` — a one-qubit gate on wire `q`. -/
def lin1 (g : SGate) (q : Nat) {Γ Δ : Ctx} [h : HasTake Γ q Δ] (k : LinC (q :: Δ)) : LinC Γ :=
  .one g h.take k

/-- `linCtrl a body k` — `body` controlled by wire `a`.  **The instance argument IS the linear
    discipline**: `body` is elaborated at `Δ`, so every draw inside it searches a context from
    which `a` has already been removed. -/
def linCtrl (a : Nat) {Γ Δ : Ctx} [ha : HasTake Γ a Δ] (body : LinC Δ) (k : LinC (a :: Δ)) :
    LinC Γ :=
  .ctrl ha.take body k

/-- `ctrl a (g b)` — a controlled ONE-QUBIT gate, the two-wire special case.  `hb` searches `Δ`:
    that single index is the aliasing guard. -/
def linCg (g : SGate) (a b : Nat) {Γ Δ Θ : Ctx} [ha : HasTake Γ a Δ] [hb : HasTake Δ b Θ]
    (k : LinC (a :: Δ)) : LinC Γ :=
  .ctrl ha.take (.one g hb.take .done) k

/-- `CX a b` = `ctrl a (X b)`, exactly as LANGUAGE.md §2 derives it — a DEFINITION over the core
    `ctrl`, not a constructor. -/
def linCX (a b : Nat) {Γ Δ Θ : Ctx} [HasTake Γ a Δ] [HasTake Δ b Θ]
    (k : LinC (a :: Δ)) : LinC Γ :=
  linCg .X a b k

/-- `CCX a b c` = `ctrl a (ctrl b (X c))` — LANGUAGE.md §2 again, and the point is that it needs
    NO new rule: three nested draws, three distinct wires, by the same index. -/
def linCCX (a b c : Nat) {Γ Δ Θ Ξ : Ctx} [ha : HasTake Γ a Δ] [hb : HasTake Δ b Θ]
    [hc : HasTake Θ c Ξ] (k : LinC (a :: Δ)) : LinC Γ :=
  .ctrl ha.take (.ctrl hb.take (.one .X hc.take .done) .done) k

/-! ### §2.2 Erasure into the EXISTING `Circ` — no second semantics -/

/-- Erase a linear circuit to a `Circ`, placing local wire `q` at global wire `off + q`.
    The offset is the L2 "map" reduced to its contiguous case; §3 uses it for cell placement. -/
def LinC.eraseAt (off : Nat) : {Γ : Ctx} → LinC Γ → Circ
  | _, .done => .skip
  | _, @LinC.one _ _ q g _ k => .seq (place g (off + q)) (LinC.eraseAt off k)
  | _, @LinC.ctrl _ _ c _ body k =>
      .seq (.ctrl (.lit (off + c)) (LinC.eraseAt off body)) (LinC.eraseAt off k)

/-- Erase at the origin. -/
def LinC.erase {Γ : Ctx} (c : LinC Γ) : Circ := c.eraseAt 0

/-! ### §2.3 THE POSITIVE CASE -/

/-- Two DISTINCT wires: a derivation exists, and instance search finds it. -/
def goodCX : LinC [0, 1, 2] := linCX 0 1 .done

/-- …and it erases to the circuit anyone would have written by hand. -/
theorem goodCX_erase :
    goodCX.erase = .seq (.ctrl (.lit 0) (.seq (.X (.lit 1)) .skip)) .skip := rfl

/-- A three-wire block, to show the discipline composes rather than being a one-gate trick. -/
def goodBlock : LinC [0, 1, 2] :=
  lin1 .H 0 <| linCX 0 1 <| linCX 1 2 <| lin1 .H 2 .done

/-- `CCX` — a NESTED control.  Three draws, three distinct wires, and no rule beyond `ctrl`. -/
def goodCCX : LinC [0, 1, 2, 3] := linCCX 0 1 2 .done

/-- The general rule at work: an arbitrary body under a control. -/
def goodCtrlBlock : LinC [0, 1, 2] :=
  linCtrl 0 (lin1 .H 1 <| linCX 1 2 .done) .done

/-! ### §2.4 ★ THE REJECTION — the aliasing terms have NO typing derivation

Three rejections, all `#guard_msgs`-checked, so the file only builds if the elaborator really
refuses.  Not a proof obligation, not a checker report, not a residual: the program does not exist.

⚠ EVERY ONE IS ATTRIBUTABLE.  Each bad term differs from a `§2.3` term that DOES elaborate in
exactly one wire name — `goodCtrlBlock`/`ctrlSelf`, `goodCX`/`linCX 0 0`, `goodCCX`/`linCCX 0 1 1`
— so the refusal cannot be blamed on anything else in the term. -/
section Rejection

-- `pp.mvars false` prints the unsolved output context as `?m` with no serial number, so these
-- negative controls do not go stale every time a declaration is added above them.
set_option pp.mvars false

-- ★ THE OWNER'S TERM, at LANGUAGE.md's core constructor 4: `ctrl 0 (X 0)`.  The body is
-- elaborated at `[1, 2]`, so `X 0` inside it has no draw.
/-- error: failed to synthesize instance of type class
  HasTake [1, 2] 0 ?_

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : LinC [0, 1, 2] := linCtrl 0 (lin1 .X 0 .done) .done

-- The same defect through the DERIVED `CX`.
/-- error: failed to synthesize instance of type class
  HasTake [1, 2] 0 ?_

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : LinC [0, 1, 2] := linCX 0 0 .done

-- …and at DEPTH TWO: a `CCX` whose inner control aliases its target.  The confinement lemma is
-- what makes this refusal exhaustive rather than a special case of the two-wire rule.
/-- error: failed to synthesize instance of type class
  HasTake [2, 3] 1 ?_

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : LinC [0, 1, 2, 3] := linCCX 0 1 1 .done

end Rejection

/-! ### §2.5 The property, as a theorem about the erasure

Rejecting one term is an anecdote.  The claim is that the discipline is EXHAUSTIVE: no linear
circuit whatsoever erases to a self-controlled node, at any offset. -/

/-- Wires a `Circ` touches, syntactically.  Mirrors `Elab.aliasViolations.touchedWires`
    (Elab.lean:700) so the two agree on what "touching" means. -/
def touchedW : Circ → List GExpr
  | .skip => []
  | .X q | .H q => [q]
  | .Rz q _ => [q]
  | .seq a b => touchedW a ++ touchedW b
  | .ctrl c b => c :: touchedW b
  | _ => []

/-- **The pathology detector.**  `true` means "no `ctrl` node whose body touches its own control".

    Every constructor OUTSIDE the erasure fragment returns `false`, so `noSelfCtrl c = true` also
    certifies that `c` lies in the fragment — no separate fragment lemma is needed, and the
    theorem below cannot be satisfied by falling off the end of the match. -/
def noSelfCtrl : Circ → Bool
  | .skip => true
  | .X _ | .H _ => true
  | .Rz _ _ => true
  | .seq a b => noSelfCtrl a && noSelfCtrl b
  | .ctrl c b => !((touchedW b).any (fun w => decide (w = c))) && noSelfCtrl b
  | _ => false

/-- A one-qubit gate is never a violation. -/
theorem noSelfCtrl_place (g : SGate) (q : Nat) : noSelfCtrl (place g q) = true := by
  cases g <;> rfl

theorem touchedW_place (g : SGate) (q : Nat) : touchedW (place g q) = [.lit q] := by
  cases g <;> rfl

/-- ★ **THE CONFINEMENT LEMMA — the reason the `ctrl` rule works at any depth.**

    Every wire an erased linear circuit touches comes from its OWN context.  A `ctrl` body typed
    at `Δ` therefore reaches only `Δ`, no matter how deeply it nests further `ctrl`s — so a
    control drawn out of `Γ` before the body is elaborated is unreachable from inside it.

    Without this the guarantee would hold only for a two-qubit gate; with it, it holds for
    LANGUAGE.md's actual constructor 4, `ctrl c b` with `b` arbitrary. -/
theorem touchedW_eraseAt : ∀ {Γ : Ctx} (c : LinC Γ) (off : Nat) (w : GExpr),
    w ∈ touchedW (c.eraseAt off) → ∃ x ∈ Γ, w = .lit (off + x) := by
  intro Γ c
  induction c with
  | done => intro off w hw; simp [LinC.eraseAt, touchedW] at hw
  | @one Γ Δ q g t k ih =>
      intro off w hw
      simp only [LinC.eraseAt, touchedW, touchedW_place, List.mem_append,
        List.mem_singleton] at hw
      rcases hw with hw | hw
      · exact ⟨q, t.mem, hw⟩
      · obtain ⟨x, hx, hxw⟩ := ih off w hw
        rcases List.mem_cons.1 hx with h1 | h1
        · exact ⟨x, h1 ▸ t.mem, hxw⟩
        · exact ⟨x, t.subset h1, hxw⟩
  | @ctrl Γ Δ c t body k ihb ih =>
      intro off w hw
      simp only [LinC.eraseAt, touchedW, List.cons_append, List.mem_cons,
        List.mem_append] at hw
      rcases hw with hw | hw | hw
      · exact ⟨c, t.mem, hw⟩
      · obtain ⟨x, hx, hxw⟩ := ihb off w hw
        exact ⟨x, t.subset hx, hxw⟩
      · obtain ⟨x, hx, hxw⟩ := ih off w hw
        rcases List.mem_cons.1 hx with h1 | h1
        · exact ⟨x, h1 ▸ t.mem, hxw⟩
        · exact ⟨x, t.subset h1, hxw⟩

/-- ★ **THE PAYOFF.**  Every linear circuit over a duplicate-free context erases — at every
    placement offset — to a circuit with no self-controlled node, at every nesting depth.

    This is the statement LANGUAGE.md §3 could not make.  There, `ctrl q (X q)` was caught by
    `aliasViolations`, a SEARCH over the inlined term that reports a violation after the fact.
    Here it is a property of the type, so there is nothing to search and nothing to report. -/
theorem linear_no_self_ctrl : ∀ {Γ : Ctx} (c : LinC Γ) (off : Nat),
    Γ.Nodup → noSelfCtrl (c.eraseAt off) = true := by
  intro Γ c
  induction c with
  | done => intro off _; rfl
  | @one Γ Δ q g t k ih =>
      intro off h
      have hk : (q :: Δ).Nodup := List.nodup_cons.2 ⟨t.not_mem h, t.nodup h⟩
      simp [LinC.eraseAt, noSelfCtrl, noSelfCtrl_place, ih off hk]
  | @ctrl Γ Δ c t body k ihb ih =>
      intro off h
      have hΔ : Δ.Nodup := t.nodup h
      have hcΔ : c ∉ Δ := t.not_mem h
      have hk : (c :: Δ).Nodup := List.nodup_cons.2 ⟨hcΔ, hΔ⟩
      -- THE STEP: the body cannot touch the control, because it is typed at `Δ` and `c ∉ Δ`.
      have hbody : ∀ w ∈ touchedW (body.eraseAt off), ¬ w = GExpr.lit (off + c) := by
        intro w hw hEq
        obtain ⟨x, hx, hxw⟩ := touchedW_eraseAt body off w hw
        rw [hxw] at hEq
        exact hcΔ ((Nat.add_left_cancel (GExpr.lit.inj hEq)) ▸ hx)
      simp only [LinC.eraseAt, noSelfCtrl, ihb off hΔ, ih off hk, Bool.and_true,
        Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      exact hbody

/-- ⚠ THE CONTROL, so the theorem is not vacuously about a predicate that is always `true`:
    the exact term LANGUAGE.md §3 records as accepted by all five shipped guards. -/
theorem shipped_pathology_is_rejected :
    noSelfCtrl (.ctrl (.lit 3) (.X (.lit 3))) = false := rfl

/-- …and the good term is accepted, so `noSelfCtrl` separates the two. -/
theorem shipped_good_is_accepted :
    noSelfCtrl (.ctrl (.lit 3) (.X (.lit 4))) = true := rfl

/-! ### §2.6 ⚠ ATTRIBUTABILITY — the theorem's content is the SEQUENTIAL DRAW, nothing else

`linear_no_self_ctrl` would be worthless if it held for any circuit language whose erasure has
this shape.  `AliasC` below is `LinC` with the linear discipline — and ONLY that — removed from
the `ctrl` rule: `body : AliasC Γ` instead of `body : LinC Δ`.  ONE INDEX.  The constructors, the
erasure clauses, the `Nodup` hypothesis and the target predicate are all unchanged, so the
difference in outcome is attributable to that index and to nothing else.

The consequence: `AliasC` admits `ctrl 3 (X 3)`, and `noSelfCtrl` rejects the result.  So
`linear_no_self_ctrl` is not a fact about `noSelfCtrl` being lenient; it is a fact about typing
the body at `Δ`.  Deleting the linearity does not break the build — it breaks the theorem. -/
section Attributable

/-- The SAME language with the linear discipline REMOVED from the `ctrl` rule. -/
inductive AliasC : Ctx → Type where
  | done {Γ : Ctx} : AliasC Γ
  | one  {Γ Δ : Ctx} {q : Nat} (g : SGate) (t : Take Γ q Δ) (k : AliasC (q :: Δ)) : AliasC Γ
  /-- ⚠ `body` is typed at `Γ`, not at `Δ`.  That is the whole difference. -/
  | ctrl {Γ Δ : Ctx} {c : Nat} (t : Take Γ c Δ) (body : AliasC Γ) (k : AliasC (c :: Δ)) : AliasC Γ

/-- Erasure, clause-for-clause the same as `LinC.eraseAt`. -/
def AliasC.eraseAt (off : Nat) : {Γ : Ctx} → AliasC Γ → Circ
  | _, .done => .skip
  | _, @AliasC.one _ _ q g _ k => .seq (place g (off + q)) (AliasC.eraseAt off k)
  | _, @AliasC.ctrl _ _ c _ body k =>
      .seq (.ctrl (.lit (off + c)) (AliasC.eraseAt off body)) (AliasC.eraseAt off k)

/-- The aliasing term the linear language cannot express: the body names the control. -/
def aliasBad : AliasC [3, 4] := .ctrl .here (.one .X .here .done) .done

/-- ★ **AND IT IS THE PATHOLOGY.**  Over a `Nodup` context — the very hypothesis
    `linear_no_self_ctrl` assumes — the non-linear language produces `ctrl 3 (X 3)`, which
    `noSelfCtrl` rejects. -/
theorem aliasBad_erase :
    aliasBad.eraseAt 0 = .seq (.ctrl (.lit 3) (.seq (.X (.lit 3)) .skip)) .skip := by
  simp [aliasBad, AliasC.eraseAt, place]

theorem aliasC_breaks_it :
    ([3, 4] : Ctx).Nodup ∧ noSelfCtrl (aliasBad.eraseAt 0) = false := by
  refine ⟨by simp, ?_⟩
  rw [aliasBad_erase]
  rfl

end Attributable

/-! ## §3. ★ THE CEILING — what happens at SYMBOLIC width

The circuits this project audits are FAMILIES over a symbolic `n`.  Everything above ran at a
context that is a LITERAL list, where instance search does the work.  This section reports what
survives and what does not. -/

/-! ### §3.1 THE NEGATIVE RESULT — a flat symbolic register puts the obligation back, verbatim -/

/-- Any member of a list can be drawn.  (The general form of `instTakeHere`/`instTakeThere`, used
    where the context is symbolic and instance search has nothing to walk.) -/
def takeOfMem : (Γ : Ctx) → (q : Nat) → q ∈ Γ → Take Γ q (Γ.erase q)
  | [],     _, h => absurd h (by simp)
  | p :: Γ, q, h =>
      if hpq : p = q then
        by subst hpq; simpa [List.erase_cons_head] using (Take.here : Take (p :: Γ) p Γ)
      else by
        have hq : q ∈ Γ := by
          rcases List.mem_cons.1 h with h1 | h1
          · exact absurd h1.symm hpq
          · exact h1
        have : Take (p :: Γ) q (p :: Γ.erase q) := .there (takeOfMem Γ q hq)
        simpa [List.erase_cons_tail, hpq, beq_iff_eq, Ne.symm hpq] using this

/-- ⚠ **THE DECISIVE LIMITATION.**  At symbolic width the context is `List.range n`, and the
    second draw of a two-qubit gate is a draw from `(List.range n).erase i`.  Membership there is
    `j < n ∧ j ≠ i` — so `drawTwo` must take `a ≠ b` **as an explicit argument**.

    Read the signature: this is the *same* disequality obligation that widths-and-maps (L2) emits
    as `Obligation.injective`.  Linearity has not removed it; it has relocated it from the checker
    into the constructor.  At a LITERAL context the elaborator discharges it by walking the list;
    at a symbolic one there is no list to walk and the caller pays. -/
def drawTwo (n a b : Nat) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    Take (List.range n) a ((List.range n).erase a) ×
      Take ((List.range n).erase a) b (((List.range n).erase a).erase b) :=
  ⟨takeOfMem _ a (List.mem_range.2 ha),
   takeOfMem _ b (by
      have hbm : b ∈ List.range n := List.mem_range.2 hb
      exact (List.mem_erase_of_ne (Ne.symm hab)).2 hbm)⟩

/-- …and the obligation is REAL, not defensive bookkeeping: drop `hab` and the second draw does
    not exist.  (Shown at a literal context so the statement is checkable; the symbolic case is
    the same fact with `n` free.) -/
theorem drawTwo_needs_disequality :
    ∀ (Θ : Ctx), Take (([0, 1, 2] : Ctx).erase 0) 0 Θ → False := by
  intro Θ t
  have := t.mem
  simp at this

/-! ### §3.2 THE POSITIVE RESULT — a CELL-STRUCTURED register survives symbolic width

The one layout shape that does scale is the one L2 identified as decidable: a register of `n`
CELLS of `k` slots each, cell `c` placed at offset `k * c`.  Write the cell body ONCE as a
`LinC (List.range k)` — its within-cell distinctness is `Take.draws_distinct`, settled once — and
then repeat it.  The repetition is a Lean recursion on `n`, so `n` may be a variable. -/

/-- `n` copies of a cell body, cell `c` at offset `k * c`.  This is `interleave(k)` from
    LANGUAGE.md §3 with the arithmetic done structurally: the placement lives in `eraseAt`, so the
    loop index NEVER enters a wire expression inside the linear term. -/
def cellsAt (k : Nat) {Γ : Ctx} (body : LinC Γ) : Nat → Circ
  | 0     => .skip
  | n + 1 => .seq (body.eraseAt (k * n)) (cellsAt k body n)

/-- ★ **Symbolic-width payoff.**  For EVERY `n`, EVERY stride `k` and EVERY duplicate-free cell,
    the repeated cell circuit has no self-controlled node — no side condition on `n`, no obligation
    emitted, and `n` is a VARIABLE.

    ⚠ READ WHAT MAKES IT WORK: the cell's `Nodup` obligation is discharged ONCE, and the loop index
    reaches the circuit only through `eraseAt`'s offset — i.e. through the LAYOUT, never through a
    wire NAME inside the linear term.  §3.3 is the class of programs where that fails. -/
theorem cells_no_self_ctrl (k : Nat) {Γ : Ctx} (hΓ : Γ.Nodup) (body : LinC Γ) :
    ∀ n, noSelfCtrl (cellsAt k body n) = true := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      simp [cellsAt, noSelfCtrl, ih, linear_no_self_ctrl body (k * m) hΓ]

/-- The same statement at a SYMBOLIC cell width `k`, where the cell context is `List.range k` and
    its `Nodup` is `List.nodup_range` — a theorem, not a hypothesis.  Both indices are variables. -/
theorem cells_no_self_ctrl_range (k : Nat) (body : LinC (List.range k)) :
    ∀ n, noSelfCtrl (cellsAt k body n) = true :=
  cells_no_self_ctrl k (List.nodup_range) body

/-- The MeasAdder layout of LANGUAGE.md §3 — `a_i`, `b_i`, `and_i` at `3i`, `3i+1`, `3i+2` — as a
    three-slot cell.  The two `linCX`s inside are the ones whose distinctness is structural. -/
def andCell : LinC [0, 1, 2] :=
  linCX 0 2 <| linCX 1 2 <| .done

/-- …and the whole `n`-cell adder skeleton is clean at symbolic `n`. -/
theorem measAdder_layout_clean : ∀ n, noSelfCtrl (cellsAt 3 andCell n) = true :=
  cells_no_self_ctrl 3 (by simp) andCell

/-- Concretely, at `n = 2`, the wires come out at the stride-3 positions LANGUAGE.md predicts. -/
theorem cellsAt_two :
    cellsAt 3 andCell 2 =
      .seq (.seq (.ctrl (.lit 3) (.seq (.X (.lit 5)) .skip))
                 (.seq (.ctrl (.lit 4) (.seq (.X (.lit 5)) .skip)) .skip))
           (.seq (.seq (.ctrl (.lit 0) (.seq (.X (.lit 2)) .skip))
                       (.seq (.ctrl (.lit 1) (.seq (.X (.lit 2)) .skip)) .skip))
                 .skip) := rfl

/-! ### §3.2b ⚠ THE FAMILY / TERM GAP — and it is checkable

`cellsAt k body` is a Lean FUNCTION `Nat → Circ`.  It is not a `Circ`.  The shipped language
represents a loop as a FINITE TERM — `Circ.forRange v lo hi body` (GateLang.lean:196) — and
everything downstream traverses that finite term: `Circ.costN?`, the emitter, `toBaseCom`.

So a linear front end types the FAMILY, and the guarantee lives on the family.  Moving it to the
loop TERM would need an unrolling lemma, and there is nothing to unroll against: `noSelfCtrl` is
not even DEFINED on a `forRange` node, because deciding it there means comparing `GExpr`s that
mention the loop BINDER — a syntactic test on open terms, which is exactly the conservative check
the design was trying to replace.  The statement below is that refusal, made checkable. -/

/-- The stride-3 cell loop as the shipped language writes it: ONE finite term, binder `i`, wires
    `3i` and `3i+2` as `GExpr`s. -/
def cellsForTerm : Circ :=
  .forRange "i" (.lit 0) (.var "n")
    (.ctrl (.mul (.lit 3) (.var "i"))
      (.X (.add (.mul (.lit 3) (.var "i")) (.lit 2))))

/-- ⚠ **THE GAP, AS A THEOREM.**  `measAdder_layout_clean` certifies the FAMILY at every `n`;
    `noSelfCtrl` REFUSES the corresponding finite loop term, because `forRange` is outside the
    fragment the linear erasure produces.  Nothing here bridges the two, and the bridge is not a
    detail: it is where the cost model and the emitter live. -/
theorem forRange_term_is_outside_the_fragment : noSelfCtrl cellsForTerm = false := rfl

/-! ### §3.3 ⚠ WHAT §3.2 DOES NOT COVER — and it is the shape our programs actually have

`cellsAt` works because every cell is the SAME linear term at a shifted offset.  Two access
patterns in the shipped programs are not of that shape:

  · `qftInv`'s inner loop `for t < i: ctrl t: Rz(i, …)` — the body's wires depend on BOTH the
    outer and the inner index, and the number of iterations depends on the outer one.  There is
    no fixed cell.
  · `for i < n/2: swap[2] @ pair(i, n-1-i)` — a NON-LOCAL pairing.  Expressing it structurally
    means presenting the register as `n/2` outside-in PAIRS, which is a DIFFERENT presentation
    from the one the `H(i)` loop over all `n` wires needs.  Both loops act on one register, so a
    linear front end must convert between the two presentations, and that conversion is a
    permutation proof — not a typing fact.

The honest summary: linearity turns wire disjointness into a structural property exactly when the
register's ACCESS PATTERN matches its STRUCTURAL DECOMPOSITION.  When one register is read by two
different patterns, one of them pays, and it pays in `Fin`/`Vector` reindexing proofs rather than
in index arithmetic.  That is a change of currency, not a discharge. -/

/-- The `qftInv` inner cell, as far as this discipline reaches: at a LITERAL width the control and
    target are distinct structurally.  What does NOT generalise is the binder — `t` and `i` are
    Lean-level `Nat`s here, and there is no `Take (List.range n) t _` without `t < n`. -/
def qftCell : LinC [0, 1] := linCg (.Rz (.lit 2)) 0 1 .done

theorem qftCell_clean : noSelfCtrl qftCell.erase = true :=
  linear_no_self_ctrl qftCell 0 (by simp)

/-! ## §3.4 ANCILLA CLEANLINESS — the cheap mechanism, and exactly where it stops

Linearity does NOT give ancilla cleanliness (header, and §4).  A usage-count discipline can force
a wire to be consumed; it cannot say what state it is consumed IN.  The mechanism that does work
is not a type system at all but Quipper's scoped `with_computed`: the uncompute is GENERATED from
the compute rather than written, so it cannot drift.  This is also what Proto-Quipper-D settles
for — a `WithGarbage` monad plus `with_computed` — having stated that proving |0⟩-restoration is
out of scope for its type system.  In this repo it is ONE LINE, because `Circ.reverse` already
exists and `Ex4_CtrlInvEmbed.lean:542` proves it involutive on ground circuits.

⚠ AND IT STOPS EXACTLY WHERE THE INTERESTING CASE BEGINS. -/

/-- Quipper's `with_computed`: compute, use, uncompute-by-construction. -/
def withComputed (compute use : Circ) : Circ := compute ⨾ use ⨾ compute.reverse

/-- ⚠ **THE LIMIT, AS A CHECKABLE FACT.**  Gidney's measurement-based uncomputation — the
    technique the Gidney-2025 and GE2021 audits are built on — measures the ancilla and applies a
    classically-controlled fixup.  `Circ.reverseOk` (GateLang.lean:621) returns `false` on
    `measure`, so `withComputed` cannot generate that uncompute, and no reversal-based discipline
    can.  The same boundary is why Silq's `qfree` automatic uncomputation does not cover it: the
    uncompute is not the inverse of the compute. -/
theorem measured_block_is_not_reversible :
    (Circ.measure (.lit 2) (.lit 2)).reverseOk = false := rfl

/-- The control: the reversible fragment IS covered, so the previous theorem is a boundary and not
    a blanket refusal. -/
theorem and_cell_is_reversible :
    (Circ.CCX (.lit 0) (.lit 1) (.lit 2)).reverseOk = true := rfl

/-! ## §4. THE LEDGER — what a reader may quote from this file

| claim | where | status |
|---|---|---|
| aliasing has no typing derivation | `§2.4`, 3 × `#guard_msgs` | ★ ESTABLISHED, at a literal context, incl. depth 2 |
| the guarantee survives an ARBITRARY controlled body | `touchedW_eraseAt` | ★ ESTABLISHED |
| …exhaustively, for every linear circuit and every offset | `linear_no_self_ctrl` | ★ ESTABLISHED |
| …and the content is the linear draw, not the predicate | `aliasC_breaks_it` | ★ ATTRIBUTED |
| no-cloning | — | follows from the same draw; NOT separately demonstrated |
| ancilla cleanliness is a typing rule | §3.4 | ⚠ **REFUTED as stated.** Nothing here constrains the STATE a wire is consumed in, and no usage-count rule can: it is a property of the value. The affordable mechanism is a SCOPED COMBINATOR (`withComputed`), not a type system — and `measured_block_is_not_reversible` shows it stops exactly at measurement-based uncomputation, which is what these audits are about |
| distinctness needs no ambient assumption | `Take.dup_defeats_linearity` | ⚠ **FALSE** — `Nodup` of the initial context is load-bearing |
| it survives a `for i < n` over a flat register | `drawTwo` | ⚠ **NO** — `a ≠ b` returns as an explicit argument |
| it survives a `for i < n` over a CELL-structured register | `cells_no_self_ctrl_range` | ★ YES, at symbolic `n` AND symbolic cell width |
| it survives two different access patterns on ONE register | `§3.3` | ⚠ NO — the conversion is a permutation proof |
| the guarantee reaches the shipped `forRange` TERM | `forRange_term_is_outside_the_fragment` | ⚠ NO — it holds of the FAMILY; the loop term is where `costN?` and the emitter live |
-/

section Verification

#verify_clean Exercise.Core.Linear.Take.draws_distinct
#verify_clean Exercise.Core.Linear.Take.dup_defeats_linearity
#verify_clean Exercise.Core.Linear.touchedW_eraseAt
#verify_clean Exercise.Core.Linear.linear_no_self_ctrl
#verify_clean Exercise.Core.Linear.shipped_pathology_is_rejected
#verify_clean Exercise.Core.Linear.aliasC_breaks_it
#verify_clean Exercise.Core.Linear.drawTwo_needs_disequality
#verify_clean Exercise.Core.Linear.cells_no_self_ctrl
#verify_clean Exercise.Core.Linear.cells_no_self_ctrl_range
#verify_clean Exercise.Core.Linear.measAdder_layout_clean
#verify_clean Exercise.Core.Linear.cellsAt_two
#verify_clean Exercise.Core.Linear.forRange_term_is_outside_the_fragment
#verify_clean Exercise.Core.Linear.goodCX_erase
#verify_clean Exercise.Core.Linear.qftCell_clean
#verify_clean Exercise.Core.Linear.measured_block_is_not_reversible
#verify_clean Exercise.Core.Linear.and_cell_is_reversible

end Verification

end Exercise.Core.Linear
