/-
  FormalRV.PPM.Proofs.ExactLowering
  ────────────────────────────────────
  **THE `hLower` MACHINERY — CHANNEL AGREEMENT, AND IT COMPOSES.**

  `CompilerCorrect.ppmSpecSat_of_resourceLocal` needs, per unit,

      ∀ ρ, c_eval Cp ρ = J dim (c_eval Cs ρ)

  and for a unit that touches no resource wire `J` is the identity, so the obligation is plain
  channel agreement between the compilation of the `.qppm` body and the `.prog` body.

  ★★★ THE TWO CIRCUITS ARE NOT EQUAL AS TERMS, AND THAT IS NOT A DEFECT — MEASURED, then handled.
  `scripts/ProbeOneGadgetEndToEnd.lean` diffs them; the whole divergence is two things the COMPILER
  introduces and the source does not have:

  | | |
  |---|---|
  | `toCircFresh` | `Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) w))` |
  | the `.prog` | `Circ.X w` |

  1. `frameCirc` is a `List.foldl` SEEDED WITH `Circ.skip`, so every Pauli frame carries a leading
     unit.  `Circ.skip` lowers to `Com.cskip` and `c_eval Com.cskip = id`, so this is `§1`.
  2. every wire is emitted as `add off w` with `off = 0`.  Wires are EVALUATED (`GExpr.eval`) on the
     way into `Com`, so this is `0 + n = n` — ⚠ `Nat.zero_add`, NOT `rfl`, because `Nat.add`
     recurses on its SECOND argument.

  ⇒ neither is physics, and neither may be waved away: both are proved denotation-preserving here,
  exactly as `railNorm`'s two normalisations were on the PPM side.

  ## §0 ⚠ WHY A `CEq` RELATION AND NOT PLAIN EQUALITY OF `BaseCom`

  The two lowerings are genuinely different `Com` TERMS (`Com.useq Com.cskip C` versus `C`), so no
  amount of normalising the `GExpr`s makes them equal.  What is true — and what the spec layer
  observes — is that they are equal AS CHANNELS.  `CEq` is that, and §2/§3 are the two closure
  properties every structural arm of the compiler needs.
-/
import FormalRV.QParamSpecPPM.CompilerCorrect

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.PPM.Proofs.ExactLowering

open FormalRV.QParamSpec.QParamSpec
-- ⚠ AFTER THE MOVE UNDER `PPM/`, `Obligation.…` no longer resolves relatively: this file used to
--   sit in `FormalRV.QParamSpecPPM.*`.  Opened rather than fully qualified at every use.
open FormalRV.QParamSpecPPM
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.Program.GateLang
-- ★ §4g's driver needs the PPM leaves, the lowering, and the spec meaning.
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpec.QParamSpec.Meaning

/-! ## §1 THE RELATION -/

/-- ★★★ **TWO LOWERINGS AGREE AS CHANNELS.**  This is `hLower`'s third conjunct at `J = id`. -/
def CEq {dim : Nat} (C₁ C₂ : BaseCom dim) : Prop := ∀ ρ, c_eval C₁ ρ = c_eval C₂ ρ

theorem CEq.refl {dim : Nat} (C : BaseCom dim) : CEq C C := fun _ => rfl

theorem CEq.symm {dim : Nat} {C₁ C₂ : BaseCom dim} (h : CEq C₁ C₂) : CEq C₂ C₁ :=
  fun ρ => (h ρ).symm

theorem CEq.trans {dim : Nat} {A B C : BaseCom dim} (h₁ : CEq A B) (h₂ : CEq B C) : CEq A C :=
  fun ρ => (h₁ ρ).trans (h₂ ρ)

/-! ## §2 THE UNIT — `Circ.skip`'s residue

★ `c_eval Com.cskip = fun ρ => ρ` (`Core/DensitySem.lean`), so both laws are `rfl`.  They are stated
anyway rather than inlined: `frameCirc` seeds EVERY Pauli frame with this unit, so it is the single
most-used step of the whole discharge, and naming it is what keeps the per-gadget proofs one line. -/

/-- ★★ **A LEADING `cskip` IS INVISIBLE** — the `foldl` seed `frameCirc` leaves behind. -/
theorem cEq_cskip_left {dim : Nat} (C : BaseCom dim) : CEq (Com.useq Com.cskip C) C :=
  fun _ => rfl

/-- ★ …and a trailing one, which `forRange`'s own `foldl` seed produces. -/
theorem cEq_cskip_right {dim : Nat} (C : BaseCom dim) : CEq (Com.useq C Com.cskip) C :=
  fun _ => rfl

/-! ## §3 COMPOSITIONALITY -/

/-- ★★★★ **`useq` IS A CONGRUENCE FOR `CEq`.**  `c_eval` is functorial over `useq`, so agreement on
the parts is agreement on the sequence.  This is `lowering_seq` at `ε = 0`. -/
theorem cEq_useq {dim : Nat} {a₁ a₂ b₁ b₂ : BaseCom dim}
    (ha : CEq a₁ a₂) (hb : CEq b₁ b₂) : CEq (Com.useq a₁ b₁) (Com.useq a₂ b₂) := by
  intro ρ
  show c_eval b₁ (c_eval a₁ ρ) = c_eval b₂ (c_eval a₂ ρ)
  rw [ha ρ]
  exact hb (c_eval a₂ ρ)

/-! ## §4 ★★★★ THE LOOP ARM — `lowering_loop` AT `ε = 0`

⚠⚠ **`forRange` IS NOT A COROLLARY OF `useq`, AND SAYING SO WOULD BE CLAIMING AN INDUCTION NOT
PERFORMED.**  `Circ.toBaseCom`'s `forRange` arm (`GateLangLower.lean:189`) is a `List.foldl` over
`List.range (hi - lo)` in the `Option` monad, seeded with `some Com.cskip`.  So the loop obligation
is a statement about that fold, and it is proved here by induction on the list.

★ STATED OVER AN ARBITRARY LIST AND ARBITRARY SEEDS, not over `List.range` and `cskip`, because the
induction has to generalise the accumulator — and in that form it also covers `forRangeDown`
(`.reverse`) with no second proof. -/
theorem foldl_useq_CEq {dim : Nat} :
    ∀ (l : List Nat) (f g : Nat → Option (BaseCom dim)) (A B : BaseCom dim),
      (∀ k, ∃ x y, f k = some x ∧ g k = some y ∧ CEq x y) →
      CEq A B →
      ∃ X Y,
        l.foldl (fun acc k =>
          match acc, f k with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) (some A) = some X
        ∧ l.foldl (fun acc k =>
          match acc, g k with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) (some B) = some Y
        ∧ CEq X Y := by
  intro l
  induction l with
  | nil => intro f g A B _ hAB; exact ⟨A, B, rfl, rfl, hAB⟩
  | cons k ks ih =>
      intro f g A B hcell hAB
      obtain ⟨x, y, hx, hy, hxy⟩ := hcell k
      -- one trip: the accumulator advances to `useq A x` / `useq B y`, still related
      have hstep : CEq (Com.useq A x) (Com.useq B y) := cEq_useq hAB hxy
      have := ih f g (Com.useq A x) (Com.useq B y) hcell hstep
      simpa [hx, hy] using this

/-- ⚠⚠ **AND §4 IS SHOWN FIRING ON THE SHAPE IT EXISTS FOR.**  A congruence lemma nobody can
instantiate is worth no more than no lemma at all, and this tree has shipped that before.  Here the
cells are exactly `frameCirc`'s output shape — a body seeded with the `cskip` unit — against the
bare body, over a real `List.range`, and the conclusion comes out of §4 with no extra work. -/
theorem foldl_useq_CEq_fires {dim : Nat} (n : Nat) (C : BaseCom dim) :
    ∃ X Y,
      (List.range n).foldl (fun acc k =>
        match acc, (fun _ => some (Com.useq Com.cskip C)) k with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) (some Com.cskip) = some X
      ∧ (List.range n).foldl (fun acc k =>
        match acc, (fun _ => some C) k with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) (some Com.cskip) = some Y
      ∧ CEq X Y :=
  foldl_useq_CEq (List.range n) _ _ Com.cskip Com.cskip
    (fun _ => ⟨Com.useq Com.cskip C, C, rfl, rfl, cEq_cskip_left C⟩)
    (CEq.refl Com.cskip)

/-! ## §4a ★★★★ `CircAgree` — THE PER-CONSTRUCTOR SHAPE, SO THE ARMS COMPOSE

★ Every arm below has the same statement: *both circuits lower, and their channels agree*.  Naming
it once turns the ladder of examples into one lemma per `Circ` constructor instead of a bespoke
`∃ X Y, …` at every site. -/
def CircAgree (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat) (c₁ c₂ : Circ) : Prop :=
  ∃ X Y : BaseCom dim,
    c₁.toBaseCom aenv dim env off = some X
    ∧ c₂.toBaseCom aenv dim env off = some Y
    ∧ CEq X Y

/-- ★★★ **SEQUENCE.**  `toBaseCom`'s `.seq` arm is a two-way `match` returning `Com.useq`, so this
is `cEq_useq` plus the bookkeeping — and it is what lets a straight-line program of any length be
discharged one instruction at a time. -/
theorem circAgree_seq {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {off : Nat}
    {a₁ a₂ b₁ b₂ : Circ}
    (ha : CircAgree aenv dim env off a₁ a₂) (hb : CircAgree aenv dim env off b₁ b₂) :
    CircAgree aenv dim env off (Circ.seq a₁ b₁) (Circ.seq a₂ b₂) := by
  obtain ⟨xa, ya, hxa, hya, hab⟩ := ha
  obtain ⟨xb, yb, hxb, hyb, hbb⟩ := hb
  exact ⟨_, _, by simp [Circ.toBaseCom, hxa, hxb], by simp [Circ.toBaseCom, hya, hyb],
         cEq_useq hab hbb⟩

/-- ★★★ **THE COMPILE-TIME CONDITIONAL.**  ⚠ `Circ.ite`'s predicate is evaluated in the ENVIRONMENT
(`toBaseCom`: `if p.eval env aenv then … else …`), so it is not a quantum control — it selects a
branch at elaboration.  The congruence is therefore a case split, and BOTH branches must agree:
taking only the `then` branch would be sound exactly when the predicate is constantly true, which
is the vacuity this arm exists to avoid.

⚠ The two circuits must share the PREDICATE.  A compiler that changed it would select a different
branch, and no per-branch agreement could repair that — so `p` is one variable here, not two. -/
theorem circAgree_ite {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {off : Nat}
    {p : GPred} {a₁ a₂ b₁ b₂ : Circ}
    (ha : CircAgree aenv dim env off a₁ a₂) (hb : CircAgree aenv dim env off b₁ b₂) :
    CircAgree aenv dim env off (Circ.ite p a₁ b₁) (Circ.ite p a₂ b₂) := by
  by_cases h : p.eval env aenv
  · obtain ⟨x, y, hx, hy, hxy⟩ := ha
    exact ⟨x, y, by simp [Circ.toBaseCom, h, hx], by simp [Circ.toBaseCom, h, hy], hxy⟩
  · obtain ⟨x, y, hx, hy, hxy⟩ := hb
    exact ⟨x, y, by simp [Circ.toBaseCom, h, hx], by simp [Circ.toBaseCom, h, hy], hxy⟩

/-- ★ A circuit agrees with itself — the arm for any fragment the compiler leaves alone. -/
theorem circAgree_refl {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {off : Nat} {c : Circ}
    {X : BaseCom dim} (h : c.toBaseCom aenv dim env off = some X) :
    CircAgree aenv dim env off c c := ⟨X, X, h, h, CEq.refl X⟩

/-! ## §4b ★★★★ THE LEAF — A PAULI-`X` FRAME CELL, AND IT IS THE COMPILER'S ACTUAL OUTPUT

`frameCirc` (`QParamPPM/ToCirc.lean`) emits `P.foldl (fun acc f => .seq acc (pauliGate …)) .skip`,
and `wireOf ancBase off f = .add off f.qubit` with `off = .lit 0` at the top of `toCircFresh`.  So a
one-factor `X` frame compiles to EXACTLY

    Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) w))

against the source's `Circ.X w`.  §4b proves those two lower to channel-equal `Com`s.

⚠ THE TWO RESIDUES ARE DIFFERENT IN KIND, and both are discharged here rather than assumed:
the `skip` is a `Com` the source does not build (§2), while the `add (lit 0)` disappears only after
the wire is EVALUATED — `Nat.zero_add`, and NOT by `rfl`, since `Nat.add` recurses on its second
argument. -/
theorem cEq_frameX_cell {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) (w : GExpr) :
    ∃ X Y : BaseCom dim,
      (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) w))).toBaseCom aenv dim env off = some X
      ∧ (Circ.X w).toBaseCom aenv dim env off = some Y
      ∧ CEq X Y := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  have hw : (GExpr.add (GExpr.lit 0) w).eval env aenv = w.eval env aenv := by
    simp [GExpr.eval]
  rw [hw]
  exact cEq_cskip_left _

/-! ## §4c ★★★★★ **A WHOLE `for … : frame X q[w]` GADGET, DISCHARGED.**

★ STATED FOR AN ARBITRARY LOOP VARIABLE, BOUNDS AND WIRE EXPRESSION, so it is not a theorem about
one gadget: every pure-frame unit of this shape is covered at once.  `80_CainXu2026`'s `qclaNotB`
(`for 0 <= k < n: frame X q[qb+st·k]`) is the instance.

⚠ THE WIRE MAY DEPEND ON THE LOOP VARIABLE, which is why §4's cell hypothesis is `∀ k` over the
per-trip environment rather than a single fixed cell — the bounded-cell discipline this tree
already records for loop rules. -/
theorem cEq_forRange_frameX {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi w : GExpr) :
    ∃ X Y : BaseCom dim,
      (Circ.forRange v lo hi
          (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) w)))).toBaseCom aenv dim env off
        = some X
      ∧ (Circ.forRange v lo hi (Circ.X w)).toBaseCom aenv dim env off = some Y
      ∧ CEq X Y := by
  -- `toBaseCom`'s `forRange` arm IS the fold §4 is about, so this is §4 applied to §4b.
  refine foldl_useq_CEq (List.range (hi.eval env aenv - lo.eval env aenv)) _ _
    Com.cskip Com.cskip (fun k => ?_) (CEq.refl _)
  exact cEq_frameX_cell aenv ((v, lo.eval env aenv + k) :: env) off w

/-! ## §4d ★★★★ THE ARMS IN `CircAgree` FORM — five lemmas, and every pure-frame program is a
corollary

★ With these, a Pauli-only program of ANY shape is discharged by structural recursion on its own
syntax: leaf, `skip`, `seq`, `ite`, `forRange`.  `PPM/Proofs/SmallPauli.lean`'s four rungs are
each one line. -/

/-- The leaf, as a `CircAgree`. -/
theorem circAgree_frameX {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {off : Nat} (w : GExpr) :
    CircAgree aenv dim env off
      (Circ.seq Circ.skip (Circ.X (GExpr.add (GExpr.lit 0) w))) (Circ.X w) :=
  cEq_frameX_cell aenv env off w

/-- ★ `Circ.skip` — the `else` branch of a written `if` with no alternative.  ⚠ It is NOT vacuous
filler: `93_PauliCond`'s conditional has exactly this on both sides, and `circAgree_ite` demands
BOTH branches. -/
theorem circAgree_skip {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {off : Nat} :
    CircAgree aenv dim env off Circ.skip Circ.skip :=
  circAgree_refl (X := Com.cskip) rfl

/-- ★★★★ **THE LOOP, IN `CircAgree` FORM.**  ⚠ The cell hypothesis is `∀ k` over the PER-TRIP
environment — the loop variable is bound to `lo + k`, so a body mentioning it is covered.  A cell
hypothesis stated over the OUTER environment would be about a different circuit. -/
theorem circAgree_forRange {aenv : ArrEnv} {dim : Nat} {env : VarEnv} {off : Nat}
    {v : String} {lo hi : GExpr} {b₁ b₂ : Circ}
    (h : ∀ k, CircAgree aenv dim ((v, lo.eval env aenv + k) :: env) off b₁ b₂) :
    CircAgree aenv dim env off (Circ.forRange v lo hi b₁) (Circ.forRange v lo hi b₂) :=
  foldl_useq_CEq (List.range (hi.eval env aenv - lo.eval env aenv)) _ _
    Com.cskip Com.cskip (fun k => h k) (CEq.refl _)

/-! ## §4e ★★★★ `Circ.forRange`'s OWN LOWERING, AS A `some` OF A FOLD

⚠ `Rail.toBaseCom_unrollAsc` proves this for `FormalRV.QParam.unrollAsc g n` — the ELABORATED form.
`Circ.forRange` is a DIFFERENT term with its own `toBaseCom` arm (`GateLangLower.lean:189`), an
`Option`-monad `foldl` that binds the loop variable in the ENVIRONMENT rather than substituting it.
A row stated about the loop SYNTAX therefore cannot cite the `unrollAsc` lemma, and this is the
missing counterpart. -/
theorem toBaseCom_forRange_cells {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
    (hc : ∀ k, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off = some (cell k)) :
    (Circ.forRange v lo hi b).toBaseCom aenv dim env off
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
                (fun acc k => Com.useq acc (cell k)) Com.cskip) := by
  show (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) (some Com.cskip) = _
  -- the accumulator must generalise, so the induction is over an arbitrary list and seed
  suffices h : ∀ (l : List Nat) (A : BaseCom dim),
      l.foldl (fun acc k =>
        match acc, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) (some A)
        = some (l.foldl (fun acc k => Com.useq acc (cell k)) A) from h _ _
  intro l
  induction l with
  | nil => intro A; rfl
  | cons k ks ih => intro A; simpa [hc k] using ih (Com.useq A (cell k))

/-! ## §4f ★★ READING A `requires` AT THE WELDED POINT

Two one-liners every parametric row needs, because `SpecBlock.pre` wraps `requires` in
`underBinders` — so a parameter lookup inside a `requires` always happens one `withVar` deep. -/

/-- ★ The width is the HEAD of `ctxOfEnv`, so it reads back directly. -/
theorem ctxOfEnv_lookupVar_dim (dim : Nat) (env : VarEnv) :
    (Obligation.ctxOfEnv dim env).lookupVar "dim" = ((dim : ℕ) : ℂ) := rfl

/-- ★ A spec BINDER does not shadow a program PARAMETER — this steps the lookup past it. -/
theorem withVar_lookupVar_ne (c : Ctx) (v s : String) (x : ℂ) (h : ¬ (v = s)) :
    (c.withVar v x).lookupVar s = c.lookupVar s := by
  simp [Ctx.withVar, Ctx.lookupVar, List.find?_cons,
        show (v == s) = false by simpa using h]

/-! ## §4g ★★★★★★ **THE DRIVER — ONE ROUTE FROM A PURE-FRAME ARTIFACT TO `ppmSpecSat`**

★★ THE FOUR CLOSED RUNGS HAD THE SAME 35-LINE ASSEMBLY FOUR TIMES.  That is the duplication this
repo forbids, and it is also the thing that would have to be written twelve more times for the real
corpus.  Everything mechanical is absorbed here; what a caller still owes is exactly the content:

  * `hInline` — the program is call-free (or its calls resolve at this fuel);
  * `hShape`  — what `toCircFresh` makes of it, DECIDED against the artifact;
  * `hAgree`  — the compiled circuit and the source have the same channel (§4d's arms);
  * `hW`      — the `ensures` names a BAND;
  * `hSrc`    — the `.prog` triple at the WELDED parameter point.

⚠ `J = id` IS BUILT IN, so this driver is for the PURE-FRAME fragment only — a unit that MEASURES
consumes a resource wire and needs `ppmSpecSat_of_resourceLocal` with a real junk channel.  Stated
as a separate driver rather than a special case so that nobody reaches for it on a measuring unit
and gets a green theorem about the wrong relation. -/
/-- ⚠★ **`p'` IS THE RESOLVED PROGRAM, NOT NECESSARILY `p`.**  For a call-free artifact
`hInline` is the identity and `p' = p` unifies silently (rungs 1–4 pass exactly that).  For a
CALLER, §4h resolves `p` to the callee's substituted body and `p'` is THAT — so the shape and
channel obligations are discharged about the CALLEE, which is the whole point: the caller cites a
contract instead of unrolling one. -/
theorem ppmSpecSat_of_circAgree
    {b : SpecBlock} {de : DefEnv} {F : Nat} {genv : PPMGadgetEnv} {ifuel : Nat} {aenv : ArrEnv}
    {p p' : PPMSymN} {src compiled : Circ}
    (hInline : inlineCalls genv ifuel p = p')
    (hShape : toCircFresh (.lit 0) (.lit 0) (.lit 0) p' = some compiled)
    (hAgree : ∀ (dim : Nat) (env : VarEnv), CircAgree aenv dim env 0 compiled src)
    (hW : ∀ post, b.ensures = some post → (Assertion.asWriter post).isSome)
    (hSrc : ∀ (dim : Nat) (env : VarEnv),
        b.pre de F (Obligation.ctxOfEnv dim env) →
          ∀ Cs : BaseCom dim, src.toBaseCom aenv dim env 0 = some Cs →
            specTriple b de F (Obligation.ctxOfEnv dim env) dim Cs) :
    Obligation.ppmSpecSat b de F genv ifuel aenv (.lit 0) (.lit 0) (.lit 0) p := by
  refine CompilerCorrect.ppmSpecSat_of_resourceLocal (src := src) (fun _ => id)
    (fun dim env => ?_) (fun dim c w => CompilerCorrect.resourceLocal_id _) hW hSrc
  obtain ⟨Cp, Cs, hp, hsrc, hEq⟩ := hAgree dim env
  refine ⟨Cp, Cs, ?_, hsrc, hEq⟩
  show (toCircFreshInlined genv ifuel (.lit 0) (.lit 0) (.lit 0) p).bind _ = _
  rw [toCircFreshInlined, hInline, hShape]
  exact hp


/-! ## §6 ★★★★★★ **AGREEMENT ON A SET OF STATES — THE GENERALITY EVERY MEASURING GADGET NEEDS**

★★ `CEq` (§1) is UNCONDITIONAL channel equality, and it is the right notion for a pure-frame
gadget: rungs 1–5 all close with it.  **It is too strong the moment a gadget touches an ancilla.**
The PPM compiler lowers `measure Z q -> c` to

    CNOT q a ⨾ meas a (X c) cskip ⨾ CNOT q a

which equals a direct `meas q (X c) cskip` **only when `a` starts in `|0⟩`** — on an `a` in `|1⟩`
the recorded bit is complemented.  So the honest statement is agreement RELATIVE TO A PRECONDITION
on the state, and that is what this section adds.

⚠⚠ **THE INVARIANT HAS TO TRAVEL ACROSS `useq`, AND THAT IS THE WHOLE DIFFICULTY.**  `cEq_useq`
composes with no side conditions because `CEq` holds at every `ρ`.  `cEqOn_useq` cannot: to use the
second agreement at `c_eval a₁ ρ` one must KNOW that state is still in the set.  That obligation is
`hstep`, and it is exactly the "ancilla returns to `|0⟩`" discipline the release calculus
(`MeasAdderAncilla`) already proves cell by cell — `zeroAt_mzInto_cell` is one such step.  Writing
`cEqOn_useq` without `hstep` would be unsound, not merely weaker. -/

/-- ★★★ **CHANNEL AGREEMENT ON THE STATES SATISFYING `S`.**  `CEq` is the case `S = fun _ => True`
(`cEq_iff_cEqOn_top`), so nothing already proved is weakened by moving to this notion. -/
def CEqOn {dim : Nat} (S : DensityMat dim → Prop) (C₁ C₂ : BaseCom dim) : Prop :=
  ∀ ρ, S ρ → c_eval C₁ ρ = c_eval C₂ ρ

theorem cEqOn_of_cEq {dim : Nat} {S : DensityMat dim → Prop} {C₁ C₂ : BaseCom dim}
    (h : CEq C₁ C₂) : CEqOn S C₁ C₂ := fun ρ _ => h ρ

/-- ★ **THE TWO NOTIONS COINCIDE AT THE TOP SET** — so §6 is a strict generalisation of §1 and the
five closed rungs are unaffected. -/
theorem cEq_iff_cEqOn_top {dim : Nat} {C₁ C₂ : BaseCom dim} :
    CEq C₁ C₂ ↔ CEqOn (fun _ => True) C₁ C₂ :=
  ⟨fun h ρ _ => h ρ, fun h ρ => h ρ trivial⟩

theorem CEqOn.refl {dim : Nat} (S : DensityMat dim → Prop) (C : BaseCom dim) : CEqOn S C C :=
  fun _ _ => rfl

theorem CEqOn.symm {dim : Nat} {S : DensityMat dim → Prop} {C₁ C₂ : BaseCom dim}
    (h : CEqOn S C₁ C₂) : CEqOn S C₂ C₁ := fun ρ hρ => (h ρ hρ).symm

theorem CEqOn.trans {dim : Nat} {S : DensityMat dim → Prop} {A B C : BaseCom dim}
    (h₁ : CEqOn S A B) (h₂ : CEqOn S B C) : CEqOn S A C :=
  fun ρ hρ => (h₁ ρ hρ).trans (h₂ ρ hρ)

/-- ★ **WEAKENING THE PRECONDITION.**  A smaller set of states is easier to agree on; this is the
direction a caller needs when it knows MORE than the lemma assumed. -/
theorem CEqOn.mono {dim : Nat} {S T : DensityMat dim → Prop} {C₁ C₂ : BaseCom dim}
    (hST : ∀ ρ, T ρ → S ρ) (h : CEqOn S C₁ C₂) : CEqOn T C₁ C₂ :=
  fun ρ hρ => h ρ (hST ρ hρ)

theorem cEqOn_cskip_left {dim : Nat} (S : DensityMat dim → Prop) (C : BaseCom dim) :
    CEqOn S (Com.useq Com.cskip C) C := fun _ _ => rfl

theorem cEqOn_cskip_right {dim : Nat} (S : DensityMat dim → Prop) (C : BaseCom dim) :
    CEqOn S (Com.useq C Com.cskip) C := fun _ _ => rfl

/-- ★★★★ **SEQUENCE, WITH THE INVARIANT CARRIED.**  `hstep` is the real content: the state after
`a₁` must land in the set `b₁`/`b₂` were compared on.  ⚠ It is stated about `a₁` (the COMPILED
side) because that is the channel actually run; `ha` then transports it to `a₂`. -/
theorem cEqOn_useq {dim : Nat} {S T : DensityMat dim → Prop} {a₁ a₂ b₁ b₂ : BaseCom dim}
    (ha : CEqOn S a₁ a₂) (hstep : ∀ ρ, S ρ → T (c_eval a₁ ρ)) (hb : CEqOn T b₁ b₂) :
    CEqOn S (Com.useq a₁ b₁) (Com.useq a₂ b₂) := by
  intro ρ hρ
  show c_eval b₁ (c_eval a₁ ρ) = c_eval b₂ (c_eval a₂ ρ)
  rw [← ha ρ hρ]
  exact hb _ (hstep ρ hρ)

/-- ★★★ **THE COMMON SPECIAL CASE — THE PREFIX IS THE *SAME* CHANNEL ON BOTH SIDES.**  Then no
agreement is needed for it and the invariant obligation is the only side condition.  This is the
shape a `frame` prefix in front of a measurement takes. -/
theorem cEqOn_useq_same {dim : Nat} {S T : DensityMat dim → Prop} {a b₁ b₂ : BaseCom dim}
    (hstep : ∀ ρ, S ρ → T (c_eval a ρ)) (hb : CEqOn T b₁ b₂) :
    CEqOn S (Com.useq a b₁) (Com.useq a b₂) :=
  cEqOn_useq (CEqOn.refl S a) hstep hb

/-- ★★ **THE SUFFIX CASE** — agreement on the head, identical tail.  ⚠ The tail must then be
compared on the IMAGE of `S`, which is what `T` names; taking `T = fun _ => True` recovers the
unconditional reading. -/
theorem cEqOn_useq_tail {dim : Nat} {S : DensityMat dim → Prop} {a₁ a₂ b : BaseCom dim}
    (ha : CEqOn S a₁ a₂) : CEqOn S (Com.useq a₁ b) (Com.useq a₂ b) :=
  cEqOn_useq ha (fun _ _ => trivial) (CEqOn.refl (fun _ => True) b)

/-- ★★★ **MEASUREMENT IS A CONGRUENCE — BUT EACH BRANCH GETS ITS OWN PRECONDITION.**  The two
arms run on the two PROJECTED states, and those are what `hT`/`hF` must be about.  Stating one
shared set for both arms would be strictly weaker and would not fit the ancilla-release pattern,
where the `|1⟩` branch is the one that needs the correction. -/
theorem cEqOn_meas {dim : Nat} {S T F : DensityMat dim → Prop} {n : Nat} {t₁ t₂ f₁ f₂ : BaseCom dim}
    (hT : CEqOn T t₁ t₂) (hF : CEqOn F f₁ f₂)
    (hTs : ∀ ρ, S ρ → T (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true).conjTranspose))
    (hFs : ∀ ρ, S ρ → F (BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false).conjTranspose)) :
    CEqOn S (Com.meas n t₁ f₁) (Com.meas n t₂ f₂) := by
  intro ρ hρ
  show c_eval t₁ _ + c_eval f₁ _ = c_eval t₂ _ + c_eval f₂ _
  rw [hT _ (hTs ρ hρ), hF _ (hFs ρ hρ)]

/-! ### §6b THE SURFACE-SYNTAX ARM

`CircAgreeOn` is to `CEqOn` what `CircAgree` is to `CEq`: it pins BOTH lowerings to a `some`, so a
gadget that fails to lower makes the statement UNPROVABLE rather than vacuously true. -/

/-- ★★★ Two `Circ`s lower, and their channels agree on the states satisfying `S`. -/
def CircAgreeOn {dim : Nat} (S : DensityMat dim → Prop) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c₁ c₂ : Circ) : Prop :=
  ∃ X Y : BaseCom dim,
    c₁.toBaseCom aenv dim env off = some X
    ∧ c₂.toBaseCom aenv dim env off = some Y
    ∧ CEqOn S X Y

/-- ★ Every unconditional agreement is an agreement on any `S` — so §4's congruences feed §6b
directly and nothing has to be re-proved for the pure-frame fragment. -/
theorem circAgreeOn_of_circAgree {dim : Nat} {S : DensityMat dim → Prop} {aenv : ArrEnv}
    {env : VarEnv} {off : Nat} {c₁ c₂ : Circ}
    (h : CircAgree aenv dim env off c₁ c₂) : CircAgreeOn S aenv env off c₁ c₂ := by
  obtain ⟨X, Y, hX, hY, hXY⟩ := h
  exact ⟨X, Y, hX, hY, cEqOn_of_cEq hXY⟩

/-- ★★★ **SEQUENCE AT THE SURFACE**, with the invariant obligation stated about the COMPILED
side's lowering — the channel that is actually run. -/
theorem circAgreeOn_seq {dim : Nat} {S T : DensityMat dim → Prop} {aenv : ArrEnv} {env : VarEnv}
    {off : Nat} {a₁ a₂ b₁ b₂ : Circ}
    (ha : CircAgreeOn S aenv env off a₁ a₂)
    (hstep : ∀ A : BaseCom dim, a₁.toBaseCom aenv dim env off = some A →
        ∀ ρ, S ρ → T (c_eval A ρ))
    (hb : CircAgreeOn T aenv env off b₁ b₂) :
    CircAgreeOn S aenv env off (Circ.seq a₁ b₁) (Circ.seq a₂ b₂) := by
  obtain ⟨xa, ya, hxa, hya, hab⟩ := ha
  obtain ⟨xb, yb, hxb, hyb, hbb⟩ := hb
  refine ⟨Com.useq xa xb, Com.useq ya yb, ?_, ?_, cEqOn_useq hab (hstep xa hxa) hbb⟩
  · simp [Circ.toBaseCom, hxa, hxb]
  · simp [Circ.toBaseCom, hya, hyb]

/-! ## §4h ★★★★★★ **A CALL RESOLVES TO ITS CALLEE'S BODY — ONE STEP, NO DEEPER**

★★ OWNER'S POINT, MADE INTO A RULE.  `.prog` and `.qppm` are the same language at the logical
level — parametric gadgets, `for` loops, calls with `@ map`, `when`/`if`.  So a proof about a
`.qppm` should follow the SAME structure a `.prog` proof does and should never have to destroy it.
The congruences above already do that for `seq`, `ite` and `forRange`; this is the missing arm for
`call`.

★ READ IT AS THE CONTRACT STEP.  A caller rewrites its `.call` to the callee's SUBSTITUTED BODY
and then cites whatever was proved about that body — `constLoad_row`, say.  It never unrolls the
callee and never looks inside it.  The remaining `fuel` is the CALLEE's budget, not the caller's.

⚠ `MapExpr.idM` IS `.gen (.var idxVar)`, which is exactly the arm `inlineCalls` resolves; a call
under a non-identity `@ map` takes the `.embed` arm instead and is NOT covered here. -/
theorem inlineCalls_call_idM (genv : PPMGadgetEnv) (fuel : Nat) (nm : String)
    (params : List String) (args : List GExpr) (qBody : PPMSymN)
    (hg : genv.find? (fun g => g.name == nm) = some ⟨nm, params, qBody⟩) :
    inlineCalls genv (fuel + 1) (.call nm args MapExpr.idM)
      = inlineCalls genv fuel (PPMSymN.substE (params.zip args) qBody) := by
  simp [inlineCalls, hg, MapExpr.idM, idxVar]

/-! ## §5 ⚠ WHAT THIS FILE DOES **NOT** DO

It gives the structural arms — unit, sequence, loop — at `ε = 0`.  It does NOT discharge any leaf:
the per-gadget obligation `∀ k, ∃ x y, f k = some x ∧ g k = some y ∧ CEq x y` is exactly the LEAF
physics, and for a gadget that MEASURES it needs the quarter-rotation channel identity at arbitrary
wires, which does not exist yet (`QuarterRotChannel` is concrete only at 4×4, `Z` and `X`).

⇒ so what §4 unlocks today is the PURE-FRAME fragment, where each cell is a Pauli and the leaf
obligation is §2 plus `Nat.zero_add`. -/


/-! ## §5 ★★★★★★ **THE LOOP INDUCTION A *MEASURING* CELL NEEDS — and the extra hypothesis is the point**

⚠⚠⚠ **`foldl_useq_CEq` (§3) DOES NOT APPLY TO ANY GADGET IN `PPM/Examples`.**  It demands
UNCONDITIONAL `CEq` of every cell.  A `quarterRot` cell agrees with its source only on states whose
resource and parity ancillas are clean — `CEqOn`, never `CEq` — so the loop over `nparH`'s `n` trips
could not be taken at all.

★★ AND THE CONDITIONED VERSION NEEDS STRICTLY MORE THAN "each cell agrees on `S`": it needs **each
cell to PRESERVE `S`**.  Trip `k+1`'s hypothesis is about the state trip `k` produced, so without
preservation the induction has nothing to feed the next cell and stops after one.  That is not a
technicality — it is exactly the discipline the ancilla RESET exists to maintain
(`MeasPChannel.reset_gives_cleanAt`), and the reason a loop of measuring gadgets is sound at all.

⚠ The invariant is carried through the fold ALONGSIDE the agreement, because the accumulated prefix
must preserve `S` too — proving agreement alone would leave `S (c_eval acc ρ)` unavailable at the
next step. -/

theorem foldl_useq_CEqOn {dim : Nat} (S : DensityMat dim → Prop)
    (f g : Nat → Option (BaseCom dim))
    (hcell : ∀ k, ∃ x y, f k = some x ∧ g k = some y ∧ CEqOn S x y
        ∧ ∀ ρ, S ρ → S (c_eval x ρ)) :
    ∀ (l : List Nat) (A B : BaseCom dim),
      CEqOn S A B → (∀ ρ, S ρ → S (c_eval A ρ)) →
      ∃ X Y,
        l.foldl (fun acc k =>
          match acc, f k with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) (some A) = some X
        ∧ l.foldl (fun acc k =>
          match acc, g k with
          | some x, some y => some (Com.useq x y)
          | _, _ => none) (some B) = some Y
        ∧ CEqOn S X Y ∧ (∀ ρ, S ρ → S (c_eval X ρ)) := by
  intro l
  induction l with
  | nil => intro A B hAB hAS; exact ⟨A, B, rfl, rfl, hAB, hAS⟩
  | cons k t ih =>
      intro A B hAB hAS
      obtain ⟨x, y, hfx, hgy, hxy, hxS⟩ := hcell k
      -- ★ the extended seed still agrees AND still preserves `S`; both are needed, and the second
      --   is the whole reason a conditioned loop needs more than §3.
      have hAB' : CEqOn S (Com.useq A x) (Com.useq B y) := by
        intro ρ hρ
        show c_eval x (c_eval A ρ) = c_eval y (c_eval B ρ)
        rw [← hAB ρ hρ]
        exact hxy _ (hAS ρ hρ)
      have hAS' : ∀ ρ, S ρ → S (c_eval (Com.useq A x) ρ) := by
        intro ρ hρ
        show S (c_eval x (c_eval A ρ))
        exact hxS _ (hAS ρ hρ)
      -- ⚠ SAME SHAPE AS §4: apply the IH to the advanced seed, then let `simpa` reduce the
      --   `foldl_cons` match against `hfx`/`hgy`.  A hand-placed `rw [List.foldl_cons, …]` leaves
      --   the match unreduced.
      have hrec := ih (Com.useq A x) (Com.useq B y) hAB' hAS'
      simpa [hfx, hgy] using hrec

-- ⚠⚠ ANTI-VACUITY NOTE.  At `S = fun _ => True` §5 degenerates to §3, so the lemma is inhabited.
--   The sharp statement — that PRESERVATION is not implied by AGREEMENT — needs `CleanAt`, which
--   lives downstream in `MeasBridge`; it is stated there rather than as a `True → True` placeholder
--   here, which would be a green line asserting nothing.

#print axioms foldl_useq_CEqOn

/-! ## §5b ★★★★★★ **A FIXED INVARIANT IS NOT ENOUGH — the resources move with the trip**

⚠⚠⚠ **§5 IS TOO WEAK FOR `nparH`, AND I FOUND THAT ONE COMMIT LATER.**  §5 threads ONE predicate `S`
through every trip.  But a `quarterRot` cell CONSUMES FRESH RECORD SLOTS — trip `k` writes the block
at `mBase + 9k` — so "the slots this cell is about to write are clean" is a DIFFERENT statement at
every trip, and no fixed `S` expresses it.  ⇒ §5 covers a loop whose cells reuse the same resources,
which is exactly the case `PPM/Examples` does not have.

★ THE FIX IS AN INDEXED INVARIANT: `S k` holds before trip `k` and `S (k+1)` after it.  The
per-trip resource advance is then part of the statement rather than something the caller has to
smuggle in.

⚠ STATED OVER `List.range n` AND NOT AN ARBITRARY LIST, deliberately.  Indexing the invariant by the
trip only makes sense when the list elements ARE the trip numbers in order, which is exactly what
`toBaseCom`'s `forRange` arm produces (`GateLangLower.lean:189`).  A version over an arbitrary list
would have to invent a relation between an element and "the next invariant", and that relation
would be fiction. -/

theorem foldl_useq_CEqOn_range {dim : Nat} (S : Nat → DensityMat dim → Prop)
    (f g : Nat → Option (BaseCom dim))
    (hcell : ∀ k, ∃ x y, f k = some x ∧ g k = some y
        ∧ (∀ ρ, S k ρ → c_eval x ρ = c_eval y ρ)
        ∧ (∀ ρ, S k ρ → S (k + 1) (c_eval x ρ)))
    (A B : BaseCom dim)
    (hAB : ∀ ρ, S 0 ρ → c_eval A ρ = c_eval B ρ)
    (hAS : ∀ ρ, S 0 ρ → S 0 (c_eval A ρ)) :
    ∀ n : Nat, ∃ X Y,
      (List.range n).foldl (fun acc k =>
        match acc, f k with
        | some a, some b => some (Com.useq a b)
        | _, _ => none) (some A) = some X
      ∧ (List.range n).foldl (fun acc k =>
        match acc, g k with
        | some a, some b => some (Com.useq a b)
        | _, _ => none) (some B) = some Y
      ∧ (∀ ρ, S 0 ρ → c_eval X ρ = c_eval Y ρ)
      ∧ (∀ ρ, S 0 ρ → S n (c_eval X ρ)) := by
  intro n
  induction n with
  | zero => exact ⟨A, B, rfl, rfl, hAB, hAS⟩
  | succ m ih =>
      obtain ⟨X, Y, hX, hY, hXY, hXS⟩ := ih
      obtain ⟨x, y, hfx, hgy, hxy, hxS⟩ := hcell m
      refine ⟨Com.useq X x, Com.useq Y y, ?_, ?_, ?_, ?_⟩
      · rw [List.range_succ, List.foldl_append, hX]; simp [hfx]
      · rw [List.range_succ, List.foldl_append, hY]; simp [hgy]
      · intro ρ hρ
        show c_eval x (c_eval X ρ) = c_eval y (c_eval Y ρ)
        rw [← hXY ρ hρ]
        exact hxy _ (hXS ρ hρ)
      · intro ρ hρ
        show S (m + 1) (c_eval x (c_eval X ρ))
        exact hxS _ (hXS ρ hρ)

/-- ★★ **§5 IS THE CONSTANT CASE OF §5b** — stated so the two cannot drift, and so the weaker one is
not reached for by habit when the resources actually move. -/
theorem foldl_useq_CEqOn_range_const {dim : Nat} (S : DensityMat dim → Prop)
    (f g : Nat → Option (BaseCom dim))
    (hcell : ∀ k, ∃ x y, f k = some x ∧ g k = some y ∧ CEqOn S x y
        ∧ ∀ ρ, S ρ → S (c_eval x ρ))
    (A B : BaseCom dim) (hAB : CEqOn S A B) (hAS : ∀ ρ, S ρ → S (c_eval A ρ)) (n : Nat) :
    ∃ X Y,
      (List.range n).foldl (fun acc k =>
        match acc, f k with
        | some a, some b => some (Com.useq a b)
        | _, _ => none) (some A) = some X
      ∧ (List.range n).foldl (fun acc k =>
        match acc, g k with
        | some a, some b => some (Com.useq a b)
        | _, _ => none) (some B) = some Y
      ∧ (∀ ρ, S ρ → c_eval X ρ = c_eval Y ρ)
      ∧ (∀ ρ, S ρ → S (c_eval X ρ)) :=
  foldl_useq_CEqOn_range (fun _ => S) f g
    (fun k => by obtain ⟨x, y, hx, hy, hxy, hxS⟩ := hcell k; exact ⟨x, y, hx, hy, hxy, hxS⟩)
    A B hAB hAS n

#print axioms foldl_useq_CEqOn_range

end FormalRV.PPM.Proofs.ExactLowering
