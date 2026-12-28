import FormalRV.QParam.Unitary
import FormalRV.Shor.Program.WiresFootprint

/-!
# Exercise E: the three loop constructors

This module proves the specification of `forRange`, `forRangeH` and `forRangeDown` at an abstract
body, trip count, environment and fuel, without unrolling at a number. `forRangeDown` elaborates as
an ascending loop over the reversed range (`elab_forRangeDown_as_unrollAsc`), and `forRange` and
`forRangeH`, which differ only in `seq` association, give the same channel
(`forRangeH_same_channel`), the same unitary on the measurement-free fragment
(`forRangeH_same_unitary`), the same cell schedule and depth (`cellsOf_unrollHead`,
`circLayerDepth_forRangeH_eq`) and the same cost expression (`costSym_forRange_eq_forRangeH`),
though they elaborate to different terms (`Elab.unrollAsc_ne_unrollHead`, the premise that makes
§4's agreement theorems non-trivial).

The specification is `FormalRV/QParam/SPECS.md` §E1. No obligation is discharged by `decide`,
`native_decide` or `rfl` on an instantiated program.

## The design answer

The `forRange`/`forRangeH` distinction is purely presentational: invisible to the state, the
unitary, the cost and the schedule, while forcing every parametric lemma to be proved twice, so one
ascending loop constructor suffices (finding E-2). `forRangeDown` is derivable at the cell level,
`unrollDown g n = unrollAsc (fun k => g (n - 1 - k)) n` (`unrollDown_eq_unrollAsc_rev`), but the
reflection lives in the environment: a `Circ`-to-`Circ` rewrite would need the body re-indexed by
`hi - 1 - v`, i.e. `Circ.substE` commuting with `Circ.instantiate`, which this development does not
have (E-4). So `forRangeDown` can stay only as sugar whose meaning is
`elab_forRangeDown_as_unrollAsc`.

## Structure

§1 is Layer 1, pure structure (`Circ = Circ`, no matrix, state or `dim`); §2 is Layer 2, the target
(`BaseCom`/`BaseUCom` only, no `Circ`); §3 the shipped lowering; §4 the composition (C-spec); §5 the
resource R-spec, independent of §1–§4, with counts through `Circ.costSymN` and depth through a
scheduler built here because the tree has none (E-1); §6 non-vacuity and negative controls; §7
the findings E-1 to E-8; §8 the verifier gate. The only `Circ`-consuming functions used are
`elabAt` (the shipped `Circ.instantiate`), `Circ.toBaseCom`, `Circ.costSymN`, `Circ.wires`, and
`cellsOf`, a static analysis of the syntax rather than a semantics; no other semantic rail (such as
`Circ.denote` or `Circ.runAt`) appears in a proof. The loop shapes, `unrollAsc`, `unrollHead`,
`unrollDown`, `downFrom` and their peel rules are reused from `QParam/Elab.lean`.
-/

-- Same hygiene as `FormalRV/QParam/Elab.lean`: an auto-bound implicit in a theorem statement is a
-- vacuity hazard (a mistyped identifier silently becomes a fresh universal variable).
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.ExE

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam

/-! # §1. Layer 1 — the elaboration of the three loops

Every statement in this section is an equation (or a disequation) between `Circ`s.  Nothing here
knows what a qubit is: `dim` does not appear and could not. -/

/-! ## §1.1 The three shapes, named at an abstract body

`Elab.elab_forRange` / `_forRangeH` / `_forRangeDown` already give the raw rules.  The three
restatements below name the trip count, which is what every parametric induction quantifies over —
and they make the shared structure visible: all three are folds of the same cell function
`fun k => elabAt … ((v, ·) :: env) b`, differing only in association and in which value the binder
receives. -/

/-- **The ascending loop.**  `forRange` elaborates to the accumulate composition of its bodies, the
binder bound to `lo + k` on trip `k`.  Abstract body, abstract bounds, abstract fuel. -/
theorem elab_forRange_at (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) :
    elabAt genv aenv (f + 1) env (.forRange v lo hi b)
      = unrollAsc (fun k => elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b) n := by
  rw [elab_forRange, hn]

/-- **The head-first loop.**  Same cells, same binder values, right-nested. -/
theorem elab_forRangeH_at (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) :
    elabAt genv aenv (f + 1) env (.forRangeH v lo hi b)
      = unrollHead (fun k => elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b) n := by
  rw [elab_forRangeH, hn]

/-- **The descending loop.**  Note the binder: `forRangeDown` has no `lo`, and the binder takes
the value `k` directly — so its cell function is not `lo + k`. -/
theorem elab_forRangeDown_at (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (hi : GExpr) (b : Circ) (n : Nat) (hn : hi.eval env aenv = n) :
    elabAt genv aenv (f + 1) env (.forRangeDown v hi b)
      = unrollDown (fun k => elabAt genv aenv f ((v, k) :: env) b) n := by
  rw [elab_forRangeDown, hn]

/-! ## §1.2 The descending loop is an ascending loop

The first half of the design answer, and it is pure list algebra: `forRangeDown` folds left over the
reversed range, and a left fold over `l.reverse` is a left fold over `l` with the index
reflected. -/

/-- `(range n).reverse` is `(range n)` with every index reflected through `n-1`.  The one list fact
the descending collapse needs. -/
private theorem range_reverse_eq_map : ∀ n : Nat,
    (List.range n).reverse = (List.range n).map (fun k => n - 1 - k) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      have hl : (List.range (n + 1)).reverse = n :: (List.range n).reverse := by
        rw [List.range_succ, List.reverse_append]; rfl
      have hr : (List.range (n + 1)).map (fun k => n + 1 - 1 - k)
              = n :: (List.range n).map (fun k => n - 1 - k) := by
        rw [List.range_succ_eq_map]
        simp only [List.map_cons, List.map_map, Nat.add_sub_cancel, Nat.sub_zero]
        congr 1
        congr 1
        funext k
        simp only [Function.comp_apply]
        omega
      rw [hl, hr, ih]

/-- **The descending unrolling is the ascending unrolling of the reflected cell function.**
Abstract cell function `g`, abstract trip count `n`, unconditional, `Circ = Circ`.

⇒ `forRangeDown` contributes no shape the ascending loop cannot produce.  The language's third loop
constructor is a re-indexing, not a new combinator. -/
theorem unrollDown_eq_unrollAsc_rev (g : Nat → Circ) (n : Nat) :
    unrollDown g n = unrollAsc (fun k => g (n - 1 - k)) n := by
  rw [unrollDown, downFrom, unrollAsc, range_reverse_eq_map, List.foldl_map]

/-- **The same statement at the language level.**  Elaborating a `forRangeDown` gives literally an
ascending unrolling — of the body elaborated with the binder bound to `n-1-k`.

The reflection lives in the environment, not in the term.  Turning this into a `Circ`-to-`Circ`
rewrite (`forRangeDown v hi b  ⇝  forRange v 0 hi (b[v := hi-1-v])`) would need `substE` to commute
with `instantiate`, which this development does not have.  See finding **E-4**. -/
theorem elab_forRangeDown_as_unrollAsc (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (hi : GExpr) (b : Circ) (n : Nat) (hn : hi.eval env aenv = n) :
    elabAt genv aenv (f + 1) env (.forRangeDown v hi b)
      = unrollAsc (fun k => elabAt genv aenv f ((v, n - 1 - k) :: env) b) n := by
  rw [elab_forRangeDown_at genv aenv f env v hi b n hn, unrollDown_eq_unrollAsc_rev]

/-! ## §1.3 `W` — well-formedness: the bound must be a variable actually in scope

> **W.** bound is a *bound* variable actually in scope. An unbound name evaluates to `0`, so a
> typo makes a zero-trip loop that elaborates to `skip` — a successful elaboration of nothing.

Three hazards, three theorems.  All are language defects, not proof artefacts. -/

/-- **W, the zero-trip floor.**  All three loops elaborate to `skip` at zero trips — not to a
failure, not to an `Option`.  Stated through the trip-count hypothesis, so it is not a toy
instance. -/
theorem elab_loops_zero_trip (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ)
    (h0 : hi.eval env aenv - lo.eval env aenv = 0) (h0' : hi.eval env aenv = 0) :
    elabAt genv aenv (f + 1) env (.forRange v lo hi b) = Circ.skip
      ∧ elabAt genv aenv (f + 1) env (.forRangeH v lo hi b) = Circ.skip
      ∧ elabAt genv aenv (f + 1) env (.forRangeDown v hi b) = Circ.skip :=
  ⟨by rw [elab_forRange_at genv aenv f env v lo hi b 0 h0, unrollAsc_zero],
   by rw [elab_forRangeH_at genv aenv f env v lo hi b 0 h0, unrollHead_zero],
   by rw [elab_forRangeDown_at genv aenv f env v hi b 0 h0', unrollDown_zero]⟩

/-- **W, hazard 1 — A misspelled bound is a successful elaboration of nothing.**
`GExpr.eval`'s `var` arm ends in `.getD 0` (`FormalRV/QParam/GateLang/ExprsAndWireMaps.lean`), so a
name that is not in the environment is not an error: it is `0`.  A loop whose upper bound is an
unbound name therefore makes zero trips and elaborates to `Circ.skip` — for all three constructors,
at an abstract body.

This is the vacuity generator the exercise warns about, and there is no elaboration-time detector:
`isGround (Circ.skip) = true`. -/
theorem elab_loops_unbound_bound (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v nv : String) (b : Circ) (h : env.find? (fun p => p.1 == nv) = none) :
    elabAt genv aenv (f + 1) env (.forRange v (.lit 0) (.var nv) b) = Circ.skip
      ∧ elabAt genv aenv (f + 1) env (.forRangeH v (.lit 0) (.var nv) b) = Circ.skip
      ∧ elabAt genv aenv (f + 1) env (.forRangeDown v (.var nv) b) = Circ.skip := by
  have hz : (GExpr.var nv).eval env aenv = 0 := by simp [nexpr_eval, h]
  exact elab_loops_zero_trip genv aenv f env v (.lit 0) (.var nv) b
    (by simp only [hz]; rfl) hz

/-- **W, hazard 2 — A backwards range is also invisible.**  `hi - lo` is truncated `Nat`
subtraction, so `lo > hi` does not error and does not warn: it makes zero trips.  Abstract bounds,
stated through the inequality. -/
theorem elab_forRange_backwards (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ) (hlt : hi.eval env aenv ≤ lo.eval env aenv) :
    elabAt genv aenv (f + 1) env (.forRange v lo hi b) = Circ.skip := by
  rw [elab_forRange_at genv aenv f env v lo hi b 0 (by omega), unrollAsc_zero]

/-- **W, hazard 3 — the bound is read in the outer environment, the body in the extended one.**
`instantiate` evaluates `lo` and `hi` in `env` and only then conses `(v, …)` for the body
(`Circ.runAt` in `FormalRV/QParam/GateLang/GuardsAndSemantics.lean`).  So a bound that mentions the
binder reads whatever `v` meant outside the loop — a shadowed parameter, or `0` — and the loop does
not diverge, it silently runs the wrong number of trips.  Witnessed here: the loop
`for v in 0 ..< v` over a binder that is not in the outer environment makes zero trips whatever the
body is. -/
theorem elab_forRange_bound_reads_outer (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (b : Circ) (h : env.find? (fun p => p.1 == v) = none) :
    elabAt genv aenv (f + 1) env (.forRange v (.lit 0) (.var v) b) = Circ.skip :=
  (elab_loops_unbound_bound genv aenv f env v v b h).1

/-! ## §1.4 `N` — the structural separations

`Elab.unrollAsc_ne_unrollHead` already refutes the Layer-1 identification of the two ascending
loops.  The two theorems below add the other two separations the spec asks for. -/

/-- **One trip is not `skip`.**  Unconditional and at an abstract cell function: the ascending
unrolling always retains its `skip` seed as a syntactic `seq` node, so a one-trip loop is never the
empty circuit — not even when the body is.  (The `N` clause "moves: one trip is not `skip`", in its
strongest, body-independent form.) -/
theorem unrollAsc_one_ne_skip (g : Nat → Circ) : unrollAsc g 1 ≠ Circ.skip := by
  intro h
  exact Circ.noConfusion h

/-- **The descending loop is not the ascending one.**  At two trips and an abstract cell
function whose first two cells differ, the two unrollings are different circuits — so
`unrollDown_eq_unrollAsc_rev`'s reflection is doing real work and is not a rewriting of the
identity.

This is a structural separation.  The semantic separation (the two channels differ) holds only
when the cells fail to commute and is not proved here — see finding **E-5**. -/
theorem unrollDown_ne_unrollAsc (g : Nat → Circ) (hne : g 0 ≠ g 1) :
    unrollDown g 2 ≠ unrollAsc g 2 := by
  intro h
  have h' : ((Circ.skip ⨾ g 1) ⨾ g 0) = ((Circ.skip ⨾ g 0) ⨾ g 1) := by
    rw [unrollDown_eq_unrollAsc_rev] at h
    simpa only [unrollAsc, List.range_succ, List.range_zero, List.foldl_nil, List.foldl_cons,
      List.foldl_append] using h
  injection h' with _ h2
  exact hne h2

/-! ## §1.5 A concrete parametric loop — still `Circ = Circ`

§5 and §6 need a loop that is a real gadget rather than an abstract body, so that the parallelism
claims are about something.  This is the spec's own §B1 gadget, and its Layer-1 elaboration is
proved here — where it belongs — not down in the resource section. -/

/-- **The `B1` band, elaborated.**  `for iv in 0 ..< nv do H (bv + iv)` elaborates to the `n`-fold
ascending composition of `H (base + k)`, at an abstract environment, abstract identifiers and
abstract fuel.

`iv ≠ bv` is load-bearing: `instantiate` conses `(iv, …)` before elaborating the body, so a binder
sharing the base parameter's name shadows it (`Ex1_ParallelH.elab_hLayer_capture`).

Reuse: this is `Ex1_ParallelH.elab_hLayer`, restated because that module is a sibling exercise and
is not imported. -/
theorem elab_hBandLoop (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) :
    elabAt genv aenv (f + 2) env
        (.forRange iv (.lit 0) (.var nv) (Circ.H (.add (.var bv) (.var iv))))
      = unrollAsc (fun k => Circ.H (.lit ((GExpr.var bv).eval env aenv + k)))
          ((GExpr.var nv).eval env aenv) := by
  rw [elab_forRange]
  simp only [nexpr_eval, Nat.sub_zero]
  congr 1
  funext k
  rw [elab_H]
  congr 2
  show (GExpr.add (.var bv) (.var iv)).eval ((iv, 0 + k) :: env) aenv = _
  simp [nexpr_eval, List.find?, hne]

/-! # §2. Layer 2 — the target

Ordinary `BaseCom` / `BaseUCom` algebra.  **`Circ` does not appear in §2**, nor does `elabAt`,
`GExpr` or an environment: delete §1 and §2 still compiles.  That separation is the design under
test. -/

/-! ## §2.1 The two loop shapes, on the target -/

/-- The accumulate chain on the target: `((cskip ; c₀) ; c₁) ; …`.  This is what `toBaseCom` emits
for `forRange` (and, via §1.2, for `forRangeDown`). -/
noncomputable def comAsc {dim : Nat} (cell : Nat → BaseCom dim) : Nat → BaseCom dim
  | 0     => Com.cskip
  | k + 1 => Com.useq (comAsc cell k) (cell k)

/-- The head-first chain: `c₀ ; (c₁ ; (… ; cskip))`.  This is what `toBaseCom` emits for
`forRangeH`. -/
noncomputable def comHead {dim : Nat} (cell : Nat → BaseCom dim) : Nat → BaseCom dim
  | 0     => Com.cskip
  | k + 1 => Com.useq (cell 0) (comHead (fun j => cell (j + 1)) k)

/-- **The order of application** — the association-free content of a loop: apply cell `0`, then
cell `1`, …, then cell `n-1`.  A `DensityMat → DensityMat`, no `BaseCom` term in sight. -/
noncomputable def applyCells {dim : Nat} (cell : Nat → BaseCom dim) :
    Nat → DensityMat dim → DensityMat dim
  | 0,     ρ => ρ
  | k + 1, ρ => c_eval (cell k) (applyCells cell k ρ)

/-- The accumulate chain applies its cells in index order. -/
theorem c_eval_comAsc {dim : Nat} (cell : Nat → BaseCom dim) :
    ∀ (n : Nat) (ρ : DensityMat dim), c_eval (comAsc cell n) ρ = applyCells cell n ρ := by
  intro n
  induction n with
  | zero => intro ρ; rfl
  | succ n ih =>
      intro ρ
      show c_eval (cell n) (c_eval (comAsc cell n) ρ) = _
      rw [ih]
      rfl

/-- Peeling the first cell off the order-of-application function.  This is the lemma the head-first
shape needs and the accumulate shape does not — the exact asymmetry `Elab.unrollHead_succ` records
at Layer 1, reappearing at Layer 2. -/
theorem applyCells_shift {dim : Nat} (cell : Nat → BaseCom dim) :
    ∀ (n : Nat) (ρ : DensityMat dim),
      applyCells (fun j => cell (j + 1)) n (c_eval (cell 0) ρ) = applyCells cell (n + 1) ρ := by
  intro n
  induction n with
  | zero => intro ρ; rfl
  | succ n ih =>
      intro ρ
      show c_eval (cell (n + 1)) (applyCells (fun j => cell (j + 1)) n (c_eval (cell 0) ρ)) = _
      rw [ih]
      rfl

/-- The head-first chain applies its cells in the same index order. -/
theorem c_eval_comHead {dim : Nat} :
    ∀ (n : Nat) (cell : Nat → BaseCom dim) (ρ : DensityMat dim),
      c_eval (comHead cell n) ρ = applyCells cell n ρ := by
  intro n
  induction n with
  | zero => intro cell ρ; rfl
  | succ n ih =>
      intro cell ρ
      show c_eval (comHead (fun j => cell (j + 1)) n) (c_eval (cell 0) ρ) = _
      rw [ih, applyCells_shift]

/-- **The two chains are the same channel.**  ∀ `dim`, ∀ cell function, ∀ trip count — and
with no side condition whatsoever: the cells may contain measurement, classical feed-forward, any
`BaseCom` at all.  This is the target-side half of the design answer, and it is strictly stronger
than a unitary statement. -/
theorem c_eval_comAsc_eq_comHead {dim : Nat} (cell : Nat → BaseCom dim) (n : Nat) :
    c_eval (comAsc cell n) = c_eval (comHead cell n) := by
  funext ρ
  rw [c_eval_comAsc, c_eval_comHead]

/-! ## §2.2 `A` — ancilla cleanliness across trips

> **A.** clean if the body is, and if bodies do not alias each other's ancillas across trips.

Stated as an invariant-preservation principle at an abstract predicate, which is what "clean if the
body is" means once the ancilla is a wire rather than a type: whatever "the ancilla is at |0⟩" is
as a predicate on states, if every trip restores it then so does the loop.  The hypothesis is
`∀ k` — per trip.  There is no theorem deriving it from one trip, and §6's
`index_blind_body_aliases` exhibits the aliasing the spec's second clause warns about. -/

/-- **`A`, the order-of-application form.** -/
theorem applyCells_preserves {dim : Nat} (Clean : DensityMat dim → Prop)
    (cell : Nat → BaseCom dim) (hstep : ∀ k ρ, Clean ρ → Clean (c_eval (cell k) ρ)) :
    ∀ (n : Nat) (ρ : DensityMat dim), Clean ρ → Clean (applyCells cell n ρ) := by
  intro n
  induction n with
  | zero => intro ρ h; exact h
  | succ n ih => intro ρ h; exact hstep n _ (ih ρ h)

/-- **`A`, for the ascending loop.**  If every trip returns the ancilla to `|0⟩`, the loop
does — at ∀ trip count.  Abstract predicate, abstract cells. -/
theorem comAsc_preserves {dim : Nat} (Clean : DensityMat dim → Prop)
    (cell : Nat → BaseCom dim) (hstep : ∀ k ρ, Clean ρ → Clean (c_eval (cell k) ρ))
    (n : Nat) (ρ : DensityMat dim) (h : Clean ρ) : Clean (c_eval (comAsc cell n) ρ) := by
  rw [c_eval_comAsc]
  exact applyCells_preserves Clean cell hstep n ρ h

/-- **`A`, for the head-first loop — by reuse, not by a second induction.**  This is the first
dividend of §2.1: the head-first `A`-obligation is discharged by rewriting with
`c_eval_comAsc_eq_comHead`, not by re-running the argument.  Under three separate loop constructors
this would have been a third proof. -/
theorem comHead_preserves {dim : Nat} (Clean : DensityMat dim → Prop)
    (cell : Nat → BaseCom dim) (hstep : ∀ k ρ, Clean ρ → Clean (c_eval (cell k) ρ))
    (n : Nat) (ρ : DensityMat dim) (h : Clean ρ) : Clean (c_eval (comHead cell n) ρ) := by
  rw [← c_eval_comAsc_eq_comHead]
  exact comAsc_preserves Clean cell hstep n ρ h

/-! ## §2.3 The unitary form — "the same unitary", literally

`c_eval` equality is a statement about channels and does not by itself pin the unitary (a channel
determines it only up to a global phase).  §2.3 proves the matrix equality directly. -/

/-- The accumulate chain as a `BaseUCom`. -/
noncomputable def ucAsc {dim : Nat} (u : Nat → BaseUCom dim) : Nat → BaseUCom dim
  | 0     => BaseUCom.SKIP
  | k + 1 => UCom.seq (ucAsc u k) (u k)

/-- The head-first chain as a `BaseUCom`. -/
noncomputable def ucHead {dim : Nat} (u : Nat → BaseUCom dim) : Nat → BaseUCom dim
  | 0     => BaseUCom.SKIP
  | k + 1 => UCom.seq (u 0) (ucHead (fun j => u (j + 1)) k)

/-- The matrix product, in application order: `Uₙ₋₁ ⋯ U₁ U₀`. -/
noncomputable def matProd {dim : Nat} (u : Nat → BaseUCom dim) : Nat → Square dim
  | 0     => 1
  | k + 1 => uc_eval (u k) * matProd u k

/-- `0 < dim` is load-bearing and is not decoration: `BaseUCom.SKIP = ID 0`, whose matrix is
`pad_u dim 0 σi` — the identity only when the register is non-empty (`uc_eval_SKIP_eq_one`).  Both
chains carry exactly one `SKIP`, so at `dim = 0` both would be the zero matrix and the theorem would
be true for the wrong reason. -/
theorem uc_eval_ucAsc {dim : Nat} (hd : 0 < dim) (u : Nat → BaseUCom dim) :
    ∀ n, uc_eval (ucAsc u n) = matProd u n := by
  intro n
  induction n with
  | zero => exact uc_eval_SKIP_eq_one hd
  | succ n ih =>
      show uc_eval (u n) * uc_eval (ucAsc u n) = _
      rw [ih]
      rfl

theorem matProd_shift {dim : Nat} (u : Nat → BaseUCom dim) :
    ∀ n, matProd (fun j => u (j + 1)) n * uc_eval (u 0) = matProd u (n + 1) := by
  intro n
  induction n with
  | zero =>
      show (1 : Square dim) * uc_eval (u 0) = uc_eval (u 0) * 1
      rw [Matrix.one_mul, Matrix.mul_one]
  | succ n ih =>
      show uc_eval (u (n + 1)) * matProd (fun j => u (j + 1)) n * uc_eval (u 0) = _
      rw [Matrix.mul_assoc, ih]
      rfl

theorem uc_eval_ucHead {dim : Nat} (hd : 0 < dim) :
    ∀ (n : Nat) (u : Nat → BaseUCom dim), uc_eval (ucHead u n) = matProd u n := by
  intro n
  induction n with
  | zero => intro u; exact uc_eval_SKIP_eq_one hd
  | succ n ih =>
      intro u
      show uc_eval (ucHead (fun j => u (j + 1)) n) * uc_eval (u 0) = _
      rw [ih, matProd_shift]

/-- **The two chains are the same unitary matrix.**  ∀ `dim > 0`, ∀ gate function, ∀ trip
count.  The literal answer to the design question. -/
theorem uc_eval_ucAsc_eq_ucHead {dim : Nat} (hd : 0 < dim) (u : Nat → BaseUCom dim) (n : Nat) :
    uc_eval (ucAsc u n) = uc_eval (ucHead u n) := by
  rw [uc_eval_ucAsc hd, uc_eval_ucHead hd]

/-! ### Extraction — the chains land in the unitary fragment cell by cell -/

/-- If every cell extracts to a unitary, the accumulate chain does. -/
theorem comUnitary_comAsc {dim : Nat} (cell : Nat → BaseCom dim) (u : Nat → BaseUCom dim)
    (h : ∀ k, comUnitary (cell k) = some (u k)) :
    ∀ n, comUnitary (comAsc cell n) = some (ucAsc u n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact comUnitary_useq ih (h n)

/-- …and so does the head-first chain. -/
theorem comUnitary_comHead {dim : Nat} :
    ∀ (n : Nat) (cell : Nat → BaseCom dim) (u : Nat → BaseUCom dim),
      (∀ k, comUnitary (cell k) = some (u k)) →
      comUnitary (comHead cell n) = some (ucHead u n) := by
  intro n
  induction n with
  | zero => intro cell u _; rfl
  | succ n ih =>
      intro cell u h
      exact comUnitary_useq (h 0) (ih (fun j => cell (j + 1)) (fun j => u (j + 1))
        (fun k => h (k + 1)))

/-! # §3. The shipped lowering — `Circ` to the repo's `BaseCom`

Still structure: `Option (BaseCom dim)` equations.  `Circ.toBaseCom` is the repo's own lowering
(`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`); nothing here defines a second
one. -/

/-- **The ascending bridge.**  Abstract cell function, abstract trip count, abstract `off`, `dim`,
`env`. -/
theorem toBaseCom_unrollAsc {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim)
    (h : ∀ k, Circ.toBaseCom aenv dim (g k) env off = some (cell k)) :
    ∀ n, Circ.toBaseCom aenv dim (unrollAsc g n) env off = some (comAsc cell n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      show (match Circ.toBaseCom aenv dim (unrollAsc g n) env off,
                  Circ.toBaseCom aenv dim (g n) env off with
            | some x, some y => some (Com.useq x y) | _, _ => none) = _
      rw [ih, h n]
      rfl


/-- **The ascending bridge, with the cell hypothesis bounded by the trip count.**

The unbounded form above is unusable for a real parametric loop, and not marginally so.  Its
`∀ k` demands a lowering for cells the loop never runs, and a `.prog` loop's body typically has no
lowering there: `gLoop2`'s trip `u` calls `gLoop2Step(D-1-u, …)`, whose argument `Nat`-truncates to
`0` past `u = D-1`, so the body at those indices is a different circuit — not merely an unproved
case but a false one.  The bound `k < n` is exactly the artifact's own loop bound.

Same defect, same shape, as `BasisMxLCFold.MxLC_foldl`'s: a lemma over an unrolled loop must
quantify its per-trip hypotheses by the trip count, or it silently asks about trips off the end.
Both were found by trying to use the lemma, not by reading it. -/
theorem toBaseCom_unrollAsc_lt {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim) :
    ∀ n, (∀ k, k < n → Circ.toBaseCom aenv dim (g k) env off = some (cell k)) →
      Circ.toBaseCom aenv dim (unrollAsc g n) env off = some (comAsc cell n) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      rw [unrollAsc_succ]
      show (match Circ.toBaseCom aenv dim (unrollAsc g n) env off,
                  Circ.toBaseCom aenv dim (g n) env off with
            | some x, some y => some (Com.useq x y) | _, _ => none) = _
      rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
      rfl

/-- **The head-first bridge.**  The induction has to generalise both the cell function and the
target chain, because `unrollHead_succ` peels the front and shifts the body — the asymmetry
`Elab.lean` records as the reason the two shapes force two proofs. -/
theorem toBaseCom_unrollHead {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∀ (n : Nat) (g : Nat → Circ) (cell : Nat → BaseCom dim),
      (∀ k, Circ.toBaseCom aenv dim (g k) env off = some (cell k)) →
      Circ.toBaseCom aenv dim (unrollHead g n) env off = some (comHead cell n) := by
  intro n
  induction n with
  | zero => intro g cell _; rfl
  | succ n ih =>
      intro g cell h
      rw [unrollHead_succ]
      show (match Circ.toBaseCom aenv dim (g 0) env off,
                  Circ.toBaseCom aenv dim (unrollHead (fun k => g (k + 1)) n) env off with
            | some x, some y => some (Com.useq x y) | _, _ => none) = _
      rw [h 0, ih (fun k => g (k + 1)) (fun j => cell (j + 1)) (fun k => h (k + 1))]
      rfl

/-- **The descending bridge — by reuse.**  §1.2 turns the descending unrolling into an ascending one
over the reflected cells, so this is `toBaseCom_unrollAsc` applied to `fun k => g (n-1-k)`, not a
third induction. -/
theorem toBaseCom_unrollDown {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim) (n : Nat)
    (h : ∀ k, Circ.toBaseCom aenv dim (g k) env off = some (cell k)) :
    Circ.toBaseCom aenv dim (unrollDown g n) env off =
    some (comAsc (fun k => cell (n - 1 - k)) n) := by
  rw [unrollDown_eq_unrollAsc_rev]
  exact toBaseCom_unrollAsc aenv env off (fun k => g (n - 1 - k)) (fun k => cell (n - 1 - k))
    (fun k => h (n - 1 - k)) n

/-! # §4. The composition — the C-spec

Layer 1 (§1) says which circuit each loop denotes.  §3 sends it through the shipped lowering.
Layer 2 (§2) says what that command does to a state.  Here — and nowhere else in this file — a
`Circ` and a state appear in the same statement. -/

/-- **The `S` obligation, ascending.**  ∀ trip count, ∀ fuel, ∀ environment, ∀ `dim`, ∀ `off`, at an
abstract body: the loop elaborates and lowers to the `n`-fold composition of the lowered bodies. -/
theorem forRange_lowers {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (off : Nat) (v : String) (lo hi : GExpr) (b : Circ) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) (cell : Nat → BaseCom dim)
    (hcell : ∀ k, Circ.toBaseCom aenv dim
        (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b) env off = some (cell k)) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRange v lo hi b)) env off
      = some (comAsc cell n) := by
  rw [elab_forRange_at genv aenv f env v lo hi b n hn]
  exact toBaseCom_unrollAsc aenv env off _ cell hcell n

/-- **The `S` obligation, head-first.**  Same hypotheses, same cells, different chain. -/
theorem forRangeH_lowers {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (off : Nat) (v : String) (lo hi : GExpr) (b : Circ) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) (cell : Nat → BaseCom dim)
    (hcell : ∀ k, Circ.toBaseCom aenv dim
        (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b) env off = some (cell k)) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRangeH v lo hi b)) env off
      = some (comHead cell n) := by
  rw [elab_forRangeH_at genv aenv f env v lo hi b n hn]
  exact toBaseCom_unrollHead aenv env off n _ cell hcell

/-- **The `S` obligation, descending.**  The cells are applied in reverse index order — which is the
whole content of the third constructor. -/
theorem forRangeDown_lowers {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (off : Nat) (v : String) (hi : GExpr) (b : Circ) (n : Nat) (hn : hi.eval env aenv = n)
    (cell : Nat → BaseCom dim)
    (hcell : ∀ k, Circ.toBaseCom aenv dim
        (elabAt genv aenv f ((v, k) :: env) b) env off = some (cell k)) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRangeDown v hi b)) env off
      = some (comAsc (fun k => cell (n - 1 - k)) n) := by
  rw [elab_forRangeDown_at genv aenv f env v hi b n hn]
  exact toBaseCom_unrollDown aenv env off _ cell n hcell

/-- **The design answer, part 1 — the two ascending loops are the same channel.**

Both spellings of the loop lower (the `Option` is discharged, not assumed), and their density
channels are equal as functions.  ∀ `dim`, ∀ trip count, ∀ body — including a body containing
`measure` or `cif`, where "the same unitary" is not even a statement one can make.

⇒ No Layer-2 theorem can distinguish `forRange` from `forRangeH`. -/
theorem forRangeH_same_channel {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (off : Nat) (v : String) (lo hi : GExpr) (b : Circ) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) (cell : Nat → BaseCom dim)
    (hcell : ∀ k, Circ.toBaseCom aenv dim
        (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b) env off = some (cell k)) :
    ∃ CA CH : BaseCom dim,
      Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRange v lo hi b)) env off
          = some CA
        ∧ Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRangeH v lo hi b)) env off
          = some CH
        ∧ c_eval CA = c_eval CH :=
  ⟨comAsc cell n, comHead cell n,
   forRange_lowers genv aenv f env off v lo hi b n hn cell hcell,
   forRangeH_lowers genv aenv f env off v lo hi b n hn cell hcell,
   c_eval_comAsc_eq_comHead cell n⟩

/-- **The design answer, part 2 — …and the same unitary matrix.**

On the measurement-free fragment, both spellings extract to a `BaseUCom` and the two matrices are
equal (not merely equal up to phase, and not merely equal as channels).  `0 < dim` is required and
is attributable: it is the `SKIP` seed both chains carry. -/
theorem forRangeH_same_unitary {dim : Nat} (hd : 0 < dim) (genv : GadgetEnv) (aenv : ArrEnv)
    (f : Nat) (env : VarEnv) (off : Nat) (v : String) (lo hi : GExpr) (b : Circ) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) (cell : Nat → BaseCom dim)
    (u : Nat → BaseUCom dim)
    (hcell : ∀ k, Circ.toBaseCom aenv dim
        (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b) env off = some (cell k))
    (hu : ∀ k, comUnitary (cell k) = some (u k)) :
    circUnitary? dim (.forRange v lo hi b) env off genv aenv (f + 1) = some (ucAsc u n)
      ∧ circUnitary? dim (.forRangeH v lo hi b) env off genv aenv (f + 1) = some (ucHead u n)
      ∧ uc_eval (ucAsc u n) = uc_eval (ucHead u n) := by
  refine ⟨?_, ?_, uc_eval_ucAsc_eq_ucHead hd u n⟩
  · rw [circUnitary?_eq, forRange_lowers genv aenv f env off v lo hi b n hn cell hcell,
      Option.bind_some]
    exact comUnitary_comAsc cell u hu n
  · rw [circUnitary?_eq, forRangeH_lowers genv aenv f env off v lo hi b n hn cell hcell,
      Option.bind_some]
    exact comUnitary_comHead n cell u hu

/-- **The `A` obligation, end to end.**  If every trip of the loop restores the ancilla
invariant, the whole loop does — at ∀ trip count, ∀ fuel, ∀ environment, abstract body, abstract
invariant.  This is `comAsc_preserves` composed with §4's lowering. -/
theorem forRange_preserves {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (off : Nat) (v : String) (lo hi : GExpr) (b : Circ) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) (cell : Nat → BaseCom dim)
    (hcell : ∀ k, Circ.toBaseCom aenv dim
        (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b) env off = some (cell k))
    (Clean : DensityMat dim → Prop)
    (hstep : ∀ k ρ, Clean ρ → Clean (c_eval (cell k) ρ)) :
    ∃ C : BaseCom dim,
      Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRange v lo hi b)) env off = some C
        ∧ ∀ ρ, Clean ρ → Clean (c_eval C ρ) :=
  ⟨comAsc cell n, forRange_lowers genv aenv f env off v lo hi b n hn cell hcell,
   fun ρ h => comAsc_preserves Clean cell hstep n ρ h⟩

/-! # §5. The R-spec — count and depth

> **R.** count: `Σ_{k<n} cost(b[k])`, `= n · cost b` when body cost is index-independent | depth:
> `= depth b` if the bodies' supports are **pairwise disjoint** (the B1 case); `= n · depth b` if
> they share a wire (the I1 case). **All parallelism lives in this one spec.**

Independent of §1–§4: nothing below mentions a state, a matrix or a `BaseCom`. -/

/-! ## §5.1 The count — through the shipped symbolic walk

**The resource path already treats the two ascending loops as one.**  `Circ.costSymN`'s
`forRange` and `forRangeH` arms emit the same `CostExpr.sum` (`CostSym.lean:131-132`), and
`Circ.costN?` (`FormalRV/QParam/GateLang/CostAndInstantiation.lean`) and `Circ.wires`
(`FormalRV/QParam/GateLang/GuardsAndSemantics.lean`) go further: there the two constructors
literally share one match arm.  So the count half of the R-spec cannot distinguish them even in
principle — the distinction is carried only by `instantiate`. -/

/-- **The count cannot see the difference.**  Definitional, at an abstract body and abstract
bounds: the shipped symbolic cost of the two ascending loops is literally the same expression. -/
theorem costSym_forRange_eq_forRangeH (v : String) (lo hi : GExpr) (b : Circ) :
    Circ.costSym (.forRange v lo hi b) = Circ.costSym (.forRangeH v lo hi b) := rfl

/-- **The count of a loop is the sum over trips.**  Through the one-call resource entry point
`Lang.circCostSym?` (fuel `0` — the loop must not be unrolled, or the parametricity is
destroyed). -/
theorem circCostSym?_forRange (v : String) (lo hi : GExpr) (b : Circ) (ce : CostExpr)
    (env : VarEnv) (genv : GadgetEnv) (aenv : ArrEnv) (h : Circ.costSymN 0 b = some ce) :
    circCostSym? (.forRange v lo hi b) env genv aenv 0 = some (CostExpr.sum v lo hi ce) := by
  show (Circ.costSymN 0 b).map (CostExpr.sum v lo hi) = _
  rw [h]
  rfl

/-- …and the descending loop sums over the reversed range. -/
theorem circCostSym?_forRangeDown (v : String) (hi : GExpr) (b : Circ) (ce : CostExpr)
    (env : VarEnv) (genv : GadgetEnv) (aenv : ArrEnv) (h : Circ.costSymN 0 b = some ce) :
    circCostSym? (.forRangeDown v hi b) env genv aenv 0 = some (CostExpr.sumDown v hi ce) := by
  show (Circ.costSymN 0 b).map (CostExpr.sumDown v hi) = _
  rw [h]
  rfl

/-! ### `= n · cost b` when the body cost is index-independent -/

private theorem cost_add_def (a b : Cost) : a + b = Cost.add a b := rfl

private theorem cost_add_scale (init c : Cost) (m : Nat) :
    init + c + Cost.scale m c = init + Cost.scale (m + 1) c := by
  refine cost_ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [cost_add_def, Cost.add, Cost.scale, Nat.succ_mul] <;> omega

private theorem cost_add_scale_zero (init c : Cost) : init = init + Cost.scale 0 c := by
  refine cost_ext ?_ ?_ ?_ ?_ ?_ <;>
    simp [cost_add_def, Cost.add, Cost.scale]

private theorem scale_cliff_one (n : Nat) : Cost.scale n { cliff := 1 } = { cliff := n } := by
  refine cost_ext ?_ ?_ ?_ ?_ ?_ <;> simp [Cost.scale]

/-- **A constant-cost fold is a multiplication.**  The arithmetic core of `Σ_{k<n} c = n · c`,
stated over an arbitrary index list so it serves both the ascending and the descending sum. -/
theorem foldl_cost_const (c : Cost) : ∀ (l : List Nat) (g : Nat → Cost) (init : Cost),
    (∀ k ∈ l, g k = c) → l.foldl (fun acc k => acc + g k) init = init + Cost.scale l.length c := by
  intro l
  induction l with
  | nil => intro g init _; exact cost_add_scale_zero init c
  | cons k ks ih =>
      intro g init h
      rw [List.foldl_cons, h k (List.mem_cons_self ..),
        ih g (init + c) (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      simpa using cost_add_scale init c ks.length

/-- **`Σ_{k<n} cost(b[k]) = n · cost b`.**  ∀ trip count, ∀ environment, at an abstract cost
expression: when the body's cost does not depend on the loop index, the loop's cost is the trip
count times the body's cost.  This is the paper-tally shape, derived rather than assumed. -/
theorem eval_sum_const (v : String) (lo hi : GExpr) (ce : CostExpr) (env : VarEnv) (aenv : ArrEnv)
    (c : Cost) (n : Nat) (hn : hi.eval env aenv - lo.eval env aenv = n)
    (hconst : ∀ k, ce.eval ((v, lo.eval env aenv + k) :: env) aenv = c) :
    (CostExpr.sum v lo hi ce).eval env aenv = Cost.scale n c := by
  show (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
      (fun acc k => acc + ce.eval ((v, lo.eval env aenv + k) :: env) aenv) {} = _
  rw [hn, foldl_cost_const c (List.range n) _ {} (fun k _ => hconst k), List.length_range]
  exact cost_zero_add _

/-- The same for the descending sum, by the same lemma over the reversed range. -/
theorem eval_sumDown_const (v : String) (hi : GExpr) (ce : CostExpr) (env : VarEnv) (aenv : ArrEnv)
    (c : Cost) (n : Nat) (hn : hi.eval env aenv = n)
    (hconst : ∀ k, ce.eval ((v, k) :: env) aenv = c) :
    (CostExpr.sumDown v hi ce).eval env aenv = Cost.scale n c := by
  show ((List.range (hi.eval env aenv)).reverse).foldl
      (fun acc k => acc + ce.eval ((v, k) :: env) aenv) {} = _
  rw [hn, foldl_cost_const c ((List.range n).reverse) _ {} (fun k _ => hconst k),
    List.length_reverse, List.length_range]
  exact cost_zero_add _

/-! ## §5.2 The depth — a layering, because the tree has none

`FormalRV/QParam/Unitary.lean` §7 records the gap in terms:

  > **Not closed — depth.** … `Cost` is a five-field tally with no layering, and there is no
  > `Circ → layers` function in the tree at all.  A depth entry point … needs a schedule, and a
  > schedule needs `Circ.wires` per node plus a disjointness/`Nodup` rule.

§5.2 builds that schedule.  It is an ASAP (as-soon-as-possible) list scheduler over a program's
gate footprints — a `List (List Nat)`, one wire list per gate, in program order.  Nothing in §5.2.1
mentions `Circ`: it is list algebra, and it is where the parallelism obligation actually lives. -/

namespace Sched

/-! ### §5.2.1 The scheduler — `List (List Nat)` only -/

/-- The largest ready-time among a gate's wires.  `peak t [] = 0`. -/
def peak (t : Nat → Nat) : List Nat → Nat
  | []      => 0
  | w :: ws => max (t w) (peak t ws)

/-- Schedule one gate: every wire it touches advances to one past the latest of them; every other
wire is untouched.  **This is where parallelism comes from** — a gate on disjoint wires reads a
ready-time that the other gates never advanced. -/
def step (W : List Nat) (t : Nat → Nat) : Nat → Nat :=
  fun w => if w ∈ W then 1 + peak t W else t w

/-- The ASAP schedule of a gate sequence. -/
def run : List (List Nat) → (Nat → Nat) → (Nat → Nat)
  | [],     t => t
  | W :: l, t => run l (step W t)

/-- Every wire starts ready at time `0`. -/
def zeroT : Nat → Nat := fun _ => 0

/-- **The layer depth** of a gate sequence: the number of layers the ASAP schedule uses.  A `Nat`;
it never sees a `Circ`, a state or a matrix. -/
def layerDepth (l : List (List Nat)) : Nat := peak (run l zeroT) l.flatten

theorem peak_mem {t : Nat → Nat} {w : Nat} : ∀ {ws : List Nat}, w ∈ ws → t w ≤ peak t ws := by
  intro ws
  induction ws with
  | nil => intro h; exact absurd h (by simp)
  | cons a l ih =>
      intro h
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

theorem peak_le {t : Nat → Nat} {m : Nat} : ∀ {ws : List Nat},
    (∀ w ∈ ws, t w ≤ m) → peak t ws ≤ m := by
  intro ws
  induction ws with
  | nil => intro _; exact Nat.zero_le _
  | cons a l ih =>
      intro h
      exact Nat.max_le.mpr
        ⟨h a (List.mem_cons_self ..), ih (fun w hw => h w (List.mem_cons_of_mem _ hw))⟩

theorem peak_append (t : Nat → Nat) : ∀ (a b : List Nat),
    peak t (a ++ b) = max (peak t a) (peak t b) := by
  intro a
  induction a with
  | nil => intro b; simp [peak]
  | cons x xs ih => intro b; simp only [List.cons_append, peak, ih, Nat.max_assoc]

theorem peak_congr {t₁ t₂ : Nat → Nat} : ∀ {ws : List Nat}, (∀ w ∈ ws, t₁ w = t₂ w) →
    peak t₁ ws = peak t₂ ws := by
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons a l ih =>
      intro h
      simp only [peak, h a (List.mem_cons_self ..),
        ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]

theorem run_append : ∀ (l₁ l₂ : List (List Nat)) (t : Nat → Nat),
    run (l₁ ++ l₂) t = run l₂ (run l₁ t) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ t; rfl
  | cons W l ih => intro l₂ t; simp only [List.cons_append, run, ih]

/-- A wire nobody touches keeps its ready-time. -/
theorem run_outside : ∀ (l : List (List Nat)) (t : Nat → Nat) (w : Nat),
    w ∉ l.flatten → run l t w = t w := by
  intro l
  induction l with
  | nil => intro t w _; rfl
  | cons W rest ih =>
      intro t w hw
      simp only [List.flatten_cons, List.mem_append, not_or] at hw
      rw [run, ih _ _ hw.2, step, ite_eq_right hw.1]

/-- **Locality — the lemma parallelism rests on.**  The schedule of a gate sequence, restricted to
the wires it touches, depends only on the initial ready-times of those wires.  ⇒ two gate sequences
on disjoint wires cannot see each other. -/
theorem run_congr : ∀ (l : List (List Nat)) (t₁ t₂ : Nat → Nat),
    (∀ w ∈ l.flatten, t₁ w = t₂ w) → ∀ w ∈ l.flatten, run l t₁ w = run l t₂ w := by
  intro l
  induction l with
  | nil => intro t₁ t₂ _ w hw; exact absurd hw (by simp)
  | cons W rest ih =>
      intro t₁ t₂ h w hw
      simp only [List.flatten_cons, List.mem_append] at h hw
      have hW : ∀ x ∈ W, t₁ x = t₂ x := fun x hx => h x (Or.inl hx)
      have hpk : peak t₁ W = peak t₂ W := peak_congr hW
      have hstep : ∀ x ∈ rest.flatten, step W t₁ x = step W t₂ x := by
        intro x hx
        by_cases hxW : x ∈ W
        · simp only [step, ite_eq_left hxW, hpk]
        · simp only [step, ite_eq_right hxW]; exact h x (Or.inr hx)
      rcases hw with hw | hw
      · by_cases hrest : w ∈ rest.flatten
        · exact ih _ _ hstep w hrest
        · rw [run, run, run_outside _ _ _ hrest, run_outside _ _ _ hrest,
            step, step, ite_eq_left hw, ite_eq_left hw, hpk]
      · exact ih _ _ hstep w hw

/-- **Disjoint supports ⇒ the depths do not add, they max.**  ∀ two gate sequences whose
wire sets are disjoint.  This is the entire content of "gates on disjoint wires share a layer", and
every parallelism claim below is a corollary. -/
theorem layerDepth_append_of_disjoint (l₁ l₂ : List (List Nat))
    (hdisj : ∀ w ∈ l₁.flatten, w ∉ l₂.flatten) :
    layerDepth (l₁ ++ l₂) = max (layerDepth l₁) (layerDepth l₂) := by
  have hone : ∀ w ∈ l₁.flatten, run l₂ (run l₁ zeroT) w = run l₁ zeroT w :=
    fun w hw => run_outside l₂ _ w (hdisj w hw)
  have hzero : ∀ w ∈ l₂.flatten, run l₁ zeroT w = zeroT w := by
    intro w hw
    refine run_outside l₁ zeroT w ?_
    intro hc
    exact hdisj w hc hw
  have htwo : ∀ w ∈ l₂.flatten, run l₂ (run l₁ zeroT) w = run l₂ zeroT w :=
    run_congr l₂ _ _ hzero
  simp only [layerDepth, List.flatten_append, run_append, peak_append]
  rw [peak_congr hone, peak_congr htwo]

/-- **A shared wire serialises.**  If every gate touches wire `q`, the schedule advances `q`
by at least one layer per gate. -/
theorem run_shared_ge (q : Nat) : ∀ (l : List (List Nat)), (∀ W ∈ l, q ∈ W) →
    ∀ t : Nat → Nat, t q + l.length ≤ run l t q := by
  intro l
  induction l with
  | nil => intro _ t; simp [run]
  | cons W rest ih =>
      intro h t
      have hq : q ∈ W := h W (List.mem_cons_self ..)
      have hpk : t q ≤ peak t W := peak_mem hq
      have hstep : 1 + t q ≤ step W t q := by
        simp only [step, ite_eq_left hq]
        omega
      have hrec := ih (fun X hX => h X (List.mem_cons_of_mem _ hX)) (step W t)
      show t q + (W :: rest).length ≤ run rest (step W t) q
      simp only [List.length_cons]
      omega

/-- **The `I1` case — no parallelism at all.**  If every gate touches a common wire, the depth
is at least the gate count.  ∀ gate sequence, ∀ shared wire. -/
theorem length_le_layerDepth (q : Nat) (l : List (List Nat)) (h : ∀ W ∈ l, q ∈ W) :
    l.length ≤ layerDepth l := by
  cases l with
  | nil => simp [layerDepth, peak]
  | cons W rest =>
      have hq : q ∈ (W :: rest).flatten := by
        simp only [List.flatten_cons, List.mem_append]
        exact Or.inl (h W (List.mem_cons_self ..))
      have h1 : zeroT q + (W :: rest).length ≤ run (W :: rest) zeroT q := run_shared_ge q _ h zeroT
      have h2 : run (W :: rest) zeroT q ≤ layerDepth (W :: rest) := peak_mem hq
      simp only [zeroT, Nat.zero_add] at h1
      omega

/-- **The `B2` case, exactly.**  A chain of single-wire gates on one wire has depth equal to
its length — `n` gates, `n` layers.  The deliberate contrast to the parallel band. -/
theorem layerDepth_of_all_singleton (q : Nat) : ∀ (l : List (List Nat)), (∀ W ∈ l, W = [q]) →
    layerDepth l = l.length := by
  intro l h
  have hrun : ∀ (l' : List (List Nat)), (∀ W ∈ l', W = [q]) →
      ∀ t : Nat → Nat, run l' t q = t q + l'.length := by
    intro l'
    induction l' with
    | nil => intro _ t; simp [run]
    | cons W rest ih =>
        intro hW t
        have hq : W = [q] := hW W (List.mem_cons_self ..)
        subst hq
        rw [run, ih (fun X hX => hW X (List.mem_cons_of_mem _ hX)) (step [q] t)]
        have : step [q] t q = t q + 1 := by
          simp only [step, ite_eq_left (List.mem_cons_self ..), peak]
          omega
        simp only [this, List.length_cons]
        omega
  have hflat : ∀ w ∈ l.flatten, w = q := by
    intro w hw
    obtain ⟨W, hW, hwW⟩ := List.mem_flatten.mp hw
    rw [h W hW] at hwW
    simpa using hwW
  cases l with
  | nil => simp [layerDepth, peak]
  | cons W rest =>
      have hq : q ∈ (W :: rest).flatten := by
        simp only [List.flatten_cons, List.mem_append]
        rw [h W (List.mem_cons_self ..)]
        exact Or.inl (List.mem_cons_self ..)
      have hle : layerDepth (W :: rest) ≤ run (W :: rest) zeroT q :=
        peak_le (fun w hw => by rw [hflat w hw])
      have hge : run (W :: rest) zeroT q ≤ layerDepth (W :: rest) := peak_mem hq
      have := hrun (W :: rest) h zeroT
      simp only [zeroT, Nat.zero_add] at this
      omega

/-- A single gate is one layer.  Not `rfl`: `step` decides `w ∈ W`, and at an abstract wire `q`
the test `q ∈ [q]` does not reduce definitionally — which is exactly why this is a theorem and why
none of the depth claims in this file is a closed-term evaluation. -/
theorem layerDepth_single (q : Nat) : layerDepth [[q]] = 1 := by
  have h := layerDepth_of_all_singleton q [[q]] (by intro W hW; simpa using hW)
  simpa using h

/-! ### §5.2.2 The loop's gate sequence — concatenation over trips -/

/-- The gate sequence of `n` trips, in ascending index order. -/
def concatUpto (cs : Nat → List (List Nat)) : Nat → List (List Nat)
  | 0     => []
  | n + 1 => concatUpto cs n ++ cs n

/-- The largest of the first `n` values — the depth an `n`-trip loop reaches when its trips are
pairwise disjoint. -/
def maxUpto (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => max (maxUpto f n) (f n)

theorem concatUpto_shift (cs : Nat → List (List Nat)) :
    ∀ n, cs 0 ++ concatUpto (fun j => cs (j + 1)) n = concatUpto cs (n + 1) := by
  intro n
  induction n with
  | zero => simp [concatUpto]
  | succ n ih =>
      show cs 0 ++ (concatUpto (fun j => cs (j + 1)) n ++ cs (n + 1)) = _
      rw [← List.append_assoc, ih]
      rfl

theorem mem_flatten_concatUpto (cs : Nat → List (List Nat)) (w : Nat) :
    ∀ n, w ∈ (concatUpto cs n).flatten ↔ ∃ i < n, w ∈ (cs i).flatten := by
  intro n
  induction n with
  | zero => simp [concatUpto]
  | succ n ih =>
      show w ∈ (concatUpto cs n ++ cs n).flatten ↔ _
      rw [List.flatten_append, List.mem_append, ih]
      constructor
      · rintro (⟨i, hi, hw⟩ | hw)
        · exact ⟨i, by omega, hw⟩
        · exact ⟨n, by omega, hw⟩
      · rintro ⟨i, hi, hw⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · exact Or.inl ⟨i, hi', hw⟩
        · exact Or.inr hw

theorem mem_concatUpto (cs : Nat → List (List Nat)) (W : List Nat) :
    ∀ n, W ∈ concatUpto cs n → ∃ i < n, W ∈ cs i := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [concatUpto])
  | succ n ih =>
      intro h
      rcases List.mem_append.mp h with h' | h'
      · obtain ⟨i, hi, hw⟩ := ih h'
        exact ⟨i, by omega, hw⟩
      · exact ⟨n, by omega, h'⟩

theorem length_concatUpto (cs : Nat → List (List Nat)) (m : Nat) (h : ∀ k, (cs k).length = m) :
    ∀ n, (concatUpto cs n).length = n * m := by
  intro n
  induction n with
  | zero => simp [concatUpto]
  | succ n ih =>
      show (concatUpto cs n ++ cs n).length = _
      rw [List.length_append, ih, h n]
      ring

/-- **The `B1` case — pairwise-disjoint trips do not add depth.**  ∀ trip count, at an
abstract per-trip gate sequence: if no two trips share a wire, the loop's depth is the largest
single trip's depth, not the sum.  **This is the entire parallelism claim of the E1 spec.** -/
theorem layerDepth_concatUpto_of_disjoint (cs : Nat → List (List Nat))
    (hdisj : ∀ i j, i ≠ j → ∀ w ∈ (cs i).flatten, w ∉ (cs j).flatten) :
    ∀ n, layerDepth (concatUpto cs n) = maxUpto (fun k => layerDepth (cs k)) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      show layerDepth (concatUpto cs n ++ cs n) = _
      rw [layerDepth_append_of_disjoint _ _ ?_, ih]
      · rfl
      · intro w hw
        obtain ⟨i, hi, hwi⟩ := (mem_flatten_concatUpto cs w n).mp hw
        exact hdisj i n (by omega) w hwi

/-- `maxUpto` of a constant is that constant, from the first trip on.  Turns the previous theorem
into a number for the uniform case. -/
theorem maxUpto_const (d : Nat) : ∀ n, maxUpto (fun _ => d) (n + 1) = d := by
  intro n
  induction n with
  | zero => simp [maxUpto]
  | succ n ih => show max (maxUpto (fun _ => d) (n + 1)) d = d; rw [ih]; omega

end Sched

/-! ### §5.2.3 The bridge — a `Circ`'s gate sequence

`cellsOf` is a static analysis of the syntax: `Circ → Option (List (List Nat))`.  It is in exactly
the class `NORM.md` §2 exempts (`cost?`, `wires`, `footprint`, `wireBound`) — its result is a list
of `Nat`s, not a state, a matrix, a probability or a rival IR.

It is `none` on precisely the three constructors `Circ.toBaseCom` refuses (`.call`, `.prim`,
`.inv`), so a gadget that was never inlined can never be reported as free.  The `.ctrl` and `.cif`
arms put the control / condition wire into every cell of the body, which is the honest reading:
a controlled block's gates all touch the control, so none of them can be scheduled in parallel with
anything else on that wire.

**Scope, stated so it is not over-read.**  The three loop arms mirror `Circ.wires`'
(`Circ.wires` in `FormalRV/QParam/GateLang/GuardsAndSemantics.lean`) folds so that `cellsOf` is
total on the `comReady` fragment, but nothing below uses them: every depth theorem in this file is
stated on the elaborated circuit, where no loop node survives, and the agreement between the loop
arms and the elaborated form is not proved.  Do not rely on `cellsOf` of an un-elaborated loop.
(Finding **E-1**.) -/

/-- **The gate sequence of a circuit** — one wire list per gate, in program order. -/
def cellsOf (aenv : ArrEnv) : Circ → VarEnv → Option (List (List Nat))
  | .skip,        _   => some []
  | .X q,         env => some [[q.eval env aenv]]
  | .CX a b,      env => some [[a.eval env aenv, b.eval env aenv]]
  | .CCX a b c,   env => some [[a.eval env aenv, b.eval env aenv, c.eval env aenv]]
  | .H q,         env => some [[q.eval env aenv]]
  | .Rz q _,      env => some [[q.eval env aenv]]
  | .measure q c, env => some [[q.eval env aenv, c.eval env aenv]]
  | .cif c b,     env =>
      (cellsOf aenv b env).map
        (fun cs => [c.eval env aenv] :: cs.map (fun W => c.eval env aenv :: W))
  | .ctrl q b,    env =>
      (cellsOf aenv b env).map (fun cs => cs.map (fun W => q.eval env aenv :: W))
  | .embed o b,   env =>
      (cellsOf aenv b env).map (fun cs => cs.map (fun W => W.map (fun w => o.eval env aenv + w)))
  | .ite p a b,   env =>
      if p.eval env aenv then cellsOf aenv a env else cellsOf aenv b env
  | .seq a b,     env =>
      match cellsOf aenv a env, cellsOf aenv b env with
      | some x, some y => some (x ++ y)
      | _, _ => none
  | .forRange v lo hi b, env =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
        (fun acc k =>
          match acc, cellsOf aenv b ((v, lo.eval env aenv + k) :: env) with
          | some x, some y => some (x ++ y)
          | _, _ => none)
        (some [])
  | .forRangeH v lo hi b, env =>
      (List.range (hi.eval env aenv - lo.eval env aenv)).foldr
        (fun k acc =>
          match cellsOf aenv b ((v, lo.eval env aenv + k) :: env), acc with
          | some x, some y => some (x ++ y)
          | _, _ => none)
        (some [])
  | .forRangeDown v hi b, env =>
      ((List.range (hi.eval env aenv)).reverse).foldl
        (fun acc k =>
          match acc, cellsOf aenv b ((v, k) :: env) with
          | some x, some y => some (x ++ y)
          | _, _ => none)
        (some [])
  | .cifPar v n c q b, env =>
      (List.range (n.eval env aenv)).foldl
        (fun acc k =>
          match acc, (if q.eval ((v, k) :: env) aenv then
              (cellsOf aenv b ((v, k) :: env)).map (fun cs =>
                [c.eval ((v, k) :: env) aenv] :: cs.map (fun W => c.eval ((v, k) :: env) aenv :: W))
            else some []) with
          | some x, some y => some (x ++ y)
          | _, _ => none)
        (some [])
  | .call _ _ _,    _   => none
  | .prim _ _,    _   => none

/-- **The depth of a circuit** — `Circ → Option Nat`.  The R-spec's depth column, on the canonical
resource path: elaborate first, then schedule. -/
def circLayerDepth (aenv : ArrEnv) (env : VarEnv) (c : Circ) : Option Nat :=
  (cellsOf aenv c env).map Sched.layerDepth

/-- **The refusal is live.**  An un-inlined gadget call has no gate sequence and therefore no
depth — it is never silently reported as zero.  (`Circ.wires` reports `[]` for a `.call`, which is
exactly the vacuity `WiresFootprint.lean` §7 is built around; `cellsOf` refuses instead.) -/
theorem cellsOf_call (aenv : ArrEnv) (env : VarEnv) (n : String) (args : List GExpr) :
    cellsOf aenv (.call n args MapExpr.idM) env = none := rfl

theorem circLayerDepth_call (aenv : ArrEnv) (env : VarEnv) (n : String) (args : List GExpr) :
    circLayerDepth aenv env (.call n args MapExpr.idM) = none := rfl

theorem cellsOf_seq (aenv : ArrEnv) (env : VarEnv) (a b : Circ) (x y : List (List Nat))
    (ha : cellsOf aenv a env = some x) (hb : cellsOf aenv b env = some y) :
    cellsOf aenv (a ⨾ b) env = some (x ++ y) := by
  show (match cellsOf aenv a env, cellsOf aenv b env with
        | some x, some y => some (x ++ y) | _, _ => none) = _
  rw [ha, hb]

/-- The ascending unrolling's gate sequence is the concatenation over trips. -/
theorem cellsOf_unrollAsc (aenv : ArrEnv) (env : VarEnv) (g : Nat → Circ)
    (cs : Nat → List (List Nat)) (h : ∀ k, cellsOf aenv (g k) env = some (cs k)) :
    ∀ n, cellsOf aenv (unrollAsc g n) env = some (Sched.concatUpto cs n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      exact cellsOf_seq aenv env _ _ _ _ ih (h n)

/-- **…and so is the head-first unrolling's — the same list.**  The two ascending loops do not
merely have the same count, they have the same gate sequence; so every schedule-derived quantity
(depth, layer widths, qubit-time) agrees too, by construction. -/
theorem cellsOf_unrollHead (aenv : ArrEnv) (env : VarEnv) :
    ∀ (n : Nat) (g : Nat → Circ) (cs : Nat → List (List Nat)),
      (∀ k, cellsOf aenv (g k) env = some (cs k)) →
      cellsOf aenv (unrollHead g n) env = some (Sched.concatUpto cs n) := by
  intro n
  induction n with
  | zero => intro g cs _; rfl
  | succ n ih =>
      intro g cs h
      rw [unrollHead_succ]
      rw [cellsOf_seq aenv env _ _ _ _ (h 0)
        (ih (fun k => g (k + 1)) (fun j => cs (j + 1)) (fun k => h (k + 1)))]
      rw [Sched.concatUpto_shift]

/-- **The two ascending loops have the same depth.**  The third strength of the design
answer, and the one on the resource path: same gate sequence ⇒ same schedule ⇒ same depth, at
∀ trip count, ∀ environment, abstract body. -/
theorem circLayerDepth_forRangeH_eq (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) (cs : Nat → List (List Nat))
    (h : ∀ k, cellsOf aenv (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b) env
        = some (cs k)) :
    circLayerDepth aenv env (elabAt genv aenv (f + 1) env (.forRange v lo hi b))
      = circLayerDepth aenv env (elabAt genv aenv (f + 1) env (.forRangeH v lo hi b)) := by
  rw [elab_forRange_at genv aenv f env v lo hi b n hn,
    elab_forRangeH_at genv aenv f env v lo hi b n hn, circLayerDepth, circLayerDepth,
    cellsOf_unrollAsc aenv env _ cs h n, cellsOf_unrollHead aenv env n _ cs h]

/-! ### §5.2.4 The two sides of the parallelism spec, as theorems about real gadgets -/

/-- **`B1` — `n` gates, depth `1`.**  The parallel Hadamard band: `for i in 0..<n do H(base+i)`
elaborated at an abstract `base` and an abstract `n`, with the loop binder distinct from the base
parameter.  Its gate sequence has `n` gates and its ASAP depth is `1`, for every `n ≥ 1`.

The wire-disjointness is not assumed: it is discharged from `base + i ≠ base + j`, which is the
obligation the spec says "*is* the obligation". -/
theorem hBand_depth_one (aenv : ArrEnv) (env : VarEnv) (base n : Nat) :
    circLayerDepth aenv env (unrollAsc (fun k => Circ.H (.lit (base + k))) (n + 1)) = some 1 := by
  have hcell : ∀ k, cellsOf aenv (Circ.H (GExpr.lit (base + k))) env = some [[base + k]] :=
    fun _ => rfl
  have hdisj : ∀ i j, i ≠ j → ∀ w ∈ ([[base + i]] : List (List Nat)).flatten,
      w ∉ ([[base + j]] : List (List Nat)).flatten := by
    intro i j hij w hw hw'
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw hw'
    omega
  have hone : (fun k => Sched.layerDepth ([[base + k]] : List (List Nat))) = (fun _ => 1) := by
    funext k
    exact Sched.layerDepth_single _
  rw [circLayerDepth, cellsOf_unrollAsc aenv env _ (fun k => [[base + k]]) hcell (n + 1),
    Option.map_some]
  congr 1
  rw [Sched.layerDepth_concatUpto_of_disjoint _ hdisj (n + 1), hone]
  exact Sched.maxUpto_const 1 n

/-- The same band's gate count is `n` — so "`n` gates, depth 1" is one theorem, not a slogan. -/
theorem hBand_gate_count (aenv : ArrEnv) (env : VarEnv) (base n : Nat) :
    (cellsOf aenv (unrollAsc (fun k => Circ.H (.lit (base + k))) n) env).map List.length
      = some n := by
  have hcell : ∀ k, cellsOf aenv (Circ.H (GExpr.lit (base + k))) env = some [[base + k]] :=
    fun _ => rfl
  rw [cellsOf_unrollAsc aenv env _ (fun k => [[base + k]]) hcell n, Option.map_some]
  congr 1
  rw [Sched.length_concatUpto _ 1 (fun _ => rfl) n]
  omega

/-- **`B2` / `I1` — `n` gates, depth `n`.**  The same loop shape, same trip count, with the
body on one wire (the phase ladder of spec §B2, and the abstract shape of the carry chain of §I1).
Its depth is `n`, not `1`.

⇒ The parallelism claim is attributable: it comes from the wire-disjointness and from nothing else.
Two loops with identical structure and identical gate counts have depths `1` and `n`. -/
theorem sameWire_ladder_depth_n (aenv : ArrEnv) (env : VarEnv) (q n : Nat) :
    circLayerDepth aenv env (unrollAsc (fun _ => Circ.H (.lit q)) n) = some n := by
  have hcell : ∀ k : Nat, cellsOf aenv (Circ.H (GExpr.lit q)) env = some [[q]] := fun _ => rfl
  rw [circLayerDepth, cellsOf_unrollAsc aenv env _ (fun _ => [[q]]) hcell n, Option.map_some]
  congr 1
  rw [Sched.layerDepth_of_all_singleton q _ ?_, Sched.length_concatUpto _ 1 (fun _ => rfl) n]
  · omega
  · intro W hW
    obtain ⟨i, _, hWi⟩ := Sched.mem_concatUpto _ W n hW
    simpa using hWi

/-- **The general lower bound — A shared wire costs `n · depth b`.**  Not restricted to
single-gate bodies: if every gate of every trip touches a common wire, the loop's depth is at least
the total gate count, which is `n` times the per-trip gate count.  ∀ trip count, abstract body. -/
theorem loop_depth_ge_of_shared_wire (q : Nat) (cs : Nat → List (List Nat)) (m : Nat)
    (hlen : ∀ k, (cs k).length = m) (hshared : ∀ k, ∀ W ∈ cs k, q ∈ W) (n : Nat) :
    n * m ≤ Sched.layerDepth (Sched.concatUpto cs n) := by
  have h : ∀ W ∈ Sched.concatUpto cs n, q ∈ W := by
    intro W hW
    obtain ⟨i, _, hWi⟩ := Sched.mem_concatUpto cs W n hW
    exact hshared i W hWi
  have := Sched.length_le_layerDepth q (Sched.concatUpto cs n) h
  rw [Sched.length_concatUpto cs m hlen n] at this
  exact this

/-! ### §5.2.5 The R-spec on a source-level loop — `n` gates, depth `1`, both parametric

§5.2.4 is stated on the elaborated band.  §5.2.5 states the same thing about the source gadget, so
the claim is about the resource path as a whole: `elab → cellsOf → layerDepth` for the depth, and
`elab-free costSymN → CostExpr.eval` for the count. -/

/-- **The headline R-spec.**  For the spec's own §B1 gadget, at ∀ base, ∀ width `n+1`,
∀ environment, ∀ fuel, ∀ identifiers with the binder distinct from the base parameter:

  * the source loop elaborates to a band of exactly `n+1` gates, and
  * the ASAP depth of that band is `1`.

Nothing is instantiated; the disjointness that gives depth `1` is discharged from `base+i ≠ base+j`
and from nothing else. -/
theorem hBandLoop_count_and_depth (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) (base n : Nat)
    (hb : (GExpr.var bv).eval env aenv = base) (hn : (GExpr.var nv).eval env aenv = n + 1) :
    (cellsOf aenv (elabAt genv aenv (f + 2) env
        (.forRange iv (.lit 0) (.var nv) (Circ.H (.add (.var bv) (.var iv))))) env).map List.length
        = some (n + 1)
      ∧ circLayerDepth aenv env (elabAt genv aenv (f + 2) env
          (.forRange iv (.lit 0) (.var nv) (Circ.H (.add (.var bv) (.var iv))))) = some 1 := by
  rw [elab_hBandLoop genv aenv f env bv nv iv hne, hb, hn]
  exact ⟨hBand_gate_count aenv env base (n + 1), hBand_depth_one aenv env base n⟩

/-- **…and the same count through the shipped symbolic cost walk.**  `n` Clifford gates and
nothing else, as an expression in the width parameter, evaluated at ∀ `n`.

Note the fuel: `0`.  The count must be taken on the parametric term — elaborating first would
unroll the loop at a concrete width and destroy the ∀-quantifier the R-spec is made of. -/
theorem hBandLoop_cost (bv nv iv : String) (env : VarEnv) (aenv : ArrEnv) (genv : GadgetEnv)
    (n : Nat) (hn : (GExpr.var nv).eval env aenv = n) :
    circCostSym? (.forRange iv (.lit 0) (.var nv) (Circ.H (.add (.var bv) (.var iv))))
          env genv aenv 0
        = some (CostExpr.sum iv (.lit 0) (.var nv) (CostExpr.lit { cliff := 1 }))
      ∧ (CostExpr.sum iv (.lit 0) (.var nv) (CostExpr.lit { cliff := 1 })).eval env aenv
        = { cliff := n } := by
  refine ⟨circCostSym?_forRange iv (.lit 0) (.var nv) _ _ env genv aenv rfl, ?_⟩
  rw [eval_sum_const iv (.lit 0) (.var nv) _ env aenv { cliff := 1 } n
    (by simp only [nexpr_eval, Nat.sub_zero]; exact hn) (fun _ => rfl)]
  exact scale_cliff_one n

/-! # §6. Non-vacuity and the attributable negative controls -/

/-- **The scheduler is not degenerate.**  A single gate has depth `1`, and the empty program has
depth `0` — so `layerDepth` is not the constant `0` that would make every parallelism theorem
vacuous. -/
theorem layerDepth_nondegenerate (q : Nat) :
    Sched.layerDepth [] = 0 ∧ Sched.layerDepth [[q]] = 1 := ⟨rfl, Sched.layerDepth_single q⟩

/-- **The aliasing hazard of the `A` clause, witnessed.**  A body that ignores the loop index
puts every trip on the same wires.  The spec's `A` clause ("bodies do not alias each other's
ancillas across trips") is therefore not automatic, and the failure is silent: the program
elaborates, lowers, and costs exactly as the disjoint one does — only the depth differs, `n`
against `1`.

Stated as one theorem so the separation is attributable to the body's index-dependence and to
nothing else: same loop constructor, same trip count, same gate count, different depth. -/
theorem index_blind_body_aliases (aenv : ArrEnv) (env : VarEnv) (base n : Nat) :
    circLayerDepth aenv env (unrollAsc (fun k => Circ.H (.lit (base + k))) (n + 1)) = some 1
      ∧ circLayerDepth aenv env (unrollAsc (fun _ => Circ.H (.lit base)) (n + 1)) = some (n + 1)
      ∧ (cellsOf aenv (unrollAsc (fun k => Circ.H (.lit (base + k))) (n + 1)) env).map List.length
          = some (n + 1)
      ∧ (cellsOf aenv (unrollAsc (fun _ => Circ.H (.lit base)) (n + 1)) env).map List.length
          = some (n + 1) := by
  refine ⟨hBand_depth_one aenv env base n, sameWire_ladder_depth_n aenv env base (n + 1),
    hBand_gate_count aenv env base (n + 1), ?_⟩
  have hcell : ∀ k : Nat, cellsOf aenv (Circ.H (GExpr.lit base)) env = some [[base]] :=
    fun _ => rfl
  rw [cellsOf_unrollAsc aenv env _ (fun _ => [[base]]) hcell (n + 1), Option.map_some]
  congr 1
  rw [Sched.length_concatUpto _ 1 (fun _ => rfl) (n + 1)]
  omega

/-- **The `A` principle is not vacuous.**  Its hypothesis is satisfiable at an abstract
invariant and abstract cells: the identity chain preserves everything.  (Without this, §2.2 could
be a true statement about an empty class of loops.) -/
theorem comAsc_preserves_inhabited {dim : Nat} (Clean : DensityMat dim → Prop) (n : Nat)
    (ρ : DensityMat dim) (h : Clean ρ) : Clean (c_eval (comAsc (fun _ => Com.cskip) n) ρ) :=
  comAsc_preserves Clean (fun _ => Com.cskip) (fun _ _ hc => hc) n ρ h

/-- The per-trip cell of the loop `for v in lo ..< hi do H v`, named once and shared by the three
inhabitation witnesses below. -/
private theorem H_body_cell {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (off : Nat) (v : String) (lo : GExpr) (k : Nat) :
    Circ.toBaseCom aenv dim
        (elabAt genv aenv (f + 1) ((v, lo.eval env aenv + k) :: env) (Circ.H (.var v))) env off
      = some (Com.embedU (BaseUCom.H (off + (lo.eval env aenv + k)))) := by
  have hm : (GExpr.var v).eval ((v, lo.eval env aenv + k) :: env) aenv = lo.eval env aenv + k := by
    simp [nexpr_eval, List.find?]
  rw [elab_H, hm]
  rfl

/-- **The C-spec is not vacuous.**  All the hypotheses of §4 are jointly satisfiable at
abstract parameters: a real parametric loop over a real gate, at ∀ width, ∀ base, ∀ trip count,
∀ environment, ∀ offset, ∀ fuel — with the cells named, so the conclusion has content. -/
theorem forRange_lowers_inhabited {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (off : Nat) (v : String) (lo hi : GExpr) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) :
    Circ.toBaseCom aenv dim
        (elabAt genv aenv (f + 2) env (.forRange v lo hi (Circ.H (.var v)))) env off
      = some (comAsc (fun k => Com.embedU (BaseUCom.H (off + (lo.eval env aenv + k)))) n) :=
  forRange_lowers genv aenv (f + 1) env off v lo hi (Circ.H (.var v)) n hn _
    (fun k => H_body_cell genv aenv f env off v lo k)

/-- **The design answer is not vacuous, channel form.**  Every hypothesis of
`forRangeH_same_channel` is met on a real parametric loop, at ∀ `dim`, ∀ trip count, ∀ environment,
∀ offset, ∀ fuel.  Without this, "the two loops have the same channel" could be a true statement
about an empty class of loops. -/
theorem forRangeH_same_channel_inhabited {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (off : Nat) (v : String) (lo hi : GExpr) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) :
    ∃ CA CH : BaseCom dim,
      Circ.toBaseCom aenv dim
            (elabAt genv aenv (f + 2) env (.forRange v lo hi (Circ.H (.var v)))) env off = some CA
        ∧ Circ.toBaseCom aenv dim
            (elabAt genv aenv (f + 2) env (.forRangeH v lo hi (Circ.H (.var v)))) env off = some CH
        ∧ c_eval CA = c_eval CH :=
  forRangeH_same_channel genv aenv (f + 1) env off v lo hi (Circ.H (.var v)) n hn _
    (fun k => H_body_cell genv aenv f env off v lo k)

/-- **…and unitary form.**  Both hypotheses of `forRangeH_same_unitary` — the lowering and the
extraction — are met at once, so the one-call entry point `circUnitary?` really does return a named
unitary for both spellings, and the two matrices really are equal. -/
theorem forRangeH_same_unitary_inhabited {dim : Nat} (hd : 0 < dim) (genv : GadgetEnv)
    (aenv : ArrEnv) (f : Nat) (env : VarEnv) (off : Nat) (v : String) (lo hi : GExpr) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) :
    circUnitary? dim (.forRange v lo hi (Circ.H (.var v))) env off genv aenv (f + 2)
        = some (ucAsc (fun k => BaseUCom.H (off + (lo.eval env aenv + k))) n)
      ∧ circUnitary? dim (.forRangeH v lo hi (Circ.H (.var v))) env off genv aenv (f + 2)
        = some (ucHead (fun k => BaseUCom.H (off + (lo.eval env aenv + k))) n)
      ∧ uc_eval (ucAsc (dim := dim) (fun k => BaseUCom.H (off + (lo.eval env aenv + k))) n)
        = uc_eval (ucHead (dim := dim) (fun k => BaseUCom.H (off + (lo.eval env aenv + k))) n) :=
  forRangeH_same_unitary hd genv aenv (f + 1) env off v lo hi (Circ.H (.var v)) n hn _ _
    (fun k => H_body_cell genv aenv f env off v lo k) (fun _ => rfl)

/-- **The zero-trip case is computed, not omitted.**  At `n = 0` all three loops lower to
`Com.cskip`, whose channel is the identity — true, and the case where every `S` claim degenerates.
This is the `N` clause's "false at: `n = 0`" made explicit rather than hidden. -/
theorem loops_zero_trip_lower {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (off : Nat) (v : String) (lo hi : GExpr) (b : Circ)
    (h0 : hi.eval env aenv - lo.eval env aenv = 0) (h0' : hi.eval env aenv = 0) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRange v lo hi b)) env off
        = some (Com.cskip : BaseCom dim)
      ∧ Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRangeH v lo hi b)) env off
        = some (Com.cskip : BaseCom dim)
      ∧ Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRangeDown v hi b)) env off
        = some (Com.cskip : BaseCom dim) := by
  obtain ⟨ha, hh, hd⟩ := elab_loops_zero_trip genv aenv f env v lo hi b h0 h0'
  exact ⟨by rw [ha]; rfl, by rw [hh]; rfl, by rw [hd]; rfl⟩

/-- **The resource entry point refuses an un-inlined loop body.**  A loop whose body is a
gadget call has no symbolic cost — so a loop can never report a cost of `0` because its body was
never inlined. -/
theorem circCostSym?_forRange_call_none (v : String) (lo hi : GExpr) (nm : String)
    (args : List GExpr) (env : VarEnv) (genv : GadgetEnv) (aenv : ArrEnv) :
    circCostSym? (.forRange v lo hi (.call nm args MapExpr.idM)) env genv aenv 0 = none := rfl

/-- …and so does the depth entry point, on the same term. -/
theorem circLayerDepth_forRange_call_none (v : String) (lo hi : GExpr) (nm : String)
    (args : List GExpr) (env : VarEnv) (aenv : ArrEnv) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n + 1) :
    circLayerDepth aenv env (.forRange v lo hi (.call nm args MapExpr.idM)) = none := by
  show ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
      (fun acc k => match acc, cellsOf aenv (Circ.call nm args MapExpr.idM)
      ((v, lo.eval env aenv + k) :: env) with | some x, some y => some (x ++ y) | _, _ => none)
      (some [])).map Sched.layerDepth = none
  rw [hn]
  have hnone : ∀ (l : List Nat) (a : Option (List (List Nat))),
      l.foldl (fun acc k =>
        match acc, cellsOf aenv (Circ.call nm args MapExpr.idM)
          ((v, lo.eval env aenv + k) :: env) with
        | some x, some y => some (x ++ y) | _, _ => none) a
        = if l = [] then a else none := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons k ks ih =>
        intro a
        rw [List.foldl_cons]
        have : (match a, cellsOf aenv (Circ.call nm args MapExpr.idM)
          ((v, lo.eval env aenv + k) :: env) with
                | some x, some y => some (x ++ y) | _, _ => none) = none := by
          cases a <;> rfl
        rw [this, ih none]
        cases ks <;> simp
  rw [List.range_succ, hnone]
  simp

/-! # §7. Findings — what this exercise exposed

Each entry names the theorem in this file that witnesses it, or says explicitly that it is a reading
of the source rather than a proof.

* **E-1 — the tree had no layering, so the R-spec's depth column was unstatable.**  `Cost` is a
  five-field tally (`t`, `toff`, `cliff`, `rot`, `meas`); `Circ.costSymN` sums it; nothing anywhere
  schedules.  `FormalRV/QParam/Unitary.lean` §7 names this as an open path gap.  §5.2 closes it for
  the loop fragment: `Sched.layerDepth` is an ASAP scheduler over gate footprints, `cellsOf` is the
  `Circ` side, and `Sched.layerDepth_append_of_disjoint` is the parallelism theorem everything rests
  on. **What is not closed**, three things, none of them worked around:
  (i) `layerDepth` is not proved subadditive
      (`layerDepth (l₁ ++ l₂) ≤ layerDepth l₁ + layerDepth l₂`),
  which is what a general "depth of a loop `≤ n · depth b`" upper bound would need.  The disjoint
  case is proved exactly (`layerDepth_concatUpto_of_disjoint`), the fully-shared single-wire case is
  proved exactly (`sameWire_ladder_depth_n`), and the general shared case is proved only as a lower
  bound (`loop_depth_ge_of_shared_wire`).
  (ii) `cellsOf`'s three loop arms are written (mirroring `Circ.wires`) but never used and never
  proved to agree with the elaborated form; every theorem here goes through `elabAt` first.
  (iii) `cellsOf` treats a `.ctrl`/`.cif` body as a sequence of cells each carrying the control
  wire.  That is the right reading for the source, but `Circ.toBaseCom` lowers a `.ctrl` to a single
  `Com.embedU`, so for that constructor the scheduler is a model of the source, not of the lowered
  term.  No theorem here relates the two.

* **E-2 — `forRangeH` is indistinguishable from `forRange` on every rail this repo has, and costs
  a duplicate proof of every parametric lemma.**  Same channel (`forRangeH_same_channel`, no side
  condition, measured bodies included), same unitary matrix (`forRangeH_same_unitary`), same gate
  sequence and therefore same depth (`cellsOf_unrollHead`, `circLayerDepth_forRangeH_eq`), and
  literally the same cost expression (`costSym_forRange_eq_forRangeH`, by `rfl`).  The only thing
  that distinguishes them is `Circ.instantiate`'s association
  (`Elab.unrollAsc_ne_unrollHead`).  ⇒ **delete `forRangeH`.**  The concrete cost of keeping it
  is visible in this file: `toBaseCom_unrollHead` needs an induction that generalises the cell
  function, because `unrollHead_succ` peels the front while `unrollAsc_succ` peels the back — two
  different inductions for one gadget.  `Ex1_ParallelH.lean` records the same thing as its defect
  **D4**, and `comHead_preserves` shows the alternative: prove it once, transport by
  `c_eval_comAsc_eq_comHead`.

* **E-3 — `forRangeDown` is a re-indexing, not a combinator.**  `unrollDown_eq_unrollAsc_rev`:
  `unrollDown g n = unrollAsc (fun k => g (n-1-k)) n`, unconditionally and at an abstract cell
  function.  Every descending-loop theorem is therefore an ascending-loop theorem — witnessed by
  `toBaseCom_unrollDown`, which is a one-line reuse of `toBaseCom_unrollAsc` rather than a third
  induction.

* **E-4 — …but the collapse cannot be performed in the source.**  The reflection `k ↦ n-1-k` lives
  in the environment (the binder is bound to `n-1-k`), so rewriting `forRangeDown v hi b` into
  `forRange v 0 hi (b[v := hi-1-v])` needs `Circ.substE` to commute with `Circ.instantiate`.  That
  commutation is not available in this development, so `elab_forRangeDown_as_unrollAsc` is stated at
  the cell level.  ⇒ A source-level `forRangeDown`-elimination pass is a path gap, named, not worked
  around.  Until it exists, `forRangeDown` must stay in the language — but its meaning should be
  defined by `elab_forRangeDown_as_unrollAsc`, so that no proof is written a third time.

* **E-5 — the ascending/descending separation is proved structurally, not semantically.**
  `unrollDown_ne_unrollAsc` refutes the identification at Layer 1 (two trips, `g 0 ≠ g 1`).  The
  semantic separation — that the two channels genuinely differ — holds only for cells that fail to
  commute, and exhibiting the matrix witness is not attempted here.  Stated so that nobody reads the
  structural refutation as more than it is.

* **E-6 — three independent ways to get a zero-trip loop, none of them detectable.**
  (i) a misspelled bound (`elab_loops_unbound_bound`: `GExpr.eval`'s `var` arm ends in `.getD 0`);
  (ii) a backwards range (`elab_forRange_backwards`: `hi - lo` is truncated `Nat` subtraction);
  (iii) a bound that mentions the binder (`elab_forRange_bound_reads_outer`: `lo`/`hi` are evaluated
  in the outer environment, before `(v, …)` is consed).  All three elaborate to `Circ.skip`, which
  `isGround` accepts and every downstream guard accepts.  ⇒ The `W` obligation of the E1 spec is
  **unstatable inside `Circ`** and must be carried as an external hypothesis, exactly as
  `Ex1_ParallelH.lean`'s defect **D3** records for the wire-range condition.

* **E-7 — the resource path already identifies the two ascending loops, the correctness path does
  not.**  `Circ.costSymN`, `Circ.costN?` and `Circ.wires` all give `forRange` and `forRangeH` a
  shared match arm; only `Circ.instantiate` and `Circ.toBaseCom` split them.  So the language is
  already inconsistent about whether the two constructors are one object, and the inconsistency runs
  in the direction that makes a resource theorem transfer while a correctness theorem does not.

* **E-8 — `cellsOf` refuses what `Circ.wires` silently zeroes.**  `Circ.wires` has no `.call` arm
  and returns `[]` (`WiresFootprint.Circ.wires_call_is_empty`), so an un-inlined gadget has an empty
  footprint and a confinement claim about it is vacuously true.  `cellsOf` is `none` on exactly the
  three constructors `Circ.toBaseCom` refuses (`cellsOf_call`, `circLayerDepth_call`,
  `circLayerDepth_forRange_call_none`), so a loop over an un-inlined body has no depth rather than
  depth `0`. -/

end FormalRV.QParam.ExE

/-! # §8. Verifier gate -/

#verify_clean FormalRV.QParam.ExE.elab_forRange_at
#verify_clean FormalRV.QParam.ExE.elab_forRangeH_at
#verify_clean FormalRV.QParam.ExE.elab_forRangeDown_at
#verify_clean FormalRV.QParam.ExE.unrollDown_eq_unrollAsc_rev
#verify_clean FormalRV.QParam.ExE.elab_forRangeDown_as_unrollAsc
#verify_clean FormalRV.QParam.ExE.elab_loops_zero_trip
#verify_clean FormalRV.QParam.ExE.elab_loops_unbound_bound
#verify_clean FormalRV.QParam.ExE.elab_forRange_backwards
#verify_clean FormalRV.QParam.ExE.elab_forRange_bound_reads_outer
#verify_clean FormalRV.QParam.ExE.unrollAsc_one_ne_skip
#verify_clean FormalRV.QParam.ExE.unrollDown_ne_unrollAsc
#verify_clean FormalRV.QParam.ExE.elab_hBandLoop
#verify_clean FormalRV.QParam.ExE.c_eval_comAsc
#verify_clean FormalRV.QParam.ExE.applyCells_shift
#verify_clean FormalRV.QParam.ExE.c_eval_comHead
#verify_clean FormalRV.QParam.ExE.c_eval_comAsc_eq_comHead
#verify_clean FormalRV.QParam.ExE.applyCells_preserves
#verify_clean FormalRV.QParam.ExE.comAsc_preserves
#verify_clean FormalRV.QParam.ExE.comHead_preserves
#verify_clean FormalRV.QParam.ExE.uc_eval_ucAsc
#verify_clean FormalRV.QParam.ExE.matProd_shift
#verify_clean FormalRV.QParam.ExE.uc_eval_ucHead
#verify_clean FormalRV.QParam.ExE.uc_eval_ucAsc_eq_ucHead
#verify_clean FormalRV.QParam.ExE.comUnitary_comAsc
#verify_clean FormalRV.QParam.ExE.comUnitary_comHead
#verify_clean FormalRV.QParam.ExE.toBaseCom_unrollAsc
#verify_clean FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt
#verify_clean FormalRV.QParam.ExE.toBaseCom_unrollHead
#verify_clean FormalRV.QParam.ExE.toBaseCom_unrollDown
#verify_clean FormalRV.QParam.ExE.forRange_lowers
#verify_clean FormalRV.QParam.ExE.forRangeH_lowers
#verify_clean FormalRV.QParam.ExE.forRangeDown_lowers
#verify_clean FormalRV.QParam.ExE.forRangeH_same_channel
#verify_clean FormalRV.QParam.ExE.forRangeH_same_unitary
#verify_clean FormalRV.QParam.ExE.forRange_preserves
#verify_clean FormalRV.QParam.ExE.costSym_forRange_eq_forRangeH
#verify_clean FormalRV.QParam.ExE.circCostSym?_forRange
#verify_clean FormalRV.QParam.ExE.circCostSym?_forRangeDown
#verify_clean FormalRV.QParam.ExE.foldl_cost_const
#verify_clean FormalRV.QParam.ExE.eval_sum_const
#verify_clean FormalRV.QParam.ExE.eval_sumDown_const
#verify_clean FormalRV.QParam.ExE.Sched.peak_mem
#verify_clean FormalRV.QParam.ExE.Sched.peak_le
#verify_clean FormalRV.QParam.ExE.Sched.peak_append
#verify_clean FormalRV.QParam.ExE.Sched.peak_congr
#verify_clean FormalRV.QParam.ExE.Sched.run_append
#verify_clean FormalRV.QParam.ExE.Sched.run_outside
#verify_clean FormalRV.QParam.ExE.Sched.run_congr
#verify_clean FormalRV.QParam.ExE.Sched.layerDepth_append_of_disjoint
#verify_clean FormalRV.QParam.ExE.Sched.run_shared_ge
#verify_clean FormalRV.QParam.ExE.Sched.length_le_layerDepth
#verify_clean FormalRV.QParam.ExE.Sched.layerDepth_of_all_singleton
#verify_clean FormalRV.QParam.ExE.Sched.layerDepth_single
#verify_clean FormalRV.QParam.ExE.Sched.concatUpto_shift
#verify_clean FormalRV.QParam.ExE.Sched.mem_flatten_concatUpto
#verify_clean FormalRV.QParam.ExE.Sched.mem_concatUpto
#verify_clean FormalRV.QParam.ExE.Sched.length_concatUpto
#verify_clean FormalRV.QParam.ExE.Sched.layerDepth_concatUpto_of_disjoint
#verify_clean FormalRV.QParam.ExE.Sched.maxUpto_const
#verify_clean FormalRV.QParam.ExE.cellsOf_call
#verify_clean FormalRV.QParam.ExE.circLayerDepth_call
#verify_clean FormalRV.QParam.ExE.cellsOf_seq
#verify_clean FormalRV.QParam.ExE.cellsOf_unrollAsc
#verify_clean FormalRV.QParam.ExE.cellsOf_unrollHead
#verify_clean FormalRV.QParam.ExE.circLayerDepth_forRangeH_eq
#verify_clean FormalRV.QParam.ExE.hBand_depth_one
#verify_clean FormalRV.QParam.ExE.hBand_gate_count
#verify_clean FormalRV.QParam.ExE.sameWire_ladder_depth_n
#verify_clean FormalRV.QParam.ExE.loop_depth_ge_of_shared_wire
#verify_clean FormalRV.QParam.ExE.hBandLoop_count_and_depth
#verify_clean FormalRV.QParam.ExE.hBandLoop_cost
#verify_clean FormalRV.QParam.ExE.layerDepth_nondegenerate
#verify_clean FormalRV.QParam.ExE.index_blind_body_aliases
#verify_clean FormalRV.QParam.ExE.comAsc_preserves_inhabited
#verify_clean FormalRV.QParam.ExE.forRange_lowers_inhabited
#verify_clean FormalRV.QParam.ExE.forRangeH_same_channel_inhabited
#verify_clean FormalRV.QParam.ExE.forRangeH_same_unitary_inhabited
#verify_clean FormalRV.QParam.ExE.loops_zero_trip_lower
#verify_clean FormalRV.QParam.ExE.circCostSym?_forRange_call_none
#verify_clean FormalRV.QParam.ExE.circLayerDepth_forRange_call_none
