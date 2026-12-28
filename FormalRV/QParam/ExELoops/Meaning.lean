import FormalRV.QParam.Unitary
import FormalRV.Shor.Program.WiresFootprint

/-!
# The three loops: elaboration, lowering and count

`forRange`, `forRangeH` and `forRangeDown` at an abstract body: their elaborations, the channel
and the unitary they lower to, and their gate count. `ExELoops` adds the depth.
-/

-- Same hygiene as `FormalRV/QParam/Elab.lean`: an auto-bound implicit in a theorem statement is a
-- vacuity hazard (a mistyped identifier silently becomes a fresh universal variable).
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.ExE

open FormalRV.QParam.GateLang
open FormalRV.Core
open FormalRV.Core.BaseCom (c_eval)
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

/-- The `B1` band, elaborated: `for iv in 0 ..< nv do H (bv + iv)` becomes the `n`-fold ascending
composition of `H (base + k)`, for every environment and fuel and for all identifiers with
`iv ≠ bv`. A binder with the name of the base parameter would shadow it
(`Ex1ParallelH.elab_hLayer_capture`).

This is `Ex1ParallelH.elab_hLayer`, restated because this file does not import that module. -/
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

/-- The unitary of the ascending chain `ucAsc u n` is the product `matProd u n`. `0 < dim` is needed
because the chain contains one `BaseUCom.SKIP = ID 0`, whose matrix `pad_u dim 0 σi` is the identity
only for a non-empty register (`uc_eval_SKIP_eq_one`). -/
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

The unbounded form above demands a lowering for cells that the loop never runs, and the body of a
`.prog` loop often has none there. In `gLoop2`, trip `u` calls `gLoop2Step(D-1-u, …)`, whose
argument truncates to `0` past `u = D-1`, so the body at those indices is a different circuit. The
bound `k < n` is the loop bound of the program.

`BasisMxLCFold.MxLC_foldl` bounds its per-trip hypotheses for the same reason. -/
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
`forRange` and `forRangeH` arms emit the same `CostExpr.sum` (`CostSym.lean`), and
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

/-- `n` copies of one Clifford gate cost `n` Cliffords. -/
theorem scale_cliff_one (n : Nat) : Cost.scale n { cliff := 1 } = { cliff := n } := by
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

end FormalRV.QParam.ExE
