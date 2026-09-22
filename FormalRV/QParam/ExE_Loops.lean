/-
  FormalRV.QParam.ExE_Loops — **EXERCISE E1: `forRange`, `forRangeH`, `forRangeDown`,
  AND THE DESIGN DECISION.**

  Spec: `FormalRV/QParam/SPECS.md` §E1.  Every obligation below is stated at an ABSTRACT body, an
  ABSTRACT trip count, an ABSTRACT environment and an ABSTRACT fuel.  No loop is ever unrolled at
  a number; there is no `decide`, no `native_decide`, no `rfl` on an instantiated program.

  ## THE ANSWER TO THE DESIGN QUESTION, UP FRONT

  > ★ **THE DESIGN QUESTION: do `forRange` and `forRangeH` have the SAME unitary?**  They differ
  > only in `seq` association and composition is associative — **prove or refute**.  If they agree,
  > the language needs **one** loop constructor, not three.

  **PROVED — they agree, and they agree on BOTH paths and at THREE strengths:**

  | strength | theorem | side condition |
  |---|---|---|
  | same CHANNEL (superoperator), ∀ body incl. `measure`/`cif` | `forRangeH_same_channel` | none |
  | same UNITARY MATRIX, on the measurement-free fragment | `forRangeH_same_unitary` | `0 < dim` |
  | same CELL SCHEDULE, hence same gate count AND same DEPTH | `cellsOf_unrollHead`, `circLayerDepth_forRangeH_eq` | none |
  | same COST EXPRESSION (by `rfl` — the shipped walk cannot see the difference) | `costSym_forRange_eq_forRangeH` | none |

  and they are NOT the same object at Layer 1 (`Elab.unrollAsc_ne_unrollHead`, restated here as
  `forRangeH_elaborates_differently`).  So the distinction is **purely presentational**: it is
  invisible to the state, invisible to the unitary, invisible to the cost and invisible to the
  schedule, while forcing every parametric lemma to be proved twice.

  **`forRangeDown` is also derivable** — `unrollDown_eq_unrollAsc_rev` proves, at an ABSTRACT cell
  function and ABSTRACT `n`, that

      unrollDown g n  =  unrollAsc (fun k => g (n - 1 - k)) n

  i.e. a descending loop's elaborate *is* an ascending loop's elaborate over the reversed cell
  function.  ⚠ But the reversal lives in the ENVIRONMENT (the binder is bound to `n-1-k`), and the
  source-level rewrite that would make this a `Circ`-to-`Circ` equation needs the body re-indexed
  by `hi-1-v`, i.e. a `substE` under `instantiate`.  That commutation is not available in this
  development, so the collapse of `forRangeDown` is proved at the CELL level and is honestly
  reported as such (§7, finding **E-4**).

  ⇒ **RECOMMENDATION: keep ONE ascending loop constructor.**  Delete `forRangeH` outright (it is
  provably indistinguishable, on every rail this repo has).  `forRangeDown` may stay as SUGAR, but
  only if `elab_forRangeDown_as_unrollAsc` below is the *definition* of its meaning, so that no
  lemma ever has to be proved a third time.

  ## STRUCTURE (the non-negotiable one)

    §1  LAYER 1 — pure structure, `Circ = Circ`.  No matrix, no state, no ket, no `dim`.
    §2  LAYER 2 — pure target, `BaseCom`/`BaseUCom` only.  `Circ` does not appear; delete §1 and
        §2 still compiles.
    §3  the shipped lowering, `Option (BaseCom dim)` equations — still structure.
    §4  COMPOSITION — the C-spec.
    §5  RESOURCE — the R-spec.  Independent of §1–§4: counts through `Circ.costSymN`, and DEPTH
        through a scheduler that is built here because the tree has none (§7, finding **E-1**).
    §6  NON-VACUITY and the attributable negative controls.
    §7  FINDINGS.

  ## WE DO NOT ADD A SEVENTEENTH SEMANTICS

  The only `Circ`-consuming functions used are `FormalRV.QParam.elabAt` (= the shipped
  `Circ.instantiate`), the shipped `Circ.toBaseCom`, the shipped `Circ.costSymN` / `Circ.wires`,
  and `cellsOf` (§5) — which is a STATIC ANALYSIS of the syntax returning `List (List Nat)`, in
  the same class as `wires` / `cost?` / `footprint`, not a semantics (`NORM.md` §2).  No forbidden
  legacy rail (`denote`, `applyNat`, `dSem`, `runAt`, `toEGate`, `toGate`, `toBaseCom!`, `nd_eval`,
  `flatC`, `denoteU`) appears in any proof.

  ## REUSE (searched first)

    * `Lang/Elab.lean` — `elab_forRange`, `elab_forRangeH`, `elab_forRangeDown`, `unrollAsc`,
      `unrollHead`, `downFrom`, `unrollDown`, and the peel rules.  Not re-derived.
    * `Lang/Unitary.lean` — `comUnitary`, `comUnitary_useq`, `uc_eval_SKIP_eq_one` (via
      `SignedCircBridge`), `circCostSym?`, `circCostSym?_sound`.
    * `Shor/Program/CostSym.lean` — `Circ.costSymN`, `CostExpr`, `Cost.scale`.  The count half of
      the R-spec is stated through the SHIPPED symbolic walk, not a private tally.
    * `Shor/Program/WiresFootprint.lean` — `Circ.wires_seq`; the wire side of the layering.
    * `Lang/Ex2_Adder.lean` has `downFrom_peel` (the OUTER peel of a descending loop).  It is a
      different lemma from `unrollDown_eq_unrollAsc_rev` and that module is not imported here.
-/
import FormalRV.QParam.Unitary
import FormalRV.Shor.Program.WiresFootprint

-- Same hygiene as `Lang/Elab.lean`: an auto-bound implicit in a THEOREM STATEMENT is a vacuity
-- hazard (a mistyped identifier silently becomes a fresh universal variable).
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.ExE

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam

/-! # §1. LAYER 1 — THE ELABORATION OF THE THREE LOOPS

Every statement in this section is an equation (or a disequation) between `Circ`s.  Nothing here
knows what a qubit is: `dim` does not appear and could not. -/

/-! ## §1.1 The three shapes, named at an abstract body

`Elab.elab_forRange` / `_forRangeH` / `_forRangeDown` already give the raw rules.  The three
restatements below name the TRIP COUNT, which is what every parametric induction quantifies over —
and they make the shared structure visible: all three are folds of the SAME cell function
`fun k => elabAt … ((v, ·) :: env) b`, differing only in association and in which value the binder
receives. -/

/-- **THE ASCENDING LOOP.**  `forRange` elaborates to the ACCUMULATE composition of its bodies, the
binder bound to `lo + k` on trip `k`.  ABSTRACT body, ABSTRACT bounds, ABSTRACT fuel. -/
theorem elab_forRange_at (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) :
    elabAt genv aenv (f + 1) env (.forRange v lo hi b)
      = unrollAsc (fun k => elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b) n := by
  rw [elab_forRange, hn]

/-- **THE HEAD-FIRST LOOP.**  Same cells, same binder values, RIGHT-nested. -/
theorem elab_forRangeH_at (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) :
    elabAt genv aenv (f + 1) env (.forRangeH v lo hi b)
      = unrollHead (fun k => elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b) n := by
  rw [elab_forRangeH, hn]

/-- **THE DESCENDING LOOP.**  ⚠ Note the binder: `forRangeDown` has NO `lo`, and the binder takes
the value `k` directly — so its cell function is NOT `lo + k`. -/
theorem elab_forRangeDown_at (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (hi : GExpr) (b : Circ) (n : Nat) (hn : hi.eval env aenv = n) :
    elabAt genv aenv (f + 1) env (.forRangeDown v hi b)
      = unrollDown (fun k => elabAt genv aenv f ((v, k) :: env) b) n := by
  rw [elab_forRangeDown, hn]

/-! ## §1.2 ★★★ THE DESCENDING LOOP IS AN ASCENDING LOOP

The first half of the design answer, and it is pure list algebra: `forRangeDown` folds LEFT over the
REVERSED range, and a left fold over `l.reverse` is a left fold over `l` with the index reflected. -/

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

/-- **★★★★★ THE DESCENDING UNROLLING IS THE ASCENDING UNROLLING OF THE REFLECTED CELL FUNCTION.**
ABSTRACT cell function `g`, ABSTRACT trip count `n`, unconditional, `Circ = Circ`.

⇒ `forRangeDown` contributes NO shape the ascending loop cannot produce.  The language's third loop
constructor is a re-indexing, not a new combinator. -/
theorem unrollDown_eq_unrollAsc_rev (g : Nat → Circ) (n : Nat) :
    unrollDown g n = unrollAsc (fun k => g (n - 1 - k)) n := by
  rw [unrollDown, downFrom, unrollAsc, range_reverse_eq_map, List.foldl_map]

/-- **THE SAME STATEMENT AT THE LANGUAGE LEVEL.**  Elaborating a `forRangeDown` gives literally an
ASCENDING unrolling — of the body elaborated with the binder bound to `n-1-k`.

⚠ The reflection lives in the ENVIRONMENT, not in the term.  Turning this into a `Circ`-to-`Circ`
rewrite (`forRangeDown v hi b  ⇝  forRange v 0 hi (b[v := hi-1-v])`) would need `substE` to commute
with `instantiate`, which this development does not have.  See finding **E-4**. -/
theorem elab_forRangeDown_as_unrollAsc (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (hi : GExpr) (b : Circ) (n : Nat) (hn : hi.eval env aenv = n) :
    elabAt genv aenv (f + 1) env (.forRangeDown v hi b)
      = unrollAsc (fun k => elabAt genv aenv f ((v, n - 1 - k) :: env) b) n := by
  rw [elab_forRangeDown_at genv aenv f env v hi b n hn, unrollDown_eq_unrollAsc_rev]

/-! ## §1.3 `W` — WELL-FORMEDNESS: THE BOUND MUST BE A VARIABLE ACTUALLY IN SCOPE

> **W.** bound is a *bound* variable actually in scope. ⚠ An unbound name evaluates to `0`, so a
> typo makes a zero-trip loop that elaborates to `skip` — a successful elaboration of nothing.

Three hazards, three theorems.  All are LANGUAGE defects, not proof artefacts. -/

/-- **W, THE ZERO-TRIP FLOOR.**  All three loops elaborate to `skip` at zero trips — not to a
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

/-- ⚠★★★★ **W, HAZARD 1 — A MISSPELLED BOUND IS A SUCCESSFUL ELABORATION OF NOTHING.**
`GExpr.eval`'s `var` arm ends in `.getD 0` (`GateLang.lean:57`), so a name that is not in the
environment is not an error: it is `0`.  A loop whose upper bound is an unbound name therefore
makes ZERO trips and elaborates to `Circ.skip` — for ALL THREE constructors, at an ABSTRACT body.

This is the vacuity generator the exercise warns about, and there is no elaboration-time detector:
`isGround (Circ.skip) = true`. -/
theorem elab_loops_unbound_bound (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v nv : String) (b : Circ) (h : env.find? (fun p => p.1 == nv) = none) :
    elabAt genv aenv (f + 1) env (.forRange v (.lit 0) (.var nv) b) = Circ.skip
      ∧ elabAt genv aenv (f + 1) env (.forRangeH v (.lit 0) (.var nv) b) = Circ.skip
      ∧ elabAt genv aenv (f + 1) env (.forRangeDown v (.var nv) b) = Circ.skip := by
  have hz : (GExpr.var nv).eval env aenv = 0 := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, h]
  exact elab_loops_zero_trip genv aenv f env v (.lit 0) (.var nv) b
    (by simp only [hz]; rfl) hz

/-- ⚠★★★ **W, HAZARD 2 — A BACKWARDS RANGE IS ALSO INVISIBLE.**  `hi - lo` is TRUNCATED `Nat`
subtraction, so `lo > hi` does not error and does not warn: it makes zero trips.  ABSTRACT bounds,
stated through the inequality. -/
theorem elab_forRange_backwards (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (lo hi : GExpr) (b : Circ) (hlt : hi.eval env aenv ≤ lo.eval env aenv) :
    elabAt genv aenv (f + 1) env (.forRange v lo hi b) = Circ.skip := by
  rw [elab_forRange_at genv aenv f env v lo hi b 0 (by omega), unrollAsc_zero]

/-- ⚠★★★ **W, HAZARD 3 — THE BOUND IS READ IN THE OUTER ENVIRONMENT, THE BODY IN THE EXTENDED ONE.**
`instantiate` evaluates `lo` and `hi` in `env` and only then conses `(v, …)` for the body
(`GateLang.lean:1228-1232`).  So a bound that mentions the binder reads whatever `v` meant OUTSIDE the
loop — a shadowed parameter, or `0` — and the loop does not diverge, it silently runs the wrong
number of trips.  Witnessed here: the loop `for v in 0 ..< v` over a binder that is not in the outer
environment makes ZERO trips whatever the body is. -/
theorem elab_forRange_bound_reads_outer (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (v : String) (b : Circ) (h : env.find? (fun p => p.1 == v) = none) :
    elabAt genv aenv (f + 1) env (.forRange v (.lit 0) (.var v) b) = Circ.skip :=
  (elab_loops_unbound_bound genv aenv f env v v b h).1

/-! ## §1.4 `N` — THE STRUCTURAL SEPARATIONS

`Elab.unrollAsc_ne_unrollHead` already refutes the Layer-1 identification of the two ascending
loops.  The two theorems below add the other two separations the spec asks for. -/

/-- ⚠★★ **ONE TRIP IS NOT `skip`.**  Unconditional and at an ABSTRACT cell function: the ascending
unrolling always retains its `skip` SEED as a syntactic `seq` node, so a one-trip loop is never the
empty circuit — not even when the body is.  (The `N` clause "moves: one trip is not `skip`", in its
strongest, body-independent form.) -/
theorem unrollAsc_one_ne_skip (g : Nat → Circ) : unrollAsc g 1 ≠ Circ.skip := by
  intro h
  exact Circ.noConfusion h

/-- ⚠★★★ **THE DESCENDING LOOP IS NOT THE ASCENDING ONE.**  At two trips and an ABSTRACT cell
function whose first two cells differ, the two unrollings are DIFFERENT circuits — so
`unrollDown_eq_unrollAsc_rev`'s reflection is doing real work and is not a rewriting of the identity.

⚠ This is a STRUCTURAL separation.  The SEMANTIC separation (the two channels differ) holds only
when the cells fail to commute and is NOT proved here — see finding **E-5**. -/
theorem unrollDown_ne_unrollAsc (g : Nat → Circ) (hne : g 0 ≠ g 1) :
    unrollDown g 2 ≠ unrollAsc g 2 := by
  intro h
  have h' : ((Circ.skip ⨾ g 1) ⨾ g 0) = ((Circ.skip ⨾ g 0) ⨾ g 1) := by
    rw [unrollDown_eq_unrollAsc_rev] at h
    simpa only [unrollAsc, List.range_succ, List.range_zero, List.foldl_nil, List.foldl_cons,
      List.foldl_append] using h
  injection h' with _ h2
  exact hne h2

/-- ★ **RESTATEMENT OF THE LAYER-1 REFUTATION.**  `Elab.unrollAsc_ne_unrollHead`: the two ascending
loops do NOT elaborate to the same circuit, witnessed at the emptiest possible body so that the
difference is purely `seq` association.  Restated here because it is exactly the premise that makes
§4's agreement theorems non-trivial. -/
theorem forRangeH_elaborates_differently :
    unrollAsc (fun _ => Circ.skip) 2 ≠ unrollHead (fun _ => Circ.skip) 2 :=
  unrollAsc_ne_unrollHead

/-! ## §1.5 A CONCRETE PARAMETRIC LOOP — still `Circ = Circ`

§5 and §6 need a loop that is a real gadget rather than an abstract body, so that the parallelism
claims are about something.  This is the spec's own §B1 gadget, and its Layer-1 elaboration is
proved here — where it belongs — not down in the resource section. -/

/-- **THE `B1` BAND, ELABORATED.**  `for iv in 0 ..< nv do H (bv + iv)` elaborates to the `n`-fold
ascending composition of `H (base + k)`, at an ABSTRACT environment, ABSTRACT identifiers and
ABSTRACT fuel.

⚠ `iv ≠ bv` is load-bearing: `instantiate` conses `(iv, …)` before elaborating the body, so a binder
sharing the base parameter's name SHADOWS it (`Ex1_ParallelH.elab_hLayer_capture`).

REUSE: this is `Ex1_ParallelH.elab_hLayer`, restated because that module is a sibling exercise and
is not imported. -/
theorem elab_hBandLoop (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) :
    elabAt genv aenv (f + 2) env
        (.forRange iv (.lit 0) (.var nv) (Circ.H (.add (.var bv) (.var iv))))
      = unrollAsc (fun k => Circ.H (.lit ((GExpr.var bv).eval env aenv + k)))
          ((GExpr.var nv).eval env aenv) := by
  rw [elab_forRange]
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.sub_zero]
  congr 1
  funext k
  rw [elab_H]
  congr 2
  show (GExpr.add (.var bv) (.var iv)).eval ((iv, 0 + k) :: env) aenv = _
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?, hne]

/-! # §2. LAYER 2 — THE TARGET

Ordinary `BaseCom` / `BaseUCom` algebra.  **`Circ` does not appear in §2**, nor does `elabAt`,
`GExpr` or an environment: delete §1 and §2 still compiles.  That separation IS the design under
test. -/

/-! ## §2.1 The two loop shapes, on the target -/

/-- The ACCUMULATE chain on the target: `((cskip ; c₀) ; c₁) ; …`.  This is what `toBaseCom` emits
for `forRange` (and, via §1.2, for `forRangeDown`). -/
noncomputable def comAsc {dim : Nat} (cell : Nat → BaseCom dim) : Nat → BaseCom dim
  | 0     => Com.cskip
  | k + 1 => Com.useq (comAsc cell k) (cell k)

/-- The HEAD-FIRST chain: `c₀ ; (c₁ ; (… ; cskip))`.  This is what `toBaseCom` emits for
`forRangeH`. -/
noncomputable def comHead {dim : Nat} (cell : Nat → BaseCom dim) : Nat → BaseCom dim
  | 0     => Com.cskip
  | k + 1 => Com.useq (cell 0) (comHead (fun j => cell (j + 1)) k)

/-- **THE ORDER OF APPLICATION** — the association-free content of a loop: apply cell `0`, then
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

/-- Peeling the FIRST cell off the order-of-application function.  This is the lemma the head-first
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

/-- The head-first chain applies its cells in the SAME index order. -/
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

/-- **★★★★★★ THE TWO CHAINS ARE THE SAME CHANNEL.**  ∀ `dim`, ∀ cell function, ∀ trip count — and
with NO side condition whatsoever: the cells may contain measurement, classical feed-forward, any
`BaseCom` at all.  This is the target-side half of the design answer, and it is strictly stronger
than a unitary statement. -/
theorem c_eval_comAsc_eq_comHead {dim : Nat} (cell : Nat → BaseCom dim) (n : Nat) :
    c_eval (comAsc cell n) = c_eval (comHead cell n) := by
  funext ρ
  rw [c_eval_comAsc, c_eval_comHead]

/-! ## §2.2 `A` — ANCILLA CLEANLINESS ACROSS TRIPS

> **A.** clean if the body is, and if bodies do not alias each other's ancillas across trips.

Stated as an INVARIANT-PRESERVATION principle at an ABSTRACT predicate, which is what "clean if the
body is" means once the ancilla is a wire rather than a type: whatever "the ancilla is at |0⟩" is
as a predicate on states, if every trip restores it then so does the loop.  ⚠ The hypothesis is
`∀ k` — PER TRIP.  There is no theorem deriving it from one trip, and §6's
`index_blind_body_aliases` exhibits the aliasing the spec's second clause warns about. -/

/-- **`A`, THE ORDER-OF-APPLICATION FORM.** -/
theorem applyCells_preserves {dim : Nat} (Clean : DensityMat dim → Prop)
    (cell : Nat → BaseCom dim) (hstep : ∀ k ρ, Clean ρ → Clean (c_eval (cell k) ρ)) :
    ∀ (n : Nat) (ρ : DensityMat dim), Clean ρ → Clean (applyCells cell n ρ) := by
  intro n
  induction n with
  | zero => intro ρ h; exact h
  | succ n ih => intro ρ h; exact hstep n _ (ih ρ h)

/-- **★★★★ `A`, FOR THE ASCENDING LOOP.**  If every trip returns the ancilla to `|0⟩`, the loop
does — at ∀ trip count.  ABSTRACT predicate, ABSTRACT cells. -/
theorem comAsc_preserves {dim : Nat} (Clean : DensityMat dim → Prop)
    (cell : Nat → BaseCom dim) (hstep : ∀ k ρ, Clean ρ → Clean (c_eval (cell k) ρ))
    (n : Nat) (ρ : DensityMat dim) (h : Clean ρ) : Clean (c_eval (comAsc cell n) ρ) := by
  rw [c_eval_comAsc]
  exact applyCells_preserves Clean cell hstep n ρ h

/-- **`A`, FOR THE HEAD-FIRST LOOP — BY REUSE, NOT BY A SECOND INDUCTION.**  This is the first
dividend of §2.1: the head-first `A`-obligation is discharged by rewriting with
`c_eval_comAsc_eq_comHead`, not by re-running the argument.  Under three separate loop constructors
this would have been a third proof. -/
theorem comHead_preserves {dim : Nat} (Clean : DensityMat dim → Prop)
    (cell : Nat → BaseCom dim) (hstep : ∀ k ρ, Clean ρ → Clean (c_eval (cell k) ρ))
    (n : Nat) (ρ : DensityMat dim) (h : Clean ρ) : Clean (c_eval (comHead cell n) ρ) := by
  rw [← c_eval_comAsc_eq_comHead]
  exact comAsc_preserves Clean cell hstep n ρ h

/-! ## §2.3 THE UNITARY FORM — "the SAME unitary", literally

`c_eval` equality is a statement about CHANNELS and does not by itself pin the unitary (a channel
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

/-- ⚠ `0 < dim` is load-bearing and is NOT decoration: `BaseUCom.SKIP = ID 0`, whose matrix is
`pad_u dim 0 σi` — the identity only when the register is non-empty (`uc_eval_SKIP_eq_one`).  Both
chains carry exactly one `SKIP`, so at `dim = 0` both would be the ZERO matrix and the theorem would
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

/-- **★★★★★★ THE TWO CHAINS ARE THE SAME UNITARY MATRIX.**  ∀ `dim > 0`, ∀ gate function, ∀ trip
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

/-! # §3. THE SHIPPED LOWERING — `Circ` to the repo's `BaseCom`

Still structure: `Option (BaseCom dim)` equations.  `Circ.toBaseCom` is the repo's own lowering
(`GateLangLower.lean:64`); nothing here defines a second one. -/

/-- **THE ASCENDING BRIDGE.**  ABSTRACT cell function, ABSTRACT trip count, ABSTRACT `off`, `dim`,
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


/-- ★★★★★ **THE ASCENDING BRIDGE, WITH THE CELL HYPOTHESIS BOUNDED BY THE TRIP COUNT.**

⚠ THE UNBOUNDED FORM ABOVE IS UNUSABLE FOR A REAL PARAMETRIC LOOP, AND NOT MARGINALLY SO.  Its
`∀ k` demands a lowering for cells the loop never runs, and a `.prog` loop's body typically has NO
lowering there: `gLoop2`'s trip `u` calls `gLoop2Step(D-1-u, …)`, whose argument `Nat`-truncates to
`0` past `u = D-1`, so the body at those indices is a DIFFERENT circuit — not merely an unproved
case but a false one.  The bound `k < n` is exactly the artifact's own loop bound.

★ Same defect, same shape, as `BasisMxLCFold.MxLC_foldl`'s: a lemma over an unrolled loop must
quantify its per-trip hypotheses by the trip count, or it silently asks about trips off the end.
Both were found by TRYING TO USE the lemma, not by reading it. -/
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

/-- **THE HEAD-FIRST BRIDGE.**  ⚠ The induction has to generalise BOTH the cell function and the
target chain, because `unrollHead_succ` peels the FRONT and shifts the body — the asymmetry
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

/-- **THE DESCENDING BRIDGE — BY REUSE.**  §1.2 turns the descending unrolling into an ascending one
over the reflected cells, so this is `toBaseCom_unrollAsc` applied to `fun k => g (n-1-k)`, not a
third induction. -/
theorem toBaseCom_unrollDown {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim) (n : Nat)
    (h : ∀ k, Circ.toBaseCom aenv dim (g k) env off = some (cell k)) :
    Circ.toBaseCom aenv dim (unrollDown g n) env off = some (comAsc (fun k => cell (n - 1 - k)) n) := by
  rw [unrollDown_eq_unrollAsc_rev]
  exact toBaseCom_unrollAsc aenv env off (fun k => g (n - 1 - k)) (fun k => cell (n - 1 - k))
    (fun k => h (n - 1 - k)) n

/-! # §4. THE COMPOSITION — THE C-SPEC

Layer 1 (§1) says which circuit each loop denotes.  §3 sends it through the shipped lowering.
Layer 2 (§2) says what that command does to a state.  Here — and NOWHERE ELSE in this file — a
`Circ` and a state appear in the same statement. -/

/-- **THE `S` OBLIGATION, ASCENDING.**  ∀ trip count, ∀ fuel, ∀ environment, ∀ `dim`, ∀ `off`, at an
ABSTRACT body: the loop elaborates and lowers to the `n`-fold composition of the lowered bodies. -/
theorem forRange_lowers {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (off : Nat) (v : String) (lo hi : GExpr) (b : Circ) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) (cell : Nat → BaseCom dim)
    (hcell : ∀ k, Circ.toBaseCom aenv dim
        (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b) env off = some (cell k)) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRange v lo hi b)) env off
      = some (comAsc cell n) := by
  rw [elab_forRange_at genv aenv f env v lo hi b n hn]
  exact toBaseCom_unrollAsc aenv env off _ cell hcell n

/-- **THE `S` OBLIGATION, HEAD-FIRST.**  Same hypotheses, same cells, different chain. -/
theorem forRangeH_lowers {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (off : Nat) (v : String) (lo hi : GExpr) (b : Circ) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) (cell : Nat → BaseCom dim)
    (hcell : ∀ k, Circ.toBaseCom aenv dim
        (elabAt genv aenv f ((v, lo.eval env aenv + k) :: env) b) env off = some (cell k)) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 1) env (.forRangeH v lo hi b)) env off
      = some (comHead cell n) := by
  rw [elab_forRangeH_at genv aenv f env v lo hi b n hn]
  exact toBaseCom_unrollHead aenv env off n _ cell hcell

/-- **THE `S` OBLIGATION, DESCENDING.**  The cells are applied in REVERSE index order — which is the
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

/-- **★★★★★★ THE DESIGN ANSWER, PART 1 — THE TWO ASCENDING LOOPS ARE THE SAME CHANNEL.**

Both spellings of the loop lower (the `Option` is discharged, not assumed), and their DENSITY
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

/-- **★★★★★★ THE DESIGN ANSWER, PART 2 — …AND THE SAME UNITARY MATRIX.**

On the measurement-free fragment, both spellings extract to a `BaseUCom` and the two matrices are
EQUAL (not merely equal up to phase, and not merely equal as channels).  ⚠ `0 < dim` is required and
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

/-- **★★★★ THE `A` OBLIGATION, END TO END.**  If every trip of the loop restores the ancilla
invariant, the whole loop does — at ∀ trip count, ∀ fuel, ∀ environment, ABSTRACT body, ABSTRACT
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

/-! # §5. THE R-SPEC — COUNT AND DEPTH

> **R.** count: `Σ_{k<n} cost(b[k])`, `= n · cost b` when body cost is index-independent | depth:
> `= depth b` if the bodies' supports are **pairwise disjoint** (the B1 case); `= n · depth b` if
> they share a wire (the I1 case). ★ **All parallelism lives in this one spec.**

Independent of §1–§4: nothing below mentions a state, a matrix or a `BaseCom`. -/

/-! ## §5.1 THE COUNT — through the SHIPPED symbolic walk

⚠★★★ **THE RESOURCE PATH ALREADY TREATS THE TWO ASCENDING LOOPS AS ONE.**  `Circ.costSymN`'s
`forRange` and `forRangeH` arms emit the SAME `CostExpr.sum` (`CostSym.lean:131-132`), and
`Circ.costN?` (`GateLang.lean:1164`) and `Circ.wires` (`GateLang.lean:717`) go further: there the
two constructors LITERALLY SHARE one match arm.  So the count half of the R-spec
cannot distinguish them EVEN IN PRINCIPLE — the distinction is carried only by `instantiate`. -/

/-- ⚠★★★ **THE COUNT CANNOT SEE THE DIFFERENCE.**  Definitional, at an ABSTRACT body and ABSTRACT
bounds: the shipped symbolic cost of the two ascending loops is literally the same expression. -/
theorem costSym_forRange_eq_forRangeH (v : String) (lo hi : GExpr) (b : Circ) :
    Circ.costSym (.forRange v lo hi b) = Circ.costSym (.forRangeH v lo hi b) := rfl

/-- **THE COUNT OF A LOOP IS THE SUM OVER TRIPS.**  Through the one-call resource entry point
`Lang.circCostSym?` (fuel `0` — the loop must NOT be unrolled, or the parametricity is destroyed). -/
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

private theorem cost_ext {a b : Cost} (ht : a.t = b.t) (hto : a.toff = b.toff)
    (hc : a.cliff = b.cliff) (hr : a.rot = b.rot) (hm : a.meas = b.meas) : a = b := by
  cases a; cases b; simp_all

private theorem cost_add_def (a b : Cost) : a + b = Cost.add a b := rfl

private theorem cost_zero_add (c : Cost) : ({} : Cost) + c = c := by
  refine cost_ext ?_ ?_ ?_ ?_ ?_ <;> simp [cost_add_def, Cost.add]

private theorem cost_add_scale (init c : Cost) (m : Nat) :
    init + c + Cost.scale m c = init + Cost.scale (m + 1) c := by
  refine cost_ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [cost_add_def, Cost.add, Cost.scale, Nat.succ_mul] <;> omega

private theorem cost_add_scale_zero (init c : Cost) : init = init + Cost.scale 0 c := by
  refine cost_ext ?_ ?_ ?_ ?_ ?_ <;>
    simp [cost_add_def, Cost.add, Cost.scale]

private theorem scale_cliff_one (n : Nat) : Cost.scale n { cliff := 1 } = { cliff := n } := by
  refine cost_ext ?_ ?_ ?_ ?_ ?_ <;> simp [Cost.scale]

/-- **A CONSTANT-COST FOLD IS A MULTIPLICATION.**  The arithmetic core of `Σ_{k<n} c = n · c`,
stated over an ARBITRARY index list so it serves both the ascending and the descending sum. -/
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

/-- **★★★★★ `Σ_{k<n} cost(b[k]) = n · cost b`.**  ∀ trip count, ∀ environment, at an ABSTRACT cost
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

/-! ## §5.2 ★★★★★★ THE DEPTH — A LAYERING, BECAUSE THE TREE HAS NONE

`Lang/Unitary.lean` §7 records the gap in terms:

  > **NOT CLOSED — depth.** … `Cost` is a five-field tally with no layering, and there is no
  > `Circ → layers` function in the tree at all.  A depth entry point … needs a schedule, and a
  > schedule needs `Circ.wires` per node plus a disjointness/`Nodup` rule.

§5.2 builds that schedule.  It is an ASAP (as-soon-as-possible) list scheduler over a program's
GATE FOOTPRINTS — a `List (List Nat)`, one wire list per gate, in program order.  Nothing in §5.2.1
mentions `Circ`: it is list algebra, and it is where the parallelism obligation actually lives. -/

namespace Sched

/-! ### §5.2.1 The scheduler — `List (List Nat)` only -/

/-- The largest ready-time among a gate's wires.  `peak t [] = 0`. -/
def peak (t : Nat → Nat) : List Nat → Nat
  | []      => 0
  | w :: ws => max (t w) (peak t ws)

/-- Schedule ONE gate: every wire it touches advances to one past the latest of them; every other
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

/-- **THE LAYER DEPTH** of a gate sequence: the number of layers the ASAP schedule uses.  A `Nat`;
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
      rw [run, ih _ _ hw.2, step, if_neg hw.1]

/-- ★ **LOCALITY — THE LEMMA PARALLELISM RESTS ON.**  The schedule of a gate sequence, restricted to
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
        · simp only [step, if_pos hxW, hpk]
        · simp only [step, if_neg hxW]; exact h x (Or.inr hx)
      rcases hw with hw | hw
      · by_cases hrest : w ∈ rest.flatten
        · exact ih _ _ hstep w hrest
        · rw [run, run, run_outside _ _ _ hrest, run_outside _ _ _ hrest,
            step, step, if_pos hw, if_pos hw, hpk]
      · exact ih _ _ hstep w hw

/-- **★★★★★★ DISJOINT SUPPORTS ⇒ THE DEPTHS DO NOT ADD, THEY MAX.**  ∀ two gate sequences whose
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

/-- **★★★★★ A SHARED WIRE SERIALISES.**  If EVERY gate touches wire `q`, the schedule advances `q`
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
        simp only [step, if_pos hq]
        omega
      have hrec := ih (fun X hX => h X (List.mem_cons_of_mem _ hX)) (step W t)
      show t q + (W :: rest).length ≤ run rest (step W t) q
      simp only [List.length_cons]
      omega

/-- **★★★★★ THE `I1` CASE — NO PARALLELISM AT ALL.**  If every gate touches a common wire, the depth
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

/-- **★★★★★ THE `B2` CASE, EXACTLY.**  A chain of single-wire gates on ONE wire has depth equal to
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
          simp only [step, if_pos (List.mem_cons_self ..), peak]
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

/-- A single gate is one layer.  ⚠ NOT `rfl`: `step` decides `w ∈ W`, and at an ABSTRACT wire `q`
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

/-- **★★★★★★ THE `B1` CASE — PAIRWISE-DISJOINT TRIPS DO NOT ADD DEPTH.**  ∀ trip count, at an
ABSTRACT per-trip gate sequence: if no two trips share a wire, the loop's depth is the LARGEST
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
into a NUMBER for the uniform case. -/
theorem maxUpto_const (d : Nat) : ∀ n, maxUpto (fun _ => d) (n + 1) = d := by
  intro n
  induction n with
  | zero => simp [maxUpto]
  | succ n ih => show max (maxUpto (fun _ => d) (n + 1)) d = d; rw [ih]; omega

end Sched

/-! ### §5.2.3 THE BRIDGE — a `Circ`'s gate sequence

`cellsOf` is a STATIC ANALYSIS of the syntax: `Circ → Option (List (List Nat))`.  It is in exactly
the class `NORM.md` §2 exempts (`cost?`, `wires`, `footprint`, `wireBound`) — its result is a list
of `Nat`s, not a state, a matrix, a probability or a rival IR.

⚠ It is `none` on precisely the three constructors `Circ.toBaseCom` refuses (`.call`, `.prim`,
`.inv`), so a gadget that was never inlined can never be reported as free.  The `.ctrl` and `.cif`
arms put the control / condition wire into EVERY cell of the body, which is the honest reading:
a controlled block's gates all touch the control, so none of them can be scheduled in parallel with
anything else on that wire.

⚠⚠ **SCOPE, STATED SO IT IS NOT OVER-READ.**  The three loop arms mirror `Circ.wires`'
(`GateLang.lean:717`) folds so that `cellsOf` is total on the `comReady` fragment, but NOTHING BELOW
USES THEM: every depth theorem in this file is stated on the ELABORATED circuit, where no loop node
survives, and the agreement between the loop arms and the elaborated form is NOT proved.  Do not
rely on `cellsOf` of an un-elaborated loop.  (Finding **E-1**.) -/

/-- **THE GATE SEQUENCE OF A CIRCUIT** — one wire list per gate, in program order. -/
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
  | .call _ _ _,    _   => none
  | .prim _ _,    _   => none

/-- **THE DEPTH OF A CIRCUIT** — `Circ → Option Nat`.  The R-spec's depth column, on the canonical
resource path: elaborate first, then schedule. -/
def circLayerDepth (aenv : ArrEnv) (env : VarEnv) (c : Circ) : Option Nat :=
  (cellsOf aenv c env).map Sched.layerDepth

/-- ⚠★★★ **THE REFUSAL IS LIVE.**  An un-inlined gadget call has NO gate sequence and therefore NO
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

/-- ★★★★ **…AND SO IS THE HEAD-FIRST UNROLLING'S — THE SAME LIST.**  The two ascending loops do not
merely have the same COUNT, they have the same GATE SEQUENCE; so every schedule-derived quantity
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

/-- **★★★★★★ THE TWO ASCENDING LOOPS HAVE THE SAME DEPTH.**  The third strength of the design
answer, and the one on the RESOURCE path: same gate sequence ⇒ same schedule ⇒ same depth, at
∀ trip count, ∀ environment, ABSTRACT body. -/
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

/-! ### §5.2.4 THE TWO SIDES OF THE PARALLELISM SPEC, AS THEOREMS ABOUT REAL GADGETS -/

/-- **★★★★★★ `B1` — `n` GATES, DEPTH `1`.**  The parallel Hadamard band: `for i in 0..<n do H(base+i)`
elaborated at an ABSTRACT `base` and an ABSTRACT `n`, with the loop binder distinct from the base
parameter.  Its gate sequence has `n` gates and its ASAP depth is `1`, for every `n ≥ 1`.

⚠ The wire-disjointness is not assumed: it is DISCHARGED from `base + i ≠ base + j`, which is the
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

/-- The same band's gate COUNT is `n` — so "`n` gates, DEPTH 1" is one theorem, not a slogan. -/
theorem hBand_gate_count (aenv : ArrEnv) (env : VarEnv) (base n : Nat) :
    (cellsOf aenv (unrollAsc (fun k => Circ.H (.lit (base + k))) n) env).map List.length
      = some n := by
  have hcell : ∀ k, cellsOf aenv (Circ.H (GExpr.lit (base + k))) env = some [[base + k]] :=
    fun _ => rfl
  rw [cellsOf_unrollAsc aenv env _ (fun k => [[base + k]]) hcell n, Option.map_some]
  congr 1
  rw [Sched.length_concatUpto _ 1 (fun _ => rfl) n]
  omega

/-- **★★★★★★ `B2` / `I1` — `n` GATES, DEPTH `n`.**  The same loop shape, same trip count, with the
body on ONE wire (the phase ladder of spec §B2, and the abstract shape of the carry chain of §I1).
Its depth is `n`, not `1`.

⇒ The parallelism claim is ATTRIBUTABLE: it comes from the wire-disjointness and from nothing else.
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

/-- ⚠★★★★ **THE GENERAL LOWER BOUND — A SHARED WIRE COSTS `n · depth b`.**  Not restricted to
single-gate bodies: if EVERY gate of EVERY trip touches a common wire, the loop's depth is at least
the total gate count, which is `n` times the per-trip gate count.  ∀ trip count, ABSTRACT body. -/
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

/-! ### §5.2.5 THE R-SPEC ON A SOURCE-LEVEL LOOP — `n` GATES, DEPTH `1`, both parametric

§5.2.4 is stated on the elaborated band.  §5.2.5 states the same thing about the SOURCE gadget, so
the claim is about the resource path as a whole: `elab → cellsOf → layerDepth` for the depth, and
`elab-free costSymN → CostExpr.eval` for the count. -/

/-- **★★★★★★ THE HEADLINE R-SPEC.**  For the spec's own §B1 gadget, at ∀ base, ∀ width `n+1`,
∀ environment, ∀ fuel, ∀ identifiers with the binder distinct from the base parameter:

  * the SOURCE loop elaborates to a band of exactly `n+1` gates, and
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

/-- **★★★★★ …AND THE SAME COUNT THROUGH THE SHIPPED SYMBOLIC COST WALK.**  `n` Clifford gates and
nothing else, as an EXPRESSION in the width parameter, evaluated at ∀ `n`.

⚠ Note the fuel: `0`.  The count must be taken on the PARAMETRIC term — elaborating first would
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
    (by simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.sub_zero]; exact hn) (fun _ => rfl)]
  exact scale_cliff_one n

/-! # §6. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROLS -/

/-- ⚠★★ **THE SCHEDULER IS NOT DEGENERATE.**  A single gate has depth `1`, and the empty program has
depth `0` — so `layerDepth` is not the constant `0` that would make every parallelism theorem
vacuous. -/
theorem layerDepth_nondegenerate (q : Nat) :
    Sched.layerDepth [] = 0 ∧ Sched.layerDepth [[q]] = 1 := ⟨rfl, Sched.layerDepth_single q⟩

/-- ⚠★★★★ **THE ALIASING HAZARD OF THE `A` CLAUSE, WITNESSED.**  A body that IGNORES the loop index
puts every trip on the SAME wires.  The spec's `A` clause ("bodies do not alias each other's
ancillas across trips") is therefore not automatic, and the failure is silent: the program
elaborates, lowers, and costs exactly as the disjoint one does — only the DEPTH differs, `n`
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

/-- ⚠★★★ **THE `A` PRINCIPLE IS NOT VACUOUS.**  Its hypothesis is satisfiable at an ABSTRACT
invariant and ABSTRACT cells: the identity chain preserves everything.  (Without this, §2.2 could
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
    simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?]
  rw [elab_H, hm]
  rfl

/-- ⚠★★★ **THE C-SPEC IS NOT VACUOUS.**  All the hypotheses of §4 are JOINTLY satisfiable at
ABSTRACT parameters: a real parametric loop over a real gate, at ∀ width, ∀ base, ∀ trip count,
∀ environment, ∀ offset, ∀ fuel — with the cells NAMED, so the conclusion has content. -/
theorem forRange_lowers_inhabited {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (env : VarEnv) (off : Nat) (v : String) (lo hi : GExpr) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n) :
    Circ.toBaseCom aenv dim
        (elabAt genv aenv (f + 2) env (.forRange v lo hi (Circ.H (.var v)))) env off
      = some (comAsc (fun k => Com.embedU (BaseUCom.H (off + (lo.eval env aenv + k)))) n) :=
  forRange_lowers genv aenv (f + 1) env off v lo hi (Circ.H (.var v)) n hn _
    (fun k => H_body_cell genv aenv f env off v lo k)

/-- ⚠★★★★ **THE DESIGN ANSWER IS NOT VACUOUS, CHANNEL FORM.**  Every hypothesis of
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

/-- ⚠★★★★ **…AND UNITARY FORM.**  Both hypotheses of `forRangeH_same_unitary` — the lowering AND the
extraction — are met at once, so the one-call entry point `circUnitary?` really does return a NAMED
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

/-- ⚠★★★ **THE ZERO-TRIP CASE IS COMPUTED, NOT OMITTED.**  At `n = 0` all three loops lower to
`Com.cskip`, whose channel is the identity — TRUE, and the case where every `S` claim degenerates.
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

/-- ⚠★★★ **THE RESOURCE ENTRY POINT REFUSES AN UN-INLINED LOOP BODY.**  A loop whose body is a
gadget CALL has no symbolic cost — so a loop can never report a cost of `0` because its body was
never inlined. -/
theorem circCostSym?_forRange_call_none (v : String) (lo hi : GExpr) (nm : String)
    (args : List GExpr) (env : VarEnv) (genv : GadgetEnv) (aenv : ArrEnv) :
    circCostSym? (.forRange v lo hi (.call nm args MapExpr.idM)) env genv aenv 0 = none := rfl

/-- ⚠★★★ …and so does the DEPTH entry point, on the same term. -/
theorem circLayerDepth_forRange_call_none (v : String) (lo hi : GExpr) (nm : String)
    (args : List GExpr) (env : VarEnv) (aenv : ArrEnv) (n : Nat)
    (hn : hi.eval env aenv - lo.eval env aenv = n + 1) :
    circLayerDepth aenv env (.forRange v lo hi (.call nm args MapExpr.idM)) = none := by
  show ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
      (fun acc k => match acc, cellsOf aenv (Circ.call nm args MapExpr.idM) ((v, lo.eval env aenv + k) :: env)
                    with | some x, some y => some (x ++ y) | _, _ => none)
      (some [])).map Sched.layerDepth = none
  rw [hn]
  have hnone : ∀ (l : List Nat) (a : Option (List (List Nat))),
      l.foldl (fun acc k =>
        match acc, cellsOf aenv (Circ.call nm args MapExpr.idM) ((v, lo.eval env aenv + k) :: env) with
        | some x, some y => some (x ++ y) | _, _ => none) a
        = if l = [] then a else none := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons k ks ih =>
        intro a
        rw [List.foldl_cons]
        have : (match a, cellsOf aenv (Circ.call nm args MapExpr.idM) ((v, lo.eval env aenv + k) :: env) with
                | some x, some y => some (x ++ y) | _, _ => none) = none := by
          cases a <;> rfl
        rw [this, ih none]
        cases ks <;> simp
  rw [List.range_succ, hnone]
  simp

/-! # §7. FINDINGS — what this exercise EXPOSED

Each entry names the theorem in this file that witnesses it, or says explicitly that it is a reading
of the source rather than a proof.

* **E-1 — THE TREE HAD NO LAYERING, SO THE R-SPEC'S DEPTH COLUMN WAS UNSTATABLE.**  `Cost` is a
  five-field TALLY (`t`, `toff`, `cliff`, `rot`, `meas`); `Circ.costSymN` sums it; nothing anywhere
  schedules.  `Lang/Unitary.lean` §7 names this as an open PATH GAP.  §5.2 closes it for the loop
  fragment: `Sched.layerDepth` is an ASAP scheduler over gate footprints, `cellsOf` is the `Circ`
  side, and `Sched.layerDepth_append_of_disjoint` is the parallelism theorem everything rests on.
  ⚠ **What is NOT closed**, three things, none of them worked around:
  (i) `layerDepth` is not proved SUBADDITIVE (`layerDepth (l₁ ++ l₂) ≤ layerDepth l₁ + layerDepth l₂`),
  which is what a general "depth of a loop `≤ n · depth b`" UPPER bound would need.  The disjoint
  case is proved EXACTLY (`layerDepth_concatUpto_of_disjoint`), the fully-shared single-wire case is
  proved EXACTLY (`sameWire_ladder_depth_n`), and the general shared case is proved only as a LOWER
  bound (`loop_depth_ge_of_shared_wire`).
  (ii) `cellsOf`'s three LOOP arms are written (mirroring `Circ.wires`) but never used and never
  proved to agree with the elaborated form; every theorem here goes through `elabAt` first.
  (iii) `cellsOf` treats a `.ctrl`/`.cif` body as a sequence of cells each carrying the control
  wire.  That is the right reading for the SOURCE, but `Circ.toBaseCom` lowers a `.ctrl` to a SINGLE
  `Com.embedU`, so for that constructor the scheduler is a model of the source, not of the lowered
  term.  No theorem here relates the two.

* **E-2 — `forRangeH` IS INDISTINGUISHABLE FROM `forRange` ON EVERY RAIL THIS REPO HAS, AND COSTS
  A DUPLICATE PROOF OF EVERY PARAMETRIC LEMMA.**  Same channel (`forRangeH_same_channel`, no side
  condition, measured bodies included), same unitary matrix (`forRangeH_same_unitary`), same gate
  sequence and therefore same depth (`cellsOf_unrollHead`, `circLayerDepth_forRangeH_eq`), and
  literally the same cost expression (`costSym_forRange_eq_forRangeH`, by `rfl`).  The ONLY thing
  that distinguishes them is `Circ.instantiate`'s association
  (`forRangeH_elaborates_differently`).  ⇒ **DELETE `forRangeH`.**  The concrete cost of keeping it
  is visible in this file: `toBaseCom_unrollHead` needs an induction that generalises the cell
  function, because `unrollHead_succ` peels the FRONT while `unrollAsc_succ` peels the BACK — two
  different inductions for one gadget.  `Ex1_ParallelH.lean` records the same thing as its defect
  **D4**, and `comHead_preserves` shows the alternative: prove it once, transport by
  `c_eval_comAsc_eq_comHead`.

* **E-3 — `forRangeDown` IS A RE-INDEXING, NOT A COMBINATOR.**  `unrollDown_eq_unrollAsc_rev`:
  `unrollDown g n = unrollAsc (fun k => g (n-1-k)) n`, unconditionally and at an abstract cell
  function.  Every descending-loop theorem is therefore an ascending-loop theorem — witnessed by
  `toBaseCom_unrollDown`, which is a one-line REUSE of `toBaseCom_unrollAsc` rather than a third
  induction.

* **E-4 — …BUT THE COLLAPSE CANNOT BE PERFORMED IN THE SOURCE.**  The reflection `k ↦ n-1-k` lives
  in the ENVIRONMENT (the binder is bound to `n-1-k`), so rewriting `forRangeDown v hi b` into
  `forRange v 0 hi (b[v := hi-1-v])` needs `Circ.substE` to commute with `Circ.instantiate`.  That
  commutation is not available in this development, so `elab_forRangeDown_as_unrollAsc` is stated at
  the CELL level.  ⇒ A source-level `forRangeDown`-elimination pass is a PATH GAP, named, not worked
  around.  Until it exists, `forRangeDown` must stay in the language — but its MEANING should be
  defined by `elab_forRangeDown_as_unrollAsc`, so that no proof is written a third time.

* **E-5 — THE ASCENDING/DESCENDING SEPARATION IS PROVED STRUCTURALLY, NOT SEMANTICALLY.**
  `unrollDown_ne_unrollAsc` refutes the identification at Layer 1 (two trips, `g 0 ≠ g 1`).  The
  SEMANTIC separation — that the two channels genuinely differ — holds only for cells that fail to
  commute, and exhibiting the matrix witness is not attempted here.  Stated so that nobody reads the
  structural refutation as more than it is.

* **E-6 — THREE INDEPENDENT WAYS TO GET A ZERO-TRIP LOOP, NONE OF THEM DETECTABLE.**
  (i) a misspelled bound (`elab_loops_unbound_bound`: `GExpr.eval`'s `var` arm ends in `.getD 0`);
  (ii) a backwards range (`elab_forRange_backwards`: `hi - lo` is truncated `Nat` subtraction);
  (iii) a bound that mentions the binder (`elab_forRange_bound_reads_outer`: `lo`/`hi` are evaluated
  in the OUTER environment, before `(v, …)` is consed).  All three elaborate to `Circ.skip`, which
  `isGround` accepts and every downstream guard accepts.  ⇒ The `W` obligation of the E1 spec is
  **unstatable inside `Circ`** and must be carried as an external hypothesis, exactly as
  `Ex1_ParallelH.lean`'s defect **D3** records for the wire-range condition.

* **E-7 — THE RESOURCE PATH ALREADY IDENTIFIES THE TWO ASCENDING LOOPS, THE CORRECTNESS PATH DOES
  NOT.**  `Circ.costSymN`, `Circ.costN?` and `Circ.wires` all give `forRange` and `forRangeH` a
  SHARED match arm; only `Circ.instantiate` and `Circ.toBaseCom` split them.  So the language is
  already inconsistent about whether the two constructors are one object, and the inconsistency runs
  in the direction that makes a resource theorem transfer while a correctness theorem does not.

* **E-8 — `cellsOf` REFUSES WHAT `Circ.wires` SILENTLY ZEROES.**  `Circ.wires` has no `.call` arm and
  returns `[]` (`WiresFootprint.Circ.wires_call_is_empty`), so an un-inlined gadget has an empty
  footprint and a confinement claim about it is vacuously true.  `cellsOf` is `none` on exactly the
  three constructors `Circ.toBaseCom` refuses (`cellsOf_call`, `circLayerDepth_call`,
  `circLayerDepth_forRange_call_none`), so a loop over an un-inlined body has NO depth rather than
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
#verify_clean FormalRV.QParam.ExE.forRangeH_elaborates_differently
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
