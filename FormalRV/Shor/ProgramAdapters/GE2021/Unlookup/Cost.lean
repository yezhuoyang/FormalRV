/-
  FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Cost
  ─────────────────────────────────────────────────
  OBLIGATION DISCHARGED: the **Toffoli cost** of `powerProduct`, at EVERY width `k`, with no
  `decide` and no instantiation.  Nothing else — no layout, no workspace, no semantics.

  ## Why this module exists

  A survey concluded that "cost is provably dead in this presentation", on two grounds: that a
  self-recursive gadget leaves a residual `.call` so `cost?` is `none`, and that `powerProduct`'s
  inner loop bound `pow n2 (v "i")` is index-dependent while `CircCostLoops` shipped only `_const`
  rules.  Both were wrong, and this file is the counterexample to the second.

  * The residual-`.call` half confused `Circ.expand` (no environment, cannot resolve a recursive
    gadget's base-case guard) with `Circ.instantiate` (evaluates arguments to literals and resolves
    the `ite` — which its own docstring says is exactly what it is for).  Measured under
    `instantiate`, `unaryQROMSeg` has `hasCall = false` and cost `isSome` at every `d`, with Toffoli
    `2^d - 1` on the nose.
  * The index-dependent half was a real gap in the LEMMA LIBRARY, not the language: `costN?`'s loop
    arm is a `foldl` accumulating `Option Cost` with the body evaluated at each index, so an
    index-dependent body sums instead of scaling.  `CircCostLoops.cost_forRange_sum` is that rule.

  So the cost column needs no evaluation and no bound on `k`: the language defines a PARAMETRIC
  circuit and the count is a theorem about it.

  ## Separation

  This module discharges ONE obligation.  It imports no `*.Layout`, no `*.Functional`, no
  `*.Workspace`, and no `Contract.Instances.CircIR` (the semantics).  Its whole dependency is the
  program, the syntactic cost algebra, and the proof gate.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Bodies
import FormalRV.Shor.Program.GE2021Paper
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircCostLoops
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.CircCostLoops

set_option autoImplicit false

/-! ## §1. The gadget body, bound to the library

`powerProduct`'s body verbatim.  The `rfl` anchor below ties it to the frozen library entry, so
editing the gadget breaks this certificate rather than silently invalidating it. -/

/-! ## §2. The count, at EVERY `k`

The chain is: CCX costs `{t := 7, toff := 1}` (`xCtrlCost 2`); the inner loop has a CONSTANT body
so `cost_forRange_const` scales it by `2^i - 1`; the OUTER loop's body cost then depends on `i`, so
`cost_forRange_sum` applies; `foldl_toff` extracts the Toffoli component; and the arithmetic is
`Σ_{j<k-1} (2^(1+j) - 1) = 2^k - k - 1`. -/

/-- `m + 1 < 2^(m+1)`, proved inline: the Mathlib spelling varies across versions and a wrong
guess is a build break, while this is four lines. -/
private theorem two_pow_pos : ∀ m : Nat, 0 < 2 ^ m := by
  intro m
  induction m with
  | zero => decide
  | succ j ihj =>
      have hp : (2 : Nat) ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
      omega

private theorem lt_two_pow_succ : ∀ m : Nat, m + 1 < 2 ^ (m + 1) := by
  intro m
  induction m with
  | zero => decide
  | succ j ihj =>
      have hp : (2 : Nat) ^ (j + 1 + 1) = 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
      have h1 : 0 < (2 : Nat) ^ (j + 1) := two_pow_pos (j + 1)
      omega

/-- The arithmetic core, by induction on `k`.  Stated over `List.range` to match the fold the cost
function actually builds. -/
theorem sum_pow_sub_one : ∀ k : Nat,
    ((List.range k).map (fun j => 2 ^ (1 + j) - 1)).sum = 2 ^ (k + 1) - k - 2 := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero]
      -- Nat subtraction: both sides need `2^(n+1) ≥ n+2` or they truncate.
      have hb : n + 1 < 2 ^ (n + 1) := lt_two_pow_succ n
      have hpow : (2 : Nat) ^ (n + 1 + 1) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
      have hc : (2 : Nat) ^ (1 + n) = 2 ^ (n + 1) := by rw [Nat.add_comm]
      omega

/-! ## §3. The count itself, at EVERY `k`

Each step names the lemma it uses; nothing here evaluates a circuit. -/

/-- A `CCX` is one Toffoli — `xCtrlCost 2`, independent of the environment. -/
theorem ccx_cost (a b c : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.CCX a b c).costN? 0 env aenv = some { t := 7, toff := 1 } := rfl

/-- **The inner AND loop**: constant body, so `cost_forRange_const` scales it by the trip count
`2^i - 1`. -/
theorem ppInner_cost (env : VarEnv) (aenv : ArrEnv) (addrBaseE ppBaseE : GExpr) :
    (ppInner addrBaseE ppBaseE).costN? 0 env aenv
      = some (costScale (2 ^ ((GExpr.var "i").eval env aenv) - 1) { t := 7, toff := 1 }) :=
  cost_forRange_const env aenv "S" (.lit 1) (.pow (.lit 2) (.var "i")) _
    { t := 7, toff := 1 } (fun _ => rfl)

/-- **The outer loop body**: a free `CX` plus the inner loop. -/
theorem ppOuterBody_cost (env : VarEnv) (aenv : ArrEnv) (addrBaseE ppBaseE : GExpr) :
    (ppOuterBody addrBaseE ppBaseE).costN? 0 env aenv
      = some ({ cliff := 1 } + costScale (2 ^ ((GExpr.var "i").eval env aenv) - 1)
                { t := 7, toff := 1 }) :=
  cost_seq env aenv _ _ _ _ rfl (ppInner_cost env aenv addrBaseE ppBaseE)

/-- The Toffoli component of the outer body at outer index `i`. -/
theorem ppOuterBody_toff (env : VarEnv) (aenv : ArrEnv) (addrBaseE ppBaseE : GExpr) :
    (((ppOuterBody addrBaseE ppBaseE).costN? 0 env aenv).map (·.toff))
      = some (2 ^ ((GExpr.var "i").eval env aenv) - 1) := by
  rw [ppOuterBody_cost]
  simp [costScale, Cost_add_def]

/-- **The outer loop**: its body cost DEPENDS on the index, so this is `cost_forRange_sum` --
the rule that did not exist before today and whose absence was read as "cost is dead". -/
theorem ppLoop_cost (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr) :
    (Circ.forRange "i" (.lit 1) kE (ppOuterBody addrBaseE ppBaseE)).costN? 0 env aenv
      = some ((List.range (kE.eval env aenv - 1)).foldl
                (fun acc j => acc + ({ cliff := 1 } + costScale (2 ^ (1 + j) - 1)
                                       { t := 7, toff := 1 })) {}) := by
  refine cost_forRange_sum env aenv "i" (.lit 1) kE (ppOuterBody addrBaseE ppBaseE)
    (fun j => { cliff := 1 } + costScale (2 ^ (1 + j) - 1) { t := 7, toff := 1 }) ?_
  intro j
  exact ppOuterBody_cost (("i", (GExpr.lit 1).eval env aenv + j) :: env) aenv addrBaseE ppBaseE

/-- **The FULL cost of `powerProduct`** — exported because `cost_seq` composes costs, not
projections.  `ppBody_toff` is its Toffoli component. -/
theorem ppBody_cost (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr) :
    (ppBody kE addrBaseE ppBaseE).costN? 0 env aenv
      = some ({ cliff := 1 } + ({ cliff := 1 } +
          (List.range (kE.eval env aenv - 1)).foldl
            (fun acc j => acc + ({ cliff := 1 } + costScale (2 ^ (1 + j) - 1)
                                   { t := 7, toff := 1 })) {})) :=
  cost_seq env aenv _ _ _ _ rfl
    (cost_seq env aenv _ _ _ _ rfl (ppLoop_cost env aenv kE addrBaseE ppBaseE))

/-- The closed form, over a genuine variable so `subst` works (a `set`-bound local blocks it). -/
private theorem count_closed (k : Nat) : 2 ^ (k - 1 + 1) - (k - 1) - 2 = 2 ^ k - k - 1 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; decide
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm := lt_two_pow_succ m
    simp only [Nat.add_sub_cancel]
    omega

/-- **★★★ THE COUNT, AT EVERY `k`.**  `powerProduct` costs `2^k - k - 1` Toffolis — the paper's
own figure — with no `decide`, no instantiation, and no bound on `k`. -/
theorem ppBody_toff (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr) :
    (((ppBody kE addrBaseE ppBaseE).costN? 0 env aenv).map (·.toff))
      = some (2 ^ (kE.eval env aenv) - kE.eval env aenv - 1) := by
  set k := kE.eval env aenv with hk
  -- name the fold BEFORE any `Cost_add_def` rewrite: that lemma rewrites `acc + f j` inside the
  -- lambda and destroys the shape `foldl_toff` matches.
  set F : Cost := (List.range (k - 1)).foldl
      (fun acc j => acc + ({ cliff := 1 } + costScale (2 ^ (1 + j) - 1) { t := 7, toff := 1 })) {}
    with hFdef
  have hbody : (ppBody kE addrBaseE ppBaseE).costN? 0 env aenv = some ({ cliff := 1 } + ({ cliff := 1 } + F)) :=
    cost_seq env aenv _ _ _ _ rfl (cost_seq env aenv _ _ _ _ rfl (ppLoop_cost env aenv kE addrBaseE ppBaseE))
  have hFtoff : F.toff = 2 ^ (k - 1 + 1) - (k - 1) - 2 := by
    rw [hFdef, foldl_toff]
    have hmap : ((List.range (k - 1)).map
        (fun j => ({ cliff := 1 } + costScale (2 ^ (1 + j) - 1) { t := 7, toff := 1 }).toff))
        = (List.range (k - 1)).map (fun j => 2 ^ (1 + j) - 1) := by
      apply List.map_congr_left; intro j _; simp [costScale, Cost_add_def]
    rw [hmap, sum_pow_sub_one (k - 1)]
    simp
  rw [hbody]
  have hleft : ({ cliff := 1 } + ({ cliff := 1 } + F) : Cost).toff = F.toff := by
    simp [Cost_add_def]
  simp only [Option.map_some, hleft, hFtoff, Option.some.injEq]
  -- Nat subtraction: `k < 2^k` keeps both sides from truncating.
  exact count_closed k

/-! ## §4. The RELEASE is Toffoli-free, at every `k`

The paper requires the measurement-based uncompute to cost no Toffolis ("the power products are
uncomputed using measurement based uncomputation").  Every gate in it is Clifford or a measurement:
`H` is `{cliff := 1}`, `measure` is `{meas := 1}`, and `Circ.CZ = .ctrl _ (.Rz _ 0)` costs
`crzCost 0 = {cliff := 3}` (GateLang.lean:1072).  So the inner body has a CONSTANT cost and only the
trip count `2^i - 1` varies — `cost_forRange_const` inside, `cost_forRangeDown_sum` outside. -/

/-- One inner iteration: H + measure + (CZ ; X) under a `cif`.  Constant, and Toffoli-free. -/
theorem relInnerBody_cost (env : VarEnv) (aenv : ArrEnv) (addrBaseE ppBaseE : GExpr) :
    (relInnerBody addrBaseE ppBaseE).costN? 0 env aenv = some { cliff := 5, meas := 1 } := rfl

theorem relInner_cost (env : VarEnv) (aenv : ArrEnv) (addrBaseE ppBaseE : GExpr) :
    (relInner addrBaseE ppBaseE).costN? 0 env aenv
      = some (costScale (2 ^ ((GExpr.var "i").eval env aenv) - 1) { cliff := 5, meas := 1 }) :=
  cost_forRange_const env aenv "S" (.lit 1) (.pow (.lit 2) (.var "i")) _
    { cliff := 5, meas := 1 } (fun _ => rfl)

theorem relOuter_cost (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr) :
    (relOuter kE addrBaseE ppBaseE).costN? 0 env aenv
      = some (((List.range (kE.eval env aenv)).reverse).foldl
                (fun acc j => acc + costScale (2 ^ j - 1) { cliff := 5, meas := 1 }) {}) :=
  cost_forRangeDown_sum env aenv "i" kE (relInner addrBaseE ppBaseE)
    (fun j => costScale (2 ^ j - 1) { cliff := 5, meas := 1 })
    (fun j => relInner_cost (("i", j) :: env) aenv addrBaseE ppBaseE)

/-- **The FULL cost of `powerProductRelease`**, likewise. -/
theorem relBody_cost (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr) :
    (relBody kE addrBaseE ppBaseE).costN? 0 env aenv
      = some ((((List.range (kE.eval env aenv)).reverse).foldl
                (fun acc j => acc + costScale (2 ^ j - 1) { cliff := 5, meas := 1 }) {})
              + (costScale (kE.eval env aenv) { cliff := 1 } + { cliff := 1 })) :=
  cost_seq env aenv _ _ _ _ (relOuter_cost env aenv kE addrBaseE ppBaseE)
    (cost_seq env aenv _ _ _ _
      (cost_forRange_const env aenv "i" (.lit 0) kE _ { cliff := 1 } (fun _ => rfl)) rfl)

/-- **★★★ THE RELEASE COSTS ZERO TOFFOLIS, at every `k`** — measurement-based uncomputation is
free in the paper's metric, and here that is a theorem rather than an `#eval`. -/
theorem relBody_toff (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr) :
    (((relBody kE addrBaseE ppBaseE).costN? 0 env aenv).map (·.toff)) = some 0 := by
  set k := kE.eval env aenv with hk
  set F : Cost := ((List.range k).reverse).foldl
      (fun acc j => acc + costScale (2 ^ j - 1) { cliff := 5, meas := 1 }) {} with hFdef
  have hcop : (relCopies kE addrBaseE ppBaseE).costN? 0 env aenv = some (costScale k { cliff := 1 }) :=
    cost_forRange_const env aenv "i" (.lit 0) kE _ { cliff := 1 } (fun _ => rfl)
  have hbody : (relBody kE addrBaseE ppBaseE).costN? 0 env aenv
      = some (F + (costScale k { cliff := 1 } + { cliff := 1 })) :=
    cost_seq env aenv _ _ _ _ (relOuter_cost env aenv kE addrBaseE ppBaseE) (cost_seq env aenv _ _ _ _ hcop rfl)
  -- every term is Toffoli-free: `costScale n C` has `toff = n * C.toff`, and `C.toff = 0` here.
  have hzero : ∀ j : Nat,
      (costScale (2 ^ j - 1) ({ cliff := 5, meas := 1 } : Cost)).toff = 0 := by
    intro j; simp [costScale]
  have hsum : ∀ l : List Nat,
      (l.map (fun j => (costScale (2 ^ j - 1) ({ cliff := 5, meas := 1 } : Cost)).toff)).sum = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, hzero, ih]
  have hFtoff : F.toff = 0 := by
    rw [hFdef, foldl_toff, hsum]
  rw [hbody]
  simp only [Option.map_some, Option.some.injEq, Cost_add_def, hFtoff, costScale]
  omega

/-- **Toffoli composes over `seq`** — the projection form of `cost_seq`, which is what a composite
count actually wants. -/
theorem toff_seq (env : VarEnv) (aenv : ArrEnv) (a b : Circ) (x y : Cost)
    (ha : a.costN? 0 env aenv = some x) (hb : b.costN? 0 env aenv = some y) :
    (((Circ.seq a b).costN? 0 env aenv).map (·.toff)) = some (x.toff + y.toff) := by
  rw [cost_seq env aenv _ _ _ _ ha hb]
  simp only [Option.map_some, Cost_add_def]

/-! ### The composition interface

A composite's Toffoli count only needs two things from each part: that its cost is DEFINED, and
what its Toffoli component is.  For the five Clifford/measurement stages the answer is "zero", and
naming their exact `Cost` folds would bury the statement.  `ToffFree` packages exactly what is
needed and nothing else. -/

/-- The part's cost is defined and contributes no Toffolis. -/
def ToffFree (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Prop :=
  ∃ x : Cost, c.costN? 0 env aenv = some x ∧ x.toff = 0

theorem toffFree_seq {env : VarEnv} {aenv : ArrEnv} {a b : Circ}
    (ha : ToffFree env aenv a) (hb : ToffFree env aenv b) : ToffFree env aenv (Circ.seq a b) := by
  obtain ⟨x, hx, hx0⟩ := ha
  obtain ⟨y, hy, hy0⟩ := hb
  exact ⟨x + y, cost_seq env aenv _ _ _ _ hx hy, by simp only [Cost_add_def, hx0, hy0]⟩

/-- A Toffoli-free prefix contributes nothing. -/
theorem toff_of_seq_free_left {env : VarEnv} {aenv : ArrEnv} {a b : Circ} {y : Cost}
    (ha : ToffFree env aenv a) (hb : b.costN? 0 env aenv = some y) :
    (((Circ.seq a b).costN? 0 env aenv).map (·.toff)) = some y.toff := by
  obtain ⟨x, hx, hx0⟩ := ha
  rw [toff_seq env aenv _ _ _ _ hx hb, hx0, Nat.zero_add]

/-- A Toffoli-free suffix likewise. -/
theorem toff_of_seq_free_right {env : VarEnv} {aenv : ArrEnv} {a b : Circ} {x : Cost}
    (ha : a.costN? 0 env aenv = some x) (hb : ToffFree env aenv b) :
    (((Circ.seq a b).costN? 0 env aenv).map (·.toff)) = some x.toff := by
  obtain ⟨y, hy, hy0⟩ := hb
  rw [toff_seq env aenv _ _ _ _ ha hy, hy0, Nat.add_zero]

/-- `toff = some 0` already implies the cost is DEFINED (a `none` cost maps to `none`), so this is
the cheap way into `ToffFree` from any theorem already proved in projection form. -/
theorem toffFree_of_toff_zero {env : VarEnv} {aenv : ArrEnv} {c : Circ}
    (h : ((c.costN? 0 env aenv).map (·.toff)) = some 0) : ToffFree env aenv c := by
  cases hc : c.costN? 0 env aenv with
  | none => rw [hc] at h; simp at h
  | some x => exact ⟨x, hc, by rw [hc] at h; simpa using h⟩

/-- A loop whose body is Toffoli-free at every index is Toffoli-free. -/
theorem toffFree_forRange (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr) (b : Circ)
    (hb : ∀ k, ToffFree ((v, lo.eval env aenv + k) :: env) aenv b) :
    ToffFree env aenv (Circ.forRange v lo hi b) := by
  refine ⟨_, cost_forRange_sum env aenv v lo hi b (fun k => (hb k).choose)
    (fun k => (hb k).choose_spec.1), ?_⟩
  rw [foldl_toff]
  have hmap : ((List.range (hi.eval env aenv - lo.eval env aenv)).map
      (fun k => ((hb k).choose).toff))
      = (List.range (hi.eval env aenv - lo.eval env aenv)).map (fun _ => 0) := by
    apply List.map_congr_left; intro k _; exact (hb k).choose_spec.2
  rw [hmap]
  have hs : ∀ l : List Nat, ((l.map (fun _ => (0 : Nat))).sum) = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih]
  rw [hs]

/-- The release is Toffoli-free, in the packaged form. -/
theorem relBody_toffFree (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr) :
    ToffFree env aenv (relBody kE addrBaseE ppBaseE) := by
  refine ⟨_, relBody_cost env aenv kE addrBaseE ppBaseE, ?_⟩
  have h := relBody_toff env aenv kE addrBaseE ppBaseE
  rw [relBody_cost env aenv kE addrBaseE ppBaseE] at h
  simpa using h

/-! ## §5. The masked phase flips are TOFFOLI-FREE, whatever the table

`maskedPhaseFlips`' body is an `ite` on TABLE DATA (`bitOf (Tbar[tOff+mL]) mH`), so how many gates
fire is not a closed form in the parameters — it is the popcount of the table.  What IS a closed
form, and what the paper actually claims ("Clifford, so Toffoli-free"), is that the Toffoli count is
zero regardless: the taken branch is `Circ.CZ = .ctrl _ (.Rz _ 0)` costing `crzCost 0 = {cliff := 3}`
and the other is `skip`.

This is why `cost_forRange_sum` takes an arbitrary `f : Nat → Cost` rather than a constant — the
per-cell cost genuinely varies, here with the DATA rather than the index. -/

/-- One cell: a CZ when the table bit is set, nothing otherwise.  Both Clifford. -/
theorem mpfInner_cost (env : VarEnv) (aenv : ArrEnv) (ppLowE ppHighE tOffE : GExpr) :
    (mpfInner ppLowE ppHighE tOffE).costN? 0 env aenv
      = some (if (GPred.testBit (.idx "Tbar" (.add tOffE (.var "mL")))
                    (.var "mH")).eval env aenv then ({ cliff := 3 } : Cost) else {}) := by
  unfold mpfInner
  simp only [Circ.costN?]
  split <;> rfl

/-- Every cell is Toffoli-free, whichever branch it takes. -/
theorem mpfInner_toff (env : VarEnv) (aenv : ArrEnv) (ppLowE ppHighE tOffE : GExpr) :
    (((mpfInner ppLowE ppHighE tOffE).costN? 0 env aenv).map (·.toff)) = some 0 := by
  rw [mpfInner_cost]
  split <;> rfl

/-- **★★★ THE MASKED PHASE FLIPS COST ZERO TOFFOLIS**, at every width and every table. -/
theorem mpfBody_toff (env : VarEnv) (aenv : ArrEnv) (kLE kHE ppLowE ppHighE tOffE : GExpr) :
    (((mpfBody kLE kHE ppLowE ppHighE tOffE).costN? 0 env aenv).map (·.toff)) = some 0 := by
  -- inner loop: per-cell cost varies with the table, so `cost_forRange_sum` with that `f`
  have hinner : ∀ (e : VarEnv),
      (Circ.forRange "mH" (.lit 0) (.pow (.lit 2) kHE) (mpfInner ppLowE ppHighE tOffE)).costN? 0 e aenv
        = some ((List.range ((GExpr.pow (.lit 2) kHE).eval e aenv
                             - (GExpr.lit 0).eval e aenv)).foldl
                  (fun acc j => acc + (if (GPred.testBit (.idx "Tbar" (.add tOffE (.var "mL")))
                        (.var "mH")).eval (("mH", (GExpr.lit 0).eval e aenv + j) :: e) aenv
                      then ({ cliff := 3 } : Cost) else {})) {}) := by
    intro e
    exact cost_forRange_sum e aenv "mH" (.lit 0) (.pow (.lit 2) kHE) (mpfInner ppLowE ppHighE tOffE) _
      (fun j => mpfInner_cost (("mH", (GExpr.lit 0).eval e aenv + j) :: e) aenv ppLowE ppHighE tOffE)
  -- both loops sum Toffoli-free cells, so the total Toffoli is 0
  have hzero : ∀ (l : List Nat) (g : Nat → Cost), (∀ j, (g j).toff = 0) →
      ((l.foldl (fun acc j => acc + g j) {} : Cost)).toff = 0 := by
    intro l g hg
    rw [foldl_toff]
    have : (l.map (fun j => (g j).toff)) = l.map (fun _ => 0) := by
      apply List.map_congr_left; intro j _; exact hg j
    rw [this]
    have hs : ∀ l' : List Nat, ((l'.map (fun _ => (0 : Nat))).sum) = 0 := by
      intro l'; induction l' with
      | nil => rfl
      | cons a l' ih => rw [List.map_cons, List.sum_cons, ih]
    rw [hs]
  unfold mpfBody
  rw [cost_forRange_sum env aenv "mL" (.lit 0) (.pow (.lit 2) kLE) _ _
        (fun j => hinner (("mL", (GExpr.lit 0).eval env aenv + j) :: env))]
  simp only [Option.map_some, Option.some.injEq]
  -- outer fold is Toffoli-free because every inner fold is
  exact hzero _ _ (fun j => hzero _ _ (fun _ => by split <;> rfl))

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost





#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.sum_pow_sub_one
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.ppInner_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.ppOuterBody_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.ppLoop_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.ppBody_toff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.relInnerBody_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.relInner_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.relOuter_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.relBody_toff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.mpfInner_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.mpfInner_toff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.mpfBody_toff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.ppBody_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.relBody_cost
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.toff_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.toffFree_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.toff_of_seq_free_left
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.toff_of_seq_free_right
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.relBody_toffFree

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.CircCostLoops

set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## §6. ★★★ THE COMPOSITE — `ge2021Unlookup`'s Toffoli count, ASSEMBLED from the leaves

Nothing here re-derives a gadget: the two power products contribute their proved counts, the five
Clifford/measurement stages contribute zero, and `toff_seq` adds them up.

⚠ The seven stage ASTs and the composite `unlkAt`, together with the `Circ.expand` anchor that
binds them to the frozen library, used to live HERE.  They moved to `Unlookup/Bodies.lean` on
2026-07-28, when a third column (`LookupAdd/Lowering.lean`, the measured-fragment refutation)
needed to name `unlkAt`: an AST is not a cost fact, and the fragment certificate must not import
the cost certificate to get one.  That is precisely the split `Bodies.lean` was created for. -/

theorem measStage_toffFree (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) :
    ToffFree env aenv (measStage WE posBaseE posStrideE segLenE segStrideE) :=
  ⟨_, cost_forRange_const env aenv "i" (.lit 0) WE _
        { cliff := 1, meas := 1 } (fun _ => rfl), by simp [costScale]⟩

theorem resetStage_toffFree (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) :
    ToffFree env aenv (resetStage WE posBaseE posStrideE segLenE segStrideE) :=
  ⟨_, cost_forRange_const env aenv "i" (.lit 0) WE _
        { cliff := 1 } (fun _ => rfl), by simp [costScale]⟩

theorem flipStage_toffFree (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE : GExpr) :
    ToffFree env aenv (flipStage WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE) :=
  toffFree_forRange env aenv "i" (.lit 0) WE _
    (fun k => toffFree_of_toff_zero (mpfBody_toff _ aenv _ _ _ _ _))

/-- **★★★ THE COMPOSITE COUNT.**  `ge2021Unlookup` costs exactly its two power products'
Toffolis; every other stage contributes none. -/
theorem unlkAt_toff (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr) :
    (((unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE).costN?
        0 env aenv).map (·.toff))
      = some ((2 ^ ((kLE wE).eval env aenv) - (kLE wE).eval env aenv - 1)
            + (2 ^ ((kHE wE).eval env aenv) - (kHE wE).eval env aenv - 1)) := by
  obtain ⟨m, hm, hm0⟩ := measStage_toffFree env aenv WE posBaseE posStrideE segLenE segStrideE
  obtain ⟨f, hf, hf0⟩ :=
    flipStage_toffFree env aenv WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE
  obtain ⟨r1, hr1, hr10⟩ := relBody_toffFree env aenv (kLE wE) addrBaseE ppLowE
  obtain ⟨r2, hr2, hr20⟩ := relBody_toffFree env aenv (kHE wE) (hiAddrE wE addrBaseE) ppHighE
  obtain ⟨z, hz, hz0⟩ := resetStage_toffFree env aenv WE posBaseE posStrideE segLenE segStrideE
  obtain ⟨P1, hp1⟩ : ∃ P : Cost, (ppBody (kLE wE) addrBaseE ppLowE).costN? 0 env aenv = some P :=
    ⟨_, ppBody_cost env aenv (kLE wE) addrBaseE ppLowE⟩
  obtain ⟨P2, hp2⟩ : ∃ P : Cost,
      (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).costN? 0 env aenv = some P :=
    ⟨_, ppBody_cost env aenv (kHE wE) (hiAddrE wE addrBaseE) ppHighE⟩
  have e1 : P1.toff = 2 ^ ((kLE wE).eval env aenv) - (kLE wE).eval env aenv - 1 := by
    have h := ppBody_toff env aenv (kLE wE) addrBaseE ppLowE
    rw [hp1] at h; simpa using h
  have e2 : P2.toff = 2 ^ ((kHE wE).eval env aenv) - (kHE wE).eval env aenv - 1 := by
    have h := ppBody_toff env aenv (kHE wE) (hiAddrE wE addrBaseE) ppHighE
    rw [hp2] at h; simpa using h
  show (((Circ.seq _ _).costN? 0 env aenv).map (·.toff)) = _
  rw [cost_seq env aenv _ _ _ _ hm
        (cost_seq env aenv _ _ _ _ hp1
          (cost_seq env aenv _ _ _ _ hp2
            (cost_seq env aenv _ _ _ _ hf
              (cost_seq env aenv _ _ _ _ hr1
                (cost_seq env aenv _ _ _ _ hr2 hz)))))]
  simp only [Option.map_some, Cost_add_def, Option.some.injEq]
  omega

/-- **★★★ THE REPO'S OWN `phaseupToff` FORMULA, PROVED** — previously a `#guard` at EIGHT tuples
(`GE2021Paper.lean:617-623`), now a theorem at every `w`, on the shipped program. -/
theorem unlkAt_toff_eq_phaseupToff (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr) (w : Nat)
    (hw : wE.eval env aenv = w) :
    (((unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE).costN?
        0 env aenv).map (·.toff))
      = some (FormalRV.Shor.Program.GE2021Paper.phaseupToff w) := by
  rw [unlkAt_toff]
  have hL : (kLE wE).eval env aenv = w / 2 := by
    show wE.eval env aenv / 2 = w / 2
    rw [hw]
  have hH : (kHE wE).eval env aenv = w - w / 2 := by
    show wE.eval env aenv - wE.eval env aenv / 2 = w - w / 2
    rw [hw]
  rw [hL, hH]
  rfl

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.flipStage_toffFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.unlkAt_toff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.measStage_toffFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.resetStage_toffFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.toffFree_of_toff_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.toffFree_forRange
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupCost.unlkAt_toff_eq_phaseupToff
