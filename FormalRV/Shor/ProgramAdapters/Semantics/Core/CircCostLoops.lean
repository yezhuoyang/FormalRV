/-
  FormalRV.Shor.ProgramAdapters.CircCostLoops
  ───────────────────────────────────────────
  SHARED INFRASTRUCTURE FOR THE **COST** RELATION — the `Circ` loop algebra, and nothing else.

  ## Which obligation this discharges

  NONE.  Cost is deliberately NOT a `Contract` obligation: `REFACTOR_PLAN_SPEC_DRIVEN.md` Part B2
  requires "cost stays a separate cost-model-parameterized relation — never a contract field".
  This module is the algebra a cost column needs (fold rules for `forRange` / `forRangeH` /
  `forRangeDown` / `seq`), lifted out of `GE2021RunwayCertificate` where it was tangled with the
  runway's functional, layout and witness columns.

  ## What this module DELIBERATELY does not import

  * `FormalRV.Contract.*` — no obligation vocabulary reaches the cost column, so a resource proof
    cannot accidentally depend on a correctness proof.
  * any semantics (`FormalRV.Arithmetic.Correctness`, `Contract.Instances.CircIR` / `EGateIR`) —
    a gate COUNT does not depend on what the gates DO.
  * any paper or gadget module (`GE2021Paper`, `GidneyPrograms`, `Equiv`, `CircGateBridge`) —
    nothing here is GE2021-specific; every lemma is about an arbitrary `Circ` body with a
    constant-cost body.

  Its entire mathematical import is `FormalRV.Shor.Program.GateLang` (where `Cost`, `Circ.cost?`
  and `Circ.costN?` live) plus `Mathlib.Tactic.Ring` for the five-field `Cost` arithmetic.

  Every theorem below moved VERBATIM out of `GE2021RunwayCertificate` §5.
-/
import FormalRV.Shor.Program.GateLang
import Mathlib.Tactic.Ring
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircCostLoops

open FormalRV.Shor.Program.GateLang

set_option autoImplicit false

/-- `n` copies of a cost vector. -/
def costScale (n : Nat) (C : Cost) : Cost :=
  { t := n * C.t, toff := n * C.toff, cliff := n * C.cliff, rot := n * C.rot, meas := n * C.meas }

theorem Cost_add_def (a b : Cost) :
    a + b = { t := a.t + b.t, toff := a.toff + b.toff, cliff := a.cliff + b.cliff
            , rot := a.rot + b.rot, meas := a.meas + b.meas } := rfl

theorem foldl_add_const (C : Cost) :
    ∀ (ks : List Nat) (c0 : Cost),
      ks.foldl (fun acc (_ : Nat) => acc + C) c0
        = { t := c0.t + ks.length * C.t, toff := c0.toff + ks.length * C.toff
          , cliff := c0.cliff + ks.length * C.cliff, rot := c0.rot + ks.length * C.rot
          , meas := c0.meas + ks.length * C.meas } := by
  intro ks
  induction ks with
  | nil => intro c0; simp
  | cons k ks ih =>
      intro c0
      rw [List.foldl_cons, ih]
      simp only [Cost_add_def, List.length_cons, Cost.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem foldl_optCost (g : Nat → Option Cost) (C : Cost) (hg : ∀ k, g k = some C) :
    ∀ (ks : List Nat) (c0 : Cost),
      ks.foldl (fun acc k => match acc, g k with
                             | some x, some y => some (x + y)
                             | _, _ => none) (some c0)
        = some (ks.foldl (fun acc (_ : Nat) => acc + C) c0) := by
  intro ks
  induction ks with
  | nil => intro c0; rfl
  | cons k ks ih => intro c0; simp only [List.foldl_cons, hg k]; exact ih _

/-! ### The INDEX-DEPENDENT rules

The `_const` rules below cover a body whose cost does not read the loop variable.  That is not the
general case and it is not even the common one: `powerProduct`'s inner bound is `pow n2 (v "i")`
(GidneyPrograms.lean), so its body cost genuinely varies with the index, and a unary-iteration
QROM's arms differ by depth.

Nothing about that is hard — `costN?`'s loop arm is a `foldl` accumulating `Option Cost` over
`List.range`, so an index-dependent body just sums instead of scaling.  These are the same two
lemmas as `foldl_optCost` / `cost_forRange_const` with `C : Cost` replaced by `f : Nat → Cost`. -/

/-- The fold, with an index-DEPENDENT body cost.  `foldl_optCost` is the special case `f = fun _ => C`. -/
theorem foldl_optCost_sum (g : Nat → Option Cost) (f : Nat → Cost) (hg : ∀ k, g k = some (f k)) :
    ∀ (ks : List Nat) (c0 : Cost),
      ks.foldl (fun acc k => match acc, g k with
                             | some x, some y => some (x + y)
                             | _, _ => none) (some c0)
        = some (ks.foldl (fun acc k => acc + f k) c0) := by
  intro ks
  induction ks with
  | nil => intro c0; rfl
  | cons k ks ih => intro c0; simp only [List.foldl_cons, hg k]; exact ih _

/-- **Cost of an accumulate loop whose body cost DEPENDS on the index.**  The general form: the
loop's cost is the fold of the body's costs over the trip range. -/
theorem cost_forRange_sum (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (f : Nat → Cost)
    (hb : ∀ k, b.costN? 0 ((v, lo.eval env aenv + k) :: env) aenv = some (f k)) :
    (Circ.forRange v lo hi b).costN? 0 env aenv
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
                (fun acc k => acc + f k) {}) := by
  show (List.range _).foldl _ (some ({} : Cost)) = _
  exact foldl_optCost_sum (fun k => b.costN? 0 ((v, lo.eval env aenv + k) :: env) aenv) f hb
          (List.range (hi.eval env aenv - lo.eval env aenv)) {}

theorem cost_forRangeH_sum (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (f : Nat → Cost)
    (hb : ∀ k, b.costN? 0 ((v, lo.eval env aenv + k) :: env) aenv = some (f k)) :
    (Circ.forRangeH v lo hi b).costN? 0 env aenv
      = some ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
                (fun acc k => acc + f k) {}) :=
  cost_forRange_sum env aenv v lo hi b f hb

theorem cost_forRangeDown_sum (env : VarEnv) (aenv : ArrEnv) (v : String) (hi : GExpr)
    (b : Circ) (f : Nat → Cost)
    (hb : ∀ k, b.costN? 0 ((v, k) :: env) aenv = some (f k)) :
    (Circ.forRangeDown v hi b).costN? 0 env aenv
      = some (((List.range (hi.eval env aenv)).reverse).foldl (fun acc k => acc + f k) {}) := by
  show ((List.range _).reverse).foldl _ (some ({} : Cost)) = _
  exact foldl_optCost_sum (fun k => b.costN? 0 ((v, k) :: env) aenv) f hb
          ((List.range (hi.eval env aenv)).reverse) {}

/-- The Toffoli component of a summed loop, which is what the paper's counts are about. -/
theorem foldl_toff (f : Nat → Cost) :
    ∀ (ks : List Nat) (c0 : Cost),
      (ks.foldl (fun acc k => acc + f k) c0).toff = c0.toff + (ks.map (fun k => (f k).toff)).sum := by
  intro ks
  induction ks with
  | nil => intro c0; simp
  | cons k ks ih =>
      intro c0
      rw [List.foldl_cons, ih]
      simp only [Cost_add_def, List.map_cons, List.sum_cons]
      omega

/-- **Cost of an accumulate loop whose body has a CONSTANT cost.**  The shape every Cuccaro chain
has: the body's cost does not read the environment at all (index expressions do not affect the
gate class), so the loop's cost is the body's, scaled by the trip count. -/
theorem cost_forRange_const (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (C : Cost)
    (hb : ∀ k, b.costN? 0 ((v, lo.eval env aenv + k) :: env) aenv = some C) :
    (Circ.forRange v lo hi b).costN? 0 env aenv
      = some (costScale (hi.eval env aenv - lo.eval env aenv) C) := by
  show (List.range _).foldl _ (some ({} : Cost)) = _
  have h := foldl_optCost (fun k => b.costN? 0 ((v, lo.eval env aenv + k) :: env) aenv) C hb
              (List.range (hi.eval env aenv - lo.eval env aenv)) {}
  rw [foldl_add_const] at h
  refine h.trans ?_
  simp [costScale]

theorem cost_forRangeH_const (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (C : Cost)
    (hb : ∀ k, b.costN? 0 ((v, lo.eval env aenv + k) :: env) aenv = some C) :
    (Circ.forRangeH v lo hi b).costN? 0 env aenv
      = some (costScale (hi.eval env aenv - lo.eval env aenv) C) :=
  cost_forRange_const env aenv v lo hi b C hb

theorem cost_forRangeDown_const (env : VarEnv) (aenv : ArrEnv) (v : String) (hi : GExpr)
    (b : Circ) (C : Cost) (hb : ∀ k, b.costN? 0 ((v, k) :: env) aenv = some C) :
    (Circ.forRangeDown v hi b).costN? 0 env aenv
      = some (costScale (hi.eval env aenv) C) := by
  show ((List.range _).reverse).foldl _ (some ({} : Cost)) = _
  have h := foldl_optCost (fun k => b.costN? 0 ((v, k) :: env) aenv) C hb
              ((List.range (hi.eval env aenv)).reverse) {}
  rw [foldl_add_const] at h
  refine h.trans ?_
  simp [costScale]

/-- **★ The TOFFOLI count of a loop whose body's Toffoli count is constant — even when its FULL
cost vector is not.**

This is the rule the GE2021 window fold actually needs, and `cost_forRange_const` is not: measured
this session, the runway lookup-add's Clifford count VARIES with the window index (135 vs 136 at
`w=3, W=6, bits=6, gSep=2, pieceLen=3`), because `maskedPhaseFlips` branches on table data at a
per-window offset `tOff = (m·numWin + k)·tSize`.  Its Toffoli count does not vary — the masked
flips are Clifford — and the Toffoli count is what the papers' headline number is.

So the body cost is supplied index-dependently (`f`), and constancy is demanded of the PROJECTION
only.  Strictly weaker hypothesis, and the one a caller can actually discharge. -/
theorem toff_forRange_const (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (f : Nat → Cost) (T : Nat)
    (hb : ∀ k, b.costN? 0 ((v, lo.eval env aenv + k) :: env) aenv = some (f k))
    (hT : ∀ k, (f k).toff = T) :
    (((Circ.forRange v lo hi b).costN? 0 env aenv).map (·.toff))
      = some ((hi.eval env aenv - lo.eval env aenv) * T) := by
  rw [cost_forRange_sum env aenv v lo hi b f hb, Option.map_some, foldl_toff]
  have hsum : ∀ l : List Nat, (l.map (fun k => (f k).toff)).sum = l.length * T := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih, hT, List.length_cons]; ring
  rw [hsum, List.length_range]
  simp

theorem cost_seq (env : VarEnv) (aenv : ArrEnv) (a b : Circ) (x y : Cost)
    (ha : a.costN? 0 env aenv = some x) (hb : b.costN? 0 env aenv = some y) :
    (Circ.seq a b).costN? 0 env aenv = some (x + y) := by
  show (match a.costN? 0 env aenv, b.costN? 0 env aenv with
        | some x, some y => some (x + y) | _, _ => none) = _
  rw [ha, hb]

end FormalRV.Shor.ProgramAdapters.CircCostLoops

#verify_clean FormalRV.Shor.ProgramAdapters.CircCostLoops.Cost_add_def
#verify_clean FormalRV.Shor.ProgramAdapters.CircCostLoops.foldl_add_const
#verify_clean FormalRV.Shor.ProgramAdapters.CircCostLoops.foldl_optCost
#verify_clean FormalRV.Shor.ProgramAdapters.CircCostLoops.cost_forRange_const
#verify_clean FormalRV.Shor.ProgramAdapters.CircCostLoops.toff_forRange_const
#verify_clean FormalRV.Shor.ProgramAdapters.CircCostLoops.cost_forRangeH_const
#verify_clean FormalRV.Shor.ProgramAdapters.CircCostLoops.cost_forRangeDown_const
#verify_clean FormalRV.Shor.ProgramAdapters.CircCostLoops.cost_seq
