import FormalRV.QParamSpec.Norm
import FormalRV.QParamSpec.Programs
import FormalRV.QParamSpec.Core.Ledger

/-!
# Cost algebra of `Circ` programs

This module proves the general cost lemmas of the spec layer: `Cost` arithmetic (`cost_add_eq`,
`cost_add_comm`), invariance of cost under `Circ.reverse` on the fragment an uncompute lives in
(`cost_reverse`), the loop folds (`cost_seq`, `cost_unrollAsc_sum`, `cost_downFrom_sum`,
`cost_unrollDown_sum`), the bitmask cell `popcN` with `sum_bitmask`, and the descent from a call to
a `forRange` to its leaves (`cost_call_forRange_sum`, `cost_call_forRange_const`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisCostAlgebra

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)

/-! #### §13.1 `Cost` arithmetic -/

theorem cost_add_eq (a b : Cost) :
    a + b = { t := a.t + b.t, toff := a.toff + b.toff, cliff := a.cliff + b.cliff,
              rot := a.rot + b.rot, meas := a.meas + b.meas } := rfl

theorem cost_add_comm (a b : Cost) : a + b = b + a := by
  cases a; cases b
  simp only [cost_add_eq, Cost.mk.injEq]
  omega

/-! #### §13.2 Cost is invariant under `Circ.reverse`

An uncompute reaches `Circ.cost?` as a reversed term. `reverse` swaps the operands of `seq`, so the
invariance follows from commutativity of `+` on `Cost`. It is proved on the fragment `cRev`. -/

/-- The fragment `reverse` acts on by leaf-identity and `seq`-swap (mirrors §11's `revOK`). -/
def cRev : Circ → Bool
  | .skip | .X _ | .CX _ _ | .CCX _ _ _ | .H _ | .Rz _ _ | .measure _ _ => true
  | .seq a b => cRev a && cRev b
  | _ => false

theorem cost_reverse (env : VarEnv) (aenv : ArrEnv) : ∀ (c : Circ) (n : Nat), cRev c = true →
    (c.reverse).costN? n env aenv = c.costN? n env aenv := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ => intro _ _; rfl
  | seq a b iha ihb =>
      intro n h
      simp only [cRev, Bool.and_eq_true] at h
      show (match (b.reverse).costN? n env aenv, (a.reverse).costN? n env aenv with
            | some x, some y => some (x + y) | _, _ => none)
          = (match a.costN? n env aenv, b.costN? n env aenv with
            | some x, some y => some (x + y) | _, _ => none)
      rw [iha n h.1, ihb n h.2]
      cases hA : a.costN? n env aenv <;> cases hB : b.costN? n env aenv <;>
        simp [cost_add_comm]
  | prim _ _ | call _ _ _ | cif _ _ _ | ctrl _ _ _ | embed _ _ _ | ite _ _ _ _ _
  | forRange _ _ _ _ _ | forRangeH _ _ _ _ _ | forRangeDown _ _ _ _ | cifPar _ _ _ _ _ _ =>
      intro _ h; simp [cRev] at h

/-- The `cRev` structural column as an instance of the one traversal (carrier `Unit`: a
    property, no value) — see `FormalRV/QParamSpec/Core/Ledger.lean`. -/
def cRevLedger : FormalRV.QParamSpec.Core.Ledger Unit :=
  FormalRV.QParamSpec.Core.Ledger.ofProp (fun c => cRev c = true) rfl
    (fun ha hb => by simp only [cRev, Bool.and_eq_true]; exact ⟨ha, hb⟩)

theorem cRev_unrollAsc {g : Nat → Circ} (hg : ∀ k, cRev (g k) = true) :
    ∀ n, cRev (FormalRV.QParam.unrollAsc g n) = true :=
  fun n => cRevLedger.unrollAsc (fun _ => ()) (fun _ => ()) rfl (fun _ => rfl) n
    (fun k _ => hg k)

/-! #### §13.3 The and chain's cost: `n − 2` Toffoli, at abstract `n` -/

/-- Cost is additive along `seq`. -/
theorem cost_seq {a b : Circ} {n : Nat} {env : VarEnv} {aenv : ArrEnv} {x y : Cost}
    (ha : a.costN? n env aenv = some x) (hb : b.costN? n env aenv = some y) :
    (a ⨾ b).costN? n env aenv = some (x + y) := by
  show (match a.costN? n env aenv, b.costN? n env aenv with
        | some u, some v => some (u + v) | _, _ => none) = _
  rw [ha, hb]

/-- The cost as an instance of the generic `Ledger` (`FormalRV/QParamSpec/Core/Ledger.lean`), with
carrier `Cost`, unit `{}` and composition `+`. The `unrollAsc` rules below are its loop rule. -/
def costLedger (n : Nat) (env : VarEnv) (aenv : ArrEnv) : FormalRV.QParamSpec.Core.Ledger Cost where
  P := fun c x => c.costN? n env aenv = some x
  one := {}
  mul := (· + ·)
  skip := rfl
  seq := fun ha hb => cost_seq ha hb
  one_mul := cost_zero_add

/-- The cost of a loop of `m` cells whose cost depends on the trip index: the componentwise sum of
the costs of the trips.

`cost_unrollAsc_const` below is the case of one cost for every trip. A carry-tree round of Draper's
adder (`⌊n/2ⁱ⌋` Toffolis at round `i`) and the loops `gLoop2` and `gUnloop2` of `Gidney2025` need
the general form. -/
theorem cost_unrollAsc_sum (env : VarEnv) (aenv : ArrEnv) (n : Nat) (x : Nat → Cost)
    {g : Nat → Circ} (hg : ∀ k, (g k).costN? n env aenv = some (x k)) :
    ∀ m, (FormalRV.QParam.unrollAsc g m).costN? n env aenv
      = some { t     := ∑ k ∈ Finset.range m, (x k).t
             , toff  := ∑ k ∈ Finset.range m, (x k).toff
             , cliff := ∑ k ∈ Finset.range m, (x k).cliff
             , rot   := ∑ k ∈ Finset.range m, (x k).rot
             , meas  := ∑ k ∈ Finset.range m, (x k).meas } :=
  fun m => (costLedger n env aenv).unrollAsc x
    (fun m => { t     := ∑ k ∈ Finset.range m, (x k).t
              , toff  := ∑ k ∈ Finset.range m, (x k).toff
              , cliff := ∑ k ∈ Finset.range m, (x k).cliff
              , rot   := ∑ k ∈ Finset.range m, (x k).rot
              , meas  := ∑ k ∈ Finset.range m, (x k).meas })
    (by
      show ({ t     := ∑ k ∈ Finset.range 0, (x k).t
            , toff  := ∑ k ∈ Finset.range 0, (x k).toff
            , cliff := ∑ k ∈ Finset.range 0, (x k).cliff
            , rot   := ∑ k ∈ Finset.range 0, (x k).rot
            , meas  := ∑ k ∈ Finset.range 0, (x k).meas } : Cost) = {}
      simp)
    (fun m => by
      show ({ t     := ∑ k ∈ Finset.range (m+1), (x k).t
            , toff  := ∑ k ∈ Finset.range (m+1), (x k).toff
            , cliff := ∑ k ∈ Finset.range (m+1), (x k).cliff
            , rot   := ∑ k ∈ Finset.range (m+1), (x k).rot
            , meas  := ∑ k ∈ Finset.range (m+1), (x k).meas } : Cost)
        = { t     := ∑ k ∈ Finset.range m, (x k).t
          , toff  := ∑ k ∈ Finset.range m, (x k).toff
          , cliff := ∑ k ∈ Finset.range m, (x k).cliff
          , rot   := ∑ k ∈ Finset.range m, (x k).rot
          , meas  := ∑ k ∈ Finset.range m, (x k).meas } + x m
      simp [cost_add_eq, Finset.sum_range_succ])
    m (fun k _ => hg k)

/-- The cost of an unrolled loop whose every cell costs the same — the `unrollAsc` form, which
    is what `elabAt` produces (going through the raw `List.range` fold is unnecessary).

    It is the constant instance of `cost_unrollAsc_sum`, so there is one loop induction on this
    rail. -/
theorem cost_unrollAsc_const (env : VarEnv) (aenv : ArrEnv) (n : Nat) (c : Cost)
    {g : Nat → Circ} (hg : ∀ k, (g k).costN? n env aenv = some c) :
    ∀ m, (FormalRV.QParam.unrollAsc g m).costN? n env aenv
      = some { t := m * c.t, toff := m * c.toff, cliff := m * c.cliff, rot := m * c.rot,
               meas := m * c.meas } := by
  intro m
  rw [cost_unrollAsc_sum env aenv n (fun _ => c) hg m]
  simp [Finset.sum_const, Finset.card_range]

/-- **The cost of an unrolled loop whose first cell differs from the rest.**  `elabAt` produces
    `unrollAsc`, whose cell `0` is the innermost, so the head is the `i = 0` cell.  ∀ trip count. -/
theorem cost_unrollAsc_head_rest (env : VarEnv) (aenv : ArrEnv) (nc : Nat) (c0 c : Cost)
    {g : Nat → Circ}
    (h0 : (g 0).costN? nc env aenv = some c0)
    (hs : ∀ k, (g (k+1)).costN? nc env aenv = some c) :
    ∀ m, (FormalRV.QParam.unrollAsc g (m+1)).costN? nc env aenv
      = some { t := c0.t + m * c.t, toff := c0.toff + m * c.toff, cliff := c0.cliff + m * c.cliff,
               rot := c0.rot + m * c.rot, meas := c0.meas + m * c.meas } :=
  fun m => (costLedger nc env aenv).unrollAsc_head_rest c0 (fun _ => c)
    (fun m => { t := c0.t + m * c.t, toff := c0.toff + m * c.toff,
                cliff := c0.cliff + m * c.cliff, rot := c0.rot + m * c.rot,
                meas := c0.meas + m * c.meas })
    (by
      show ({ t := c0.t + 0 * c.t, toff := c0.toff + 0 * c.toff, cliff := c0.cliff + 0 * c.cliff,
              rot := c0.rot + 0 * c.rot, meas := c0.meas + 0 * c.meas } : Cost) = c0
      cases c0; simp)
    (fun m => by
      show ({ t := c0.t + (m+1) * c.t, toff := c0.toff + (m+1) * c.toff,
              cliff := c0.cliff + (m+1) * c.cliff, rot := c0.rot + (m+1) * c.rot,
              meas := c0.meas + (m+1) * c.meas } : Cost)
        = { t := c0.t + m * c.t, toff := c0.toff + m * c.toff, cliff := c0.cliff + m * c.cliff,
            rot := c0.rot + m * c.rot, meas := c0.meas + m * c.meas } + c
      cases c0; cases c
      simp [cost_add_eq, Nat.succ_mul]
      omega)
    m h0 (fun k _ => hs k)

/-! #### §13.2a′ The descending loop

`elabAt` sends `forRangeDown` to `FormalRV.QParam.unrollDown`, whose peel rule changes the seed and
not the tail: `unrollDown g (m+1) = downFrom g (skip ⨾ g m) m` (`downFrom_succ` in
`FormalRV/QParam/Elab.lean`). The induction of `Ledger.unrollAsc` keeps the accumulator fixed and
appends at the end, so it does not apply here.

The induction below generalises the seed. It is stated over `downFrom` at an arbitrary seed, and
`unrollDown` is the instance `seed := skip`.

The result is the same sum as for the ascending loop, because `Cost` addition is commutative and the
descending fold visits the same cells in the other order. -/

/-- **A descending fold from an explicit seed prices as the seed plus the cell sum.**
    The seed is universally quantified inside the induction — `downFrom_succ` moves it, so an
    induction that fixed it could not take the step. -/
theorem cost_downFrom_sum (env : VarEnv) (aenv : ArrEnv) (n : Nat) (x : Nat → Cost)
    {g : Nat → Circ} (hg : ∀ k, (g k).costN? n env aenv = some (x k)) :
    ∀ (m : Nat) (seed : Circ) (s : Cost), seed.costN? n env aenv = some s →
      (FormalRV.QParam.downFrom g seed m).costN? n env aenv
        = some { t     := s.t     + ∑ k ∈ Finset.range m, (x k).t
               , toff  := s.toff  + ∑ k ∈ Finset.range m, (x k).toff
               , cliff := s.cliff + ∑ k ∈ Finset.range m, (x k).cliff
               , rot   := s.rot   + ∑ k ∈ Finset.range m, (x k).rot
               , meas  := s.meas  + ∑ k ∈ Finset.range m, (x k).meas } := by
  intro m
  induction m with
  | zero =>
      intro seed s hs
      rw [show FormalRV.QParam.downFrom g seed 0 = seed from rfl, hs]
      simp
  | succ p ih =>
      intro seed s hs
      rw [FormalRV.QParam.downFrom_succ,
          ih (seed ⨾ g p) (s + x p) (cost_seq hs (hg p))]
      simp only [Option.some_inj, cost_add_eq, Cost.mk.injEq, Finset.sum_range_succ]
      and_intros <;> omega

/-- **The descending loop rule** — `cost_downFrom_sum` at `seed := skip`.
    `Circ.skip` costs `{}` at every control depth (`Circ.costN?` in
    `FormalRV/QParam/GateLang/CostAndInstantiation.lean`), which is what makes the seed term vanish
    and the answer coincide with `cost_unrollAsc_sum`'s. -/
theorem cost_unrollDown_sum (env : VarEnv) (aenv : ArrEnv) (n : Nat) (x : Nat → Cost)
    {g : Nat → Circ} (hg : ∀ k, (g k).costN? n env aenv = some (x k)) :
    ∀ m, (FormalRV.QParam.unrollDown g m).costN? n env aenv
      = some { t     := ∑ k ∈ Finset.range m, (x k).t
             , toff  := ∑ k ∈ Finset.range m, (x k).toff
             , cliff := ∑ k ∈ Finset.range m, (x k).cliff
             , rot   := ∑ k ∈ Finset.range m, (x k).rot
             , meas  := ∑ k ∈ Finset.range m, (x k).meas } := by
  intro m
  have h := cost_downFrom_sum env aenv n x hg m Circ.skip {} rfl
  simpa [FormalRV.QParam.unrollDown] using h

/-- Check of the descending loop. With a cell that costs `k` Cliffords on trip `k`, three trips cost
`0 + 1 + 2 = 3`, the same total as the ascending loop. The two circuits are not equal. -/
example (env : VarEnv) (aenv : ArrEnv) :
    (FormalRV.QParam.unrollDown
      (fun k => FormalRV.QParam.unrollAsc (fun _ => Circ.X (.lit 0)) k) 3).costN? 0 env aenv
      = some { cliff := 3 } := by
  rw [cost_unrollDown_sum env aenv 0 (fun k => { cliff := k })
    (fun k => by
      simpa using cost_unrollAsc_const env aenv 0 ({ cliff := 1 } : Cost) (fun _ => rfl) k)]
  simp [Finset.sum_range_succ]

/-! #### §13.2b The bitmask cell — `popc`, and no third induction

14 of the 115 `FormalRV/Arithmetic/` gadgets are a loop whose cell is a bit test on a constant
(`maPrepMasked`: `if (N >> k) % 2 = 1: CX(flag, 3*k)`).  `elabAt` decides that `if` at elaboration
time (`elab_ite_true`/`elab_ite_false`), so cell `k` is either the body or `skip` — a varying cell,
which is exactly what `cost_unrollAsc_sum` above already walks.

Nothing below is a loop rule. This is the arithmetic identity that turns `cost_unrollAsc_sum`'s
componentwise answer at a bitmask cell into the `popc(n, x)` the `.prog` declares. -/

/-- the `.prog`'s `popc(n, x) = Σ b < n . bit(x, b)`, at the Nat level. -/
def popcN (C n : Nat) : Nat := ∑ k ∈ Finset.range n, (if Nat.testBit C k then 1 else 0)

theorem popcN_succ (C j : Nat) :
    popcN C (j + 1) = popcN C j + (if Nat.testBit C j then 1 else 0) :=
  Finset.sum_range_succ _ _

/-- `popcN` as a `List` sum — the shape `evalF_sum_nat` hands back. -/
theorem popcN_eq_list_sum (C : Nat) : ∀ n : Nat,
    popcN C n = ((List.range n).map (fun j => if C.testBit j then 1 else 0)).sum := by
  intro n
  induction n with
  | zero => simp [popcN]
  | succ t ih => rw [popcN_succ, ih, List.range_succ]; simp

/-- **The bridge.**  A bitmask cell's componentwise partial sum is `popcN * cellCost`.
    Stated per-component because `Cost` has five independent fields and `cost_unrollAsc_sum`
    answers componentwise, so each of the five keys lands on this one lemma. -/
theorem sum_bitmask (C : Nat) (w : Nat) :
    ∀ m, (∑ k ∈ Finset.range m, (if Nat.testBit C k then w else 0)) = popcN C m * w := by
  intro m
  induction m with
  | zero => simp [popcN]
  | succ j ih =>
      rw [Finset.sum_range_succ, ih, popcN_succ, Nat.add_mul]
      by_cases hb : Nat.testBit C j
      · rw [ite_eq_left hb, ite_eq_left hb, Nat.one_mul]
      · rw [ite_eq_right hb, ite_eq_right hb, Nat.zero_mul]

/-- Anti-vacuity: the bridge really counts bits — `5 = 0b101` over 3 bits is 2, not 3 and not
    0 — and it saturates past the top set bit rather than growing with the trip count. -/
example : popcN 5 3 = 2 := by decide
example : popcN 5 4 = 2 := by decide
example : popcN 0 8 = 0 := by decide

/-- And the constant rule genuinely does not apply: at `C = 5` cell 0 costs `w` and cell 1
    costs `0`, so `cost_unrollAsc_const`'s hypothesis `∀ k, … = some c` is unsatisfiable here. -/
example (w : Nat) (hw : w ≠ 0) :
    (if Nat.testBit 5 0 then w else 0) ≠ (if Nat.testBit 5 1 then w else 0) := by
  rw [show Nat.testBit 5 0 = true from by decide, show Nat.testBit 5 1 = false from by decide]
  simpa using hw

/-! #### §13.3a The cost of a call to a gadget whose body is one `for` loop

`cost_call_forRange_sum` combines `elab_call_idM`, `elab_forRange` and `cost_unrollAsc_sum`. The
caller supplies `hbody`, the body after parameter substitution, and `hcell`, the cost of each
cell. -/

/-- The cost of a call to a gadget whose body is one `for` loop is the sum of the costs of its
cells.

`hbody` gives the body after parameter substitution, the term that `elab_call_idM` returns. It is
`rfl` at a literal gadget, and so is `hrev`. The trip count is `hi.eval - lo.eval` with truncated
subtraction, as `elab_forRange` produces it. -/
theorem cost_call_forRange_sum {genv : GadgetEnv} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    {name : String} {d : GadgetDef} (hfind : GadgetEnv.find genv name = some d)
    (args : List GExpr) {m : MapExpr} (hm : m.isId = true)
    (hrev : FormalRV.Shor.Program.GateLang.isRev name = false)
    {v : String} {lo hi : GExpr} {cell : Circ}
    (hbody : d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange v lo hi cell)
    (x : Nat → Cost)
    (hcell : ∀ k, (elabAt genv aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
      = some (x k)) :
    (elabAt genv aenv (f + 2) eenv (Circ.call name args m)).costN? 0 lenv aenv
      = some { t     := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).t
             , toff  := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).toff
             , cliff := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).cliff
             , rot   := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).rot
             , meas  := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv),
               (x k).meas } := by
  show (elabAt genv aenv (f + 1 + 1) eenv (Circ.call name args m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 1) eenv hfind args hm hrev, hbody,
      FormalRV.QParam.elab_forRange genv aenv f eenv v lo hi cell]
  exact cost_unrollAsc_sum lenv aenv 0 x hcell _

/-- `cost_call_forRange_sum` for cells of equal cost. `hn` names the trip count. -/
theorem cost_call_forRange_const {genv : GadgetEnv} {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    {name : String} {d : GadgetDef} (hfind : GadgetEnv.find genv name = some d)
    (args : List GExpr) {m : MapExpr} (hm : m.isId = true)
    (hrev : FormalRV.Shor.Program.GateLang.isRev name = false)
    {v : String} {lo hi : GExpr} {cell : Circ}
    (hbody : d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange v lo hi cell)
    (c : Cost) (nv : Nat) (hn : hi.eval eenv aenv - lo.eval eenv aenv = nv)
    (hcell : ∀ k, (elabAt genv aenv f ((v, lo.eval eenv aenv + k) :: eenv) cell).costN? 0 lenv aenv
      = some c) :
    (elabAt genv aenv (f + 2) eenv (Circ.call name args m)).costN? 0 lenv aenv
      = some { t := nv * c.t, toff := nv * c.toff, cliff := nv * c.cliff, rot := nv * c.rot,
               meas := nv * c.meas } := by
  rw [cost_call_forRange_sum eenv lenv f hfind args hm hrev hbody (fun _ => c) hcell, hn]
  simp [Finset.sum_const, Finset.card_range]

end FormalRV.QParamSpec.BasisCostAlgebra
