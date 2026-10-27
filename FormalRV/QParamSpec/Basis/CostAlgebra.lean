/-
  FormalRV.QParamSpec.BasisCostAlgebra
  ────────────────────────────────────
  **THE COST ALGEBRA — `Cost` arithmetic, the loop folds, and the `call -> forRange` descent.**

  NONE OF THIS IS ABOUT GROVER.  It lived in `QParamSpec/Grover.lean` §13.1-§13.3a because Grover
  was the first program whose resource column needed it, and it stayed there while FOUR
  `Arithmetic/Corpus/CorpusArithResource*.lean` files grew to
  depend on it — a general rail reachable only through an example.

  What it holds:

  * `Cost` arithmetic (`cost_add_eq`, `cost_add_comm`, `cost_zero_add`) and `costToff`-style field
    algebra;
  * COST IS INVARIANT UNDER `Circ.reverse` on the fragment an uncompute lives in (`cRev`,
    `cost_reverse`, `cRevLedger`, `cRev_unrollAsc`);
  * the loop folds: `cost_seq`, `costLedger`, `cost_unrollAsc_sum` / `_const` / `_head_rest`,
    `cost_downFrom_sum`, `cost_unrollDown_sum`;
  * the bitmask cell `popcN` with `popcN_succ` and `sum_bitmask` — `popcN` IS DEFINED HERE, with
    `popcN_eq_list_sum`;
  * the `call -> forRange -> leaf` descent, once: `cost_call_forRange_sum` / `_const`.

  The Grover-specific cost proofs that consume these (`andChain_cost`, `mcz_cost`,
  `groverOracle_cost`, ...) stay with Grover.
-/

import FormalRV.QParamSpec.Norm
import FormalRV.QParamSpec.Programs
import FormalRV.QParamSpec.Core.Ledger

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

/-! #### §13.2 COST IS INVARIANT UNDER `Circ.reverse`, on the fragment the uncompute lives in

`elab_inv` is elaborate-THEN-reverse, so the `mcz` uncompute reaches `Circ.cost?` as a REVERSED
term.  `reverse` swaps `seq` operands, so cost invariance is exactly commutativity of `Cost` `+` —
which is why it is a theorem and not a `rfl`. -/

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

/-- The `cRev` structural column as an instance of the ONE traversal (carrier `Unit`: a
    property, no value) — see `FormalRV/QParamSpec/Core/Ledger.lean`. -/
def cRevLedger : FormalRV.QParamSpec.Core.Ledger Unit :=
  FormalRV.QParamSpec.Core.Ledger.ofProp (fun c => cRev c = true) rfl
    (fun ha hb => by simp only [cRev, Bool.and_eq_true]; exact ⟨ha, hb⟩)

theorem cRev_unrollAsc {g : Nat → Circ} (hg : ∀ k, cRev (g k) = true) :
    ∀ n, cRev (FormalRV.QParam.unrollAsc g n) = true :=
  fun n => cRevLedger.unrollAsc (fun _ => ()) (fun _ => ()) rfl (fun _ => rfl) n
    (fun k _ => hg k)

/-! #### §13.3 The AND chain's cost: `n − 2` Toffoli, at abstract `n` -/

/-- Cost is additive along `seq` — the composition step every band below uses.

    MOVED UP from §13.4 so that `costLedger` (immediately below) can be stated here: it is the
    `seq` field of the resource column's ledger, and the loop rules must come after it. -/
theorem cost_seq {a b : Circ} {n : Nat} {env : VarEnv} {aenv : ArrEnv} {x y : Cost}
    (ha : a.costN? n env aenv = some x) (hb : b.costN? n env aenv = some y) :
    (a ⨾ b).costN? n env aenv = some (x + y) := by
  show (match a.costN? n env aenv, b.costN? n env aenv with
        | some u, some v => some (u + v) | _, _ => none) = _
  rw [ha, hb]

/-- **THE RESOURCE COLUMN IS AN INSTANCE OF THE ONE TRAVERSAL** (`FormalRV/QParamSpec/Core/Ledger.lean`).
    Carrier `Cost`, unit `{}` (`cost_zero_add`), compose `+` (`cost_seq`).  The `unrollAsc` rules
    below — the head/rest variant included — are that generic walk, not a second
    induction: the SAME theorem that carries `KZ`'s projector fact and `StL`'s state map. -/
def costLedger (n : Nat) (env : VarEnv) (aenv : ArrEnv) : FormalRV.QParamSpec.Core.Ledger Cost where
  P := fun c x => c.costN? n env aenv = some x
  one := {}
  mul := (· + ·)
  skip := rfl
  seq := fun ha hb => cost_seq ha hb
  one_mul := cost_zero_add

/-- **THE LOOP RULE — `m` CELLS WHOSE COST MOVES WITH THE TRIP INDEX.**

**THIS IS THE GENERAL FORM, AND `cost_unrollAsc_const` BELOW IS ITS CONSTANT INSTANCE — NOT A
SECOND RAIL.**  `cost_unrollAsc_const` demands `∀ k, (g k).costN? … = some c`: ONE cost for every
trip.  A Draper carry-tree round (`⌊n/2ⁱ⌋` Toffolis at round `i`) and `Gidney2025`'s
`gLoop2`/`gUnloop2` (whose step runs at `n = D−1−u`) both have a cell whose cost DEPENDS ON THE
INDEX, and the constant rule cannot see them.  A per-paper agent proving Cain–Xu's QCLA columns
named the absence of this rule as one of exactly two blockers.

NOT A NEW INDUCTION.  It is `FormalRV.QParamSpec.Core.Ledger.unrollAsc` at `F := x` and the
componentwise partial sum for `G` — exactly what the constant rule already was, with `F` no longer
forced to ignore its argument.  The `skip`/`⨾`/`unrollAsc` walk is derived ONCE, in `Core/Ledger`. -/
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

/-- The cost of an unrolled loop whose every cell costs the SAME — the `unrollAsc` form, which
    is what `elabAt` produces (going through the raw `List.range` fold is unnecessary).

    **RE-DERIVED 2026-08-24 AS THE CONSTANT INSTANCE OF `cost_unrollAsc_sum`.**  The STATEMENT
    is byte-identical to what it always was — every consumer (`andChain_cost`,
    `MeasAdderResource`, all seven `*_elab_cost` lemmas in `Audit/CainXu2026/ResourceProof.lean`)
    is untouched — but there is now ONE loop induction on this rail instead of two. -/
theorem cost_unrollAsc_const (env : VarEnv) (aenv : ArrEnv) (n : Nat) (c : Cost)
    {g : Nat → Circ} (hg : ∀ k, (g k).costN? n env aenv = some c) :
    ∀ m, (FormalRV.QParam.unrollAsc g m).costN? n env aenv
      = some { t := m * c.t, toff := m * c.toff, cliff := m * c.cliff, rot := m * c.rot,
               meas := m * c.meas } := by
  intro m
  rw [cost_unrollAsc_sum env aenv n (fun _ => c) hg m]
  simp [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **THE COST OF AN UNROLLED LOOP WHOSE FIRST CELL DIFFERS FROM THE REST.**  `elabAt` produces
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

/-! #### §13.2a′ THE **DESCENDING** LOOP, AND WHY IT NEEDED ITS OWN WALK

**`for n > k ≥ 0` IS A DIFFERENT FOLD, NOT A REVERSED ONE.**  `elabAt` sends `forRangeDown` to
`FormalRV.QParam.unrollDown`, whose peel rule changes the **SEED** rather than the tail
(`Elab.lean:404`: *"the descending shape has NO seed-independent peel rule"* —
`unrollDown g (m+1) = downFrom g (skip ⨾ g m) m`).  `Ledger.unrollAsc` cannot be instantiated at it:
that rule's induction keeps the accumulator fixed and appends at the end, which is exactly what a
descending fold does NOT do.

SO THE INDUCTION BELOW GENERALISES THE SEED, which is the one thing `Elab.lean`'s own docstring
says any descending induction must do.  It is stated over `downFrom` at an ARBITRARY seed — that is
what makes it provable — and `unrollDown` is the `seed := skip` instance, not a second walk.

WHY IT WAS WORTH BUILDING.  `Audit/CainXu2026/ResourceProof.lean` §10 names the absence of this
rule as one of exactly two blockers on `qclaFanoutInv`'s column (the other, a varying cell, is
`cost_unrollAsc_sum`'s business and was already discharged).  `FormalRV/Arithmetic/` has descending
uncompute loops in the same shape.  Nothing about `Cost` is re-derived: the step is `cost_seq`
and the arithmetic is `Finset.sum_range_succ`.

AND THE ANSWER IS THE **SAME** SUM AS THE ASCENDING RULE'S, because `Cost` addition is
commutative — the descending fold visits the same cells in the other order.  That is a fact about
the CARRIER, not about the loop, and stating the answer over `Finset.range m` rather than over a
reversed list is where it is spent. -/

/-- **A DESCENDING FOLD FROM AN EXPLICIT SEED PRICES AS THE SEED PLUS THE CELL SUM.**
    The seed is universally quantified INSIDE the induction — `downFrom_succ` moves it, so an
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

/-- **THE DESCENDING LOOP RULE** — `cost_downFrom_sum` at `seed := skip`.
    `Circ.skip` costs `{}` at every control depth (`GateLang.lean:1998`), which is what makes the
    seed term vanish and the answer coincide with `cost_unrollAsc_sum`'s. -/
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

/-- ANTI-VACUITY, AND IT DISTINGUISHES THE TWO FOLDS.  At a cell that costs `k` Cliffords on
    trip `k`, three trips cost `0 + 1 + 2 = 3` — the same TOTAL as ascending, which is the point of
    the commutativity remark above.  What it does NOT show is that the two CIRCUITS are equal;
    they are not, and the rule never claims it. -/
example (env : VarEnv) (aenv : ArrEnv) :
    (FormalRV.QParam.unrollDown
      (fun k => FormalRV.QParam.unrollAsc (fun _ => Circ.X (.lit 0)) k) 3).costN? 0 env aenv
      = some { cliff := 3 } := by
  rw [cost_unrollDown_sum env aenv 0 (fun k => { cliff := k })
    (fun k => by
      simpa using cost_unrollAsc_const env aenv 0 ({ cliff := 1 } : Cost) (fun _ => rfl) k)]
  simp [Finset.sum_range_succ]

/-! #### §13.2b THE BITMASK CELL — `popc`, AND **NO THIRD INDUCTION**

14 of the 115 `FormalRV/Arithmetic/` gadgets are a loop whose cell is a BIT TEST ON A CONSTANT
(`maPrepMasked`: `if (N >> k) % 2 = 1: CX(flag, 3*k)`).  `elabAt` decides that `if` at ELABORATION
time (`elab_ite_true`/`elab_ite_false`), so cell `k` is EITHER the body OR `skip` — a VARYING cell,
which is exactly what `cost_unrollAsc_sum` above already walks.

SO NOTHING BELOW IS A LOOP RULE.  The first draft of this section proved
`cost_unrollAsc_bitmask` by its own `Ledger.unrollAsc` instance and it type-checked — and it was a
THIRD induction on a rail that had just been consolidated from two to one.  It was deleted.  What
remains is the ARITHMETIC IDENTITY that turns `cost_unrollAsc_sum`'s componentwise answer at a
bitmask cell into the `popc(n, x)` the `.prog` declares, which is the only part that was missing. -/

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

/-- **THE BRIDGE.**  A bitmask cell's componentwise partial sum IS `popcN * cellCost`.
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
      · rw [if_pos hb, if_pos hb, Nat.one_mul]
      · rw [if_neg hb, if_neg hb, Nat.zero_mul]

/-- ANTI-VACUITY: the bridge really counts bits — `5 = 0b101` over 3 bits is 2, not 3 and not
    0 — and it saturates past the top set bit rather than growing with the trip count. -/
example : popcN 5 3 = 2 := by decide
example : popcN 5 4 = 2 := by decide
example : popcN 0 8 = 0 := by decide

/-- AND THE CONSTANT RULE GENUINELY DOES NOT APPLY: at `C = 5` cell 0 costs `w` and cell 1
    costs `0`, so `cost_unrollAsc_const`'s hypothesis `∀ k, … = some c` is unsatisfiable here. -/
example (w : Nat) (hw : w ≠ 0) :
    (if Nat.testBit 5 0 then w else 0) ≠ (if Nat.testBit 5 1 then w else 0) := by
  rw [show Nat.testBit 5 0 = true from by decide, show Nat.testBit 5 1 = false from by decide]
  simpa using hw

/-! #### §13.3a THE `call → forRange → leaf` DESCENT, ONCE

**THE EVIDENCE.**  `FormalRV/Audit/CainXu2026/ResourceProof.lean` carries SEVEN pricing lemmas
(`qclaInitG_elab_cost`, `qclaInitP_`, `hadamards_`, `qclaSumOut_`, `qclaSumIn_`, `qclaNotB_`,
`qclaMask_`) whose proof scripts are IDENTICAL modulo the gadget name, the argument list and the
leaf: `obtain … := *_defines` → `show` at `f + 2 + 1` → `rw [elab_call_idM, hparams, hbody]` →
`simp only [Circ.substE, …, elab_forRange]` → a second `show` transcribing the substituted cell →
`rw [Nat.sub_zero, hnE]` → `cost_unrollAsc_const … (fun k => rfl)` → `and_intros <;> omega`.
About twenty lines, seven times, for one descent.  `MeasAdderResource.lean`'s `*_elab_cost` family
walks the same path.

THE RULE BELOW IS THAT DESCENT.  The only lane-specific input left is `hbody` — the SUBSTITUTED
body, which the lane already writes down in its `show` — and `hcell`, which every one of the seven
discharges with `fun k => rfl`.  Nothing is re-derived: the loop step is `cost_unrollAsc_sum`. -/

/-- **A GADGET WHOSE BODY IS ONE `for` LOOP PRICES AS THE SUM OF ITS CELLS.**

`hbody` is the gadget's body AFTER parameter substitution — the term `elab_call_idM` hands back —
so it is `rfl` at any literal gadget, and it is the only place a lane transcribes its own circuit.

`lo`/`hi` are arbitrary `GExpr`s: the trip count is `hi.eval − lo.eval`, ℕ-monus and all, exactly
as `elab_forRange` produces it.  `hrev` is explicit because `name` is a VARIABLE here; at a
literal name it is `rfl`. -/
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
             , meas  := ∑ k ∈ Finset.range (hi.eval eenv aenv - lo.eval eenv aenv), (x k).meas } := by
  show (elabAt genv aenv (f + 1 + 1) eenv (Circ.call name args m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 1) eenv hfind args hm hrev, hbody,
      FormalRV.QParam.elab_forRange genv aenv f eenv v lo hi cell]
  exact cost_unrollAsc_sum lenv aenv 0 x hcell _

/-- **THE CONSTANT-CELL INSTANCE** — the shape all seven Cain–Xu pricing lemmas have.
    `hn` names the trip count so the caller never touches `Nat.sub_zero` or the argument's
    evaluation by hand. -/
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
  simp [Finset.sum_const, Finset.card_range, smul_eq_mul]

end FormalRV.QParamSpec.BasisCostAlgebra
