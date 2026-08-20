/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost
  ══════════════════════════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE GATE COST OF THE IDEAL QFT, FROM THE REPO'S OWN COST TRAVERSAL.**

  PROOFS ONLY.  No new cost function is defined here — that is the point.  The counting is done by
  `Circ.costN?` (`GateLang.lean:1095`), a third-party, paper-agnostic traversal of the `Circ` AST
  that knows nothing about GE2021, and by the loop-induction lemmas in
  `ProgramAdapters/CircCostLoops.lean`.  This module only states and proves what that traversal
  returns on the two exponent reads.

  ## ★★★★★ THE WHOLE RESOURCE DIFFERENCE IS ONE GATE-LEVEL FACT

  The two reads differ by one constructor (`QFTSwap.lean` proves that), and `costN?` prices the two
  constructors differently because a QUANTUM control raises the gate class while a CLASSICAL one
  does not (`GateLang.lean:1112-1117`):

      Circ.cphase  a b k = .ctrl a (.Rz b k)   ↦  costN? 0  =  crzCost k
      Circ.cphaseC c b k = .cif  c (.Rz b k)   ↦  costN? 0  =  rzCost  k

  and `crzCost k = rzCost (k+1) + rzCost (k+1) + {cliff := 2}` for `k ≠ 0` (`GateLang.lean:1081`),
  the standard `CRz(θ) = Rz(θ/2)·CX·Rz(-θ/2)·CX` decomposition.

  ⇒ **Each ladder step of the ideal QFT costs TWO rotations at one finer index, plus two Cliffords,
  where the semi-classical step costs ONE rotation.**  §1 proves exactly that, parametrically in the
  angle index.  It is not a claim about GE2021; it is a claim about controlled rotations.

  ## What the traversal actually returns (§3, each by `rfl`)

  At a three-group schedule (`wExp = 2`, `numMults = 3`, `nA = 4`), summed over all groups:

  | | T | Clifford | rotations | measurements |
  |---|---|---|---|---|
  | ideal (coherent)   | 8 | 20 | **6** | **0** |
  | shipped (recycled) | 2 | 22 | **1** | **6** |

  Two readings, both machine-checked:

  * the ideal QFT buys its lack of feed-forward with **more rotations and more T**, not merely with
    more qubits — the qubit delta is the sibling `Resource.lean`'s result;
  * the recycled QFT's six measurements are exactly `n_e`, and the ideal QFT has **zero**.  A
    measurement count of zero is the resource shadow of feed-forward freedom
    (`QFTSwap.idealRead_is_feedforward_free`).

  ⚠ SCOPE.  These are counts of the EXPONENT READ only, at one witness schedule, plus a parametric
  per-step law.  They are not a whole-algorithm total and are not compared against any published
  figure.  Nothing here says the ideal QFT is cheap or expensive in absolute terms.

  ## ⚠ The `getD` trap, guarded

  `Circ.cost = (c.cost? env aenv).getD {}` (`GateLang.lean:1150`) — an UNCOSTABLE circuit reads back
  as the ZERO cost vector, so a totals theorem alone cannot distinguish "free" from "not priced".
  Every cost claim below is therefore paired with `Circ.costDefined = true` (§4).
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircCostLoops
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Bodies (idealReadBody shippedReadBody)
open GExpr Circ

set_option autoImplicit false

/-! ## §1. ★★★★★ THE PER-STEP LAW — parametric in the angle index

Nothing in this section mentions a circuit, a schedule, or a publication.  It is a statement about
what it costs to make a phase correction QUANTUM-controlled rather than CLASSICALLY-controlled. -/

/-- `Rz` at index `≥ 3` is a genuine synthesised rotation. -/
theorem rzCost_of_three_le (k : Nat) (h : 3 ≤ k) : rzCost k = { rot := 1 } := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  rfl

/-- A singly-controlled `Rz` at index `≥ 2` costs TWO synthesised rotations and two Cliffords,
because the decomposition emits two `Rz` at index `k+1 ≥ 3`. -/
theorem crzCost_of_two_le (k : Nat) (h : 2 ≤ k) : crzCost k = { cliff := 2, rot := 2 } := by
  have hk : ¬ (k = 0) := by omega
  have h1 : rzCost (k + 1) = { rot := 1 } := rzCost_of_three_le _ (by omega)
  unfold crzCost
  rw [if_neg hk, h1]
  rfl

/-- **★★★★★ QUANTUM CONTROL DOUBLES THE ROTATION COUNT OF A PHASE CORRECTION.**

For every angle index `k ≥ 3`, the coherent step emits twice the rotations of the semi-classical
step. This single inequality is the entire gate-level cost of abandoning feed-forward; everything in
§3 is this fact summed over a schedule. -/
theorem coherent_control_doubles_rotations (k : Nat) (h : 3 ≤ k) :
    (crzCost k).rot = 2 * (rzCost k).rot := by
  rw [crzCost_of_two_le k (by omega), rzCost_of_three_le k h]
  try rfl

/-- ...and it adds two Cliffords that the semi-classical step does not pay. -/
theorem coherent_control_adds_two_cliffords (k : Nat) (h : 3 ≤ k) :
    (crzCost k).cliff = (rzCost k).cliff + 2 := by
  rw [crzCost_of_two_le k (by omega), rzCost_of_three_le k h]
  try rfl

/-- The cost traversal prices the coherent correction as `crzCost` — the quantum control is seen. -/
theorem cphase_costs_crz (a b k : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.cphase a b k).costN? 0 env aenv = some (crzCost (k.eval env aenv)) := rfl

/-- The cost traversal prices the semi-classical correction as `rzCost` — a classical control does
NOT raise the gate class (`GateLang.lean:1116`). -/
theorem cphaseC_costs_rz (c b k : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.cphaseC c b k).costN? 0 env aenv = some (rzCost (k.eval env aenv)) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.rzCost_of_three_le
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.crzCost_of_two_le
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.coherent_control_doubles_rotations
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.coherent_control_adds_two_cliffords
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.cphase_costs_crz
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.cphaseC_costs_rz

/-! ## §2. The schedule the totals are taken at

`wExp = 2`, `numMults = 3` (so the exponent length is `6`), `nA = 4` (two blocks: bits 0–3 and
4–5).  Chosen because it is the smallest schedule that exercises BOTH a cross-group ladder (group 1)
and a block boundary (group 2); a one-group schedule would price a degenerate read. -/

/-- The exponent-arm environment at group `m`. -/
def envAt (m : Nat) : VarEnv :=
  [("wExp", 2), ("m", m), ("nA", 4), ("expWire", 400), ("recBase", 500), ("numMults", 3)]

/-- Total cost of a read over the whole three-group schedule. -/
def scheduleCost (body : Circ) : Cost :=
  (List.range 3).foldl (fun acc m => acc + Circ.cost (envAt m) [] body) {}

/-! ## §3. WHAT THE TRAVERSAL RETURNS

Each `rfl` is a kernel computation of `Circ.costN?` over the AST — no `#guard`, no evaluator. -/

theorem ideal_cost_m0 :
    Circ.cost (envAt 0) [] idealReadBody = { t := 2, cliff := 4 } := rfl

/-- Group 1 is the cross-group ladder, and it is where the rotations appear: six of them. -/
theorem ideal_cost_m1 :
    Circ.cost (envAt 1) [] idealReadBody = { t := 4, cliff := 12, rot := 6 } := rfl

theorem ideal_cost_m2 :
    Circ.cost (envAt 2) [] idealReadBody = { t := 2, cliff := 4 } := rfl

theorem shipped_cost_m1 :
    Circ.cost (envAt 1) [] shippedReadBody = { t := 2, cliff := 8, rot := 1, meas := 2 } := rfl

/-- **★★★★★ THE TOTALS.**

`rot`: 6 against 1 — the coherent ladder pays six synthesised rotations where the recycled one pays
one, which is §1's per-step doubling (plus the index shift) summed over the schedule.

`meas`: 0 against 6 — the recycled read measures once per exponent bit (`6 = numMults·wExp`); the
ideal read measures nothing at all.  That zero is the cost-side shadow of
`QFTSwap.idealRead_is_feedforward_free`. -/
theorem schedule_totals :
    scheduleCost idealReadBody = { t := 8, cliff := 20, rot := 6, meas := 0 }
    ∧ scheduleCost shippedReadBody = { t := 2, cliff := 22, rot := 1, meas := 6 } :=
  ⟨rfl, rfl⟩

/-- **The ideal QFT strictly dominates on rotations, and is strictly dominated on measurements.**
Both directions stated, so neither reads as "the ideal QFT is simply worse". -/
theorem ideal_trades_measurements_for_rotations :
    (scheduleCost shippedReadBody).rot < (scheduleCost idealReadBody).rot
    ∧ (scheduleCost idealReadBody).meas < (scheduleCost shippedReadBody).meas := by
  have hr1 : (scheduleCost shippedReadBody).rot = 1 := rfl
  have hr6 : (scheduleCost idealReadBody).rot = 6 := rfl
  have hm0 : (scheduleCost idealReadBody).meas = 0 := rfl
  have hm6 : (scheduleCost shippedReadBody).meas = 6 := rfl
  rw [hr1, hr6, hm0, hm6]
  exact ⟨by omega, by omega⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.ideal_cost_m0
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.ideal_cost_m1
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.ideal_cost_m2
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.shipped_cost_m1
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.schedule_totals
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.ideal_trades_measurements_for_rotations

/-! ## §4. ⚠ THE `getD` GUARD, and non-degeneracy

`Circ.cost` collapses an UNPRICEABLE circuit to the zero vector.  Without these, §3 could not tell
"costs nothing" from "could not be costed" — and `costN?` genuinely returns `none` on several
constructors (`.prim`, `.call`, `.inv`, an `H` under a control, an `Rz` under two). -/

/-- Both reads are genuinely PRICED at every group: `costDefined` holds, so §3's numbers are counts
and not `getD` defaults. -/
theorem both_reads_are_costable :
    Circ.costDefined (envAt 0) [] idealReadBody = true
    ∧ Circ.costDefined (envAt 1) [] idealReadBody = true
    ∧ Circ.costDefined (envAt 2) [] idealReadBody = true
    ∧ Circ.costDefined (envAt 0) [] shippedReadBody = true
    ∧ Circ.costDefined (envAt 1) [] shippedReadBody = true
    ∧ Circ.costDefined (envAt 2) [] shippedReadBody = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- And the totals are not the zero vector — a read that emitted nothing would satisfy every
inequality in §3 vacuously.

⚠ Proved by PROJECTION rather than `decide`, per the standing rule against `decide` in theorems. -/
theorem schedule_totals_are_nonzero :
    scheduleCost idealReadBody ≠ {} ∧ scheduleCost shippedReadBody ≠ {} := by
  refine ⟨?_, ?_⟩
  · intro h
    have ht := congrArg Cost.t h
    rw [show scheduleCost idealReadBody
        = { t := 8, cliff := 20, rot := 6, meas := 0 } from rfl] at ht
    simp at ht
  · intro h
    have ht := congrArg Cost.meas h
    rw [show scheduleCost shippedReadBody
        = { t := 2, cliff := 22, rot := 1, meas := 6 } from rfl] at ht
    simp at ht

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.both_reads_are_costable
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.schedule_totals_are_nonzero

/-! ## §5. * THE CLOSED FORM -- the ideal QFT NEVER MEASURES, at ANY schedule

3's totals are witnesses.  This section removes the witness: it proves, by induction over the
`Circ` AST and over the loop folds, that the coherent read is priced with ZERO measurements at
*every* environment and *every* control depth -- no `wExp`, no `numMults`, no `nA` fixed.

That is the closed-form statement of the recycling trade.  A semi-classical QFT must measure once
per exponent bit, because that measurement IS the control its next correction reads; a coherent QFT
measures nothing, because its controls are live qubits.  The qubit delta (`Resource.lean`) and the
rotation delta (1) are the price of that zero.

The machinery is deliberately generic -- `measFree` and `costN_meas_zero` mention no gadget, no
schedule and no program -- so any other `Circ` development can reuse them. -/

/-- No `.measure` node anywhere in the AST. -/
def measFree : Circ -> Bool
  | .measure _ _ => false
  | .cif _ b | .ctrl _ b | .embed _ b => measFree b
  | .ite _ a b | .seq a b => measFree a && measFree b
  | .forRange _ _ _ b | .forRangeH _ _ _ b => measFree b
  | .forRangeDown _ _ b => measFree b
  | _ => true

theorem rzCost_meas (k : Nat) : (rzCost k).meas = 0 := by
  match k with | 0 => rfl | 1 => rfl | 2 => rfl | (_ + 3) => rfl

theorem crzCost_meas (k : Nat) : (crzCost k).meas = 0 := by
  unfold crzCost
  split
  . rfl
  . show (rzCost (k + 1)).meas + (rzCost (k + 1)).meas + (0 : Nat) = 0
    rw [rzCost_meas]

/-- ⚠ 2026-08-20: the STATEMENT is unchanged; only the last arm's proof moved.  It used to close by
`simp [xCtrlCost] at h`, i.e. by `xCtrlCost` being `none` above two controls.  `xCtrlCost` is now
TOTAL and the arm is discharged by `blocksCost_meas` — the control compiler emits unitaries only,
so no depth introduces a measurement.  This is the reason the widening did not disturb any
`meas`-counting claim anywhere in the GE2021 column. -/
theorem xCtrlCost_meas (n : Nat) (c : Cost) (h : xCtrlCost n = some c) : c.meas = 0 :=
  xCtrlCost_meas_eq_zero h

/-- A `meas`-free accumulator stays `meas`-free across a cost fold -- the loop case of
`costN_meas_zero`, isolated because `costN?`'s three loop arms share it. -/
theorem foldl_meas_zero (g : Nat -> Option Cost) (hg : forall k x, g k = some x -> x.meas = 0) :
    forall (ks : List Nat) (acc : Option Cost),
      (forall x, acc = some x -> x.meas = 0) ->
      forall x, (ks.foldl (fun a k => match a, g k with
                                      | some p, some q => some (p + q)
                                      | _, _ => none) acc) = some x -> x.meas = 0 := by
  intro ks
  induction ks with
  | nil => intro acc hacc x hx; exact hacc x hx
  | cons k ks ih =>
    intro acc hacc x hx
    refine ih _ ?_ x hx
    intro y hy
    dsimp only at hy
    cases hacc' : acc with
    | none => rw [hacc'] at hy; simp at hy
    | some p =>
      rw [hacc'] at hy
      cases hgk : g k with
      | none => rw [hgk] at hy; simp at hy
      | some q =>
        rw [hgk] at hy
        injection hy with hy'
        subst hy'
        show p.meas + q.meas = 0
        rw [hacc p hacc', hg k q hgk]

/-- ** A MEASUREMENT-FREE CIRCUIT IS PRICED WITH ZERO MEASUREMENTS** -- at every control depth
and every environment.  Induction over the `Circ` AST; the loop arms go through `foldl_meas_zero`.

Paper-agnostic and program-agnostic: reusable by any `Circ` development. -/
theorem costN_meas_zero : forall (c : Circ), measFree c = true ->
    forall (n : Nat) (env : VarEnv) (aenv : ArrEnv) (x : Cost),
      c.costN? n env aenv = some x -> x.meas = 0 := by
  intro c
  induction c with
  | skip => intro _ n env aenv x h; injection h with h; subst h; rfl
  | X q => intro _ n env aenv x h; exact xCtrlCost_meas n x h
  | CX a b => intro _ n env aenv x h; exact xCtrlCost_meas (n + 1) x h
  | CCX a b c => intro _ n env aenv x h; exact xCtrlCost_meas (n + 2) x h
  -- ⚠ 2026-08-20: was a `by_cases n == 0` with the `else` branch closing on `none`.  `.H` now has
  -- a price at every depth, and `hCtrlCost_meas_eq_zero` is the one-line replacement.
  | H q => intro _ n env aenv x h; exact hCtrlCost_meas_eq_zero h
  | Rz q k =>
      intro _ n env aenv x h
      match n, h with
      | 0, h => injection h with h; subst h; exact rzCost_meas _
      | 1, h => injection h with h; subst h; exact crzCost_meas _
      -- ⚠ 2026-08-20: was `simp [Circ.costN?] at h` (the arm was `none`).
      | (_ + 2), h => injection h with h; subst h; exact rzCtrlCost_meas _
  | measure q c => intro hm _ _ _ _ _; simp [measFree] at hm
  | cif c b ih =>
      intro hm n env aenv x h
      by_cases hn : n == 0
      . rw [show (Circ.cif c b).costN? n env aenv
              = if n == 0 then b.costN? 0 env aenv else none from rfl, if_pos hn] at h
        exact ih hm 0 env aenv x h
      . rw [show (Circ.cif c b).costN? n env aenv
              = if n == 0 then b.costN? 0 env aenv else none from rfl, if_neg hn] at h
        simp at h
  | prim nm args => intro _ _ _ _ _ h; simp [Circ.costN?] at h
  | call nm args => intro _ _ _ _ _ h; simp [Circ.costN?] at h
  | ctrl cc b ih => intro hm n env aenv x h; exact ih hm (n + 1) env aenv x h
  | embed o b ih => intro hm n env aenv x h; exact ih hm n env aenv x h
  | ite p a b iha ihb =>
      intro hm n env aenv x h
      simp [measFree] at hm
      by_cases hp : p.eval env aenv
      . rw [show (Circ.ite p a b).costN? n env aenv
              = if p.eval env aenv then a.costN? n env aenv else b.costN? n env aenv from rfl,
            if_pos hp] at h
        exact iha hm.1 n env aenv x h
      . rw [show (Circ.ite p a b).costN? n env aenv
              = if p.eval env aenv then a.costN? n env aenv else b.costN? n env aenv from rfl,
            if_neg hp] at h
        exact ihb hm.2 n env aenv x h
  | seq a b iha ihb =>
      intro hm n env aenv x h
      simp [measFree] at hm
      cases ha : a.costN? n env aenv with
      | none =>
        rw [show (Circ.seq a b).costN? n env aenv
              = match a.costN? n env aenv, b.costN? n env aenv with
                | some p, some q => some (p + q) | _, _ => none from rfl, ha] at h
        simp at h
      | some p =>
        cases hb : b.costN? n env aenv with
        | none =>
          rw [show (Circ.seq a b).costN? n env aenv
                = match a.costN? n env aenv, b.costN? n env aenv with
                  | some p, some q => some (p + q) | _, _ => none from rfl, ha, hb] at h
          simp at h
        | some q =>
          rw [show (Circ.seq a b).costN? n env aenv
                = match a.costN? n env aenv, b.costN? n env aenv with
                  | some p, some q => some (p + q) | _, _ => none from rfl, ha, hb] at h
          injection h with h; subst h
          show p.meas + q.meas = 0
          rw [iha hm.1 n env aenv p ha, ihb hm.2 n env aenv q hb]
  | forRange v lo hi b ih =>
      intro hm n env aenv x h
      exact foldl_meas_zero _ (fun k y hy => ih hm n _ aenv y hy) _ _
        (fun y hy => by injection hy with hy; subst hy; rfl) x h
  | forRangeH v lo hi b ih =>
      intro hm n env aenv x h
      exact foldl_meas_zero _ (fun k y hy => ih hm n _ aenv y hy) _ _
        (fun y hy => by injection hy with hy; subst hy; rfl) x h
  | forRangeDown v hi b ih =>
      intro hm n env aenv x h
      exact foldl_meas_zero _ (fun k y hy => ih hm n _ aenv y hy) _ _
        (fun y hy => by injection hy with hy; subst hy; rfl) x h

/-- The coherent read contains no measurement node. -/
theorem idealRead_is_measurement_free : measFree idealReadBody = true := rfl

/-- NEGATIVE CONTROL -- the shipped read DOES contain one, so `measFree` discriminates.  Without
this, `idealRead_is_measurement_free` could hold of a predicate that is constantly `true`. -/
theorem shippedRead_is_not_measurement_free : measFree shippedReadBody = false := rfl

/-- ** THE CLOSED FORM: the ideal QFT's measurement count is ZERO at every schedule.**

No environment is fixed -- `wExp`, `numMults`, `nA`, `expWire` are all arbitrary -- and no control
depth is fixed.  Contrast 3, where the recycled read's count is `6 = numMults * wExp = n_e`. -/
theorem idealRead_never_measures (n : Nat) (env : VarEnv) (aenv : ArrEnv) (x : Cost)
    (h : idealReadBody.costN? n env aenv = some x) : x.meas = 0 :=
  costN_meas_zero idealReadBody idealRead_is_measurement_free n env aenv x h

/-- The recycled read's measurement total at the 2 schedule IS `numMults * wExp`, i.e. one per
exponent bit -- the closed form the previous theorem is the zero of. -/
theorem shipped_meas_is_one_per_exponent_bit :
    (scheduleCost shippedReadBody).meas = 3 * 2 := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.rzCost_meas
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.crzCost_meas
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.xCtrlCost_meas
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.foldl_meas_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.costN_meas_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.idealRead_is_measurement_free
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.shippedRead_is_not_measurement_free
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.idealRead_never_measures
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.shipped_meas_is_one_per_exponent_bit

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost
