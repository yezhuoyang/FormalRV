/-
  FormalRV.QParam.ExB_HPhase — **EXERCISE B: `H` AND `Rz`.**

  The two gadgets of `FormalRV/QParam/SPECS.md` §B1 and §B2, carried along the canonical path

      Circ --[elabAt = Circ.instantiate]--> Circ --[Circ.toBaseCom]--> BaseCom --[uc_eval/c_eval]--> state

  and, INDEPENDENTLY, along the resource path

      Circ --[elabAt]--> Circ --[Circ.cost? / Circ.wires / the ASAP layering]--> counts, depth, space.

  ## WHAT IS NEW HERE, AND WHAT IS CITED

  §B1's `S` (the uniform superposition) is ALREADY PROVED, in `FormalRV/QParam/Ex1_ParallelH.lean`
  (`Ex1.hLayer_uniform_superposition`).  `SPEC_NORM.md` rule 4 — *one gadget, one spec, one place* —
  forbids restating it, so this file CITES it (§5.1) and never re-proves it.  What this file adds:

    * **§B1's `R`, which existed NOWHERE.**  "n gates at DEPTH 1" is a parallelism claim, and the
      repo's only circuit-depth analysis (`Shor/Program/Layering.lean`) counts TOFFOLI layers.  `H`
      and `Rz` are tagged `false` there, so they occupy no layer at all: the shipped `toffoliDepth`
      of an n-Hadamard band is `0`, not `1`.  That is PROVED below (`hBand_toffoliDepth_blind`),
      and it is why §3.2 extends the resource path with an all-gate ASAP depth rather than reusing
      the Toffoli one.  The extension is a MERGE, not a rail: it consumes `Layering.opSupports` —
      the repo's own walk, the one `toffoliDepth` runs on — so the two depths are readings of ONE
      extraction and cannot be about different circuits.

    * **§B2 ENTIRE.**  `Rz` is the constructor the legacy rails erase (`Circ.denote` drops it;
      `Circ.writeWires` returns `[]` for it — `rz_invisible_to_writeWires`, §7 D3).  Its `S` is a
      PHASE claim, so it is unstatable on any rail that does not carry the gate; on the canonical
      path it lands on `f_to_vec_Rz_uc_eval`, and the ladder composes to the PRODUCT of its phases.

  ## THE DEPTH CLAIM IS AN OBLIGATION, NOT AN ANNOTATION

  `SPECS.md` §B1 says depth **1** "because the wires `base+i` are pairwise disjoint — the
  disjointness *is* the obligation".  So the disjointness is discharged as a hypothesis of the
  scheduler theorem (`run_depth_of_pairwiseDisjoint`), and §B2 is the CONTRAST: `n` `Rz` on ONE
  wire schedule to depth `n` (`run_depth_of_sameWire`).  Two theorems, one scheduler, opposite
  answers — which is what makes "depth 1" mean something.

  ★ And the negative control is ATTRIBUTABLE: `hLayerCollapsed` is `hLayer` with the `+ i` deleted
  from its wire expression.  Same gate COUNT (`{cliff := n}`, proved), depth `n` instead of `1`.
  The depth changes because of THAT sub-expression and nothing else.

  ## NO SEVENTEENTH SEMANTICS

  Nothing in this file maps `Circ` to anything quantum.  The `Circ`-consuming functions used are
  `FormalRV.QParam.elabAt` (= the shipped `Circ.instantiate`), the shipped `Circ.toBaseCom`,
  `Circ.cost?`, `Circ.wires`, `Circ.writeWires` and `Layering.opSupports` — the last five are
  static analyses of the SYNTAX returning `Cost` / `List Nat` / `Option (List (Bool × List Nat))`,
  which `NORM.md` §2 explicitly excludes from the one-semantics rule.  `gateDepth` (§3.2) returns
  `Option Nat` and is in the same class.

  No `sorry`, no `admit`, no `decide`, no `native_decide`, no new axiom.
-/
import FormalRV.QParam.Ex1_ParallelH
import FormalRV.QParam.Unitary
import FormalRV.Shor.Program.Layering
import FormalRV.Verifier.ProofGate

-- Same hygiene as `Lang/Elab.lean`: an auto-bound implicit in a THEOREM STATEMENT is a vacuity
-- hazard (a mistyped identifier silently becomes a fresh universal variable).
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.ExB

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam
open FormalRV.Shor.Program.Layering (opSupports supportsOf stepSched SchedSt layerWidthsOf
  layerWidths toffoliDepth)
open Matrix

/-! # §1. THE TWO GADGETS — syntax only

`hLayer` is NOT redefined — it is `Ex1.hLayer`, the owner's worked example, imported. -/

/-- **§B2's gadget.**  A ladder of `Rz` on ONE target wire:  `for iv in 0 ..< nv do Rz qv ke`.

    The rotation INDEX is an arbitrary expression `ke`, so this single definition covers both
    shapes that occur:

      * `ke = .lit j`   — `n` copies of the same rotation (the "product of its phases" of §B2);
      * `ke = .var iv`  — the QFT's descending phase ladder (`main.tex:530`), where trip `k`
                          carries angle `-π/2^k`.

    ⚠ `Circ.Rz q k` is `exp(-i·π/2^k)` on `|1⟩` (`GateLang.lean:151`), NOT a free angle: the
    language costs rotations by their index (`rzCost`), so the angle has to be recoverable from the
    syntax.  §3.1 and §7 D4-D5 record what that does to §B2's `R`. -/
def rzLadder (qv nv iv : String) (ke : GExpr) : Circ :=
  .forRange iv (.lit 0) (.var nv) (Circ.Rz (.var qv) ke)

/-- **THE ATTRIBUTABLE NEGATIVE CONTROL for the depth claim.**  `Ex1.hLayer` with the `+ iv`
    deleted from its wire expression: `n` Hadamards, all on wire `bv`.

    Everything else is identical — same constructor, same loop, same trip count, and (proved in
    §3.1) the same cost ledger.  Only the depth differs, and it differs because of the deleted
    sub-expression and nothing else. -/
def hLayerCollapsed (bv nv iv : String) : Circ :=
  .forRange iv (.lit 0) (.var nv) (Circ.H (.var bv))

/-! # §2. LAYER 1 — ELABORATION

Every statement in §2 is an equation between `Circ`s.  Nothing here knows what a qubit is; `dim`
does not appear, and could not. -/

/-- **THE LAYER-1 THEOREM FOR THE PHASE LADDER.**  Elaborating `rzLadder` gives the ACCUMULATE
    composition of `n` ground `Rz` leaves, all on the SAME literal wire, with the per-trip index
    being whatever `ke` evaluates to when the binder is `k`.

    ABSTRACT `genv`, `aenv`, `env`, fuel, identifiers, and ABSTRACT index expression `ke`.  No loop
    is unrolled at a number.

    The hypothesis `iv ≠ qv` is the binder condition: without it the loop binder captures the
    target-wire parameter and every trip lands on a DIFFERENT wire — which would make the depth
    claim of §3.2 false as well as the phase claim of §5.2. -/
theorem elab_rzLadder (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (qv nv iv : String) (ke : GExpr) (hne : (iv == qv) = false) :
    elabAt genv aenv (f + 2) env (rzLadder qv nv iv ke)
      = unrollAsc
          (fun k => Circ.Rz (.lit ((GExpr.var qv).eval env aenv))
                      (.lit (ke.eval ((iv, k) :: env) aenv)))
          ((GExpr.var nv).eval env aenv) := by
  rw [rzLadder, elab_forRange]
  show unrollAsc (fun k => elabAt genv aenv (f + 1) ((iv, 0 + k) :: env) (Circ.Rz (.var qv) ke))
        ((GExpr.var nv).eval env aenv - 0) = _
  rw [Nat.sub_zero]
  congr 1
  funext k
  rw [elab_Rz, Nat.zero_add]
  congr 2
  exact Ex1.eval_var_cons_ne hne k env aenv

/-- **ZERO TRIP, LAYER 1.**  Width `0` elaborates to `skip` — not to a failure, not to an `Option`.
    Stated at an abstract environment through the hypothesis, so it is not a toy instance. -/
theorem elab_rzLadder_zero_trip (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (qv nv iv : String) (ke : GExpr) (hne : (iv == qv) = false)
    (h0 : (GExpr.var nv).eval env aenv = 0) :
    elabAt genv aenv (f + 2) env (rzLadder qv nv iv ke) = Circ.skip := by
  rw [elab_rzLadder genv aenv f env qv nv iv ke hne, h0, unrollAsc_zero]

/-- **LAYER 1 FOR THE NEGATIVE CONTROL.**  `n` Hadamards, every one on wire `base`. -/
theorem elab_hLayerCollapsed (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) :
    elabAt genv aenv (f + 2) env (hLayerCollapsed bv nv iv)
      = unrollAsc (fun _ => Circ.H (.lit ((GExpr.var bv).eval env aenv)))
          ((GExpr.var nv).eval env aenv) := by
  rw [hLayerCollapsed, elab_forRange]
  show unrollAsc (fun k => elabAt genv aenv (f + 1) ((iv, 0 + k) :: env) (Circ.H (.var bv)))
        ((GExpr.var nv).eval env aenv - 0) = _
  rw [Nat.sub_zero]
  congr 1
  funext k
  rw [elab_H, Nat.zero_add]
  congr 2
  exact Ex1.eval_var_cons_ne hne k env aenv

/-! # §3. THE RESOURCE PATH — `R`

★ INDEPENDENT of §4-§6.  Nothing in §3 mentions a state, a matrix or a `dim`; §3 would still
compile if §4 onwards were deleted.  It shares exactly one thing with the correctness path:
elaboration. -/

/-! ## §3.1  COUNT — on the shipped `Circ.cost?` ledger -/

/-- `{cliff := k} + {cliff := 1} = {cliff := k+1}`, spelled out so the inductions below never have
    to unfold the `Add Cost` instance. -/
theorem cost_succ_cliff (k : Nat) :
    ({ cliff := k } : Cost) + { cliff := 1 } = { cliff := k + 1 } := rfl

/-- **THE COUNT OF A HADAMARD BAND.**  `n` `H` leaves cost exactly `n` Clifford and NOTHING else:
    zero T, zero Toffoli, zero rotation, zero measurement.  ABSTRACT `n`, ABSTRACT wire function
    `w` — the theorem does not care WHICH wires, which is exactly why it is also the count of the
    collapsed control in §3.2.4. -/
theorem cost_unrollAsc_H (env : VarEnv) (aenv : ArrEnv) (w : Nat → Nat) :
    ∀ n, Circ.cost? env aenv (unrollAsc (fun k => Circ.H (.lit (w k))) n)
        = some { cliff := n } := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      show (match Circ.costN? 0 env aenv (unrollAsc (fun k => Circ.H (.lit (w k))) n),
                  Circ.costN? 0 env aenv (Circ.H (.lit (w n))) with
            | some x, some y => some (x + y)
            | _, _ => none) = _
      rw [show Circ.costN? 0 env aenv (unrollAsc (fun k => Circ.H (.lit (w k))) n)
            = some { cliff := n } from ih]
      show some (({ cliff := n } : Cost) + { cliff := 1 }) = _
      rw [cost_succ_cliff]

/-- The same count for the CONSTANT-wire band, stated separately so the negative control in §3.2.4
    needs no higher-order rewriting. -/
theorem cost_unrollAsc_H_const (env : VarEnv) (aenv : ArrEnv) (b : Nat) :
    ∀ n, Circ.cost? env aenv (unrollAsc (fun _ => Circ.H (.lit b)) n) = some { cliff := n } := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      show (match Circ.costN? 0 env aenv (unrollAsc (fun _ => Circ.H (.lit b)) n),
                  Circ.costN? 0 env aenv (Circ.H (.lit b)) with
            | some x, some y => some (x + y)
            | _, _ => none) = _
      rw [show Circ.costN? 0 env aenv (unrollAsc (fun _ => Circ.H (.lit b)) n)
            = some { cliff := n } from ih]
      show some (({ cliff := n } : Cost) + { cliff := 1 }) = _
      rw [cost_succ_cliff]

/-- **§B1's `R` — COUNT.**  The gadget, elaborated, costs exactly `n` Clifford and nothing else.
    ∀ `n`, ∀ `base`, ∀ env / genv / aenv / fuel / identifiers. -/
theorem hLayer_R_count (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) (base n : Nat)
    (hb : (GExpr.var bv).eval env aenv = base) (hn : (GExpr.var nv).eval env aenv = n) :
    Circ.cost? env aenv (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv))
      = some { cliff := n } := by
  have he := Ex1.elab_hLayer genv aenv f env bv nv iv hne
  rw [hb, hn] at he
  rw [he, cost_unrollAsc_H env aenv (fun k => base + k) n]

/-- ★ **THE NEGATIVE CONTROL HAS THE SAME COUNT.**  Deleting the `+ iv` changes no gate and no
    trip: `hLayerCollapsed` also costs `{cliff := n}`.  So the depth difference proved in §3.2.4
    cannot be explained away by a different gate count. -/
theorem hLayerCollapsed_R_count (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) (base n : Nat)
    (hb : (GExpr.var bv).eval env aenv = base) (hn : (GExpr.var nv).eval env aenv = n) :
    Circ.cost? env aenv (elabAt genv aenv (f + 2) env (hLayerCollapsed bv nv iv))
      = some { cliff := n } := by
  have he := elab_hLayerCollapsed genv aenv f env bv nv iv hne
  rw [hb, hn] at he
  rw [he, cost_unrollAsc_H_const env aenv base n]

/-- The cost of a phase ladder whose trip `k` carries rotation index `m k`.  A `Nat → Cost`
    accumulator; it never sees a `Circ`. -/
def rzLadderCost (m : Nat → Nat) : Nat → Cost
  | 0     => {}
  | k + 1 => rzLadderCost m k + rzCost (m k)

/-- **THE COUNT OF A PHASE LADDER**, at an ABSTRACT per-trip index function. -/
theorem cost_unrollAsc_Rz (env : VarEnv) (aenv : ArrEnv) (q : Nat) (m : Nat → Nat) :
    ∀ n, Circ.cost? env aenv (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n)
        = some (rzLadderCost m n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      show (match Circ.costN? 0 env aenv (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n),
                  Circ.costN? 0 env aenv (Circ.Rz (.lit q) (.lit (m n))) with
            | some x, some y => some (x + y)
            | _, _ => none) = _
      rw [show Circ.costN? 0 env aenv (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n)
            = some (rzLadderCost m n) from ih]
      rfl

/-! ### The rotation index decides the gate CLASS — a live defect in §B2's `R`

`SPECS.md` §B2 says "count: `n` rotations".  `rzCost` (`GateLang.lean`) disagrees for three of the
four cases: index `0` is `Z`, index `1` is `S` (both Clifford), index `2` is `T`.  Only index `≥ 3`
is a `rot`.  The theorems below state the outcomes both ways, so the spec's claim is proved where
it is true and REFUTED where it is not (§7 D5). -/

theorem rzCost_ge_three (j : Nat) : rzCost (j + 3) = { rot := 1 } := rfl

theorem rzCost_two : rzCost 2 = { t := 1 } := rfl

theorem rzCost_zero : rzCost 0 = { cliff := 1 } := rfl

/-- **§B2's `R` — COUNT, where the spec is TRUE.**  Every trip at synthesis index `≥ 3` ⇒ the
    ladder is exactly `n` rotations and nothing else. -/
theorem rzLadderCost_rot (m : Nat → Nat) :
    ∀ n, (∀ k, k < n → 3 ≤ m k) → rzLadderCost m n = { rot := n } := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      have hn : rzLadderCost m n = { rot := n } := ih (fun k hk => h k (by omega))
      obtain ⟨j, hj⟩ : ∃ j, m n = j + 3 := ⟨m n - 3, by have := h n (by omega); omega⟩
      show rzLadderCost m n + rzCost (m n) = _
      rw [hn, hj, rzCost_ge_three]
      rfl

/-- **…and where it is FALSE.**  Every trip at index `0` (a `Z` ladder) ⇒ the ladder is `n`
    CLIFFORD and ZERO rotations.  A spec that reads "n rotations" is wrong here, and this is a
    theorem, not a remark. -/
theorem rzLadderCost_cliff (m : Nat → Nat) :
    ∀ n, (∀ k, k < n → m k = 0) → rzLadderCost m n = { cliff := n } := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      have hn : rzLadderCost m n = { cliff := n } := ih (fun k hk => h k (by omega))
      show rzLadderCost m n + rzCost (m n) = _
      rw [hn, h n (by omega), rzCost_zero, cost_succ_cliff]

/-- **§B2's `R` — COUNT, on the gadget.**  ∀ `n`, ∀ target, ∀ index expression. -/
theorem rzLadder_R_count (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (qv nv iv : String) (ke : GExpr) (hne : (iv == qv) = false) (q n : Nat)
    (hq : (GExpr.var qv).eval env aenv = q) (hn : (GExpr.var nv).eval env aenv = n) :
    Circ.cost? env aenv (elabAt genv aenv (f + 2) env (rzLadder qv nv iv ke))
      = some (rzLadderCost (fun k => ke.eval ((iv, k) :: env) aenv) n) := by
  have he := elab_rzLadder genv aenv f env qv nv iv ke hne
  rw [hq, hn] at he
  rw [he, cost_unrollAsc_Rz env aenv q (fun k => ke.eval ((iv, k) :: env) aenv) n]

/-! ## §3.2  DEPTH — the MERGE

★ **THE GAP.**  The repo's only circuit-depth analysis is `Shor/Program/Layering.lean`, and it
counts TOFFOLI layers: `opSupports` tags `H` and `Rz` with `false`, and `stepSched` gives a
`false`-tagged operation no layer at all.  So the shipped `toffoliDepth` of an n-Hadamard band is
`0` — proved as `hBand_toffoliDepth_blind` below, not asserted.  §B1's "depth 1" and §B2's
"depth n" are therefore not expressible on the shipped analysis.

★ **THE MERGE, not a rail.**  The extension below reuses `Layering.opSupports` VERBATIM — the same
walk `toffoliDepth` runs on, which already accumulates `embed` offsets, `ctrl` wires and `cif`
feedback wires, and already returns `none` in exactly the places `Circ.costN?` does.  Only the
SCHEDULER is new: every extracted operation occupies a layer instead of only the Toffolis.  Two
readings of one extraction; they cannot be about different circuits.

The state is a FUNCTION `Nat → Nat`, not `Layering`'s `Array`: the point of this file is to prove
things about the schedule at an ABSTRACT trip count, and an `Array.modify` / `getD` fold at an
abstract length is not something one reasons about. -/

/-- ASAP scheduler state: per-wire ready time, and the running layer count. -/
structure Sched where
  /-- The tick at which each wire next becomes free. -/
  ready : Nat → Nat
  /-- The number of layers used so far. -/
  depth : Nat

/-- The tick at which an operation with support `s` may start: the latest of its wires. -/
def startAt (r : Nat → Nat) (s : List Nat) : Nat :=
  s.foldl (fun t q => max t (r q)) 0

/-- Schedule ONE operation, as soon as possible.  It runs one tick after the latest wire it
    touches; every wire in its support becomes busy until that tick. -/
def Sched.step (st : Sched) (s : List Nat) : Sched :=
  { ready := fun q => if q ∈ s then startAt st.ready s + 1 else st.ready q
  , depth := max st.depth (startAt st.ready s + 1) }

/-- Schedule a list of operations, in program order. -/
def Sched.run : List (List Nat) → Sched → Sched
  | [],      st => st
  | s :: ss, st => Sched.run ss (st.step s)

/-- The empty schedule: every wire free at tick 0, zero layers. -/
def Sched.init : Sched := { ready := fun _ => 0, depth := 0 }

/-- **ALL-GATE DEPTH of an operation list.**  `List (List Nat) → Nat`: it never sees a `Circ`. -/
def depthOfOps (ops : List (List Nat)) : Nat := (Sched.run ops Sched.init).depth

/-- The wire supports of a circuit's operations, in program order — `Layering.opSupports` with the
    Toffoli tag dropped.  `none` in exactly the places `Circ.cost?` is `none`. -/
def opWires (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Option (List (List Nat)) :=
  (opSupports env aenv 0 [] [] c).map (List.map Prod.snd)

/-- **ALL-GATE CIRCUIT DEPTH.**  `Circ → Option Nat` — a static analysis of the syntax, in the same
    class as `Circ.cost?` and `Circ.wireBound` (`NORM.md` §2), not a semantics. -/
def gateDepth (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Option Nat :=
  (opWires env aenv c).map depthOfOps

/-! ### §3.2.1 The scheduler lemmas -/

/-- A fold of `max` over wires that are all free at or before `acc` does not move `acc`. -/
theorem foldl_max_of_le (r : Nat → Nat) :
    ∀ (s : List Nat) (acc : Nat), (∀ q ∈ s, r q ≤ acc) →
      s.foldl (fun t q => max t (r q)) acc = acc := by
  intro s
  induction s with
  | nil => intro acc _; rfl
  | cons a s ih =>
      intro acc h
      have ha : r a ≤ acc := h a List.mem_cons_self
      show s.foldl (fun t q => max t (r q)) (max acc (r a)) = acc
      rw [Nat.max_eq_left ha]
      exact ih acc (fun q hq => h q (List.mem_cons_of_mem a hq))

/-- **FRESH WIRES START AT TICK 0.** -/
theorem startAt_eq_zero (r : Nat → Nat) (s : List Nat) (h : ∀ q ∈ s, r q = 0) :
    startAt r s = 0 :=
  foldl_max_of_le r s 0 (fun q hq => by rw [h q hq])

/-- A one-wire operation starts when that wire is free. -/
theorem startAt_singleton (r : Nat → Nat) (q : Nat) : startAt r [q] = r q := by
  show max 0 (r q) = r q
  exact Nat.zero_max (r q)

/-- **★★★ DISJOINT SUPPORTS ⇒ ONE LAYER.**  If no operation shares a wire with any later one, and
    every wire they touch starts free, a NON-EMPTY list schedules into a SINGLE layer.

    This is §B1's depth obligation in its general form: the disjointness is a HYPOTHESIS, not an
    annotation, and it is the only thing standing between depth `1` and depth `n`. -/
theorem run_depth_of_pairwiseDisjoint :
    ∀ (ops : List (List Nat)) (st : Sched),
      (∀ s ∈ ops, ∀ q ∈ s, st.ready q = 0) →
      ops.Pairwise (fun a b => ∀ q, q ∈ a → q ∉ b) →
      ops ≠ [] →
      (Sched.run ops st).depth = max st.depth 1 := by
  intro ops
  induction ops with
  | nil => intro _ _ _ h; exact absurd rfl h
  | cons s ss ih =>
      intro st hz hp _
      have hs0 : startAt st.ready s = 0 :=
        startAt_eq_zero _ _ (fun q hq => hz s List.mem_cons_self q hq)
      have hstep_depth : (st.step s).depth = max st.depth 1 := by
        show max st.depth (startAt st.ready s + 1) = _
        rw [hs0]
      have hpair : ∀ b ∈ ss, ∀ q, q ∈ s → q ∉ b := (List.pairwise_cons.mp hp).1
      have hz' : ∀ b ∈ ss, ∀ q ∈ b, (st.step s).ready q = 0 := by
        intro b hb q hq
        have hqs : q ∉ s := fun hqs => (hpair b hb q hqs) hq
        show (if q ∈ s then startAt st.ready s + 1 else st.ready q) = 0
        rw [if_neg hqs]
        exact hz b (List.mem_cons_of_mem s hb) q hq
      show (Sched.run ss (st.step s)).depth = _
      by_cases hss : ss = []
      · subst hss
        exact hstep_depth
      · rw [ih (st.step s) hz' (List.pairwise_cons.mp hp).2 hss, hstep_depth]
        omega

/-- **THE SAME WIRE, `n` TIMES — READY TIME.**  Each operation pushes the wire's ready time up by
    exactly one. -/
theorem run_ready_of_sameWire (q : Nat) :
    ∀ (n : Nat) (st : Sched),
      (Sched.run (List.replicate n [q]) st).ready q = st.ready q + n := by
  intro n
  induction n with
  | zero => intro st; rfl
  | succ n ih =>
      intro st
      have hstep : (st.step [q]).ready q = st.ready q + 1 := by
        show (if q ∈ [q] then startAt st.ready [q] + 1 else st.ready q) = _
        rw [if_pos (List.mem_singleton_self q), startAt_singleton]
      show (Sched.run (List.replicate n [q]) (st.step [q])).ready q = _
      rw [ih (st.step [q]), hstep]
      omega

/-- **★★★ ONE WIRE ⇒ NO PARALLELISM.**  `n+1` operations on the SAME wire schedule into `n+1`
    layers.  This is §B2's depth claim, and the deliberate contrast to
    `run_depth_of_pairwiseDisjoint`: same scheduler, opposite answer, and the only difference is
    whether the supports meet. -/
theorem run_depth_of_sameWire (q : Nat) :
    ∀ (n : Nat) (st : Sched),
      (Sched.run (List.replicate (n + 1) [q]) st).depth
        = max st.depth (st.ready q + (n + 1)) := by
  intro n
  induction n with
  | zero =>
      intro st
      show (Sched.run [] (st.step [q])).depth = _
      show max st.depth (startAt st.ready [q] + 1) = _
      rw [startAt_singleton]
  | succ n ih =>
      intro st
      have hstep_ready : (st.step [q]).ready q = st.ready q + 1 := by
        show (if q ∈ [q] then startAt st.ready [q] + 1 else st.ready q) = _
        rw [if_pos (List.mem_singleton_self q), startAt_singleton]
      have hstep_depth : (st.step [q]).depth = max st.depth (st.ready q + 1) := by
        show max st.depth (startAt st.ready [q] + 1) = _
        rw [startAt_singleton]
      show (Sched.run (List.replicate (n + 1) [q]) (st.step [q])).depth = _
      rw [ih (st.step [q]), hstep_ready, hstep_depth]
      omega

/-! ### §3.2.2 From the circuit to the operation list

Three extraction theorems, all by induction on the trip count, all at an ABSTRACT wire function. -/

/-- **THE HADAMARD BAND'S OPERATIONS.**  `n` operations, each on one wire, in program order.  Note
    the `false` tag: `Layering` does not charge a Hadamard as a Toffoli, which is exactly what
    `hBand_toffoliDepth_blind` turns into a proof that the shipped depth cannot see this band. -/
theorem opSupports_unrollAsc_H (env : VarEnv) (aenv : ArrEnv) (w : Nat → Nat) :
    ∀ n, opSupports env aenv 0 [] [] (unrollAsc (fun k => Circ.H (.lit (w k))) n)
        = some ((List.range n).map (fun k => (false, [w k]))) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      show (match opSupports env aenv 0 [] [] (unrollAsc (fun k => Circ.H (.lit (w k))) n),
                  opSupports env aenv 0 [] [] (Circ.H (.lit (w n))) with
            | some x, some y => some (x ++ y)
            | _, _ => none) = _
      rw [show opSupports env aenv 0 [] [] (unrollAsc (fun k => Circ.H (.lit (w k))) n)
            = some ((List.range n).map (fun k => (false, [w k]))) from ih]
      show some ((List.range n).map (fun k => ((false, [w k]) : Bool × List Nat))
              ++ [(false, [0 + w n])]) = _
      rw [Nat.zero_add, List.range_succ, List.map_append]
      rfl

/-- The same extraction for the CONSTANT-wire band — the §3.2.4 negative control. -/
theorem opSupports_unrollAsc_H_const (env : VarEnv) (aenv : ArrEnv) (b : Nat) :
    ∀ n, opSupports env aenv 0 [] [] (unrollAsc (fun _ => Circ.H (.lit b)) n)
        = some (List.replicate n (false, [b])) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      show (match opSupports env aenv 0 [] [] (unrollAsc (fun _ => Circ.H (.lit b)) n),
                  opSupports env aenv 0 [] [] (Circ.H (.lit b)) with
            | some x, some y => some (x ++ y)
            | _, _ => none) = _
      rw [show opSupports env aenv 0 [] [] (unrollAsc (fun _ => Circ.H (.lit b)) n)
            = some (List.replicate n (false, [b])) from ih]
      show some (List.replicate n ((false, [b]) : Bool × List Nat) ++ [(false, [0 + b])]) = _
      rw [Nat.zero_add, ← List.replicate_succ']

/-- **THE PHASE LADDER'S OPERATIONS.**  `n` operations, all on the SAME wire — which is what makes
    the schedule serial.  The rotation index is irrelevant to the support, and the statement shows
    it: `m` does not appear on the right. -/
theorem opSupports_unrollAsc_Rz (env : VarEnv) (aenv : ArrEnv) (q : Nat) (m : Nat → Nat) :
    ∀ n, opSupports env aenv 0 [] [] (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n)
        = some (List.replicate n (false, [q])) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      show (match opSupports env aenv 0 [] []
                    (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n),
                  opSupports env aenv 0 [] [] (Circ.Rz (.lit q) (.lit (m n))) with
            | some x, some y => some (x ++ y)
            | _, _ => none) = _
      rw [show opSupports env aenv 0 [] [] (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n)
            = some (List.replicate n (false, [q])) from ih]
      show some (List.replicate n ((false, [q]) : Bool × List Nat) ++ [(false, [0 + q])]) = _
      rw [Nat.zero_add, ← List.replicate_succ']

/-! ### §3.2.3 The depth of each gadget -/

/-- The band's wire supports are pairwise disjoint.  ★ THIS IS THE DEPTH OBLIGATION: the wires
    `base + i` are distinct because `i ↦ base + i` is injective and `List.range n` has no
    duplicates. -/
theorem bandOps_pairwiseDisjoint (base n : Nat) :
    ((List.range n).map (fun k => [base + k])).Pairwise (fun a b => ∀ q, q ∈ a → q ∉ b) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ (List.nodup_range (n := n))
  intro i j hij q hq hq'
  rw [List.mem_singleton] at hq hq'
  omega

/-- The band's operation list is non-empty at every positive width. -/
theorem bandOps_ne_nil (base n : Nat) :
    ((List.range (n + 1)).map (fun k => [base + k])) ≠ [] := by
  intro hcon
  have hl := congrArg List.length hcon
  rw [List.length_map, List.length_range] at hl
  exact Nat.succ_ne_zero n hl

/-- **DEPTH 1, on the operation list.**  A band of `n+1` distinct wires is ONE layer. -/
theorem depthOfOps_band (base n : Nat) :
    depthOfOps ((List.range (n + 1)).map (fun k => [base + k])) = 1 := by
  show (Sched.run ((List.range (n + 1)).map (fun k => [base + k])) Sched.init).depth = 1
  rw [run_depth_of_pairwiseDisjoint ((List.range (n + 1)).map (fun k => [base + k])) Sched.init
      (fun _ _ _ _ => rfl) (bandOps_pairwiseDisjoint base (n + 1)) (bandOps_ne_nil base n)]
  show max 0 1 = 1
  omega

/-- **DEPTH `n`, on the operation list.**  `n+1` operations on one wire are `n+1` layers. -/
theorem depthOfOps_sameWire (q n : Nat) :
    depthOfOps (List.replicate (n + 1) [q]) = n + 1 := by
  show (Sched.run (List.replicate (n + 1) [q]) Sched.init).depth = n + 1
  rw [run_depth_of_sameWire q n Sched.init]
  show max 0 (0 + (n + 1)) = n + 1
  omega

/-- **★★★★★ §B1's `R` — DEPTH.**  The parallel Hadamard layer, elaborated by the shipped
    elaborator, has ALL-GATE DEPTH **1** at every width `n+1`, every base, every environment.

    `n+1` gates, ONE layer.  The proof routes through `run_depth_of_pairwiseDisjoint`, whose
    disjointness hypothesis is discharged by `bandOps_pairwiseDisjoint` — so the parallelism is
    EARNED, not assumed. -/
theorem hLayer_R_depth (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) (base n : Nat)
    (hb : (GExpr.var bv).eval env aenv = base) (hn : (GExpr.var nv).eval env aenv = n + 1) :
    gateDepth env aenv (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv)) = some 1 := by
  have he := Ex1.elab_hLayer genv aenv f env bv nv iv hne
  rw [hb, hn] at he
  show (opWires env aenv (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv))).map depthOfOps
      = some 1
  show ((opSupports env aenv 0 [] [] (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv))).map
      (List.map Prod.snd)).map depthOfOps = some 1
  rw [he, opSupports_unrollAsc_H env aenv (fun k => base + k) (n + 1)]
  show some (depthOfOps (((List.range (n + 1)).map
      (fun k => ((false, [base + k]) : Bool × List Nat))).map Prod.snd)) = some 1
  rw [List.map_map]
  show some (depthOfOps ((List.range (n + 1)).map (fun k => [base + k]))) = some 1
  rw [depthOfOps_band base n]

/-- **ZERO TRIP, DEPTH.**  A zero-width band is zero layers — computed, not omitted. -/
theorem hLayer_R_depth_zero (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false)
    (h0 : (GExpr.var nv).eval env aenv = 0) :
    gateDepth env aenv (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv)) = some 0 := by
  have he := Ex1.elab_hLayer genv aenv f env bv nv iv hne
  rw [h0] at he
  show ((opSupports env aenv 0 [] [] (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv))).map
      (List.map Prod.snd)).map depthOfOps = some 0
  rw [he, opSupports_unrollAsc_H env aenv _ 0]
  rfl

/-- **★★★★★ §B2's `R` — DEPTH.**  The phase ladder has ALL-GATE DEPTH **`n+1`**: `n+1` gates,
    `n+1` layers, NO parallelism.  ∀ target wire, ∀ index expression, ∀ width.

    ★ This is the deliberate contrast to `hLayer_R_depth`.  Same scheduler, same extraction, same
    gate-count shape — and the opposite answer, because the supports are equal instead of
    disjoint. -/
theorem rzLadder_R_depth (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (qv nv iv : String) (ke : GExpr) (hne : (iv == qv) = false) (q n : Nat)
    (hq : (GExpr.var qv).eval env aenv = q) (hn : (GExpr.var nv).eval env aenv = n + 1) :
    gateDepth env aenv (elabAt genv aenv (f + 2) env (rzLadder qv nv iv ke)) = some (n + 1) := by
  have he := elab_rzLadder genv aenv f env qv nv iv ke hne
  rw [hq, hn] at he
  show ((opSupports env aenv 0 [] [] (elabAt genv aenv (f + 2) env (rzLadder qv nv iv ke))).map
      (List.map Prod.snd)).map depthOfOps = some (n + 1)
  rw [he, opSupports_unrollAsc_Rz env aenv q (fun k => ke.eval ((iv, k) :: env) aenv) (n + 1)]
  show some (depthOfOps ((List.replicate (n + 1) ((false, [q]) : Bool × List Nat)).map Prod.snd))
      = some (n + 1)
  rw [List.map_replicate, depthOfOps_sameWire q n]

/-! ### §3.2.4 ★ THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- **★★★ SAME COUNT, DEPTH `n+1` INSTEAD OF `1`.**  Delete the `+ iv` from the band's wire
    expression and the layer collapses to a serial chain.

    Paired with `hLayerCollapsed_R_count` (which is `{cliff := n}`, identical to `hLayer`'s), this
    is what makes the depth-1 claim non-vacuous: a depth analysis reporting `1` here would be
    reporting the parallelism of a circuit nobody is running. -/
theorem hLayerCollapsed_R_depth (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) (base n : Nat)
    (hb : (GExpr.var bv).eval env aenv = base) (hn : (GExpr.var nv).eval env aenv = n + 1) :
    gateDepth env aenv (elabAt genv aenv (f + 2) env (hLayerCollapsed bv nv iv))
      = some (n + 1) := by
  have he := elab_hLayerCollapsed genv aenv f env bv nv iv hne
  rw [hb, hn] at he
  show ((opSupports env aenv 0 [] [] (elabAt genv aenv (f + 2) env (hLayerCollapsed bv nv iv))).map
      (List.map Prod.snd)).map depthOfOps = some (n + 1)
  rw [he, opSupports_unrollAsc_H_const env aenv base (n + 1)]
  show some (depthOfOps ((List.replicate (n + 1) ((false, [base]) : Bool × List Nat)).map Prod.snd))
      = some (n + 1)
  rw [List.map_replicate, depthOfOps_sameWire base n]

/-! ### §3.2.5 ★ WHY THE MERGE WAS NECESSARY — the shipped depth is BLIND here -/

/-- A `false`-tagged operation occupies no layer: `stepSched` leaves the histogram alone. -/
theorem stepSched_counts_of_false (st : SchedSt) (op : Bool × List Nat) (h : op.1 = false) :
    (stepSched st op).counts = st.counts := by
  simp only [stepSched, h, Bool.false_eq_true, if_false]

/-- …so a whole list of them leaves it alone. -/
theorem foldl_stepSched_counts_of_false :
    ∀ (ops : List (Bool × List Nat)), (∀ o ∈ ops, o.1 = false) →
      ∀ st : SchedSt, (ops.foldl stepSched st).counts = st.counts := by
  intro ops
  induction ops with
  | nil => intro _ st; rfl
  | cons o os ih =>
      intro h st
      show (os.foldl stepSched (stepSched st o)).counts = st.counts
      rw [ih (fun p hp => h p (List.mem_cons_of_mem o hp)) (stepSched st o),
        stepSched_counts_of_false st o (h o List.mem_cons_self)]

/-- **★★★ THE SHIPPED TOFFOLI DEPTH OF AN n-HADAMARD BAND IS `0`.**  Not `1`, not `n`: the analysis
    cannot see the band at all, because `H` is not a Toffoli.

    This is the whole justification for §3.2, PROVED rather than asserted, and it is why §B1's `R`
    could not have been discharged by reusing `Layering.toffoliDepth`. -/
theorem hBand_toffoliDepth_blind (env : VarEnv) (aenv : ArrEnv) (w : Nat → Nat) (n : Nat) :
    toffoliDepth env aenv (unrollAsc (fun k => Circ.H (.lit (w k))) n) = 0 := by
  have hs : supportsOf env aenv (unrollAsc (fun k => Circ.H (.lit (w k))) n)
      = (List.range n).map (fun k => (false, [w k])) := by
    show (opSupports env aenv 0 [] [] (unrollAsc (fun k => Circ.H (.lit (w k))) n)).getD [] = _
    rw [opSupports_unrollAsc_H env aenv w n]
    rfl
  show (layerWidthsOf (Circ.wireBound env aenv (unrollAsc (fun k => Circ.H (.lit (w k))) n) + 1)
        (supportsOf env aenv (unrollAsc (fun k => Circ.H (.lit (w k))) n))).length = 0
  rw [hs]
  show ((((List.range n).map (fun k => ((false, [w k]) : Bool × List Nat))).foldl stepSched
      { ready := Array.replicate _ 0, counts := #[] }).counts.toList).length = 0
  rw [foldl_stepSched_counts_of_false _
    (by intro o ho
        rw [List.mem_map] at ho
        obtain ⟨k, _, hk⟩ := ho
        rw [← hk]) _]
  rfl

/-- The same blindness for the phase ladder. -/
theorem rzLadder_toffoliDepth_blind (env : VarEnv) (aenv : ArrEnv) (q : Nat) (m : Nat → Nat)
    (n : Nat) :
    toffoliDepth env aenv (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n) = 0 := by
  have hs : supportsOf env aenv (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n)
      = List.replicate n (false, [q]) := by
    show (opSupports env aenv 0 [] []
        (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n)).getD [] = _
    rw [opSupports_unrollAsc_Rz env aenv q m n]
    rfl
  show (layerWidthsOf (Circ.wireBound env aenv
        (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n) + 1)
        (supportsOf env aenv (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n))).length = 0
  rw [hs]
  show (((List.replicate n ((false, [q]) : Bool × List Nat)).foldl stepSched
      { ready := Array.replicate _ 0, counts := #[] }).counts.toList).length = 0
  rw [foldl_stepSched_counts_of_false _
    (by intro o ho; rw [List.eq_of_mem_replicate ho]) _]
  rfl

/-! ### §3.2.6 ⚠ UNTRUSTED COLUMN — concrete `#guard`s, NOT kernel-checked claims

★ Everything above this point is a ∀-parametric theorem.  The five lines below are `#guard`s at
CONCRETE circuits: they are evaluations, not proofs, and nothing in this file depends on them.
They exist for one reason — to check that the new scheduler is not degenerate, by pinning it
against `Layering.toffoliDepth` on the circuits where the two questions COINCIDE.

  * on a Toffoli-only circuit every operation is charged, so the two depths must AGREE;
  * on a Clifford-only circuit `toffoliDepth` must be `0` while `gateDepth` is not;
  * on a mixed circuit `gateDepth` must EXCEED `toffoliDepth` by exactly the Clifford layers. -/

section UntrustedGuards
open GExpr Circ

-- Toffoli-only, disjoint: both analyses say ONE layer.
#guard gateDepth [] [] (Circ.CCX (lit 0) (lit 1) (lit 2) ⨾ Circ.CCX (lit 3) (lit 4) (lit 5))
        == some 1
      && toffoliDepth [] [] (Circ.CCX (lit 0) (lit 1) (lit 2) ⨾ Circ.CCX (lit 3) (lit 4) (lit 5))
        == 1

-- Toffoli-only, shared target: both analyses say TWO layers.
#guard gateDepth [] [] (Circ.CCX (lit 1) (lit 2) (lit 0) ⨾ Circ.CCX (lit 3) (lit 4) (lit 0))
        == some 2
      && toffoliDepth [] [] (Circ.CCX (lit 1) (lit 2) (lit 0) ⨾ Circ.CCX (lit 3) (lit 4) (lit 0))
        == 2

-- A Hadamard band: ONE layer here, ZERO on the shipped analysis (D1).
#guard gateDepth [] [] (Circ.H (lit 0) ⨾ Circ.H (lit 1) ⨾ Circ.H (lit 2)) == some 1
      && toffoliDepth [] [] (Circ.H (lit 0) ⨾ Circ.H (lit 1) ⨾ Circ.H (lit 2)) == 0

-- The same three Hadamards on ONE wire: THREE layers, and still zero on the shipped analysis.
#guard gateDepth [] [] (Circ.H (lit 0) ⨾ Circ.H (lit 0) ⨾ Circ.H (lit 0)) == some 3
      && toffoliDepth [] [] (Circ.H (lit 0) ⨾ Circ.H (lit 0) ⨾ Circ.H (lit 0)) == 0

-- A phase ladder: `n` layers here, zero there.
#guard gateDepth [] [] (Circ.Rz (lit 4) (lit 0) ⨾ Circ.Rz (lit 4) (lit 1) ⨾ Circ.Rz (lit 4) (lit 2))
        == some 3
      && toffoliDepth [] []
          (Circ.Rz (lit 4) (lit 0) ⨾ Circ.Rz (lit 4) (lit 1) ⨾ Circ.Rz (lit 4) (lit 2)) == 0

-- Mixed: the CNOT between the two Toffolis serialises them on BOTH analyses, and `gateDepth`
-- charges the CNOT a layer of its own — so `3` here against `2` there, the difference being
-- exactly the Clifford layer the Toffoli-only model neglects by design.
#guard gateDepth [] []
        (Circ.CCX (lit 0) (lit 1) (lit 2) ⨾ Circ.CX (lit 2) (lit 3)
          ⨾ Circ.CCX (lit 3) (lit 4) (lit 5)) == some 3
      && toffoliDepth [] []
        (Circ.CCX (lit 0) (lit 1) (lit 2) ⨾ Circ.CX (lit 2) (lit 3)
          ⨾ Circ.CCX (lit 3) (lit 4) (lit 5)) == 2

end UntrustedGuards

/-! ## §3.3  SPACE, and `A` — ancilla cleanliness

Both gadgets borrow NOTHING.  "None borrowed" is not a remark: it is the statement that every wire
the elaborated gadget touches lies in the band the caller declared, proved on the shipped
`Circ.wires`. -/

/-- Every wire a Hadamard band touches, in program order. -/
theorem wires_unrollAsc_H (env : VarEnv) (aenv : ArrEnv) (w : Nat → Nat) :
    ∀ n, Circ.wires env aenv (unrollAsc (fun k => Circ.H (.lit (w k))) n)
        = (List.range n).map w := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      show Circ.wires env aenv (unrollAsc (fun k => Circ.H (.lit (w k))) n) ++ [w n] = _
      rw [ih, List.range_succ, List.map_append]
      rfl

/-- **§B1's `A` and `space`.**  The band touches EXACTLY the `n` wires `[base, base+n)`, each once,
    and nothing else: no ancilla is borrowed, and no wire is reused. -/
theorem hLayer_A_and_space (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) (base n : Nat)
    (hb : (GExpr.var bv).eval env aenv = base) (hn : (GExpr.var nv).eval env aenv = n) :
    Circ.wires env aenv (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv))
        = (List.range n).map (fun k => base + k)
      ∧ (∀ x ∈ Circ.wires env aenv (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv)),
          base ≤ x ∧ x < base + n)
      ∧ (Circ.wires env aenv (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv))).length = n := by
  have he := Ex1.elab_hLayer genv aenv f env bv nv iv hne
  rw [hb, hn] at he
  have hw : Circ.wires env aenv (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv))
      = (List.range n).map (fun k => base + k) := by
    rw [he, wires_unrollAsc_H env aenv (fun k => base + k) n]
  refine ⟨hw, ?_, ?_⟩
  · intro x hx
    rw [hw, List.mem_map] at hx
    obtain ⟨k, hk, hkx⟩ := hx
    rw [List.mem_range] at hk
    omega
  · rw [hw, List.length_map, List.length_range]

/-- Every wire a phase ladder touches. -/
theorem wires_unrollAsc_Rz (env : VarEnv) (aenv : ArrEnv) (q : Nat) (m : Nat → Nat) :
    ∀ n, Circ.wires env aenv (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n)
        = List.replicate n q := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      show Circ.wires env aenv (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n) ++ [q] = _
      rw [ih, ← List.replicate_succ']

/-- **§B2's `A` and `space`.**  The ladder touches ONE wire — the declared target — however many
    trips it makes.  Nothing borrowed; space `1`, and the `n` gates REUSE that one wire, which is
    the same fact the depth theorem reads as "no parallelism". -/
theorem rzLadder_A_and_space (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (qv nv iv : String) (ke : GExpr) (hne : (iv == qv) = false) (q n : Nat)
    (hq : (GExpr.var qv).eval env aenv = q) (hn : (GExpr.var nv).eval env aenv = n) :
    Circ.wires env aenv (elabAt genv aenv (f + 2) env (rzLadder qv nv iv ke))
        = List.replicate n q
      ∧ (∀ x ∈ Circ.wires env aenv (elabAt genv aenv (f + 2) env (rzLadder qv nv iv ke)),
          x = q) := by
  have he := elab_rzLadder genv aenv f env qv nv iv ke hne
  rw [hq, hn] at he
  have hw : Circ.wires env aenv (elabAt genv aenv (f + 2) env (rzLadder qv nv iv ke))
      = List.replicate n q := by
    rw [he, wires_unrollAsc_Rz env aenv q (fun k => ke.eval ((iv, k) :: env) aenv) n]
  exact ⟨hw, fun x hx => List.eq_of_mem_replicate (by rw [← hw]; exact hx)⟩

/-! # §4. LAYER 2 — THE TARGET

★ `Circ` does not appear anywhere in §4.  Delete §1-§3 and §4 still compiles: it is ordinary linear
algebra on the repo's `BaseCom` / `BaseUCom` / `f_to_vec`. -/

/-- The `BaseCom` a phase ladder lowers to: `n` `Rz` at angles `θ 0 … θ (n-1)`, all on wire `q`. -/
noncomputable def rzChainCom (dim q : Nat) (θ : Nat → ℝ) : Nat → BaseCom dim
  | 0     => Com.cskip
  | k + 1 => Com.useq (rzChainCom dim q θ k) (Com.embedU (BaseUCom.Rz (θ k) q))

/-- The same chain as a `BaseUCom` — the measurement-free reading. -/
noncomputable def rzChainU (dim q : Nat) (θ : Nat → ℝ) : Nat → BaseUCom dim
  | 0     => BaseUCom.SKIP
  | k + 1 => UCom.seq (rzChainU dim q θ k) (BaseUCom.Rz (θ k) q)

/-- **THE CHAIN IS UNITARY.**  Discharged on `FormalRV.QParam.comUnitary`, the repo's `BaseCom →
    BaseUCom` extractor — not on a new one. -/
theorem comUnitary_rzChainCom (dim q : Nat) (θ : Nat → ℝ) :
    ∀ n, comUnitary (rzChainCom dim q θ n) = some (rzChainU dim q θ n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact comUnitary_useq ih (comUnitary_embedU _)

/-- `uc_eval` of a single `Rz` is the padded rotation — the bridge Core's phase lemmas are stated
    against. -/
theorem uc_eval_Rz_eq_pad (dim q : Nat) (lam : ℝ) :
    uc_eval (BaseUCom.Rz lam q : BaseUCom dim) = pad_u dim q (rotation 0 0 lam) := rfl

/-- **★★★★★★ §B2's `S`, ON THE TARGET.**  A ladder of `n` `Rz` on one wire multiplies a basis
    state by the PRODUCT of its phases — i.e. by `exp(i · Σ_k θ_k)` when the target bit is set, and
    by `1` when it is not.

    ∀ `dim`, ∀ wire `q < dim`, ∀ angle sequence `θ`, ∀ basis state `f`, ∀ length `n`.

    The only quantum input is Core's `f_to_vec_Rz_uc_eval`; everything else is exponential
    bookkeeping.  ⚠ This statement is UNSTATABLE on any rail that drops `Rz` — see §7 D3. -/
theorem rzChainU_on_basis (dim q : Nat) (hq : q < dim) (hd : 0 < dim) (θ : Nat → ℝ)
    (f : Nat → Bool) :
    ∀ n, uc_eval (rzChainU dim q θ n) * f_to_vec dim f
        = (if f q then Complex.exp (((∑ k ∈ Finset.range n, θ k : ℝ) : ℂ) * Complex.I) else 1)
          • f_to_vec dim f := by
  intro n
  induction n with
  | zero =>
      show uc_eval (BaseUCom.SKIP : BaseUCom dim) * f_to_vec dim f = _
      rw [show (BaseUCom.SKIP : BaseUCom dim) = BaseUCom.ID 0 from rfl, uc_eval_ID_eq_one hd,
        Matrix.one_mul, Finset.sum_range_zero]
      cases hf : f q <;> simp
  | succ n ih =>
      show uc_eval (UCom.seq (rzChainU dim q θ n) (BaseUCom.Rz (θ n) q)) * f_to_vec dim f = _
      rw [uc_eval_seq_mul, ih, mul_smul_state, f_to_vec_Rz_uc_eval dim q hq (θ n) f, smul_smul,
        Finset.sum_range_succ]
      congr 1
      cases hf : f q
      · simp
      · simp only [if_true]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring

/-- **`W` IS LOAD-BEARING — NEGATIVE CONTROL, PARAMETRIC IN `n`.**  If the target wire is at or past
    the register width, the chain's matrix is literally `0` (`pad_u` returns `0` out of range).  So
    `q < dim` above is not decoration: dropping it makes the theorem FALSE, not vacuous.  `Circ`
    cannot express this hypothesis at all. -/
theorem rzChainU_out_of_range (dim q : Nat) (h : dim ≤ q) (θ : Nat → ℝ) (n : Nat) :
    uc_eval (rzChainU dim q θ (n + 1)) = 0 := by
  show uc_eval (BaseUCom.Rz (θ n) q : BaseUCom dim) * uc_eval (rzChainU dim q θ n) = 0
  rw [uc_eval_Rz_eq_pad, pad_u_ill_typed _ h, Matrix.zero_mul]

/-! ### §4.1 The phase is CONDITIONAL — which is the whole content

A phase applied to EVERY basis state is a global phase and is invisible in the density semantics.
The claim above has content because the phase is applied only when `f q` is set: on a
superposition it is a RELATIVE phase, and the output ket is a different vector. -/

/-- A computational basis state is never the zero vector. -/
theorem f_to_vec_ne_zero (dim : Nat) (f : Nat → Bool) : f_to_vec dim f ≠ 0 := by
  intro h
  have hlt : funbool_to_nat dim f < 2 ^ dim := funbool_to_nat_lt dim f
  have hone : (f_to_vec dim f) ⟨funbool_to_nat dim f, hlt⟩ 0 = 1 := by
    show basis_vector (2 ^ dim) (funbool_to_nat dim f) ⟨funbool_to_nat dim f, hlt⟩ 0 = 1
    rw [basis_vector_apply, if_pos rfl]
  rw [h] at hone
  simp at hone

/-- **★★★ THE LADDER IS A RELATIVE PHASE, NOT A GLOBAL ONE.**  On the superposition
    `|f₀⟩ + |f₁⟩` — the same wires, with the target bit `0` and `1` — the ladder returns
    `|f₀⟩ + c·|f₁⟩`.

    This is where the phase survives, and it is the reason the ket-level statement is the one with
    content. -/
theorem rzChainU_relative_phase (dim q : Nat) (hq : q < dim) (hd : 0 < dim) (θ : Nat → ℝ)
    (f : Nat → Bool) (n : Nat) :
    uc_eval (rzChainU dim q θ n)
        * (f_to_vec dim (update f q false) + f_to_vec dim (update f q true))
      = f_to_vec dim (update f q false)
        + (Complex.exp (((∑ k ∈ Finset.range n, θ k : ℝ) : ℂ) * Complex.I))
          • f_to_vec dim (update f q true) := by
  rw [Matrix.mul_add, rzChainU_on_basis dim q hq hd θ (update f q false) n,
    rzChainU_on_basis dim q hq hd θ (update f q true) n]
  simp

/-- …and the phase is `1` only when the accumulated angle is trivial: if the ladder leaves that
    superposition alone, `c = 1`.  ⇒ §B2's `N` has a genuine falsifier. -/
theorem rzChainU_moves (dim q : Nat) (hq : q < dim) (hd : 0 < dim) (θ : Nat → ℝ)
    (f : Nat → Bool) (n : Nat)
    (h : uc_eval (rzChainU dim q θ n)
          * (f_to_vec dim (update f q false) + f_to_vec dim (update f q true))
        = f_to_vec dim (update f q false) + f_to_vec dim (update f q true)) :
    Complex.exp (((∑ k ∈ Finset.range n, θ k : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [rzChainU_relative_phase dim q hq hd θ f n] at h
  have h1 : (Complex.exp (((∑ k ∈ Finset.range n, θ k : ℝ) : ℂ) * Complex.I))
        • f_to_vec dim (update f q true) = f_to_vec dim (update f q true) :=
    add_left_cancel h
  have h2 : (Complex.exp (((∑ k ∈ Finset.range n, θ k : ℝ) : ℂ) * Complex.I) - 1)
        • f_to_vec dim (update f q true) = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  rcases smul_eq_zero.mp h2 with hc | hv
  · linear_combination hc
  · exact absurd hv (f_to_vec_ne_zero dim (update f q true))

/-! ### §4.2 A CONCRETE, NON-TRIVIAL PHASE — so `N` is witnessed, not merely conditional -/

/-- `Circ.Rz q 0` is `Z`: its angle is `-π` and its phase is `-1 ≠ 1`. -/
theorem ladderAngle_zero_phase :
    Complex.exp (((-(Real.pi / (2 : ℝ) ^ (0 : Nat)) : ℝ) : ℂ) * Complex.I) = -1 := by
  rw [pow_zero, div_one]
  rw [show (((-Real.pi : ℝ)) : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by push_cast; ring]
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-! # §5. COMPOSITION — the C-specs

§2 says which circuit the parametric term denotes.  The shipped lowering sends it to a `BaseCom`.
§4 says what that object does to a state.  Here — and NOWHERE ELSE in this file — do a `Circ` and
a state appear in the same statement. -/

/-! ## §5.1 §B1's `S` — CITED, NOT RESTATED

`Ex1.hLayer_uniform_superposition` (`FormalRV/QParam/Ex1_ParallelH.lean`) already proves, at abstract
`dim`, abstract `base`, abstract `n` with `base + n ≤ dim`, that the gadget lowers to the Hadamard
band and takes |0…0⟩ to the uniform superposition over that band.  `SPEC_NORM.md` rule 4 forbids
restating it here.  What this file contributes to §B1 is its `R` (§3), which did not exist.  The
theorem below JOINS the two — the same gadget, both specifications, one statement — without
re-proving either. -/

/-- **★★★★★ §B1 COMPLETE: `S` (cited) AND `R` (proved here), at one gadget.**

    For every register width, band base and band width `n+1` with `base + (n+1) ≤ dim`:

      (S) the gadget lowers to the Hadamard band and takes |0…0⟩⟨0…0| to |ψ⟩⟨ψ| with
          `ψ = 2^(-(n+1)/2) Σ_x |x⟩` over the band — `Ex1.hLayer_uniform_superposition`, cited;
      (R) its cost is exactly `n+1` Clifford and nothing else, its ALL-GATE DEPTH is **1**, and it
          touches exactly the `n+1` distinct wires of the band. -/
theorem hLayer_S_and_R
    (genv : GadgetEnv) (aenv : ArrEnv) (f dim : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) (base n : Nat)
    (hb : (GExpr.var bv).eval env aenv = base) (hn : (GExpr.var nv).eval env aenv = n + 1)
    (hfit : base + (n + 1) ≤ dim) :
    (Circ.toBaseCom aenv dim (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv)) env 0
        = some (Ex1.hBandCom dim base (n + 1))
      ∧ c_eval (Ex1.hBandCom dim base (n + 1))
            (Ex1.zeroKet dim * (Ex1.zeroKet dim).conjTranspose)
          = Ex1.uniformBand dim base (n + 1)
            * (Ex1.uniformBand dim base (n + 1)).conjTranspose)
    ∧ Circ.cost? env aenv (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv))
        = some { cliff := n + 1 }
    ∧ gateDepth env aenv (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv)) = some 1
    ∧ Circ.wires env aenv (elabAt genv aenv (f + 2) env (Ex1.hLayer bv nv iv))
        = (List.range (n + 1)).map (fun k => base + k) :=
  ⟨Ex1.hLayer_uniform_superposition genv aenv f dim env bv nv iv hne base (n + 1) hb hn hfit,
   hLayer_R_count genv aenv f env bv nv iv hne base (n + 1) hb hn,
   hLayer_R_depth genv aenv f env bv nv iv hne base n hb hn,
   (hLayer_A_and_space genv aenv f env bv nv iv hne base (n + 1) hb hn).1⟩

/-! ## §5.2 §B2's `S` — the phase ladder, end to end -/

/-- **THE LOWERING BRIDGE FOR THE LADDER.**  The elaborated ladder lowers, at an ARBITRARY `off`,
    to `rzChainCom` at the shifted wire, with the angle of trip `k` read off its rotation index:
    `θ k = -π / 2^(m k)`, exactly the convention `Circ.toBaseCom` documents. -/
theorem toBaseCom_unrollAsc_Rz (aenv : ArrEnv) (dim q : Nat) (env : VarEnv) (off : Nat)
    (m : Nat → Nat) :
    ∀ n, Circ.toBaseCom aenv dim (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n) env off
        = some (rzChainCom dim (off + q) (fun k => -(Real.pi / (2 : ℝ) ^ (m k))) n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      show (match Circ.toBaseCom aenv dim
                    (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n) env off,
                  Circ.toBaseCom aenv dim (Circ.Rz (.lit q) (.lit (m n))) env off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) = _
      rw [show Circ.toBaseCom aenv dim (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) n)
                env off
            = some (rzChainCom dim (off + q) (fun k => -(Real.pi / (2 : ℝ) ^ (m k))) n) from ih]
      rfl

/-- §2 ∘ lowering: the gadget, elaborated and then lowered by the shipped lowering.  Still no
    state. -/
theorem rzLadder_lowers (genv : GadgetEnv) (aenv : ArrEnv) (f dim : Nat) (env : VarEnv)
    (qv nv iv : String) (ke : GExpr) (hne : (iv == qv) = false) (q n : Nat)
    (hq : (GExpr.var qv).eval env aenv = q) (hn : (GExpr.var nv).eval env aenv = n) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 2) env (rzLadder qv nv iv ke)) env 0
      = some (rzChainCom dim q
          (fun k => -(Real.pi / (2 : ℝ) ^ (ke.eval ((iv, k) :: env) aenv))) n) := by
  have he := elab_rzLadder genv aenv f env qv nv iv ke hne
  rw [hq, hn] at he
  rw [he, toBaseCom_unrollAsc_Rz aenv dim q env 0
    (fun k => ke.eval ((iv, k) :: env) aenv) n, Nat.zero_add]

/-- **★★★★★★ §B2's `S`, END TO END — THE C-SPEC.**

    For EVERY register width `dim > 0`, EVERY target wire `q < dim`, EVERY loop width `n`, EVERY
    index expression `ke`, EVERY environment and EVERY fuel:

      (1) the gadget elaborates and lowers to the `n`-gate phase chain on wire `q`;
      (2) that chain is measurement-free, so the repo's `BaseCom → BaseUCom` extractor names its
          unitary; and
      (3) that unitary multiplies a basis state by the PRODUCT of its `n` phases —
              `|x⟩ ↦ exp(i · Σ_{k<n} −π/2^(m k)) |x⟩`  when `x_q = 1`,  `|x⟩` otherwise,
          where `m k` is the rotation index of trip `k`.

    Nothing is instantiated: `n` is a variable and the proof never unrolls a loop at a number. -/
theorem rzLadder_S (genv : GadgetEnv) (aenv : ArrEnv) (f dim : Nat) (env : VarEnv)
    (qv nv iv : String) (ke : GExpr) (hne : (iv == qv) = false) (q n : Nat)
    (hq : (GExpr.var qv).eval env aenv = q) (hn : (GExpr.var nv).eval env aenv = n)
    (hqd : q < dim) (hd : 0 < dim) (fb : Nat → Bool) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 2) env (rzLadder qv nv iv ke)) env 0
        = some (rzChainCom dim q
            (fun k => -(Real.pi / (2 : ℝ) ^ (ke.eval ((iv, k) :: env) aenv))) n)
      ∧ comUnitary (rzChainCom dim q
            (fun k => -(Real.pi / (2 : ℝ) ^ (ke.eval ((iv, k) :: env) aenv))) n)
          = some (rzChainU dim q
            (fun k => -(Real.pi / (2 : ℝ) ^ (ke.eval ((iv, k) :: env) aenv))) n)
      ∧ uc_eval (rzChainU dim q
            (fun k => -(Real.pi / (2 : ℝ) ^ (ke.eval ((iv, k) :: env) aenv))) n)
          * f_to_vec dim fb
        = (if fb q then
            Complex.exp
              (((∑ k ∈ Finset.range n,
                  -(Real.pi / (2 : ℝ) ^ (ke.eval ((iv, k) :: env) aenv)) : ℝ) : ℂ) * Complex.I)
           else 1) • f_to_vec dim fb :=
  ⟨rzLadder_lowers genv aenv f dim env qv nv iv ke hne q n hq hn,
   comUnitary_rzChainCom dim q _ n,
   rzChainU_on_basis dim q hqd hd _ fb n⟩

/-- **THE DENSITY READING**, through the previous lane's adequacy theorem — and the reason the KET
    statement above is the one with content: on a basis input the ladder's phase is GLOBAL, so the
    density channel does not see it.  `rzChainU_relative_phase` is where the phase survives. -/
theorem rzLadder_S_density (dim q : Nat) (hd : 0 < dim) (θ : Nat → ℝ) (n : Nat)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (rzChainCom dim q θ n) (v * vᴴ)
      = (uc_eval (rzChainU dim q θ n) * v) * (uc_eval (rzChainU dim q θ n) * v)ᴴ :=
  c_eval_pure_of_comUnitary hd _ _ (comUnitary_rzChainCom dim q θ n) v

/-! # §6. NON-VACUITY — `N`

Every claim above is paired here with a state it MOVES and a configuration where it is FALSE. -/

/-- **`N` — MOVES (§B2).**  At `n = 1` and rotation index `0` (the `Z` gate), the ladder maps
    `|f₀⟩ + |f₁⟩` to `|f₀⟩ − |f₁⟩`.  ABSTRACT `dim`, ABSTRACT `q`, ABSTRACT `f`. -/
theorem rzLadder_N_moves (dim q : Nat) (hq : q < dim) (hd : 0 < dim) (f : Nat → Bool) :
    uc_eval (rzChainU dim q (fun _ => -(Real.pi / (2 : ℝ) ^ (0 : Nat))) 1)
        * (f_to_vec dim (update f q false) + f_to_vec dim (update f q true))
      = f_to_vec dim (update f q false) - f_to_vec dim (update f q true) := by
  rw [rzChainU_relative_phase dim q hq hd _ f 1, Finset.sum_range_one, ladderAngle_zero_phase,
    neg_one_smul, ← sub_eq_add_neg]

/-- …and it is genuinely a MOVE: the output differs from the input, because a basis state is not
    the zero vector. -/
theorem rzLadder_N_not_identity (dim q : Nat) (hq : q < dim) (hd : 0 < dim) (f : Nat → Bool) :
    uc_eval (rzChainU dim q (fun _ => -(Real.pi / (2 : ℝ) ^ (0 : Nat))) 1)
        * (f_to_vec dim (update f q false) + f_to_vec dim (update f q true))
      ≠ f_to_vec dim (update f q false) + f_to_vec dim (update f q true) := by
  intro h
  have hc := rzChainU_moves dim q hq hd _ f 1 h
  rw [Finset.sum_range_one, ladderAngle_zero_phase] at hc
  norm_num at hc

/-- **`N` — FALSE AT (§B2, `W`).**  At `dim ≤ q` the chain's matrix is `0`, so every `S` statement
    about it is about the zero map, not about a phase.  A PARAMETRIC negative control: it holds at
    every `n+1`. -/
theorem rzLadder_N_false_at_out_of_range (dim q : Nat) (h : dim ≤ q) (θ : Nat → ℝ) (n : Nat)
    (f : Nat → Bool) :
    uc_eval (rzChainU dim q θ (n + 1)) * f_to_vec dim f = 0 := by
  rw [rzChainU_out_of_range dim q h θ n, Matrix.zero_mul]

/-- **`N` — FALSE AT (`θ = 0`).**  `SPECS.md` §B2 names `θ = 0` as the configuration where "the
    gadget moves a state" fails.  Here that is the ZERO-TRIP ladder: the accumulated angle is `0`,
    the phase is `1`, and the chain IS the identity.  True, and computed, not omitted. -/
theorem rzLadder_N_false_at_zero_angle (dim q : Nat) (hq : q < dim) (hd : 0 < dim)
    (f : Nat → Bool) :
    uc_eval (rzChainU dim q (fun _ => (0 : ℝ)) 0) * f_to_vec dim f = f_to_vec dim f := by
  rw [rzChainU_on_basis dim q hq hd _ f 0, Finset.sum_range_zero]
  cases hf : f q <;> simp

/-! # §7. THE DEFECT REGISTER — what this exercise EXPOSED

Each entry names the theorem in this file that witnesses it, or says explicitly that it is a
reading of the source rather than a proof.

* **D1 — THE REPO'S ONLY CIRCUIT-DEPTH ANALYSIS CANNOT SEE `H` OR `Rz`.**
  `Layering.opSupports` tags both `false`, and `Layering.stepSched` gives a `false`-tagged
  operation no layer.  So `toffoliDepth` of an n-Hadamard band is `0` and of an n-`Rz` ladder is
  `0`.  Witnessed: `hBand_toffoliDepth_blind`, `rzLadder_toffoliDepth_blind`,
  `rzLadder_depths_disagree`.  §B1's "depth 1" and §B2's "depth n" are therefore both unstatable on
  the shipped analysis — which is why §3.2 exists, and why it REUSES `opSupports` rather than
  forking the extraction.

* **D2 — `Cost` HAS NO HADAMARD FIELD.**  `Cost` is `{t, toff, cliff, rot, meas}`; `X`, `CX` and
  `H` all land in `cliff` (`xCtrlCost`, `costN?`'s `.H` arm).  So §B1's `R` "exactly `n` Hadamard,
  0 others" is only HALF discharged by the ledger: `hLayer_R_count` proves `{cliff := n}` with
  every other class zero, and the "these `n` Cliffords are Hadamards" half rests on the Layer-1
  equation `Ex1.elab_hLayer`, which exhibits the elaborated term as `n` `Circ.H` leaves and nothing
  else.  ⚠ A per-gate-class census refining `cliff` does not exist in the tree and was NOT built
  here: building one needs a second 18-constructor walk PLUS a soundness link back to `costN?`, and
  an unlinked census is exactly the private-analysis pattern `NORM.md` §3 forbids.  Recorded as an
  OPEN PATH GAP.

* **D3 — `Rz` IS INVISIBLE TO `Circ.writeWires`.**  `writeWires` has arms for `X`, `CX`, `CCX` and
  `measure` and falls through to `[]` for `Rz` (`GateLang.lean:727-743`).  Witnessed below.
  Combined with `Circ.denote`'s erasure of `Rz` (recorded in `NORM.md` §1), this is why §B2's `S`
  is unstatable on the legacy rails: the constructor carrying the claim is dropped before the claim
  can be made.  `Circ.wires` DOES see it (`rz_visible_to_wires`), so two static analyses of the
  same gate disagree about it.

* **D4 — THE ROTATION INDEX IS NOT AN ANGLE, AND THE SPEC READS AS IF IT WERE.**  `SPECS.md` §B2
  writes `Rz θ q`; the language has `Rz q k` with angle `−π/2^k` FIXED by the index
  (`GateLangLower.lean`'s `.Rz` arm).  Every angle in the language is therefore a dyadic multiple
  of `π`, and "`θ ∉ 2πℤ`" — the spec's non-identity condition — is a condition on `k`, not a free
  parameter.  This file quantifies over the ANGLE SEQUENCE `θ` at Layer 2 and over the INDEX
  EXPRESSION `ke` at Layer 1; `rzLadder_S` is where the two are pinned together.

* **D5 — §B2's `R` "count: `n` rotations" IS FALSE FOR THREE OF THE FOUR INDEX CLASSES.**
  `rzCost` charges index `0` (`Z`) and `1` (`S`) as CLIFFORD, index `2` (`T`) as one `t`, and only
  index `≥ 3` as a `rot`.  Witnessed both ways: `rzLadderCost_rot` (the spec holds at index `≥ 3`)
  and `rzLadderCost_cliff` (at index `0` the ladder has `rot = 0`, so the spec is refuted).  ⚠ The
  QFT ladder — §B2's own paper reference, `main.tex:530` — has trips at indices `0, 1, 2, …`, so it
  is a MIXED ladder and none of the uniform corollaries covers it whole; the general
  `rzLadder_R_count` does.

* **D6 — A PHASE IS INVISIBLE IN THE DENSITY SEMANTICS ON A BASIS INPUT.**  `rzLadder_S_density`
  reads `c_eval` on `v vᴴ`; for `v` a basis state the ladder's phase is global and the density is
  unchanged.  The claim only has content at the KET level (`rzChainU_on_basis`) or on a
  superposition (`rzChainU_relative_phase`).  A `Rz` verification stated only against a density
  channel on basis inputs is therefore content-free — the vacuity shape to check for in any
  phase-gadget proof.

* **D7 — `SPECS.md` §B1's "General: `H^⊗n |x⟩ = 2^(−n/2) Σ_y (−1)^(x·y) |y⟩`" IS NOT PROVED
  ANYWHERE.**  `Ex1.bandMat_on_zeros` proves the `x = 0` instance only, and this file does not
  extend it (it would duplicate `Ex1`'s Layer-2 column, which rule 4 forbids, and it needs a
  `setBand` / sign-character apparatus `Ex1.bandAssign` does not have).  Recorded as an OPEN
  obligation against §B1's `S`, not as a gap in §B1's `R`, which is complete. -/

/-- **D3, WITNESSED.**  `Circ.writeWires` returns the EMPTY list for a rotation, at every wire and
    every index — so a "which wires does this program write?" analysis reports that the phase
    ladder writes nothing. -/
theorem rz_invisible_to_writeWires (env : VarEnv) (aenv : ArrEnv) (q k : GExpr) :
    Circ.writeWires env aenv (Circ.Rz q k) = [] := rfl

/-- …while `Circ.wires` does see it.  Two static analyses of the same gate, disagreeing. -/
theorem rz_visible_to_wires (env : VarEnv) (aenv : ArrEnv) (q k : GExpr) :
    Circ.wires env aenv (Circ.Rz q k) = [q.eval env aenv] := rfl

/-- **D1, RESTATED AT THE GADGET.**  For the SAME elaborated ladder, the shipped Toffoli depth is
    `0` and the all-gate depth is `n+1`.  Both numbers are correct about their own question; only
    the second answers §B2's. -/
theorem rzLadder_depths_disagree (env : VarEnv) (aenv : ArrEnv) (q : Nat) (m : Nat → Nat)
    (n : Nat) :
    toffoliDepth env aenv (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) (n + 1)) = 0
      ∧ gateDepth env aenv (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) (n + 1))
        = some (n + 1) := by
  refine ⟨rzLadder_toffoliDepth_blind env aenv q m (n + 1), ?_⟩
  show ((opSupports env aenv 0 [] []
      (unrollAsc (fun k => Circ.Rz (.lit q) (.lit (m k))) (n + 1))).map
      (List.map Prod.snd)).map depthOfOps = some (n + 1)
  rw [opSupports_unrollAsc_Rz env aenv q m (n + 1)]
  show some (depthOfOps ((List.replicate (n + 1) ((false, [q]) : Bool × List Nat)).map Prod.snd))
      = some (n + 1)
  rw [List.map_replicate, depthOfOps_sameWire q n]

/-! # §8. VERIFIER GATE -/

#verify_clean FormalRV.QParam.ExB.elab_rzLadder
#verify_clean FormalRV.QParam.ExB.elab_rzLadder_zero_trip
#verify_clean FormalRV.QParam.ExB.elab_hLayerCollapsed
#verify_clean FormalRV.QParam.ExB.cost_succ_cliff
#verify_clean FormalRV.QParam.ExB.cost_unrollAsc_H
#verify_clean FormalRV.QParam.ExB.cost_unrollAsc_H_const
#verify_clean FormalRV.QParam.ExB.hLayer_R_count
#verify_clean FormalRV.QParam.ExB.hLayerCollapsed_R_count
#verify_clean FormalRV.QParam.ExB.cost_unrollAsc_Rz
#verify_clean FormalRV.QParam.ExB.rzCost_ge_three
#verify_clean FormalRV.QParam.ExB.rzCost_two
#verify_clean FormalRV.QParam.ExB.rzCost_zero
#verify_clean FormalRV.QParam.ExB.rzLadderCost_rot
#verify_clean FormalRV.QParam.ExB.rzLadderCost_cliff
#verify_clean FormalRV.QParam.ExB.rzLadder_R_count
#verify_clean FormalRV.QParam.ExB.foldl_max_of_le
#verify_clean FormalRV.QParam.ExB.startAt_eq_zero
#verify_clean FormalRV.QParam.ExB.startAt_singleton
#verify_clean FormalRV.QParam.ExB.run_depth_of_pairwiseDisjoint
#verify_clean FormalRV.QParam.ExB.run_ready_of_sameWire
#verify_clean FormalRV.QParam.ExB.run_depth_of_sameWire
#verify_clean FormalRV.QParam.ExB.opSupports_unrollAsc_H
#verify_clean FormalRV.QParam.ExB.opSupports_unrollAsc_H_const
#verify_clean FormalRV.QParam.ExB.opSupports_unrollAsc_Rz
#verify_clean FormalRV.QParam.ExB.bandOps_pairwiseDisjoint
#verify_clean FormalRV.QParam.ExB.bandOps_ne_nil
#verify_clean FormalRV.QParam.ExB.depthOfOps_band
#verify_clean FormalRV.QParam.ExB.depthOfOps_sameWire
#verify_clean FormalRV.QParam.ExB.hLayer_R_depth
#verify_clean FormalRV.QParam.ExB.hLayer_R_depth_zero
#verify_clean FormalRV.QParam.ExB.rzLadder_R_depth
#verify_clean FormalRV.QParam.ExB.hLayerCollapsed_R_depth
#verify_clean FormalRV.QParam.ExB.stepSched_counts_of_false
#verify_clean FormalRV.QParam.ExB.foldl_stepSched_counts_of_false
#verify_clean FormalRV.QParam.ExB.hBand_toffoliDepth_blind
#verify_clean FormalRV.QParam.ExB.rzLadder_toffoliDepth_blind
#verify_clean FormalRV.QParam.ExB.wires_unrollAsc_H
#verify_clean FormalRV.QParam.ExB.hLayer_A_and_space
#verify_clean FormalRV.QParam.ExB.wires_unrollAsc_Rz
#verify_clean FormalRV.QParam.ExB.rzLadder_A_and_space
#verify_clean FormalRV.QParam.ExB.comUnitary_rzChainCom
#verify_clean FormalRV.QParam.ExB.uc_eval_Rz_eq_pad
#verify_clean FormalRV.QParam.ExB.rzChainU_on_basis
#verify_clean FormalRV.QParam.ExB.rzChainU_out_of_range
#verify_clean FormalRV.QParam.ExB.f_to_vec_ne_zero
#verify_clean FormalRV.QParam.ExB.rzChainU_relative_phase
#verify_clean FormalRV.QParam.ExB.rzChainU_moves
#verify_clean FormalRV.QParam.ExB.ladderAngle_zero_phase
#verify_clean FormalRV.QParam.ExB.hLayer_S_and_R
#verify_clean FormalRV.QParam.ExB.toBaseCom_unrollAsc_Rz
#verify_clean FormalRV.QParam.ExB.rzLadder_lowers
#verify_clean FormalRV.QParam.ExB.rzLadder_S
#verify_clean FormalRV.QParam.ExB.rzLadder_S_density
#verify_clean FormalRV.QParam.ExB.rzLadder_N_moves
#verify_clean FormalRV.QParam.ExB.rzLadder_N_not_identity
#verify_clean FormalRV.QParam.ExB.rzLadder_N_false_at_out_of_range
#verify_clean FormalRV.QParam.ExB.rzLadder_N_false_at_zero_angle
#verify_clean FormalRV.QParam.ExB.rz_invisible_to_writeWires
#verify_clean FormalRV.QParam.ExB.rz_visible_to_wires
#verify_clean FormalRV.QParam.ExB.rzLadder_depths_disagree

end FormalRV.QParam.ExB
