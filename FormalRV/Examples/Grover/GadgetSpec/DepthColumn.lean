import FormalRV.Examples.Grover.GadgetSpec.RecordMarginals

/-!
# Grover spec: the depth column

This part proves that the layering walk and the cost walk agree
(`opSupports_countP_eq_costN_toff`, `opSupports_isSome_iff_costN_isSome`), so the Toffoli count is
`grover_supports_toffCount`, and states the depth line with a non-vacuity clause as
`groverRdepthFixed`. It shows that the layer-width histogram sums to the Toffoli count
(`layerWidthsOf_sum`) and that every width is at least one (`layerWidthsOf_pos`), so the depth
conjunct reduces to the width conjunct (`depth_of_width`, `grover_depth_of_width`), checks four
positive instantiation points (`grover_R_depth_at_n2` and its neighbours), and reduces
`groverRdepthFixed` to one ripple hypothesis (`groverRdepthFixed_of_ripple`).
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisCostAlgebra
open FormalRV.QParamSpec.BasisZeroAt

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)

open Matrix

/-! ## §19. The layering walk and the cost walk agree

`opSupports` (`FormalRV/Shor/Program/Layering.lean`) and `Circ.costN?` walk a program in the same
way. The theorems below state this at every `Circ`, every environment and every control depth: both
succeed on the same programs, and the number of Toffoli entries of the first is the Toffoli count of
the second.

The depth line needs this. `toffoliDepth` and `maxLayerWidth` read `supportsOf`, which is
`(opSupports …).getD []` and gives depth `0` for a program the walk refuses. `grover_R_count_holds`
(§13.7) shows that the cost walk succeeds at every parameter point with `2 ≤ n`, so the layering
walk succeeds too. -/

/-- The `Cost` monoid on the Toffoli field. -/
theorem costToff_add (x y : Cost) : (x + y).toff = x.toff + y.toff := rfl

/-- `rzCost` never charges a Toffoli — at any index.  (`Z`, `S`, `T`, synthesis.) -/
theorem rzCost_toff_zero (m : Nat) : (rzCost m).toff = 0 := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | (_ + 3) => rfl

/-- Neither does a singly-controlled `Rz` — `CZ` is three Cliffords and `CRz` is two rotations plus
    two `CX`s.  This is the arm that makes `mcz`'s phase kick Toffoli-free on both walks. -/
theorem crzCost_toff_zero (m : Nat) : (crzCost m).toff = 0 := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | (_ + 2) => rfl

/-- The `seq` step of §17's induction, isolated so the `forRange` fold can reuse it verbatim. -/
theorem opSupports_countP_seq (oa ob : Option (List (Bool × List Nat))) (ca cb : Option Cost)
    (h1 : oa.map (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
            = ca.map (fun (x : Cost) => x.toff))
    (h2 : ob.map (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
            = cb.map (fun (x : Cost) => x.toff)) :
    (match oa, ob with | some x, some y => some (x ++ y) | _, _ => none).map
        (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
      = (match ca, cb with | some x, some y => some (x + y) | _, _ => none).map
          (fun (x : Cost) => x.toff) := by
  revert h1 h2
  rcases oa with _ | x <;> rcases ob with _ | y <;> rcases ca with _ | cx <;>
    rcases cb with _ | cy <;> intro h1 h2 <;> simp_all [List.countP_append]; rfl

/-- The loop step, at an arbitrary starting accumulator — which is what makes the induction go
    through, and what lets one lemma serve `forRange`, `forRangeH` and `forRangeDown`.

    Note the invariant is an equation between the two `Option.map`s, not two `isSome`s: `none` on
    one side and `some 0` on the other is exactly the shape a weaker invariant would admit, and it
    is the shape in which a refused walk masquerades as a zero count. -/
theorem opSupports_countP_fold :
    ∀ (l : List Nat) (F : Nat → Option (List (Bool × List Nat))) (G : Nat → Option Cost),
      (∀ k, (F k).map (fun (L : List (Bool × List Nat)) => L.countP
      (fun (p : Bool × List Nat) => p.1)) = (G k).map (fun (x : Cost) => x.toff)) →
      ∀ (accS : Option (List (Bool × List Nat))) (accC : Option Cost),
        accS.map (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
            = accC.map (fun (x : Cost) => x.toff) →
        (l.foldl (fun acc k => match acc, F k with
            | some x, some y => some (x ++ y) | _, _ => none) accS).map
              (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
          = (l.foldl (fun acc k => match acc, G k with
              | some x, some y => some (x + y) | _, _ => none) accC).map
                (fun (x : Cost) => x.toff) := by
  intro l
  induction l with
  | nil => intro F G hFG accS accC h; exact h
  | cons k r ih =>
      intro F G hFG accS accC h
      exact ih F G hFG _ _ (opSupports_countP_seq accS (F k) accC (G k) h (hFG k))

/-- **The tagged-op count of the layering walk *is* the Toffoli field of the cost walk.**

    ∀ `Circ`, ∀ `env`, ∀ `aenv`, ∀ embed offset, ∀ accumulated controls, ∀ classical deps.  Nothing
    here is Grover-specific; nothing here is `Exercise`-specific.

    Both sides are `Option`-valued and the statement is an equation between the two `Option.map`s,
    so it says three things at once:
      * the two walks refuse on exactly the same circuits (`opSupports_isSome_iff_costN_isSome`);
      * when they succeed, the histogram describes the same gates as the ledger;
      * the control-depth bookkeeping agrees — `opSupports` carries a list of controls and
        `costN?` carries their count, and `ctrls.length` is the bridge.

    The `Rz` arm is where the two walks could most easily have drifted: `opSupports` tags a
    singly-controlled `Rz` `false` on a `ctrls.length ≤ 1` test, while `costN?` sends it to
    `crzCost`, a five-case function of the rotation index.  `crzCost_toff_zero` is what makes them
    agree, and it is a fact about the cost model, not about the extractor.

    The cost model prices what `Circ.toBaseCom` emits under a quantum control (per-`embedU`-leaf
    `BaseUCom.control`; `GateLang` §9a), so `.X` past 2 controls, `.CX` past 1, `.CCX` past 0,
    `.H` past 0 and `.Rz` past 1 all have prices.  Those five arms close by
    `Layering.countP_blockSupports`, the single lemma saying the tagged-op count of a block census
    is its `Cost.toff`.

    This theorem is what keeps the two walks in lockstep: pricing a controlled leaf in `costN?`
    alone would refute it at `ctrl w (CCX a b c)` — `none` on the left against `some 6` on the
    right.  The `.inv` arms need the same lockstep. -/
theorem opSupports_countP_eq_costN_toff :
    ∀ (c : Circ) (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat),
      (FormalRV.Shor.Program.Layering.opSupports env aenv off ctrls deps c).map
          (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
        = (Circ.costN? ctrls.length env aenv c).map (fun (x : Cost) => x.toff) := by
  intro c
  induction c with
  | skip => intro env aenv off ctrls deps; rfl
  | X qe =>
      intro env aenv off ctrls deps
      rcases ctrls with _|⟨w1,_|⟨w2,_|⟨w3,t⟩⟩⟩
      · rfl
      · rfl
      · rfl
      · exact congrArg some (FormalRV.Shor.Program.Layering.countP_blockSupports _ _)
  | CX ae be =>
      intro env aenv off ctrls deps
      rcases ctrls with _|⟨w1,_|⟨w2,t⟩⟩
      · rfl
      · rfl
      · exact congrArg some (FormalRV.Shor.Program.Layering.countP_blockSupports _ _)
  | CCX ae be ce =>
      intro env aenv off ctrls deps
      rcases ctrls with _|⟨w1,t⟩
      · rfl
      · exact congrArg some (FormalRV.Shor.Program.Layering.countP_blockSupports _ _)
  | H qe =>
      intro env aenv off ctrls deps
      rcases ctrls with _|⟨w1,_|⟨w2,t⟩⟩
      · rfl
      · rfl
      · exact congrArg some (FormalRV.Shor.Program.Layering.countP_blockSupports _ _)
  | Rz qe ke =>
      intro env aenv off ctrls deps
      rcases ctrls with _|⟨w1,_|⟨w2,t⟩⟩
      · exact congrArg some (rzCost_toff_zero _).symm
      · exact congrArg some (crzCost_toff_zero _).symm
      · exact congrArg some (FormalRV.Shor.Program.Layering.countP_blockSupports _ _)
  | measure qe ce => intro env aenv off ctrls deps; rcases ctrls with _|⟨w1,t⟩ <;> rfl
  | cif ce bd ih =>
      intro env aenv off ctrls deps
      rcases ctrls with _|⟨w1,t⟩
      · exact ih env aenv off [] ((off + ce.eval env aenv) :: deps)
      · rfl
  | prim nm args => intro env aenv off ctrls deps; rfl
  | call nm args pl => intro env aenv off ctrls deps; rfl
  | ctrl qe bd ih =>
      intro env aenv off ctrls deps
      exact ih env aenv off ((off + qe.eval env aenv) :: ctrls) deps
  | embed oe bd ih =>
      intro env aenv off ctrls deps
      exact ih env aenv (off + oe.eval env aenv) ctrls deps
  | ite pe ba bb iha ihb =>
      intro env aenv off ctrls deps
      cases hp : pe.eval env aenv with
      | false =>
          simp only [FormalRV.Shor.Program.Layering.opSupports, Circ.costN?, hp,
            Bool.false_eq_true, ite_false]
          exact ihb env aenv off ctrls deps
      | true =>
          simp only [FormalRV.Shor.Program.Layering.opSupports, Circ.costN?, hp, ite_true]
          exact iha env aenv off ctrls deps
  | seq ba bb iha ihb =>
      intro env aenv off ctrls deps
      exact opSupports_countP_seq _ _ _ _ (iha env aenv off ctrls deps)
        (ihb env aenv off ctrls deps)
  | forRange v lo hi bd ih =>
      intro env aenv off ctrls deps
      exact opSupports_countP_fold (List.range (hi.eval env aenv - lo.eval env aenv))
        (fun k => FormalRV.Shor.Program.Layering.opSupports
          ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps bd)
        (fun k => Circ.costN? ctrls.length ((v, lo.eval env aenv + k) :: env) aenv bd)
        (fun k => ih ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps)
        (some []) (some ({} : Cost)) rfl
  | forRangeH v lo hi bd ih =>
      intro env aenv off ctrls deps
      exact opSupports_countP_fold (List.range (hi.eval env aenv - lo.eval env aenv))
        (fun k => FormalRV.Shor.Program.Layering.opSupports
          ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps bd)
        (fun k => Circ.costN? ctrls.length ((v, lo.eval env aenv + k) :: env) aenv bd)
        (fun k => ih ((v, lo.eval env aenv + k) :: env) aenv off ctrls deps)
        (some []) (some ({} : Cost)) rfl
  | forRangeDown v hi bd ih =>
      intro env aenv off ctrls deps
      exact opSupports_countP_fold ((List.range (hi.eval env aenv)).reverse)
        (fun k => FormalRV.Shor.Program.Layering.opSupports ((v, k) :: env) aenv off ctrls deps bd)
        (fun k => Circ.costN? ctrls.length ((v, k) :: env) aenv bd)
        (fun k => ih ((v, k) :: env) aenv off ctrls deps)
        (some []) (some ({} : Cost)) rfl
  | cifPar v n0 ce qe bd ih =>
      intro env aenv off ctrls deps
      exact opSupports_countP_fold (List.range 1)
        (fun k => FormalRV.Shor.Program.Layering.opSupports
          ((v, (GExpr.lit 0).eval env aenv + k) :: env) aenv off ctrls
          (((List.range (n0.eval env aenv)).filterMap (fun j =>
              if qe.eval ((v, j) :: env) aenv then some (off + ce.eval ((v, j) :: env) aenv)
              else none)) ++ deps) bd)
        (fun k => Circ.costN? ctrls.length ((v, (GExpr.lit 0).eval env aenv + k) :: env) aenv bd)
        (fun k => ih _ aenv off ctrls _)
        (some []) (some ({} : Cost)) rfl
  -- On `.inv` both walks recurse under the same guard `Circ.revCostOk`, so the arm is the
  -- induction hypothesis on the guard's true branch and `none = none` on its false one.  Recursing
  -- in `costN?` alone would refute this theorem at `.inv (.CCX a b d)`.

/-- **The layering walk refuses exactly where the cost walk refuses.**  `Layering.lean`'s header
    asserts this in prose ("returns `none` in exactly the same places"); here it is a theorem.

    ⇒ any program with a cost has a supports list, and any depth claim about it is a claim about a
    circuit that was actually traversed.  This is the general form of the guard `dj_R_depth` states
    by hand as `∃ sups`. -/
theorem opSupports_isSome_iff_costN_isSome
    (c : Circ) (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat) :
    (FormalRV.Shor.Program.Layering.opSupports env aenv off ctrls deps c).isSome
      = (Circ.costN? ctrls.length env aenv c).isSome := by
  have hh := opSupports_countP_eq_costN_toff c env aenv off ctrls deps
  rcases hs : FormalRV.Shor.Program.Layering.opSupports env aenv off ctrls deps c with _ | L <;>
    rcases hcc : Circ.costN? ctrls.length env aenv c with _ | C <;>
    rw [hs, hcc] at hh <;> simp_all

/-! ## §18. A non-vacuity clause for `grover_R_depth`

`groverRdepth` (§5) has no `∃ sups` clause, while `dj_R_depth`
(`FormalRV/Examples/DJ/GadgetSpec/SpecFields.lean`) has one. `Layering.supportsOf` is
`(opSupports …).getD []` (`supportsOf` in `FormalRV/Shor/Program/Layering.lean`), so on a program
the walk refuses both conjuncts of `groverRdepth` are satisfied for free — `toffoliDepth = 0` and
`maxLayerWidth = 0 ≤ 1` — and at `n = 2` the first conjunct's right-hand side is `4·k·0 = 0` as
well, so the whole field is then `0 = 0` (`grover_R_depth_clause_is_not_decoration`).

A clause of the shape `∀ L, opSupports … = some L → Ripple … L` does not help: it is satisfied by a
refused walk, and then `supportsOf = [].getD [] = []`, `toffoliDepth = 0`, and `4·k·(n−2) ≠ 0` for
`n ≥ 3, k ≥ 1`, so the field would be false. The clause must be the `∃` witness. -/

/-- **The `∃ sups` clause holds** — ∀ `n`, ∀ `k`, ∀ `s`, ∀ `anc`, ∀ `rec`, at `2 ≤ n`.

    The layering walk succeeds exactly where the cost walk does
    (`opSupports_isSome_iff_costN_isSome`), and `grover_R_count_holds` (§13.7) gives the success of
    the cost walk at each of these points. -/
theorem grover_R_depth_sups (n k s anc rec : Nat) (hn : 2 ≤ n) :
    ∃ sups, FormalRV.Shor.Program.Layering.opSupports (groverEnv n k s anc rec) [] 0 [] []
      (groverElab n k s anc rec) = some sups := by
  have hk := opSupports_countP_eq_costN_toff (groverElab n k s anc rec)
    (groverEnv n k s anc rec) [] 0 [] []
  have hcst : Circ.costN? ([] : List Nat).length (groverEnv n k s anc rec) []
      (groverElab n k s anc rec) = some (groverCost n k s) :=
    grover_R_count_holds n k s anc rec hn
  rw [hcst] at hk
  cases hS : FormalRV.Shor.Program.Layering.opSupports (groverEnv n k s anc rec) [] 0 [] []
      (groverElab n k s anc rec) with
  | none => rw [hS] at hk; exact absurd hk (by simp)
  | some L => exact ⟨L, rfl⟩

/-- **The supports list carries exactly `4·k·(n−2)` Toffoli-tagged operations**, ∀-parametrically.

    This is the quantity `toffoliDepth` has to spread over layers, and it is the Toffoli count of
    `grover_R_count`. -/
theorem grover_supports_toffCount (n k s anc rec : Nat) (hn : 2 ≤ n) :
    (FormalRV.Shor.Program.Layering.supportsOf (groverEnv n k s anc rec) []
      (groverElab n k s anc rec)).countP (fun (p : Bool × List Nat) => p.1)
      = 4 * k * (n - 2) := by
  have hk := opSupports_countP_eq_costN_toff (groverElab n k s anc rec)
    (groverEnv n k s anc rec) [] 0 [] []
  have hcst : Circ.costN? ([] : List Nat).length (groverEnv n k s anc rec) []
      (groverElab n k s anc rec) = some (groverCost n k s) :=
    grover_R_count_holds n k s anc rec hn
  rw [hcst] at hk
  show (((FormalRV.Shor.Program.Layering.opSupports (groverEnv n k s anc rec) [] 0 [] []
    (groverElab n k s anc rec)).getD []).countP (fun (p : Bool × List Nat) => p.1)) = _
  cases hS : FormalRV.Shor.Program.Layering.opSupports (groverEnv n k s anc rec) [] 0 [] []
      (groverElab n k s anc rec) with
  | none => rw [hS] at hk; exact absurd hk (by simp)
  | some L =>
      rw [hS] at hk
      simp only [Option.map_some, Option.getD_some, Option.some_inj] at hk ⊢
      exact hk

/-- **Without the `∃ sups` clause the depth line can hold vacuously.**

`groverProg` is the source program and contains `.call`s, so the layering walk refuses it. Both
conjuncts of `groverRdepth` then hold for it at `n = 2`, where `4·k·(n−2) = 0`, and say nothing
about a circuit. The `∃ sups` conjunct of `groverRdepthFixed` excludes this case.
`FormalRV.Examples.DJ.Spec.circDepth_is_vacuous_on_an_uninlined_call` is the same fact for
Deutsch–Jozsa. -/
theorem grover_R_depth_clause_is_not_decoration :
    FormalRV.Shor.Program.Layering.opSupports (groverEnv 2 1 3 2 2) [] 0 [] [] groverProg = none
      ∧ FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv 2 1 3 2 2) [] groverProg = 0
      ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv 2 1 3 2 2) [] groverProg = 0
      ∧ (4 * 1 * (2 - 2) : Nat) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The depth line with a non-vacuity clause**: `groverRdepth`
(`FormalRV/Examples/Grover/GadgetSpec/SpecFields.lean`) and the statement that the layering walk
succeeds. `grover_R_depth_sups` proves the first conjunct, and `FormalRV.Examples.Grover.Depth`
proves all three (`groverRdepthFixed_holds`). -/
def groverRdepthFixed : Prop :=
  ∀ n k s anc rec : Nat, 2 ≤ n →
    (∃ sups, FormalRV.Shor.Program.Layering.opSupports (groverEnv n k s anc rec) [] 0 [] []
        (groverElab n k s anc rec) = some sups)
    ∧ FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) = 4 * k * (n - 2)
    ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) ≤ 1

/-- The first conjunct of `groverRdepthFixed`. -/
theorem groverRdepthFixed_sups_half :
    ∀ n k s anc rec : Nat, 2 ≤ n →
      ∃ sups, FormalRV.Shor.Program.Layering.opSupports (groverEnv n k s anc rec) [] 0 [] []
        (groverElab n k s anc rec) = some sups :=
  fun n k s anc rec hn => grover_R_depth_sups n k s anc rec hn

#verify_clean FormalRV.Examples.Grover.Spec.costToff_add
#verify_clean FormalRV.Examples.Grover.Spec.rzCost_toff_zero
#verify_clean FormalRV.Examples.Grover.Spec.crzCost_toff_zero
#verify_clean FormalRV.Examples.Grover.Spec.opSupports_countP_seq
#verify_clean FormalRV.Examples.Grover.Spec.opSupports_countP_fold
#verify_clean FormalRV.Examples.Grover.Spec.opSupports_countP_eq_costN_toff
#verify_clean FormalRV.Examples.Grover.Spec.opSupports_isSome_iff_costN_isSome
#verify_clean FormalRV.Examples.Grover.Spec.grover_R_depth_sups
#verify_clean FormalRV.Examples.Grover.Spec.grover_supports_toffCount
#verify_clean FormalRV.Examples.Grover.Spec.grover_R_depth_clause_is_not_decoration
#verify_clean FormalRV.Examples.Grover.Spec.groverRdepthFixed_sups_half

/-! ## §20. The depth conjunct reduces to the width conjunct

`layerWidthsOf_sum` proves, ∀ `bound` and ∀ support list, that the layer-width histogram's total
is the Toffoli count.  With `layerWidthsOf_pos` (every layer holds at least one operation),
`length = sum` exactly when no layer holds two, so `depth_of_width` reduces a depth equation to a
width bound at every `Circ`, and `grover_depth_of_width` instantiates it.  So `groverRdepth`'s two
conjuncts are one: prove `maxLayerWidth ≤ 1` and the depth equation follows, because §19's
`grover_supports_toffCount` pins the count at `4·k·(n−2)`.  The depth conjunct itself is
`grover_R_depth_holds` (`Grover/Depth.lean`).

The four `grover_R_depth_at_*` controls compute `(toffoliDepth, maxLayerWidth)` at
`(n,k) = (2,1),(3,1),(3,2),(4,1)` and get `(0,0),(4,1),(8,1),(8,1)`.  They need
`set_option maxRecDepth 100000`: at `n ≥ 3` the concrete walk exceeds the default depth, a
computation limit, not a counterexample.
-/

/-! ## §19. The layer-width histogram sums to the Toffoli count

`layerWidthsOf_sum` says so at every `bound` and every support list. The induction runs over
`counts.toList`, with one lemma for each of the two updates of `stepSched`, `Array.modify` and
`Array.push`. -/

/-- `List.modify` at the three shapes the induction needs.  All three are `rfl`. -/
theorem listModify_nil : ∀ (i : Nat) (f : Nat → Nat), ([] : List Nat).modify i f = [] := by
  intro i f; cases i <;> rfl

theorem listModify_zero : ∀ (a : Nat) (r : List Nat) (f : Nat → Nat),
    (a :: r).modify 0 f = f a :: r := by
  intro a r f; rfl

theorem listModify_succ : ∀ (a : Nat) (r : List Nat) (j : Nat) (f : Nat → Nat),
    (a :: r).modify (j + 1) f = a :: r.modify j f := by
  intro a r j f; rfl

/-- Incrementing an in-range entry raises the sum by exactly one.  The `i < l.length` side
    condition is what the `t <= counts.size` test in `stepSched` is there to supply. -/
theorem listModify_sum : ∀ (l : List Nat) (i : Nat), i < l.length →
    (l.modify i (· + 1)).sum = l.sum + 1 := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons a r ih =>
      intro i hi
      cases i with
      | zero => simp [List.modify]; omega
      | succ j => simp [List.modify] at *; rw [ih j (by omega)]; omega

/-- Adding one to one entry of an array of naturals adds one to its sum. -/
theorem arrModify_sum : ∀ (a : Array Nat) (i : Nat), i < a.size →
    (a.modify i (· + 1)).toList.sum = a.toList.sum + 1 := by
  intro a i hi
  rw [show (a.modify i (· + 1)).toList = a.toList.modify i (· + 1) by simp]
  exact listModify_sum a.toList i (by simpa using hi)

theorem arrPush_sum : ∀ (a : Array Nat), (a.push 1).toList.sum = a.toList.sum + 1 := by
  intro a; simp

/-- One scheduled operation raises the histogram total by `1` if it is Toffoli-tagged and by `0`
    otherwise — whichever of the two `counts` branches it takes.  This is the step that makes the
    `#guard` a theorem: `t = m + 1` is what discharges both `1 <= t` (so `t - 1` does not truncate)
    and `t - 1 < counts.size` (from the branch test `t <= counts.size`). -/
theorem stepSum : ∀ (st : FormalRV.Shor.Program.Layering.SchedSt) (op : Bool × List Nat),
    (FormalRV.Shor.Program.Layering.stepSched st op).counts.toList.sum
      = st.counts.toList.sum + (if op.1 then 1 else 0) := by
  intro st op
  rcases op with ⟨b, s⟩
  cases b
  · simp [FormalRV.Shor.Program.Layering.stepSched]
  · simp only [FormalRV.Shor.Program.Layering.stepSched]
    split
    · split
      · rename_i hle
        have hlt : List.foldl (fun m q => max m (st.ready.getD q 0)) 0 s + 1 - 1
            < st.counts.size := by omega
        rw [arrModify_sum st.counts _ hlt]
      · rw [arrPush_sum]
    · rename_i hbad
      exact absurd trivial hbad

/-- The fold, at an arbitrary starting state — which is what makes the induction go through. -/
theorem layerSum : ∀ (sups : List (Bool × List Nat))
    (st : FormalRV.Shor.Program.Layering.SchedSt),
    (sups.foldl FormalRV.Shor.Program.Layering.stepSched st).counts.toList.sum
      = st.counts.toList.sum + sups.countP (fun (p : Bool × List Nat) => p.1) := by
  intro sups
  induction sups with
  | nil => intro st; simp
  | cons op r ih =>
      intro st
      rw [List.foldl_cons, ih (FormalRV.Shor.Program.Layering.stepSched st op), stepSum,
        List.countP_cons]
      split <;> omega

/-- **Sub-lemma (A)**: the sum of the layer widths is the number of tagged operations, ∀ `bound`, ∀
`sups`. -/
theorem layerWidthsOf_sum : ∀ (bound : Nat) (sups : List (Bool × List Nat)),
    ((FormalRV.Shor.Program.Layering.layerWidthsOf bound sups).foldl (· + ·) 0)
      = sups.countP (fun (p : Bool × List Nat) => p.1) := by
  intro bound sups
  show ((sups.foldl FormalRV.Shor.Program.Layering.stepSched
      { ready := Array.replicate bound 0, counts := #[] }).counts.toList).foldl (· + ·) 0 = _
  rw [← List.sum_eq_foldl,
    layerSum sups { ready := Array.replicate bound 0, counts := #[] }]
  simp

/-! ## §20. Every emitted layer width is >= 1

The reduction in §21 needs this: with a `0` in the histogram, `maxLayerWidth <= 1` would not imply
that the number of layers equals the Toffoli count. -/

theorem listModify_pos : ∀ (l : List Nat) (i : Nat), (∀ w ∈ l, 1 ≤ w) →
    ∀ w ∈ l.modify i (· + 1), 1 ≤ w := by
  intro l
  induction l with
  | nil => intro i hall w hw; rw [listModify_nil] at hw; cases hw
  | cons a r ih =>
      intro i hall w hw
      cases i with
      | zero =>
          rw [listModify_zero] at hw
          rcases List.mem_cons.mp hw with rfl | hr
          · omega
          · exact hall w (List.mem_cons_of_mem a hr)
      | succ j =>
          rw [listModify_succ] at hw
          rcases List.mem_cons.mp hw with rfl | hr
          · exact hall w (List.mem_cons_self ..)
          · exact ih j (fun x hx => hall x (List.mem_cons_of_mem a hx)) w hr

theorem arrModify_pos : ∀ (a : Array Nat) (i : Nat), (∀ w ∈ a.toList, 1 ≤ w) →
    ∀ w ∈ (a.modify i (· + 1)).toList, 1 ≤ w := by
  intro a i hall w hw
  rw [show (a.modify i (· + 1)).toList = a.toList.modify i (· + 1) by simp] at hw
  exact listModify_pos a.toList i hall w hw

theorem arrPush_pos : ∀ (a : Array Nat), (∀ w ∈ a.toList, 1 ≤ w) →
    ∀ w ∈ (a.push 1).toList, 1 ≤ w := by
  intro a hall w hw
  rw [show (a.push 1).toList = a.toList ++ [1] by simp] at hw
  rcases List.mem_append.mp hw with hl | hr
  · exact hall w hl
  · simp at hr; omega

theorem stepPos : ∀ (st : FormalRV.Shor.Program.Layering.SchedSt) (op : Bool × List Nat),
    (∀ w ∈ st.counts.toList, 1 ≤ w) →
    ∀ w ∈ (FormalRV.Shor.Program.Layering.stepSched st op).counts.toList, 1 ≤ w := by
  intro st op hall
  rcases op with ⟨b, s⟩
  cases b
  · simpa [FormalRV.Shor.Program.Layering.stepSched] using hall
  · simp only [FormalRV.Shor.Program.Layering.stepSched]
    split
    · split
      · exact arrModify_pos st.counts _ hall
      · exact arrPush_pos st.counts hall
    · rename_i hbad
      exact absurd trivial hbad

theorem foldPos : ∀ (sups : List (Bool × List Nat))
    (st : FormalRV.Shor.Program.Layering.SchedSt),
    (∀ w ∈ st.counts.toList, 1 ≤ w) →
    ∀ w ∈ (sups.foldl FormalRV.Shor.Program.Layering.stepSched st).counts.toList, 1 ≤ w := by
  intro sups
  induction sups with
  | nil => intro st hall; exact hall
  | cons op r ih =>
      intro st hall
      exact ih (FormalRV.Shor.Program.Layering.stepSched st op) (stepPos st op hall)

/-- No layer is ever empty.  The `#[]` seed vacuously satisfies the invariant. -/
theorem layerWidthsOf_pos : ∀ (bound : Nat) (sups : List (Bool × List Nat)),
    ∀ w ∈ FormalRV.Shor.Program.Layering.layerWidthsOf bound sups, 1 ≤ w := by
  intro bound sups
  exact foldPos sups { ready := Array.replicate bound 0, counts := #[] } (by simp)

/-! ## §21. The depth conjunct follows from the width conjunct

`maxLayerWidth <= 1`
bounds every width above by `1`, §20 bounds every width below by `1`, so every width is `1`, so
the sum (§19, = the tagged-op count) equals the length (= `toffoliDepth`). -/

theorem sumEqLen : ∀ (ws : List Nat), (∀ w ∈ ws, w = 1) → ws.foldl (· + ·) 0 = ws.length := by
  intro ws hall
  rw [← List.sum_eq_foldl]
  induction ws with
  | nil => rfl
  | cons a r ih =>
      rw [List.sum_cons, List.length_cons, hall a (List.mem_cons_self ..),
        ih (fun w hw => hall w (List.mem_cons_of_mem a hw))]
      omega

/-- **The reduction, at every circuit.**  Nothing Grover-specific, nothing
    `Exercise`-specific: for any `Circ` whose schedule never puts two Toffolis in one layer, the
    Toffoli depth is the Toffoli count read off the supports list.

    **Vacuity warning — this lemma certifies nothing on its own.**  Its hypothesis
    `maxLayerWidth env aenv c ≤ 1` is satisfied by a walk that refused (`opSupports = none`, so
    `supportsOf` is `[].getD []` and every reading is `0`) and by a zero-trip loop, in both cases
    with the conclusion collapsing to `0 = 0`.  A consumer must pair it with a nonzero count —
    `grover_depth_of_width` does exactly that, via `grover_supports_toffCount`, whose own
    non-vacuity comes from §19's `grover_R_depth_sups` (the `∃ sups` witness). -/
theorem depth_of_width : ∀ (env : VarEnv) (aenv : ArrEnv) (c : Circ),
    FormalRV.Shor.Program.Layering.maxLayerWidth env aenv c ≤ 1 →
    FormalRV.Shor.Program.Layering.toffoliDepth env aenv c
      = (FormalRV.Shor.Program.Layering.supportsOf env aenv c).countP
          (fun (p : Bool × List Nat) => p.1) := by
  intro env aenv c hw
  have hLW : FormalRV.Shor.Program.Layering.layerWidths env aenv c
      = FormalRV.Shor.Program.Layering.layerWidthsOf (Circ.wireBound env aenv c + 1)
          (FormalRV.Shor.Program.Layering.supportsOf env aenv c) := rfl
  have hall : ∀ w ∈ FormalRV.Shor.Program.Layering.layerWidths env aenv c, w = 1 := by
    intro w hwm
    have h1 : 1 ≤ w := by
      rw [hLW] at hwm
      exact layerWidthsOf_pos _ _ w hwm
    have h2 : w ≤ 1 :=
      Nat.le_trans
        (FormalRV.Core.le_foldl_max (FormalRV.Shor.Program.Layering.layerWidths env aenv c) 0 w hwm)
        hw
    omega
  have hsum : (FormalRV.Shor.Program.Layering.layerWidths env aenv c).foldl (· + ·) 0
      = (FormalRV.Shor.Program.Layering.supportsOf env aenv c).countP
          (fun (p : Bool × List Nat) => p.1) := by
    rw [hLW]
    exact layerWidthsOf_sum (Circ.wireBound env aenv c + 1)
      (FormalRV.Shor.Program.Layering.supportsOf env aenv c)
  show (FormalRV.Shor.Program.Layering.layerWidths env aenv c).length = _
  rw [← hsum, sumEqLen _ hall]

/-- **The depth number `4*k*(n-2)` follows from the width bound**, ∀ `n k s anc rec` with `2 <= n`,
by §19, §21 and `grover_supports_toffCount`. So what is left of `groverRdepth` is
`maxLayerWidth <= 1`: no two Toffolis share a layer. -/
theorem grover_depth_of_width : ∀ (n k s anc rec : Nat), 2 ≤ n →
    FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv n k s anc rec) []
      (groverElab n k s anc rec) ≤ 1 →
    FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv n k s anc rec) []
      (groverElab n k s anc rec) = 4 * k * (n - 2) := by
  intro n k s anc rec hn hw
  rw [depth_of_width _ _ _ hw, grover_supports_toffCount n k s anc rec hn]

/-! ## §22. Depth and width at four concrete points

The four points vary `n` and `k` independently: `n=3,k=2` and `n=4,k=1` both give `8`, one through
the factor `k` and one through `n - 2`.

Each theorem is a kernel `rfl` over an elaborated Grover program at fuel 32 and needs
`maxRecDepth 100000`. -/

set_option maxRecDepth 100000 in
/-- `n = 2`: the AND chain is empty, `mcz` is a bare `CZ`, and `4*k*(n-2) = 0`. -/
theorem grover_R_depth_at_n2 :
    FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv 2 1 3 2 2) []
        (groverElab 2 1 3 2 2) = 0
      ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv 2 1 3 2 2) []
        (groverElab 2 1 3 2 2) = 0 :=
  ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- `n = 3, k = 1`: `4*1*(3-2) = 4`.  Depth 4, width 1 — the ripple claim, verified. -/
theorem grover_R_depth_at_n3_k1 :
    FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv 3 1 5 3 5) []
        (groverElab 3 1 5 3 5) = 4
      ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv 3 1 5 3 5) []
        (groverElab 3 1 5 3 5) = 1
      ∧ (FormalRV.Shor.Program.Layering.supportsOf (groverEnv 3 1 5 3 5) []
        (groverElab 3 1 5 3 5)).countP (fun (p : Bool × List Nat) => p.1) = 4 :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- `n = 3, k = 2`: `4*2*(3-2) = 8`.  Separates the `k` factor. -/
theorem grover_R_depth_at_n3_k2 :
    FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv 3 2 5 3 5) []
        (groverElab 3 2 5 3 5) = 8
      ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv 3 2 5 3 5) []
        (groverElab 3 2 5 3 5) = 1 :=
  ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- `n = 4, k = 1`: `4*1*(4-2) = 8`.  Separates the `n` factor — same number, different route. -/
theorem grover_R_depth_at_n4_k1 :
    FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv 4 1 9 4 6) []
        (groverElab 4 1 9 4 6) = 8
      ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv 4 1 9 4 6) []
        (groverElab 4 1 9 4 6) = 1
      ∧ (FormalRV.Shor.Program.Layering.supportsOf (groverEnv 4 1 9 4 6) []
        (groverElab 4 1 9 4 6)).countP (fun (p : Bool × List Nat) => p.1) = 8 :=
  ⟨rfl, rfl, rfl⟩

#verify_clean FormalRV.Examples.Grover.Spec.listModify_nil
#verify_clean FormalRV.Examples.Grover.Spec.listModify_zero
#verify_clean FormalRV.Examples.Grover.Spec.listModify_succ
#verify_clean FormalRV.Examples.Grover.Spec.listModify_sum
#verify_clean FormalRV.Examples.Grover.Spec.arrModify_sum
#verify_clean FormalRV.Examples.Grover.Spec.arrPush_sum
#verify_clean FormalRV.Examples.Grover.Spec.stepSum
#verify_clean FormalRV.Examples.Grover.Spec.layerSum
#verify_clean FormalRV.Examples.Grover.Spec.layerWidthsOf_sum
#verify_clean FormalRV.Examples.Grover.Spec.listModify_pos
#verify_clean FormalRV.Examples.Grover.Spec.arrModify_pos
#verify_clean FormalRV.Examples.Grover.Spec.arrPush_pos
#verify_clean FormalRV.Examples.Grover.Spec.stepPos
#verify_clean FormalRV.Examples.Grover.Spec.foldPos
#verify_clean FormalRV.Examples.Grover.Spec.layerWidthsOf_pos
#verify_clean FormalRV.Examples.Grover.Spec.sumEqLen
#verify_clean FormalRV.Examples.Grover.Spec.depth_of_width
#verify_clean FormalRV.Examples.Grover.Spec.grover_depth_of_width
#verify_clean FormalRV.Examples.Grover.Spec.grover_R_depth_at_n2
#verify_clean FormalRV.Examples.Grover.Spec.grover_R_depth_at_n3_k1
#verify_clean FormalRV.Examples.Grover.Spec.grover_R_depth_at_n3_k2
#verify_clean FormalRV.Examples.Grover.Spec.grover_R_depth_at_n4_k1

/-! ## §21. `grover_R_depth` reduced to one ripple hypothesis.

The general rule is `FormalRV.Shor.Program.Layering.Serial` (in `FormalRV/QParam/DepthOne.lean`):
`ExG.layerWidthsOf_serial` needs one wire in every operation, which Grover's elaborate does not have
(its opening `H` band contributes pairwise-disjoint singletons).  What the AND chain does satisfy is
a ripple — each operation shares a wire with its predecessor.

`groverRdepthFixed_of_ripple` takes the ripple property of Grover's own support list as a
hypothesis and yields `groverRdepthFixed` outright — both the depth equation and the width bound.
`FormalRV.Examples.Grover.Depth` establishes that hypothesis at abstract `n` (`grover_hrip`) and
proves `grover_R_depth_holds`.
-/

open FormalRV.Shor.Program.Layering
open FormalRV.Shor.Program.Layering.Serial
open FormalRV.Shor.Program.GateLang

set_option maxRecDepth 40000

/-- **`groverRdepthFixed` from the ripple property.** The hypothesis `hrip` is proved as
    `grover_hrip` in `FormalRV.Examples.Grover.Depth`.  `grover_supports_toffCount` turns the
    content-free `toffoliDepth = countP` into `toffoliDepth = 4·k·(n−2)`; its proof consumes
    `grover_R_count_holds`, which needs the layering walk to succeed.  A refused walk would force
    `0 = 4·k·(n−2)`, false at `n ≥ 3, k ≥ 1`. At `k = 0` the depth equation reads `0 = 0` for every
    `n`. -/
theorem groverRdepthFixed_of_ripple
    (hrip : ∀ n k s anc rec : Nat, 2 ≤ n →
      Ripple (Circ.wireBound (groverEnv n k s anc rec) [] (groverElab n k s anc rec) + 1) none
        (supportsOf (groverEnv n k s anc rec) [] (groverElab n k s anc rec))) :
    groverRdepthFixed := by
  intro n k s anc rec hn
  obtain ⟨hd, hw⟩ :=
    depth_and_width_of_ripple (groverEnv n k s anc rec) [] (groverElab n k s anc rec)
      (hrip n k s anc rec hn)
  exact ⟨grover_R_depth_sups n k s anc rec hn,
         hd.trans (grover_supports_toffCount n k s anc rec hn), hw⟩

/-! ### §E′. Instantiation controls

These are `rfl` on closed terms. They check the statement at a few points and do not prove it in
general. -/

/-- The full histogram at `n = 4, k = 1`: eight layers of width one, `= 4·1·(4−2) = 8`. -/
theorem grover_widths_4_1 :
    layerWidths (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = List.replicate 8 1 := rfl

theorem grover_maxWidth_4_1 :
    maxLayerWidth (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = 1 := rfl

/-- Two `k`-loop trips, `n = 5`: depth `24 = 4·2·(5−2)`, so consecutive trips do serialise. -/
theorem grover_depth_5_2 :
    toffoliDepth (groverEnv 5 2 21 5 10) [] (groverElab 5 2 21 5 10) = 4 * 2 * (5 - 2) := rfl

theorem grover_maxWidth_5_2 :
    maxLayerWidth (groverEnv 5 2 21 5 10) [] (groverElab 5 2 21 5 10) = 1 := rfl

/-- `n = 6`: the AND chain is four cells long, so cell `j` and cell `j+2` are wire-disjoint here —
    the configuration that refutes `ExG.layerWidthsOf_serial`'s one-shared-wire hypothesis. -/
theorem grover_maxWidth_6_1 :
    maxLayerWidth (groverEnv 6 1 33 6 12) [] (groverElab 6 1 33 6 12) = 1 := rfl

/-- A degenerate layout.  `groverRdepthFixed` assumes only `2 ≤ n` — not `GroverW` —
    so `hrip` is quantified over layouts violating `n ≤ anc` and `anc + (n−2) ≤ rec`.  Had the
    width blown up here, `hrip` would be unsatisfiable and `groverRdepthFixed_of_ripple` vacuous.
    It does not: `anc = rec = 0` still schedules at width one. -/
theorem grover_maxWidth_4_1_degenerate :
    maxLayerWidth (groverEnv 4 1 9 0 0) [] (groverElab 4 1 9 0 0) = 1 := rfl

/-! ### Axiom checks -/

#verify_clean FormalRV.Shor.Program.Layering.Serial.stepSched_ripple_toff
#verify_clean FormalRV.Shor.Program.Layering.Serial.stepSched_ripple_cliff
#verify_clean FormalRV.Shor.Program.Layering.Serial.foldl_stepSched_ripple
#verify_clean FormalRV.Shor.Program.Layering.Serial.layerWidthsOf_ripple
#verify_clean FormalRV.Shor.Program.Layering.Serial.depth_and_width_of_ripple
#verify_clean FormalRV.Shor.Program.Layering.Serial.ripple_positive_control
#verify_clean FormalRV.Shor.Program.Layering.Serial.ripple_negative_control
#verify_clean FormalRV.Shor.Program.Layering.Serial.lastTagged_append
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_append
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_of_common_wire
#verify_clean FormalRV.Shor.Program.Layering.Serial.opSupports_seq_eq
#verify_clean FormalRV.Shor.Program.Layering.Serial.Ripple_seq
#verify_clean FormalRV.Examples.Grover.Spec.groverRdepthFixed_of_ripple
#verify_clean FormalRV.Examples.Grover.Spec.grover_widths_4_1
#verify_clean FormalRV.Examples.Grover.Spec.grover_maxWidth_4_1
#verify_clean FormalRV.Examples.Grover.Spec.grover_depth_5_2
#verify_clean FormalRV.Examples.Grover.Spec.grover_maxWidth_5_2
#verify_clean FormalRV.Examples.Grover.Spec.grover_maxWidth_6_1
#verify_clean FormalRV.Examples.Grover.Spec.grover_maxWidth_4_1_degenerate

end FormalRV.Examples.Grover.Spec
