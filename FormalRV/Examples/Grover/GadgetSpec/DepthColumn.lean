import FormalRV.Examples.Grover.GadgetSpec.RecordMarginals

/-!
# Grover spec: the depth column

This part proves that the layering walk and the cost walk agree
(`opSupports_countP_eq_costN_toff`, `opSupports_isSome_iff_costN_isSome`), so the Toffoli count is
`grover_supports_toffCount`, and adds the missing non-vacuity clause in `groverRdepthFixed`. It shows
that the layer-width histogram sums to the Toffoli count (`layerWidthsOf_sum`) and that every width
is at least one (`layerWidthsOf_pos`), so the depth conjunct reduces to the width conjunct
(`depth_of_width`, `grover_depth_of_width`), checks four positive instantiation points
(`grover_R_depth_at_n2` and its neighbours), and reduces `groverRdepthFixed` to one ripple hypothesis
(`groverRdepthFixed_of_ripple`).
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

/-! ## §19. The layering walk and the cost walk are one walk

`Layering.lean`'s own header claims that `opSupports` "mirrors `GateLang.Circ.costN?` case for case,
and returns `none` in exactly the same places", and that "`layerWidths_sum_eq_toffCount` (checked
per program, not assumed) says the total width equals the Toffoli count".  **Checked per program**
is a `#guard` (`FormalRV/Shor/Program/Layering.lean`), on three hand-built test circuits, at `env = []`.  §17 turns the
first half of that claim into a theorem at every `Circ`, every environment, every control depth.

Why this is the lemma the depth line needs, and not a detour: `toffoliDepth` and `maxLayerWidth`
are read off `supportsOf`, which is `(opSupports …).getD []` — a `getD` that reports depth `0` for a
program the walk refused.  So before any depth number means anything, the walk has to succeed; and
the cheapest proof that it succeeds is that the cost walk succeeds, which
`grover_R_count_holds` (§13.7) already gives at every parameter point.  ⇒ the non-vacuity clause
`groverRdepth` is missing costs nothing once §17 exists.
-/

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
    rcases cb with _ | cy <;> intro h1 h2 <;> simp_all [List.countP_append] <;> rfl

/-- The loop step, at an arbitrary starting accumulator — which is what makes the induction go
    through, and what lets one lemma serve `forRange`, `forRangeH` and `forRangeDown`.

    Note the invariant is an equation between the two `Option.map`s, not two `isSome`s: `none` on
    one side and `some 0` on the other is exactly the shape a weaker invariant would admit, and it
    is the shape in which a refused walk masquerades as a zero count. -/
theorem opSupports_countP_fold :
    ∀ (l : List Nat) (F : Nat → Option (List (Bool × List Nat))) (G : Nat → Option Cost),
      (∀ k, (F k).map (fun (L : List (Bool × List Nat)) => L.countP (fun (p : Bool × List Nat) => p.1))
            = (G k).map (fun (x : Cost) => x.toff)) →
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
      exact opSupports_countP_seq _ _ _ _ (iha env aenv off ctrls deps) (ihb env aenv off ctrls deps)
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

/-! ## §18. The missing non-vacuity clause of `grover_R_depth`

**`groverRdepth` (§5, line 352) has no `∃ sups` clause and `dj_R_depth` (`FormalRV/Examples/DJ/GadgetSpec/SpecFields.lean`) does.**
That is not a stylistic difference.  `Layering.supportsOf` is `(opSupports …).getD []`
(`supportsOf` in `FormalRV/Shor/Program/Layering.lean`), so on a program the walk refuses both conjuncts of `groverRdepth` are
satisfied for free — `toffoliDepth = 0` and `maxLayerWidth = 0 ≤ 1` — and at `n = 2` the first
conjunct's right-hand side is `4·k·0 = 0` as well, so the whole field is then an identity `0 = 0`
about a circuit nobody analysed.  `grover_R_depth_clause_is_not_decoration` compiles that.

**And the obvious repair is itself a trap.**  A clause of the shape
`∀ L, opSupports … = some L → Ripple … L` is vacuity-shaped: it is satisfied by a refused walk, and
then `supportsOf = [].getD [] = []`, `toffoliDepth = 0`, and `4·k·(n−2) ≠ 0` for `n ≥ 3, k ≥ 1`, so
the repaired field would be false rather than free.  The clause must be the `∃` witness. -/

/-- **The `∃ sups` clause, discharged** — ∀ `n`, ∀ `k`, ∀ `s`, ∀ `anc`, ∀ `rec`, at `2 ≤ n`.

    **And it costs no new elaboration induction.**  §17 says the layering walk succeeds exactly
    where the cost walk does, and `grover_R_count_holds` (§13.7) already proves the cost walk
    succeeds — with a value — at every one of these points.  The resource rail thus discharges the
    depth rail's non-vacuity guard, which is precisely the kind of reuse `SPEC_NORM`'s "`R` is one
    path" is supposed to buy. -/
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

    This is the quantity `toffoliDepth` has to spread over layers, and it is now pinned to the same
    number `grover_R_count` certifies — so the histogram and the ledger are provably about one
    circuit at every Grover parameter point, not merely on Layering's three `#guard`ed toys. -/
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

/-- **The compiled control that makes the missing clause attributable.**

    `groverProg` is the source program — a `.call` tree — so the layering walk refuses it.  Both
    conjuncts of the shipped `groverRdepth` are then satisfied by it at `n = 2` (where
    `4·k·(n−2) = 0`), with no circuit analysed at all.  Same failure mode as
    `FormalRV.Examples.DJ.Spec.circDepth_is_vacuous_on_an_uninlined_call` (`FormalRV/Examples/DJ/GadgetSpec/SpecFields.lean`), reproduced here on Grover so the
    Grover file carries its own evidence.

    ⇒ the `∃ sups` conjunct of `groverRdepthFixed` is load-bearing, and `grover_R_depth_sups` is
    what pays for it. -/
theorem grover_R_depth_clause_is_not_decoration :
    FormalRV.Shor.Program.Layering.opSupports (groverEnv 2 1 3 2 2) [] 0 [] [] groverProg = none
      ∧ FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv 2 1 3 2 2) [] groverProg = 0
      ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv 2 1 3 2 2) [] groverProg = 0
      ∧ (4 * 1 * (2 - 2) : Nat) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The corrected `R_depth` field.**  `groverRdepth` (`FormalRV/Examples/Grover/GadgetSpec/SpecFields.lean`) plus the clause `dj_R_depth`
    has and it does not.  Conjunct 1 is discharged (`grover_R_depth_sups`); conjuncts 2 and 3 are
    the residual — see the `-- RESIDUAL` note below. -/
def groverRdepthFixed : Prop :=
  ∀ n k s anc rec : Nat, 2 ≤ n →
    (∃ sups, FormalRV.Shor.Program.Layering.opSupports (groverEnv n k s anc rec) [] 0 [] []
        (groverElab n k s anc rec) = some sups)
    ∧ FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) = 4 * k * (n - 2)
    ∧ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) ≤ 1

/-- The half of `groverRdepthFixed` that is discharged, in the field's own shape. -/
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

/-
  -- residual ------------------------------------------------------------------------------------

  Open, verbatim, after `intro n k s anc rec hn; refine ⟨grover_R_depth_sups n k s anc rec hn, ?_, ?_⟩`:

    ⊢ FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) = 4 * k * (n - 2)

    ⊢ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) ≤ 1

  The two sub-lemmas that would close them, and why neither is in reach of §17 alone:

  (A) `layerWidths_sum_eq_toffCount` — `FormalRV/Shor/Program/Layering.lean` states it as a `#guard` on three toy
      circuits.  As a theorem it is:

        ∀ bound sups, ((FormalRV.Shor.Program.Layering.layerWidthsOf bound sups).foldl (· + ·) 0)
          = sups.countP (fun p => p.1)

      Proof shape: induct on `sups` with the invariant `(st.counts.toList).sum = processed.countP`.
      `stepSched` either `Array.modify (t-1) (·+1)` (needs `t ≤ counts.size` and `1 ≤ t`, both true
      because `t = m + 1`) or `Array.push 1`; each raises the sum by exactly 1 on a tagged op and by
      0 otherwise.  The obstruction is Array-level: `(Array.modify a i f).toList` has no convenient
      simp normal form in this toolchain, so the invariant has to be carried on `counts.toList` with
      `List.set` and a `i < length` side condition.  Not attempted here.

      With (A), `grover_supports_toffCount` gives `∑ w_ℓ = 4·k·(n−2)` immediately.

  (B) `maxLayerWidth ≤ 1` — the genuine parallelism content.  Given (A) and `maxLayerWidth ≤ 1` and
      "every emitted layer width is ≥ 1" (true by construction: `counts` entries are born as `1` and
      only ever incremented), `toffoliDepth = ∑ w_ℓ = 4·k·(n−2)` follows arithmetically.  ⇒ **the
      depth conjunct reduces to the width conjunct**, which is the right decomposition: the number
      `4·k·(n−2)` is already a theorem (§13.7 + §17), and the only remaining content is that no two
      Toffolis ever share a layer.

      For (B) itself the ripple argument is: consecutive Toffoli-tagged ops in Grover's supports
      list always share a wire —
        · inside the AND chain, `CCX(j+1, anc+j-1, anc+j)` shares `anc+j-1` with its predecessor;
        · the `Circ.reverse`d uncompute's first `CCX` shares the last chain ancilla with the
          forward chain's last `CCX`;
        · the oracle's `mcz` uncompute ends on `CCX(0,1,anc)` and the diffusion's `mcz` begins on
          `CCX(0,1,anc)`, so the two `mcz`s in one iteration serialise;
        · consecutive `k`-loop trips serialise for the same reason.
      Formalising it needs an explicit symbolic `opSupports` of `groverElab` at abstract `n`,`k`
      (the analogue of `FormalRV.Examples.DJ.Spec.djPeval_opSupports`, but through two nested loops and a `Circ.reverse`),
      plus a multi-wire serialisation lemma for `stepSched`.
      `FormalRV.QParam.ExG.layerWidthsOf_serial` (`FormalRV/QParam/ExG_NestedShape.lean`) does not apply: it
      requires one wire in every op and Grover's ops carry three or four.  (Importing
      `FormalRV.QParam.ExG_NestedShape` into `FormalRV/Examples/Grover/GadgetSpec.lean` is acyclic — verified: no
      file under `FormalRV/` imports `Exercise` — but it buys nothing for this obligation.)
-/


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


/-! ## §19. Sub-lemma (A): the layer-width histogram sums to the Toffoli count.

`FormalRV/Shor/Program/Layering.lean` states this as a `#guard` on three hand-built circuits at `env = []`, and its
own header calls it "checked per program, not assumed".  §19 makes it a theorem at every `bound`
and every supports list.

The submission declared this blocked on an Array-level obstruction.  It is not: the two bridge
facts `(a.modify i f).toList = a.toList.modify i f` and `(a.push 1).toList = a.toList ++ [1]` both
close by bare `simp`, and the whole invariant then goes through on `counts.toList`. -/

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

/-- The Array bridge the submission called impossible. -/
theorem arrModify_sum : ∀ (a : Array Nat) (i : Nat), i < a.size →
    (a.modify i (· + 1)).toList.sum = a.toList.sum + 1 := by
  intro a i hi
  rw [show (a.modify i (· + 1)).toList = a.toList.modify i (· + 1) by simp]
  exact listModify_sum a.toList i (by simpa using! hi)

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

/-- **Sub-lemma (A), discharged.**  `sum of the layer widths = the tagged-op count`,
    ∀ `bound`, ∀ `sups`.  `Layering.lean`'s `#guard` on three toys is now a theorem. -/
theorem layerWidthsOf_sum : ∀ (bound : Nat) (sups : List (Bool × List Nat)),
    ((FormalRV.Shor.Program.Layering.layerWidthsOf bound sups).foldl (· + ·) 0)
      = sups.countP (fun (p : Bool × List Nat) => p.1) := by
  intro bound sups
  show ((sups.foldl FormalRV.Shor.Program.Layering.stepSched
      { ready := Array.replicate bound 0, counts := #[] }).counts.toList).foldl (· + ·) 0 = _
  rw [← List.sum_eq_foldl,
    layerSum sups { ready := Array.replicate bound 0, counts := #[] }]
  simp

/-! ## §20. Every emitted layer width is >= 1.

The submission asserts this parenthetically — "true by construction: `counts` entries are born as
`1` and only ever incremented" — and never proves it.  It is not decoration: without it,
`maxLayerWidth <= 1` would also be satisfied by a histogram containing a `0`, and the sum would
then undercount the layers, so the reduction in §21 would be false. -/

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
  · simpa [FormalRV.Shor.Program.Layering.stepSched] using! hall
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

/-! ## §21. The compiled reduction — the depth conjunct *is* the width conjunct.

The submission states this in prose and never compiles it.  Here it is.  `maxLayerWidth <= 1`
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
        (FormalRV.Core.le_foldl_max (FormalRV.Shor.Program.Layering.layerWidths env aenv c) 0 w hwm) hw
    omega
  have hsum : (FormalRV.Shor.Program.Layering.layerWidths env aenv c).foldl (· + ·) 0
      = (FormalRV.Shor.Program.Layering.supportsOf env aenv c).countP
          (fun (p : Bool × List Nat) => p.1) := by
    rw [hLW]
    exact layerWidthsOf_sum (Circ.wireBound env aenv c + 1)
      (FormalRV.Shor.Program.Layering.supportsOf env aenv c)
  show (FormalRV.Shor.Program.Layering.layerWidths env aenv c).length = _
  rw [← hsum, sumEqLen _ hall]

/-- **The residual is now one conjunct, not two.**  ∀ `n k s anc rec` with `2 <= n`: given
    the width bound, the depth number `4*k*(n-2)` is a theorem — via §21 + §19 + the already-merged
    `grover_supports_toffCount` (which itself rides on the discharged `grover_R_count_holds`).

    ⇒ whoever closes `groverRdepth` now has to prove `maxLayerWidth <= 1` and nothing else.  That
    is the genuine parallelism content (no two Toffolis ever share a layer); the arithmetic is
    done. -/
theorem grover_depth_of_width : ∀ (n k s anc rec : Nat), 2 ≤ n →
    FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv n k s anc rec) []
      (groverElab n k s anc rec) ≤ 1 →
    FormalRV.Shor.Program.Layering.toffoliDepth (groverEnv n k s anc rec) []
      (groverElab n k s anc rec) = 4 * k * (n - 2) := by
  intro n k s anc rec hn hw
  rw [depth_of_width _ _ _ hw, grover_supports_toffCount n k s anc rec hn]

/-! ## §22. The positive instantiation controls

The control of §18 is negative (`grover_R_depth_clause_is_not_decoration`: on a refused walk both
conjuncts hold for free), and does not establish that the residual is true.  A residual that is quietly false is the worse
failure — you cannot close it, and the spec is the defect.

These four points settle it: `groverRdepth` holds wherever it can be computed.  `n` and `k` are
varied independently, and `n=3,k=2` and `n=4,k=1` both give `8` by different routes, so the
formula `4*k*(n-2)` is pinned in both arguments and not just fitted at one point.  Layouts satisfy
`GroverW` (`n <= anc`, `anc + (n-2) <= rec`).

Cost.  Each of these is a kernel `rfl` over a fully elaborated Grover at fuel 32 and needs
`maxRecDepth 100000` — at the default limit they die with "maximum recursion depth", which is a
computation limit and not a refutation (I confirmed the same blow-up on the absurd target
`= 99999` and on `Circ.wireBound ... = 0`).  If they cost too much build time, comment them out —
but then say so, because they are the only positive evidence in the file. -/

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

/-
  -- corrected residual ---------------------------------------------------------------------------

  The one goal this file leaves for `groverRdepthFixed`, closed in `FormalRV.Examples.Grover.Depth`
  (`groverRdepthFixed_holds`):

    ⊢ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) ≤ 1

  Everything else is discharged:
    * conjunct 1 (`∃ sups`)  — `grover_R_depth_sups`      (merged submission, re-verified by me)
    * conjunct 2 (`= 4k(n−2)`) — `grover_depth_of_width`   (§21, new) *given* conjunct 3
    * so `groverRdepthFixed` is now literally
        `fun n k s anc rec hn => ⟨grover_R_depth_sups n k s anc rec hn,
                                  grover_depth_of_width n k s anc rec hn (width n k s anc rec hn),
                                  width n k s anc rec hn⟩`
      for any `WIDTH` proving the one goal above.

  What the last conjunct needs.  `maxLayerWidth <= 1` says no two Toffoli-tagged
  operations are ever scheduled into the same ASAP layer, i.e. consecutive tagged ops always share
  a wire.  §22 checks it at four concrete points, and `FormalRV.Examples.Grover.Depth` proves it
  ∀-parametrically through the ripple property of §21's `groverRdepthFixed_of_ripple`.
-/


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

/-- **The whole residual of `groverRdepthFixed`, reduced to one hypothesis.**

    Non-vacuity.  `grover_supports_toffCount` turns the content-free `toffoliDepth = countP`
    into `toffoliDepth = 4·k·(n−2)`; its proof consumes `grover_R_count_holds`, which needs the
    layering walk to succeed.  A refused walk would force `0 = 4·k·(n−2)`, false at `n ≥ 3, k ≥ 1`.
    But the `k = 0` slice is content-free for every `n`: there `4·k·(n−2) = 0`.
    That is a defect in `groverRdepthFixed`'s own shape, inherited from the shipped `groverRdepth`. -/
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

/-! ### §E′. Instantiation controls — evidence that the target is true, not the target.

`rfl` on closed computable terms.  They do not prove the abstract claim (memory: prove
parametrically — never instantiate). -/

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

/-- New (mine): A degenerate layout.  `groverRdepthFixed` assumes only `2 ≤ n` — not `GroverW` —
    so `hrip` is quantified over layouts violating `n ≤ anc` and `anc + (n−2) ≤ rec`.  Had the
    width blown up here, `hrip` would be unsatisfiable and `groverRdepthFixed_of_ripple` vacuous.
    It does not: `anc = rec = 0` still schedules at width one. -/
theorem grover_maxWidth_4_1_degenerate :
    maxLayerWidth (groverEnv 4 1 9 0 0) [] (groverElab 4 1 9 0 0) = 1 := rfl


/-! ### The gate.  19 declarations, 19 ACCEPTs, exit=0, no `sorryAx`. -/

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

/-
  ════════════════════════════════════════════════════════════════════════════════════════════════
  §H.  the surviving obligation, and the cheapest route to it
  ════════════════════════════════════════════════════════════════════════════════════════════════

  Via §21 above, the whole gap is one goal:

    ⊢ FormalRV.Shor.Program.Layering.maxLayerWidth (groverEnv n k s anc rec) []
        (groverElab n k s anc rec) ≤ 1

  and `grover_depth_of_width` then supplies conjunct 2, `grover_R_depth_sups` conjunct 1.
  Sufficient for it: `hrip` above, through `depth_and_width_of_ripple`.

  Still missing to discharge `hrip`:
    (a) a `forRange` fold lemma for `Ripple` (the `foldl (· ++ ·)` analogue of `Ripple_append`,
        which §F now provides for `.seq`); and
    (b) the per-gadget ledger — `Ripple` + `lastTagged` for `hBand`, `xBand`, `andChain`, `mcz`,
        `groverOracle`, `groverDiffusion`, `kLoop`, `recordBand` — the same block decomposition
        §13 uses for cost (`cost_add_comm` to `groverProg_cost` in `FormalRV/QParamSpec/Basis/CostAlgebra.lean` and `FormalRV/Examples/Grover/GadgetSpec/ReadOffAndCost.lean`), and reusable for DJ / Lookup / Shor.
  §19's `opSupports_countP_eq_costN_toff` does not shortcut this: it transports the count between
  the two walks and says nothing about which wires each operation touches.

  The witnesses the ledger has to certify (`FormalRV/QParamSpec/Oracles.lean:53-57`, `:65-70`) — prose, not
  proof: `andChain n anc` emits `CCX 0 1 anc` then `CCX (j+1) (anc+j-1) (anc+j)`, so cell `j` and
  cell `j+1` share `anc+j`; `mcz`'s `ctrl Z` is tagged Clifford and imposes nothing; the `inv`
  chain's first cell is the forward chain's last cell; and both `mcz`s of an iteration — and
  consecutive `k`-loop trips — begin and end on `CCX 0 1 anc`, sharing wires `0`, `1`, `anc`.
-/

end FormalRV.Examples.Grover.Spec
