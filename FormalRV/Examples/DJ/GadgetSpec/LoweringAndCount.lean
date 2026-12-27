import FormalRV.Examples.DJ.GadgetSpec.SpecFields

/-!
# Deutsch–Jozsa spec: groundness, lowering and the count line

This part opens the proof lane, whose theorems carry the exact types of the `DJObligations` fields.
`dj_loopsLiveSource_holds` discharges `loopsLiveSource`; `djProg_elab_isGround` shows the elaborate is
ground at abstract `n` and `a`, and `dj_lowers_holds` that it lowers, by composition of
`hBand_elab_lowers`, `djOracle_elab_lowers` and `recordBand_elab_lowers`. `dj_R_holds` discharges the
count line on the independent cost path, through `foldl_guard_cost` and
`popCountBelow_eq_filter_length`.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.DJ.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExH (circDepth)
open FormalRV.Shor.Program.Layering (opSupports)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)
open FormalRV.QParamSpec.Basis (minusAt minusAt_update_self cnot_minusAt z_minusAt x_minusAt)
open Matrix

/-! ════════════════════════════════════════════════════════════════════════════════════════════
## §12. THE PROOF LANE — obligations DISCHARGED

Every theorem here carries the EXACT type of the `DJObligations` field it is named after, so the
bundle can be assembled field-for-field with no restatement.  A field absent from this section is
NOT proved: there is no partial credit, and there is no `sorry` in this file.

Read §11's ledger item 8 first.  Discharging a field here moves it out of that ledger and
NOWHERE else; the four §8 payoff theorems stay statements about a hypothesis until the WHOLE
bundle is closed.
════════════════════════════════════════════════════════════════════════════════════════════ -/

/-- **DISCHARGED — `DJObligations.loopsLiveSource`.**

    Every loop of the SOURCE program has a positive trip count at a `W`-admitted point.  All three
    `forRange`s run `i ∈ [0, n)` and all three bodies are gate leaves, which `loopsRun` accepts
    unconditionally — so the entire content of this obligation is `W1`, and the proof consumes `W1`
    and nothing else.  ∀ `dim`, ∀ `env`.

    This is the field §9's FINDING 1 shows the record's own `loopsLive` CANNOT supply: there the
    subject is the ELABORATE, whose `forRange`s have already been unrolled into `.seq` chains, so
    `loopsRun`'s catch-all returns `true` at every environment including the zero-trip ones.
    And it is blind to the oracle's own loop (§11 item 7): `loopsRun` has no `.call` arm. -/
theorem dj_loopsLiveSource_holds (dim : Nat) (env : VarEnv) (hw : dj_W dim env) :
    loopsRun [] env djProg = true := by
  have hn : 0 < djN env := hw.1
  simp [djProg, FormalRV.QParamSpec.Programs.dj, FormalRV.QParamSpec.Programs.v, FormalRV.QParamSpec.Programs.n0,
    FormalRV.QParamSpec.Programs.gc, Circ.mzInto, loopsRun]
  exact hn


#verify_clean FormalRV.Examples.DJ.Spec.djSpec_prog
#verify_clean FormalRV.Examples.DJ.Spec.djSpec_genv
#verify_clean FormalRV.Examples.DJ.Spec.djSpec_S_on_the_circuit
#verify_clean FormalRV.Examples.DJ.Spec.djSpec_R_at_every_env
#verify_clean FormalRV.Examples.DJ.Spec.loopsLive_is_vacuous_on_the_elaborated_term
#verify_clean FormalRV.Examples.DJ.Spec.djEnvZero_is_a_real_degeneracy
#verify_clean FormalRV.Examples.DJ.Spec.circDepth_is_vacuous_on_an_uninlined_call

/-! ### §12.1 Groundness — the Layer-1 half of `lowers`, at abstract `n` and `a`

`GadgetSpec.lowers` asks for a `BaseCom`.  `Circ.toBaseCom` returns `none` on any surviving
`.call`, `.ite`, `forRange*` or `.inv`, so the FIRST thing `lowers` needs is that elaboration has
removed all four — which is exactly `FormalRV.QParam.isGround`.  Nothing below evaluates `n` or `a`:
the loops are handled by `isGround_unrollAsc` at an abstract trip count and the oracle's
compile-time `ite` by a case split on its predicate, so this is a ∀-width statement.
-/

/-- The oracle's definition, DOC-INSENSITIVELY.  `GadgetDef` carries `doc : String`, so a
    `genv.find nm = some ⟨…⟩` equation is prose-sensitive and a docstring edit breaks the build.
    The `Defines` shape (`Ex2_Adder.lean:158-180`) is the one to use, and this is it. -/
theorem djOracle_defines :
    ∃ d : GadgetDef, djGenv.find "djOracle" = some d
      ∧ d.params = ["n", "a"]
      ∧ d.body = Circ.forRange "i" (.lit 0) (.var "n")
          (Circ.ite (GPred.testBit (.var "a") (.var "i"))
            (Circ.CX (.var "i") (.var "n")) Circ.skip) :=
  ⟨_, rfl, rfl, rfl⟩

/-- **THE ORACLE ELABORATES GROUND, ∀ `a`, ∀ `n`, ∀ fuel ≥ 2.**

    One `forRange` whose body is an `ite` ON THE BINDER — the shape `SPECS.md` §1, §2 and §4 share
    (DJ's oracle, Grover's X-mask, `unaryQROMSeg`'s leaf).  The `ite` is resolved AT ELABORATION,
    so each cell is either a ground `CX` or `skip`; `isGround_unrollAsc` then lifts that to the
    whole unrolling at an ABSTRACT trip count. -/
theorem djOracle_elab_isGround (aenv : ArrEnv) (env : VarEnv) (f : Nat) (nE aE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt djGenv aenv (f + 4) env (Circ.call "djOracle" [nE, aE] MapExpr.idM)) = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := djOracle_defines
  -- THE FUEL IS A SHAPE, `f + 4`, AND ALL FOUR LEVELS ARE FORCED: one for the `call`, one for
  -- the `forRange`, one for the `ite` in its body, and — the one that is easy to miss — ONE FOR
  -- THE LEAF.  At fuel `0` elaboration is the IDENTITY (`elab_fuel_zero`), so the cell would come
  -- back as `CX (var "i") …` with the binder UNLITERALISED, which `isGround` rejects.  Dropping
  -- the fourth level does not make this theorem harder to prove; it makes it FALSE.
  -- `f + 4` and `f + 1 + 1 + 1 + 1` are defeq but not syntactically equal and `rw` matches
  -- syntactically, so `show` is what re-associates them.
  show FormalRV.QParam.isGround
    (elabAt djGenv aenv (f + 1 + 1 + 1 + 1) env (Circ.call "djOracle" [nE, aE] MapExpr.idM)) = true
  rw [FormalRV.QParam.elab_call_idM djGenv aenv (f + 1 + 1 + 1) env hfind [nE, aE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  -- the callee body, arguments literalised: the loop bound is now a `.lit`
  show FormalRV.QParam.isGround
    (elabAt djGenv aenv (f + 1 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env aenv))
        (Circ.ite (GPred.testBit (.lit (aE.eval env aenv)) (.var "i"))
          (Circ.CX (.var "i") (.lit (nE.eval env aenv))) Circ.skip))) = true
  rw [FormalRV.QParam.elab_forRange]
  -- ABSTRACT TRIP COUNT — nothing here evaluates `n`
  refine FormalRV.QParam.isGround_unrollAsc (fun k => ?_) _
  -- ONE CELL: the compile-time branch RESOLVES, and both arms are ground
  rw [FormalRV.QParam.elab_ite]
  cases (GPred.testBit (GExpr.lit (aE.eval env aenv)) (GExpr.var "i")).eval
      (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv
  · simp only [Bool.false_eq_true, ite_false, FormalRV.QParam.elab_skip]
    rfl
  · simp only [ite_true, FormalRV.QParam.elab_CX]
    rfl


/-- An `H` layer over `[0, n)` elaborates ground, ∀ trip count, ∀ fuel ≥ 2.  Shared by DJ's two
    `H` bands and — verbatim in shape — by Grover's. -/
theorem hBand_elab_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt djGenv aenv (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))) = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParam.isGround_unrollAsc (fun k => ?_) _
  rw [FormalRV.QParam.elab_H]
  rfl

/-- **THE JOINT READOUT BAND ELABORATES GROUND**, ∀ trip count, ∀ fuel ≥ 5.

    `forRange i 0 n (mzInto (b+i) (base+i))` -- with `base` the unit's OWN record base, which
    for a program is its declared `q:` width -- is literally the last line of `dj`, the last of
    `grover`, and the whole body of `measurePhase` — the largest object these programs share, at
    its Layer-1 half.  FIVE fuel levels, and they are all forced: `forRange`, the
    `seq`, the `cif`, the `seq` inside it, and the leaf. -/
theorem recordBand_elab_isGround (aenv : ArrEnv) (env : VarEnv) (g : Nat) (nE recE : GExpr) :
    FormalRV.QParam.isGround
      (elabAt djGenv aenv (g + 5) env
        (Circ.forRange "i" (.lit 0) nE (Circ.mzInto (.var "i") (recE.add (.var "i"))))) = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine FormalRV.QParam.isGround_unrollAsc (fun k => ?_) _
  -- one step shorter than it was: `mzInto` has no `CX` layer, so the old
  --   `elab_seq ; elab_CX` pair inside the `cif` body is gone.
  rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
    FormalRV.QParam.elab_X]
  rfl

/-- **THE WHOLE DEUTSCH–JOZSA PROGRAM ELABORATES GROUND — ∀ `n`, ∀ `a`, ∀ `rec`, ∀ fuel ≥ 10.**

    This is the Layer-1 half of `DJObligations.lowers`: `Circ.toBaseCom` returns `none` on any
    surviving `.call`, `.ite`, `forRange*` or `.inv`, so without this there is no `BaseCom` for `S`
    to be about.  Nothing here evaluates `n` or `a` — the three loops are handled at an abstract
    trip count and the oracle's compile-time branch by a case split, so it is a ∀-width statement
    and not a measurement at one size.

    TEN fuel levels, and the bound is TIGHT in shape, not generous: five `.seq` nodes peel one
    level each, and the deepest component (the record band) then needs five of its own. -/
theorem djProg_elab_isGround (env : VarEnv) (f : Nat) :
    FormalRV.QParam.isGround (elabAt djGenv [] (f + 10) env djProg) = true := by
  show FormalRV.QParam.isGround
    (elabAt djGenv [] (f + 10) env
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.X (.var "n") ⨾ Circ.H (.var "n")
        ⨾ Circ.call "djOracle" [.var "n", .var "a"] MapExpr.idM
        ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))) = true
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  simp only [FormalRV.QParam.isGround, Bool.and_eq_true]
  -- `⨾` is `infixr:25` (`FormalRV/QParam/GateLang/CircAndGadgets.lean`), so the `isGround` conjunction nests to the RIGHT.
  refine ⟨hBand_elab_isGround [] env (f + 7) _,
          ?_, ?_, djOracle_elab_isGround [] env (f + 2) _ _,
          hBand_elab_isGround [] env (f + 3) _,
          recordBand_elab_isGround [] env f _ _⟩
  · rw [FormalRV.QParam.elab_X]; rfl
  · rw [FormalRV.QParam.elab_H]; rfl


/-- **DISCHARGED — `DJObligations.loopsLive`.**  Immediate from `djProg_elab_isGround` and
    `loopsRun_of_isGround`: `djFuel = 64 = 54 + 10`, so the elaborate is ground and a ground
    circuit has no loop to run.

    AND THAT IS EXACTLY WHY THE FIELD IS VACUOUS.  The proof never mentions `n`, never uses
    `hw`, and would go through verbatim at `n = 0` — §9's FINDING 1, now with the discharge in
    hand rather than only the witness.  The obligation that does the work is
    `dj_loopsLiveSource_holds`, on the SOURCE, where the `forRange`s still exist. Discharging this
    field is bookkeeping; discharging that one is the guard. -/
theorem dj_loopsLive_holds (dim : Nat) (env : VarEnv) (_hw : dj_W dim env) :
    loopsRun [] env (elabAt djGenv [] (djFuel env) env djProg) = true :=
  loopsRun_of_isGround _ (djProg_elab_isGround env 54) [] env


/-! ### §12.2 `lowers` — by composition, using `Norm.lean` §1b.2's introduction rules

Each component below is one line: state which rule fires.  That is the whole point of presenting
the lowering's domain as introduction rules rather than as a Boolean analysis — the proof mirrors
the program's own structure, and nothing had to be re-derived here. -/

/-- An `H` layer lowers, ∀ trip count, ∀ offset. -/
theorem hBand_elab_lowers {dim : Nat} (env : VarEnv) (g : Nat) (nE : GExpr) (off : Nat) :
    ((elabAt djGenv [] (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))).toBaseCom [] dim env off).isSome
      = true := by
  rw [FormalRV.QParam.elab_forRange]
  exact lower_unrollAsc [] (fun k => by rw [FormalRV.QParam.elab_H]; exact lower_H [] _ env off) _

/-- The oracle lowers: each cell is a `CX` or a `skip`. -/
theorem djOracle_elab_lowers {dim : Nat} (env : VarEnv) (f : Nat) (nE aE : GExpr) (off : Nat) :
    ((elabAt djGenv [] (f + 4) env
        (Circ.call "djOracle" [nE, aE] MapExpr.idM)).toBaseCom [] dim env off).isSome = true := by
  obtain ⟨d, hfind, hparams, hbody⟩ := djOracle_defines
  show (((elabAt djGenv [] (f + 1 + 1 + 1 + 1) env
      (Circ.call "djOracle" [nE, aE] MapExpr.idM))).toBaseCom [] dim env off).isSome = true
  rw [FormalRV.QParam.elab_call_idM djGenv [] (f + 1 + 1 + 1) env hfind [nE, aE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show ((elabAt djGenv [] (f + 1 + 1 + 1) env
      (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
        (Circ.ite (GPred.testBit (.lit (aE.eval env [])) (.var "i"))
          (Circ.CX (.var "i") (.lit (nE.eval env []))) Circ.skip))).toBaseCom [] dim env off).isSome
      = true
  rw [FormalRV.QParam.elab_forRange]
  refine lower_unrollAsc [] (fun k => ?_) _
  rw [FormalRV.QParam.elab_ite]
  cases (GPred.testBit (GExpr.lit (aE.eval env [])) (GExpr.var "i")).eval
      (("i", (GExpr.lit 0).eval env [] + k) :: env) []
  · simp only [Bool.false_eq_true, ite_false, FormalRV.QParam.elab_skip]
    exact lower_skip [] env off
  · simp only [ite_true, FormalRV.QParam.elab_CX]
    exact lower_CX [] _ _ env off

/-- The joint readout band lowers: `measure ⨾ cif (CX ⨾ X)`, one rule per constructor. -/
theorem recordBand_elab_lowers {dim : Nat} (env : VarEnv) (g : Nat) (nE recE : GExpr) (off : Nat) :
    ((elabAt djGenv [] (g + 5) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.mzInto (.var "i") (recE.add (.var "i"))))).toBaseCom [] dim env off).isSome
      = true := by
  rw [FormalRV.QParam.elab_forRange]
  refine lower_unrollAsc [] (fun k => ?_) _
  -- no `CX` leg any more: the measurement writes the record itself.
  rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif,
    FormalRV.QParam.elab_X]
  exact lower_seq [] (lower_measure [] _ _ env off) (lower_cif [] (lower_X [] _ env off))

/-- **DISCHARGED — `DJObligations.lowers`.**  ∀ `dim`, ∀ `env`, at every `W`-admitted point:
    the elaboration of the Deutsch–Jozsa program lowers into the canonical IR, and the result does
    at least one operation.

    `0 < comOps` is not decoration and it is where the `X` gate earns its keep: a lowering that
    was `cskip`, or a `useq` chain of `cskip`s, would satisfy `= some C` and prove nothing.  The
    second component is `X (var "n")`, whose lowering is a single `embedU` leaf, so the count is
    positive INDEPENDENTLY of `n` — this survives even the zero-trip point `W1` excludes. -/
theorem dj_lowers_holds (dim : Nat) (env : VarEnv) (_hw : dj_W dim env) :
    ∃ C : BaseCom dim,
      (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C
        ∧ 0 < comOps C := by
  obtain ⟨C1, h1⟩ := Option.isSome_iff_exists.mp
    (hBand_elab_lowers (dim := dim) env 61 (.var "n") 0)
  obtain ⟨C3, h3⟩ := Option.isSome_iff_exists.mp
    (show ((elabAt djGenv [] (60 + 1) env (Circ.H (.var "n"))).toBaseCom [] dim env 0).isSome = true
      by rw [FormalRV.QParam.elab_H]; exact lower_H [] _ env 0)
  obtain ⟨C4, h4⟩ := Option.isSome_iff_exists.mp
    (djOracle_elab_lowers (dim := dim) env 56 (.var "n") (.var "a") 0)
  obtain ⟨C5, h5⟩ := Option.isSome_iff_exists.mp
    (hBand_elab_lowers (dim := dim) env 57 (.var "n") 0)
  obtain ⟨C6, h6⟩ := Option.isSome_iff_exists.mp
    -- the record base EXPRESSION is `rec + n`, not `rec`: `c[i]` is the slot, and the program
    --   declares `q: rec + n`, so the slot's WIRE is `(rec + n) + i`.
    (recordBand_elab_lowers (dim := dim) env 54 (.var "n") ((GExpr.var "rec").add (.var "n")) 0)
  have h2 : (elabAt djGenv [] (61 + 1) env (Circ.X (.var "n"))).toBaseCom [] dim env 0
      = some (Com.embedU (BaseUCom.X (0 + (GExpr.var "n").eval env []))) := by
    rw [FormalRV.QParam.elab_X]; rfl
  -- the witness is NAMED, so `0 < comOps` is a computation on it and not a second existential
  have heq : (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0
      = some (Com.useq C1 (Com.useq (Com.embedU (BaseUCom.X (0 + (GExpr.var "n").eval env [])))
          (Com.useq C3 (Com.useq C4 (Com.useq C5 C6))))) := by
    show ((elabAt djGenv [] 64 env
      (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.X (.var "n") ⨾ Circ.H (.var "n")
        ⨾ Circ.call "djOracle" [.var "n", .var "a"] MapExpr.idM
        ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
        ⨾ Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i"))))).toBaseCom
      [] dim env 0) = _
    rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
      FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    exact lower_seq_eq [] h1 (lower_seq_eq [] h2 (lower_seq_eq [] h3
      (lower_seq_eq [] h4 (lower_seq_eq [] h5 h6))))
  refine ⟨_, heq, ?_⟩
  -- the `X` leaf contributes exactly one operation, ∀ `n` — so this survives even at `n = 0`
  simp only [comOps]
  omega


/-! ### §12.3 `R` — the resource line.  independent path; no `BaseCom`, no state, no matrix

`Circ.pevalAt` inlines the oracle call and leaves the three loops SYMBOLIC, so the cost expression
below is a statement about all widths.  Everything here is `CostExpr` arithmetic; nothing in this
section mentions the semantics, which is the norm rule 4 made structural. -/

/-- A `CostExpr.sum` of a CONSTANT is that constant repeated — the shape all three of DJ's loops
    have (the oracle's is a constant under an `iteE`, handled next). -/
theorem costSum_const (v : String) (lo hi : GExpr) (c : Cost) (env : VarEnv) (aenv : ArrEnv) :
    (CostExpr.sum v lo hi (CostExpr.lit c)).eval env aenv
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl (fun acc _ => acc + c) {} := rfl

/-- Folding a constant `n` times over `Cost` — read off componentwise. -/
theorem foldl_const_cliff (c : Cost) :
    ∀ (l : List Nat) (a : Cost),
      (l.foldl (fun acc _ => acc + c) a)
        = { t := a.t + l.length * c.t, toff := a.toff + l.length * c.toff,
            cliff := a.cliff + l.length * c.cliff, rot := a.rot + l.length * c.rot,
            meas := a.meas + l.length * c.meas } := by
  intro l
  induction l with
  | nil => intro a; cases a; simp
  | cons k ks ih =>
      intro a
      rw [List.foldl_cons, ih]
      cases a
      simp [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Nat.succ_mul]
      omega

/-- **The oracle loop: a constant under a compile-time branch sums to the POPULATION COUNT.**

    Stated at an ABSTRACT guard `f : Nat → Bool`, which is the fix the first version needed:
    `Circ.pevalAt` builds the binder as `("i", <substituted lo>.eval env aenv + k) :: env`, so a
    lemma written at a hand-made environment cannot match.  ∀ list, ∀ accumulator. -/
theorem foldl_guard_cost (f : Nat -> Bool) (c : Cost) :
    ∀ (l : List Nat) (acc : Cost),
      (l.foldl (fun acc k => acc + (if f k then c else ({} : Cost))) acc)
        = { t := acc.t + (l.filter f).length * c.t,
            toff := acc.toff + (l.filter f).length * c.toff,
            cliff := acc.cliff + (l.filter f).length * c.cliff,
            rot := acc.rot + (l.filter f).length * c.rot,
            meas := acc.meas + (l.filter f).length * c.meas } := by
  intro l
  induction l with
  | nil => intro acc; cases acc; simp
  | cons k ks ih =>
      intro acc
      obtain ⟨t0, tf, cl, ro, me⟩ := acc
      rw [List.foldl_cons, ih]
      by_cases hb : f k
      · simp [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, hb, List.filter_cons, Nat.succ_mul]
        omega
      · simp [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, hb, List.filter_cons]

/-- `popCountBelow` IS the length of the filtered range — the bridge from §6's definition to the
    shape `foldl_guard_cost` produces. -/
theorem popCountBelow_eq_filter_length (n a : Nat) :
    popCountBelow n a = ((List.range n).filter (fun i => a.testBit i)).length := rfl

/-- **DISCHARGED — `DJObligations.R_holds`.**  The symbolic cost of the partially-evaluated
    program EXISTS and is the closed form of §6, at every environment and every array environment.

    The independent path, end to end, and it never touches the semantics: `Circ.pevalAt` inlines
    the oracle call and keeps all three loops SYMBOLIC, `Circ.costSym` walks that to a `CostExpr`
    with three `sum` nodes, and the two fold lemmas evaluate them at an ABSTRACT width —

        Σ_{i<n} cliff 1  +  cliff 1  +  cliff 1
          +  Σ_{i<n} (if testBit a i then cliff 1 else 0)
          +  Σ_{i<n} cliff 1  +  Σ_{i<n} (meas 1 + cliff 1)
        =  cliff (3n + 2 + popCount)  +  meas n   =  djCost n a.

    The readout term is `meas 1 + cliff 1`, one Clifford per released qubit: `Circ.mzInto` writes
    the record with the measurement itself, so only the `X q` reset remains.

    Composed with `GadgetSpec.R_holds_at_every_env` this yields `Circ.costN? = some (djCost n a)`
    for ALL sizes — a ∀-parametric resource claim, not a measurement at one point.

    Nothing in this proof mentions `BaseCom`, `c_eval`, or a matrix.  That is `SPEC_NORM` rule 4
    made structural. -/
theorem dj_R_holds : ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg) = some ce ∧ dj_R_count ce := by
  refine ⟨_, rfl, ?_⟩
  intro env aenv
  show (CostExpr.eval env aenv _) = _
  -- THREE SEPARATE PASSES, AND THE ORDER IS FORCED.  `FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq` distributes `+` into
  -- components, so it must NOT run until the folds have been rewritten at `Cost` level — that is
  -- why it is not a `@[simp]` lemma.
  simp only [CostExpr.eval]
  simp only [foldl_const_cliff, foldl_guard_cost]
  simp [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, List.length_range, djCost, djN, djA, FormalRV.QParamSpec.Programs.v,
    FormalRV.QParamSpec.Programs.n0, FormalRV.QParamSpec.Oracles.v, FormalRV.QParamSpec.Oracles.n0, GPred.subst, FormalRV.Symbolic.NExpr.subst,
    GPred.eval, nexpr_eval, Nat.sub_zero, Nat.zero_add, popCountBelow_eq_filter_length,
    Cost.mk.injEq]
  omega


#verify_clean FormalRV.Examples.DJ.Spec.dj_loopsLiveSource_holds
#verify_clean FormalRV.Examples.DJ.Spec.djOracle_defines
#verify_clean FormalRV.Examples.DJ.Spec.djOracle_elab_isGround
#verify_clean FormalRV.Examples.DJ.Spec.hBand_elab_isGround
#verify_clean FormalRV.Examples.DJ.Spec.recordBand_elab_isGround
#verify_clean FormalRV.Examples.DJ.Spec.djProg_elab_isGround
#verify_clean FormalRV.Examples.DJ.Spec.dj_loopsLive_holds
#verify_clean FormalRV.Examples.DJ.Spec.hBand_elab_lowers
#verify_clean FormalRV.Examples.DJ.Spec.djOracle_elab_lowers
#verify_clean FormalRV.Examples.DJ.Spec.recordBand_elab_lowers
#verify_clean FormalRV.Examples.DJ.Spec.dj_lowers_holds
#verify_clean FormalRV.Examples.DJ.Spec.costSum_const
#verify_clean FormalRV.Examples.DJ.Spec.foldl_const_cliff
#verify_clean FormalRV.Examples.DJ.Spec.foldl_guard_cost
#verify_clean FormalRV.Examples.DJ.Spec.popCountBelow_eq_filter_length
#verify_clean FormalRV.Examples.DJ.Spec.dj_R_holds

end FormalRV.Examples.DJ.Spec
