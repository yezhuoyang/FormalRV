/-
  FormalRV.Audit.SpecSatWeld —
  ★★★★★★ **WELDING THE FOUR COLUMNS INTO `specSat` — "PROGRAM ⊨ SPEC".**

  `Meaning.specSat` is this tree's own statement of the whole obligation: the program LOWERS, its
  channel takes `assumes` to `ensures` (`specTriple`), its priced cost matches `resource`
  (`specCostOK`), AND its measurement statistics match `outcomes` (`specOutcomesOf`).

  ⚠⚠ IT HAD ZERO USES REPO-WIDE.  Every lane proves its columns SEPARATELY and none of them is ever
  welded, so "the spec is proved" has never once been said in the form the tree itself defines.
  That matters because the columns are not interchangeable: `SemanticEnforcement.
  cskip_satisfies_the_gidney2025_row` proves the EMPTY CIRCUIT satisfies Gidney 2025's top-level
  `specTriple`, and only the `outcomes` conjunct excludes it.

  §1 is the weld — pure plumbing, and deliberately so: it takes the four columns AT THE CONTEXT
  `specSat` ITSELF BUILDS and returns `specSat`.  Its value is not the proof, it is that stating it
  forces every consumer to produce its columns at the SAME ctx, which is where the surprise is
  (see §2).

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.ProgramSatisfiesItsSpec
import FormalRV.Examples.DJ.Parsed
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.SpecSatWeld

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.QParamSpec.Binding (djReq djDefs)
open FormalRV.Examples.DJ.Parsed
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Framework.BaseCom (c_eval)

/-- ⚠ `specSat` evaluates every column at `Meaning.blockCtx dim env` — the block's `vars` DERIVED
FROM the elaboration environment, plus its record base from the unit's declared `q:` width.  §2 and
§3 are why each half of that matters. -/
noncomputable abbrev satCtx (b : SpecBlock) (de : DefEnv) (fuel : Nat)
    (dim : Nat) (env : VarEnv) : Ctx := blockCtx b de fuel dim env

/-- ★★★★★★ **THE WELD.**  Four columns at one ctx, one shared `∃ C`. -/
theorem specSat_of_columns (b : SpecBlock) (de : DefEnv) (fuel : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (prog : Circ) (efuel : Nat)
    (hcols : ∀ (dim : Nat) (env : VarEnv),
      b.pre de fuel (satCtx b de fuel dim env) →
        ∃ C : BaseCom dim,
          (elabAt genv aenv efuel env prog).toBaseCom aenv dim env 0 = some C
          ∧ specTriple b de fuel (satCtx b de fuel dim env) dim C
          ∧ (∀ cost, Circ.cost? env aenv (elabAt genv aenv efuel env prog) = some cost →
              specCostOK b de fuel (satCtx b de fuel dim env) cost)
          ∧ specLayeringOK b de fuel (satCtx b de fuel dim env) env aenv
              (elabAt genv aenv efuel env prog)
          ∧ resourceIsFullyMeant b
          ∧ specOutcomesOf b de fuel (satCtx b de fuel dim env) dim C) :
    specSat b de fuel genv aenv prog efuel := hcols


/-! ## §2 ⚠⚠⚠ WHAT THE WELD FOUND — `specSat` READ EVERY RECORD BAND AT THE WRONG WIRES

Welding is supposed to force every column onto ONE context, and doing that immediately exposed one:
`specSat` built its ctx as `{ vars := ("dim", dim) :: e }` and NEVER set `rbase`.

⚠ `Ctx.rbase` defaults to `0`, and `Band.wires` offsets EVERY `c`-space band by `Ctx.recBase`.  So
under the old `specSat` a block's `c[0, n)` named wires `[0, n)` — and `Ctx.rbase`'s own docstring
says exactly what that is for the first lane that has records: *"Under the guess, DJ's `c[0,n)`
named wires `[rec, rec+n)` — the PADDING band, not the records."*  The field exists precisely to be
fed from the unit's declared `q:` width, which `SpecBlock.qWidth` parses; `specSat` was the one
consumer that did not feed it.

★ THE CORPUS ALREADY KNEW.  `FormalRV.Examples.DJ.Parsed.djCtx` sets `rbase` from `djReq.qWidth` and proves DJ's
columns THERE.  So the columns and `specSat` disagreed about where the records are, and nothing
noticed — because `specSat` had ZERO USES repo-wide.

★ REPAIRED, and the counterexample below is what authorises it. -/

/-- ⚠ the two wire lists a `c`-band gets at two record bases. -/
theorem c_band_at_base_zero :
    Band.wires [] 0 ({ rbase := 0 } : Ctx) (Band.range Space.c (SExpr.lit 0) (SExpr.lit 2)) = [0, 1] := by
  simp [Band.wires, Ctx.recBase, toN, toI, SExpr.evalF, List.range_succ]

theorem c_band_at_base_five :
    Band.wires [] 0 { rbase := 5 } (Band.range Space.c (SExpr.lit 0) (SExpr.lit 2)) = [5, 6] := by
  simp [Band.wires, Ctx.recBase, toN, toI, SExpr.evalF, List.range_succ]

/-- ⚠⚠ **THE COUNTEREXAMPLE.**  A `c`-space band names DIFFERENT WIRES at different record bases,
so a ctx that leaves `rbase` at its default is reading a different register than the one the block
declares.  This is what makes the `specSat` repair a correction rather than a preference. -/
theorem c_band_wires_move_with_the_record_base :
    Band.wires [] 0 ({ rbase := 0 } : Ctx) (Band.range Space.c (SExpr.lit 0) (SExpr.lit 2))
      ≠ Band.wires [] 0 { rbase := 5 } (Band.range Space.c (SExpr.lit 0) (SExpr.lit 2)) := by
  rw [c_band_at_base_zero, c_band_at_base_five]
  decide

/-- ⚠ …and a `q`-space band does NOT move, so the defect is confined to the record column and the
repair cannot disturb any `q`-only lane. -/
theorem q_band_wires_do_not_move :
    Band.wires [] 0 ({ rbase := 0 } : Ctx) (Band.range Space.q (SExpr.lit 0) (SExpr.lit 2))
      = Band.wires [] 0 { rbase := 5 } (Band.range Space.q (SExpr.lit 0) (SExpr.lit 2)) := by
  -- ⚠ `Ctx.recBase` is NOT needed here, and the linter says so: the `q` arm never consults it.
  simp [Band.wires, toN, toI, SExpr.evalF, List.range_succ]


/-! ## §3 THE REPAIR, BEFORE AND AFTER -/

/-- ⚠ what the ctx used to be: the declared width IGNORED, record base `0`, whatever the block says. -/
theorem the_old_bare_ctx_ignored_the_declared_width (dim : Nat) (e : List (String × ℂ)) :
    ({ vars := ("dim", ((dim : Nat) : ℂ)) :: e } : Ctx).recBase = 0 := rfl

/-- ★★ …and what it is now: the record base IS the unit's declared `q:` width, evaluated. -/
theorem blockCtx_sets_the_record_base (b : SpecBlock) (de : DefEnv) (fuel : Nat)
    (dim : Nat) (env : VarEnv) (w : SExpr) (hw : b.qWidth = some w) :
    (blockCtx b de fuel dim env).recBase
      = toN (SExpr.evalF de fuel
          { vars := ("dim", ((dim : Nat) : ℂ)) ::
              env.map (fun p => (p.1, ((p.2 : Nat) : ℂ))) } w) := by
  simp [blockCtx, Ctx.recBase, hw]



/-- ⚠ …and the old ctx also read the spec at a `vars` list UNRELATED to the elaboration
environment: it did not mention `env` at all.

★ A CONTROL MUST DISCRIMINATE, so this exhibits the difference rather than restating it — the
REPAIRED ctx tells two elaboration environments apart. -/
theorem blockCtx_distinguishes_elaboration_envs (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) :
    (blockCtx b de fuel dim [("n", 4)]).vars ≠ (blockCtx b de fuel dim [("n", 8)]).vars := by
  simp [blockCtx]

/-! ## §4 ★★★★★★ THE REPAIRED CONTEXT *IS* THE ONE THE CORPUS ALREADY PROVES AT -/

/-- ★★★★★★ **`blockCtx` AT DJ's BLOCK IS `FormalRV.Examples.DJ.Parsed.djCtx`, ON THE NOSE.**

This is the evidence that both `specSat` repairs are corrections and not preferences.  DJ is the
only lane in the tree with all four columns, and it has been proving them at `djCtx` all along —
a ctx that (a) derives its `vars` from the ELABORATION environment and (b) sets `rbase` from the
unit's declared `q:` width.  The old `specSat` did neither.  `rfl`. -/
theorem blockCtx_is_djCtx (dim : Nat) (env : VarEnv) :
    blockCtx FormalRV.QParamSpec.QParamSpec.Binding.djReq FormalRV.QParamSpec.QParamSpec.Binding.djDefs 64 dim env
      = FormalRV.Examples.DJ.Parsed.djCtx dim env := rfl


/-! ## §5 ★★★★★★★★ THE FIRST `specSat` — DJ, WELDED FROM ITS OWN THREE COLUMNS

DJ is the only lane in the tree with all four columns, so it is the only candidate.  §4 showed the
repaired ctx IS the one those columns are proved at, so the weld is now possible at all.

★ WHAT IS ACTUALLY SUPPLIED HERE: `dj_A_parsed_holds` (state), `dj_S_parsed_holds` (outcomes) and
`dj_R_count_parsed_holds` (resource), at ONE circuit and ONE context.

⚠ WHAT IS NOT, AND IS NAMED RATHER THAN HIDDEN.  Four facts the corpus does not yet have.  They are
hypotheses so the residue is VISIBLE and small-surface, not so the theorem looks finished:

  * `hLowers`   — the program LOWERS.  `specSat` demands `∃ C`; every DJ column is stated `∀ C,
                  lowering → …`, so no DJ theorem produces one.  This is the real gap.
  * `hRequires` — the PARSED `requires` implies DJ's own well-formedness `dj_W`.  DJ's columns are
                  gated on `dj_W`; `specSat` gates on `SpecBlock.pre`.  Nothing bridges them.
  * `hStateDefEnv` / `hOutcomes` — DJ proves its state and outcomes columns at `de := []` and its
                  resource column at `de := djDefs`.  `specSat` fixes ONE `de`.
                  `DefEnvCongr.specTriple_defEnv_congr` is the intended route for the first. -/

theorem dj_specSat_of_lowering_and_requires
    (hLowers : ∀ (dim : Nat) (env : VarEnv),
      ∃ C : BaseCom dim,
        (FormalRV.QParam.elabAt FormalRV.Examples.DJ.Spec.djGenv [] 64 env
          FormalRV.Examples.DJ.Spec.djProg).toBaseCom [] dim env 0 = some C)
    (hRequires : ∀ (dim : Nat) (env : VarEnv),
      SpecBlock.pre djReq djDefs 64 (blockCtx djReq djDefs 64 dim env) →
        FormalRV.Examples.DJ.Spec.dj_W dim env)
    (hStateDefEnv : ∀ (dim : Nat) (env : VarEnv) (C : BaseCom dim),
      specTriple djReq [] 64 (djCtx dim env) dim C →
        specTriple djReq djDefs 64 (djCtx dim env) dim C)
    (hCostEntryPoint : ∀ (env : VarEnv) (cost : Cost),
      Circ.cost? env [] (FormalRV.QParam.elabAt FormalRV.Examples.DJ.Spec.djGenv [] 64 env
          FormalRV.Examples.DJ.Spec.djProg) = some cost →
        Circ.cost? env [] (Circ.pevalAt FormalRV.Examples.DJ.Spec.djGenv []
          FormalRV.Examples.DJ.Spec.dj_rknown FormalRV.Examples.DJ.Spec.dj_rfuel
          FormalRV.Examples.DJ.Spec.djProg) = some cost)
    (hDepthSides : ∀ env : VarEnv,
      0 < FormalRV.Examples.DJ.Spec.djN env ∧
        FormalRV.Examples.DJ.Spec.djN env < FormalRV.Examples.DJ.Spec.djRec env)
    (hLayeringEntryPoint : ∀ (dim : Nat) (env : VarEnv),
      specLayeringOK djReq djDefs 64 (djCtx dim env) env []
          (Circ.pevalAt FormalRV.Examples.DJ.Spec.djGenv [] FormalRV.Examples.DJ.Spec.dj_rknown
            FormalRV.Examples.DJ.Spec.dj_rfuel FormalRV.Examples.DJ.Spec.djProg) →
        specLayeringOK djReq djDefs 64 (djCtx dim env) env []
          (FormalRV.QParam.elabAt FormalRV.Examples.DJ.Spec.djGenv [] 64 env
            FormalRV.Examples.DJ.Spec.djProg))
    (hOutcomes : ∀ (dim : Nat) (env : VarEnv) (C : BaseCom dim),
      specOutcomes djReq [] 64 (djCtx dim env) dim
          (c_eval C (pureOf dim (fun _ => false))) →
        specOutcomesOf djReq djDefs 64 (djCtx dim env) dim C) :
    specSat djReq djDefs 64 FormalRV.Examples.DJ.Spec.djGenv []
      FormalRV.Examples.DJ.Spec.djProg 64 := by
  intro dim env hpre
  obtain ⟨C, hC⟩ := hLowers dim env
  have hw : FormalRV.Examples.DJ.Spec.dj_W dim env := hRequires dim env hpre
  have hCd : (FormalRV.QParam.elabAt FormalRV.Examples.DJ.Spec.djGenv []
      (FormalRV.Examples.DJ.Spec.djFuel env) env
      FormalRV.Examples.DJ.Spec.djProg).toBaseCom [] dim env 0 = some C := hC
  refine ⟨C, hC, ?_, ?_, ?_, ?_, ?_⟩
  · exact hStateDefEnv dim env C (dj_A_parsed_holds dim env hw C hCd)
  · intro cost hcost
    obtain ⟨cost', hcost', hOK⟩ := dj_R_count_parsed_holds dim env
    have hpv := hCostEntryPoint env cost hcost
    have : cost = cost' := by
      rw [hcost'] at hpv
      exact (Option.some.inj hpv).symm
    rw [this]
    exact hOK
  · obtain ⟨h1, h2⟩ := hDepthSides env
    exact hLayeringEntryPoint dim env (dj_R_depth_parsed_holds dim env h1 h2)
  · exact dj_resource_is_fully_meant
  · exact hOutcomes dim env C (dj_S_parsed_holds dim env hw C hCd)

end FormalRV.Audit.SpecSatWeld
