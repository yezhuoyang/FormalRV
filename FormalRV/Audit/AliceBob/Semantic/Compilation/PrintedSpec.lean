import FormalRV.Audit.AliceBob.Semantic.Compilation.ArtifactMeetsSpecCT
import FormalRV.Audit.AliceBob.Semantic.Compilation.EndToEnd
import FormalRV.Audit.Gidney2025.Semantic.Compilation.PrintedSpec
import FormalRV.Descent.Passes.DefCongrExt
import FormalRV.QParamSpec.Congr.DefEnvHoldsCongr

/-!
# `AliceBob.qppm` meets its own printed specification, on a machine with located logical errors

This module follows Gidney2025's `Compilation/PrintedSpec`. The artifact's global `noise`
specification (`qppm_noise_def`) and its `spec program:` row (`qppm_tracenorm_def`), read from the
file, are

    noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)
            prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)
            idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)
            frame                      : Φ~ = Φ
            N_L = …        N_T = …        N_I = V        NL_g(…) = …        NT_g(…) = …

    requires  …                                  (the source row's, verbatim)
    assumes   {{ |0⟩_q[0, dim) }}
    ensures   {{ |0⟩ on the discrete-log rail ⊗ |0⟩ on the accumulator rail }}
              within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)
    outcomes  Pr[ ehGoodPair(…) ∧ c[cb, cb + mx) ≠ 0 ]  ≥  1/8 - E - (pL * N_L + pT * N_T + pI *
    N_I)

with `E = Σ rv_i < gradBits . synthEps[gradBits - (rv_i + 1) + 1]` the synthesis error of the
phase-gradient preparation, the only gadget that requests rotation synthesis, and
`pL * N_L + pT * N_T + pI * N_I` the located logical error: two separate terms. The paper's own
source-level approximations are inside the source row and its Assumption 2; they are not counted
in `E`.

`artifact_meets_printed_spec` proves the row, as parsed, for every located realisation of the
artifact (`LocatedGround`) with at most `V` idle locations, under the certified Clifford+T policy
(`NoisyRow`), at every parameter point meeting the parsed `requires`. Its hypotheses beyond the
row's own are those of Gidney2025's theorem: the paper's Assumption 2 on the instance's ideal
masked state (`Assumption2 u`) and the instance's numeric margin `SuccessMargin u`. Admission
comes from the gadget contracts (`EndToEnd`).

There is no trace-preservation hypothesis and no per-point check: the machine's run preserves
trace because the artifact passes the located checker `groundOKB` at every admitted, fitted point
(`artifact_checked`, from `groundOKB_of_admitted_with false .autoOpen`; Assumption 2 is not used
there). `N_I = V` is a free quantity of the `.qppm`, which has no time; the schedule bounds it.

## The artifact's definition table

The row is read in the artifact's own `define` table `abRow_defs`. It is the table `gDefs` of the
source rows followed by the three `define`s `AliceBob.prog` adds, the Toffoli counts
`abToffReduce`, `abToffOnePrime` and `abToffApprox` (`row_defs`, `own_defs_names`). No clause of
the row and no `define` of `gDefs` calls one of the three (`requires_calls`, `row_calls`,
`defs_closed`), so the `requires` and the source row's contract mean the same in both tables
(`requires_printed`, by `DefEnvHoldsCongr.holds_defEnv_congr`, and
`DefCongrExt.semanticAt_defEnv_congr` under `EndToEnd.artifact_meets_row_e2e`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.AliceBob.Compilation

open FormalRV.Audit.Gidney2025
open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.QParamSpec.QParamSpec.DefCongr (DefAgreeOn DefClosedOn holds_defEnv_congr)
open FormalRV.Descent.Passes.DefCongrExt
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctEps_le_depth ctDepthL ctDepthT)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation (gradBound gradLoopR gradBound_ge requests_of_countE
  countS countA count_agree)
open FormalRV.Audit.AliceBob.Semantic.Top (abtrow abtrow_outcomes)
open FormalRV.Audit.AliceBob.Semantic.Success (ab_top_num)

qppm_tracenorm_def abRow from "FormalRV/Audit/AliceBob/AliceBob.qppm" for "program"
qppm_noise_def abNoise from "FormalRV/Audit/AliceBob/AliceBob.qppm"

/-! ## The printed row -/

/-- The artifact's row states the source row's clauses, text for text, and its outcome bound
relaxed by the synthesis budget, then by the located logical-error term. -/
theorem row_clauses :
    abRow.requires = abtrow.requires ∧ abRow.assumes = abtrow.assumes ∧
      abRow.ensures = abtrow.ensures ∧ abRow.qWidth = abtrow.qWidth ∧
      abRow.outcomes = widen SpecText.programLterm (widen gradBound abtrow.outcomes) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The printed trace-norm bound is the gradient preparation's synthesis budget plus twice the
located logical-error term, and the row carries no other error suffix. -/
theorem row_bounds :
    abRow_traceNormError = some (.add gradBound (.mul (.lit 2) SpecText.programLterm)) ∧
      abRow_outcomeError = none :=
  ⟨rfl, rfl⟩

/-! ## The artifact's definition table -/

/-- The `define`s the artifact's table holds after those of the source rows' table. -/
def abOwnDefs : DefEnv := abRow_defs.drop gDefs.length

/-- The artifact's `define` table is the source rows' table followed by this program's own
`define`s. -/
theorem row_defs : abRow_defs = gDefs ++ abOwnDefs := rfl

/-- The program's own `define`s are its three Toffoli counts. -/
theorem own_defs_names :
    abOwnDefs.map (·.1) = ["abToffReduce", "abToffOnePrime", "abToffApprox"] := by
  qppm_kernel_rfl

/-- The names the source rows' table defines. -/
def defNames : List String := gDefs.map (·.1)

/-- The two tables resolve every name of the source rows' table the same way. -/
theorem defs_agree : DefAgreeOn gDefs abRow_defs defNames := by
  rw [row_defs]
  exact defAgreeOn_append_of gDefs abOwnDefs defNames (by qppm_kernel_rfl)

/-- No `define` of the source rows' table calls a name outside it. -/
theorem defs_closed : DefClosedOn gDefs defNames :=
  defClosedOn_ofK gDefs defNames (by qppm_kernel_rfl)

/-- The `requires` calls only names of the source rows' table. -/
theorem requires_calls : ∀ x ∈ DefCongr.SProp'.appsOf abtrow.requires, x ∈ defNames := by
  rw [← spApK_eq]
  exact within_of (by qppm_kernel_rfl)

/-- The row's state assertions and outcomes call only names of the source rows' table. -/
theorem row_calls : ∀ x ∈ rowAppsOf abtrow, x ∈ defNames := by
  rw [← rowApK_eq]
  exact within_of (by qppm_kernel_rfl)

/-- **The printed `requires`, read in the artifact's table, is the source row's `requires` read
in the source rows' table.** -/
theorem requires_printed (fuel : Nat) (c : Ctx) :
    SProp'.holds abRow_defs fuel c abRow.requires ↔ SProp'.holds gDefs fuel c abtrow.requires := by
  rw [row_clauses.1]
  exact (holds_defEnv_congr gDefs abRow_defs defNames defs_agree defs_closed fuel abtrow.requires
    requires_calls c).symm

/-! ## The synthesis requests of the artifact -/

/-- The library outside the phase-gradient preparation requests no synthesis. -/
def quietGadgets : List String :=
  (abArtifact.gadgets.map (·.name)).filter (fun n ↦ n != "gGradientPrep")

/-- No gadget outside the phase-gradient preparation requests a rotation synthesis. -/
theorem quiet_lib : LibRotFree abArtifact.gadgets quietGadgets = true := by
  qppm_kernel_rfl

/-- The program's symbolic budget: the gradient preparation's, under its call. -/
theorem program_budgetR :
    (reqOf abArtifact.gadgets quietGadgets 64 abArtifact.prog).map ReqE.norm =
      some (.call ["g", "gradBase"] [.var "gradBits", .var "gradBase"] gradLoopR) := by
  qppm_kernel_rfl

/-- The program's symbolic request count: one per gradient bit. -/
theorem program_countE :
    (countOf abArtifact.gadgets quietGadgets 64 abArtifact.prog).map CountE.norm =
      some (.call ["g", "gradBase"] [.var "gradBits", .var "gradBase"]
        (.loop "i" (.lit 0) (.var "g") (.lit 1))) := by
  qppm_kernel_rfl

/-- **The instantiated artifact's certified synthesis budget** is at most the certified error
of one request of each depth `g - i`, `i < gradBits`. -/
theorem program_budget (aenv : ArrEnv) (f : Nat) (env : VarEnv) (u : String → Nat)
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    {Gp : List QParamPPMAST}
    (hinst : inst abArtifact.gadgets aenv f env abArtifact.prog = some Gp) :
    budget (ctEps aenv) Gp ≤
      ((List.range (u "gradBits")).map (fun i ↦ ctDepthEps (u "gradBits" - (i + 1) + 1))).sum := by
  refine (budget_of_reqOf (ctEps aenv) quiet_lib ctDepthEps
    (fun q e he ↦ ctEps_le_depth aenv q e he) hinst program_budgetR).trans (le_of_eq ?_)
  have hg := hv "gradBits"
  have hb := hv "gradBase"
  simp only [nexpr_eval] at hg hb
  simp [ReqE.eval, gradLoopR, nexpr_eval, hg]

/-- **The instantiated artifact has `gradBits` synthesis requests.** -/
theorem program_requests (aenv : ArrEnv) (f : Nat) (env : VarEnv) (u : String → Nat)
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    {Gp : List QParamPPMAST}
    (hinst : inst abArtifact.gadgets aenv f env abArtifact.prog = some Gp) :
    countAll Gp = u "gradBits" :=
  requests_of_countE _ _ _ quiet_lib program_countE aenv f env u hv hinst

/-! ## The outcome records are data -/

/-- The success event reads records below the data bound, in the artifact's table. -/
theorem outcomes_on_data (fuel : Nat) (c : Ctx) (u : String → Nat) (D : Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (hx : 1 ≤ u "mx") (hg : 1 ≤ u "gradBits")
    (hdata : u "top" + (u "cb" + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) + u "my") ≤ D) :
    OutcomesOnData abRow_defs fuel c D abtrow.outcomes := by
  refine (outcomesOnData_defEnv_congr gDefs abRow_defs defNames defs_agree defs_closed fuel c D
    abtrow.outcomes (fun x hx ↦ row_calls x (List.mem_append_right _ hx))).mp ?_
  rw [abtrow_outcomes]
  exact Gidney2025.Compilation.outcomes_on_data fuel c u D hu hrb hx hg hdata

/-! ## The printed specification -/

/-- **The printed rate declarations** are the ones the theorem assumes. -/
theorem noise_rates : abNoise.rates = NoiseSurface.paperRates := by decide

/-- **The printed count functions are the gadgets'**: the kernel renders every gadget's counts
and compares them with the noise block's definitions. -/
theorem noise_tables :
    tableOKB .L abArtifact.gadgets abNoise.defs countS countA = true ∧
      tableOKB .T abArtifact.gadgets abNoise.defs countS countA = true := by
  constructor <;> qppm_kernel_rfl

/-- **The printed `N_L`, `N_T` are the program's counts.** -/
theorem noise_program :
    (renderLin .L abArtifact.prog).map Lin.toExpr = .ok abNoise.nL ∧
      (renderLin .T abArtifact.prog).map Lin.toExpr = .ok abNoise.nT ∧
      pOK countS countA abArtifact.prog = true := by
  refine ⟨?_, ?_, ?_⟩ <;> qppm_kernel_rfl

/-- **The printed `N_I` is the idle bound `V`**, a free name of the noise specification. -/
theorem noise_idle : abNoise.nI = .var "V" := rfl

open FormalRV.QParamSpec.QParamSpec.CtxCongr in
/-- The row's clauses and definitions read no name of the noise specification. -/
theorem noise_fresh :
    DefEnvFresh abRow_defs locNames ∧
      FreshOff locNames (stateVarsOf abtrow.assumes) ∧
      FreshOff locNames (stateVarsOf abtrow.ensures) ∧
      FreshOff locNames (outcomesVarsOf abtrow.outcomes) := by
  refine ⟨defEnvFresh_ofK ?_, stateFresh_ofK ?_, stateFresh_ofK ?_, outcomesFresh_ofK ?_⟩ <;>
    qppm_kernel_rfl

/-- **The artifact passes the located checker at every admitted, fitted point.**  From the
pins, the admission of the source program at every parameter point meeting the row's `requires`
(`EndToEnd.source_admitted`) and the layout, with no per-point computation and without
Assumption 2.  With `locatedGround_trace_eq` it makes every located realisation of the artifact
trace preserving. -/
theorem artifact_checked
    (F : Nat) (c : Ctx) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    groundOKB (ctPolicy aenv) abArtifact.gadgets f F' aenv (u "dim") ab mb ma env
      abArtifact.prog = true := by
  -- admission, from the contracts
  have hadm := source_admitted D aenv (topFuel F u) c u hu hr env hv hdata
  -- the pins and the checker
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen abSourceGadgets L :=
    libCompiledW_raw false .autoOpen abSourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hfit' : groundFit (ctPolicy aenv) (printedLib L) f F' aenv ab mb ma env (printed T0) =
      some (sites, r) := by rw [hLp, hTp]; exact hfit
  have h := groundOKB_of_admitted_with false .autoOpen abSourceGadgets L aenv (u "dim") D Bmax
    Rmax ab mb ma env
    abSourceProgram T0 hlib hT0 hD hA hR hM _ hadm f F' sites r hfit' hsites hrec
  rw [hLp, hTp] at h
  exact h

/-- **`AliceBob.qppm` meets its own printed `spec program:` row on a machine with located
logical errors**, as parsed from the file and read in the file's own `define` table, at every
parameter point meeting the parsed `requires`, under the paper's Assumption 2.

The context's `synthEps` table is at least the certified error of a request of each depth
(`ctDepthEps`), its `synthBits` and `tSynth` tables at least the Clifford+T policy's steps of each
depth (`ctDepthL`, `ctDepthT`), and the row is read at a fuel at which the program instantiates.
The machine's data region covers the record register (`recTop ≤ D`).  Whenever the artifact's
footprint fits the machine:

* the ideal program denotes a channel;
* for all rates `pL, pT, pI ≥ 0`, every idle bound `V` and every located realisation `N` of the
  program with at most `V` idle locations on a machine meeting the file's `noise` specification
  (`LocatedGround`), the row holds of `N` in the row's context with `pL`, `pT`, `pI`, the
  program's step counts `N_L`, `N_T` and `N_I = V` bound as the noise specification defines them.

No trace preservation is assumed of `N`: it follows from the model (`artifact_checked`). -/
theorem artifact_meets_printed_spec
    (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hreq : SProp'.holds abRow_defs (topFuel F u) c abRow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst abArtifact.gadgets aenv f₀ env abArtifact.prog = some G₀ ∧
      f₀ ≤ topFuel F u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) abArtifact.gadgets f F' aenv ab mb ma env
      abArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom (u "dim"),
      groundDenote (ctPolicy aenv) abArtifact.gadgets f F' aenv (u "dim") ab mb ma env
        abArtifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N : Square (u "dim") → Square (u "dim")),
      LocatedGround rs (ctPolicy aenv) abArtifact.gadgets f F' aenv (u "dim") ab mb ma env
        abArtifact.prog N V →
      NoisyRow abRow abRow_defs (topFuel F u)
        (withLoc c rs.pL rs.pT rs.pI (SExpr.evalF abNoise.defs (topFuel F u) c abNoise.nL)
          (SExpr.evalF abNoise.defs (topFuel F u) c abNoise.nT) (V : ℂ))
        (u "dim") D (pool ma mb (mb + r)) abRow_traceNormError N := by
  obtain ⟨-, hassm, hens, -, hout⟩ := row_clauses
  have hreq' : SProp'.holds gDefs (topFuel F u) c abtrow.requires :=
    (requires_printed (topFuel F u) c).mp hreq
  -- the pass chain's contract, with the source row read in the artifact's table
  have hE := artifact_meets_row_e2e abtrow abRow_defs (topFuel F u) c (topFuel F u) c u aenv env
    hu hv hreq' D Bmax Rmax ab mb ma hdata hD hA hR hM
    (fun Cs hCs ↦ semanticAt_defEnv_congr gDefs abRow_defs defNames defs_agree defs_closed
      (topFuel F u) c abtrow Cs row_calls
      (source_semantic F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hreq' hA2 hmargin
        D 12 (by omega) (source_admitted D aenv (topFuel F u) c u hu hreq' env hv hdata) Cs hCs))
  refine ⟨hE.1, fun f F' sites r hfit hsites hrec ↦ ?_⟩
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ := hE.2 f F' sites r hfit hsites hrec
  have hok := artifact_checked F c u aenv env hu hv hreq' D Bmax Rmax ab mb ma hdata hD hA hR hM
    f F' sites r hfit hsites hrec
  refine ⟨⟨actual, hden⟩, fun rs hrs V N hN ↦ ?_⟩
  set cN := withLoc c rs.pL rs.pT rs.pI (SExpr.evalF abNoise.defs (topFuel F u) c abNoise.nL)
    (SExpr.evalF abNoise.defs (topFuel F u) c abNoise.nT) (V : ℂ) with hcN
  have hagree := withLoc_agree c rs.pL rs.pT rs.pI
    (SExpr.evalF abNoise.defs (topFuel F u) c abNoise.nL)
    (SExpr.evalF abNoise.defs (topFuel F u) c abNoise.nT) (V : ℂ)
  obtain ⟨lpL, lpT, lpI, lxL, lxT, lxI⟩ := withLoc_lookups c rs.pL rs.pT rs.pI
    (SExpr.evalF abNoise.defs (topFuel F u) c abNoise.nL)
    (SExpr.evalF abNoise.defs (topFuel F u) c abNoise.nT) (V : ℂ)
  obtain ⟨hde, hfa, hfe, hfo⟩ := noise_fresh
  -- the synthesis error is at most the printed `E`, read in the noisy context
  have hvN : ∀ s, s ∉ locNames → cN.lookupVar s = (u s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hu s)
  have hsynN : ∀ k, ctDepthEps k ≤ (cN.lookupArr "synthEps" k).re := fun k ↦ hsyn k
  have hle : ε ≤ (SExpr.evalF abRow_defs (topFuel F u) cN gradBound).re :=
    hε.trans ((program_budget aenv f env u hv hinst).trans
      (gradBound_ge _ _ cN (u "gradBits") (hvN "gradBits" (by decide)) ctDepthEps hsynN))
  -- the located error is at most twice the printed term
  obtain ⟨f₀, G₀, hf₀, hfe₀⟩ := hfuel
  obtain ⟨tL, tT⟩ := noise_tables
  obtain ⟨pL', pT', hpOK⟩ := noise_program
  cases hrL : renderLin .L abArtifact.prog with
  | error e => rw [hrL] at pL'; cases pL'
  | ok lL =>
  cases hrT : renderLin .T abArtifact.prog with
  | error e => rw [hrT] at pT'; cases pT'
  | ok lT =>
  rw [hrL] at pL'; rw [hrT] at pT'
  simp only [Except.map, Except.ok.injEq] at pL' pT'
  have hc := count_agree env aenv c u tb hu hv ht hb hPmA hPm1A hT
  obtain ⟨cNch, -, hclose⟩ := located_lsum_printed hrs hden hN (tableOK_of tL) (tableOK_of tT)
    hrL hrT hpOK hc hwL hwT (topFuel F u) f₀ G₀ hf₀ hfe₀ abRow_defs (topFuel F u) cN _ _ _ lpL
    lpT lpI lxL lxT lxI (by rw [pL']) (by rw [pT']) (by simp)
  -- the outcome window, and the row
  have N0 := ab_top_num _ c u hu hreq'
  have hd := outcomes_on_data (topFuel F u) c u D hu hrb (by have := N0.mx1; omega)
    (by have := N0.g2; omega) (by have := N0.recs; have := N0.recTop; omega)
  have hdN := (outcomesOnData_congr abRow_defs locNames hde (topFuel F u) cN c hagree D _
    hfo).mpr hd
  have hne : NoNe abtrow.outcomes := by
    rw [abtrow_outcomes, t_outcomes]; exact fun h ↦ nomatch h
  have hEt : ε + 2 * (SExpr.evalF abRow_defs (topFuel F u) cN SpecText.programLterm).re ≤
      boundValue abRow_defs (topFuel F u) cN abRow_traceNormError := by
    rw [row_bounds.1]
    have h2 := twice_value abRow_defs (topFuel F u) cN SpecText.programLterm
    simp only [boundValue]
    rw [evalF_add_any, Complex.add_re]
    linarith
  exact locatedRow_ext locNames hde hagree hfa hfe hfo happ cNch hclose
    (fun ρ _ _ _ ↦ locatedGround_trace_eq hrs hN hok ρ) (by omega) hassm hens hout hne hdN hEt
    hle le_rfl

#verify_clean row_clauses
#verify_clean row_bounds
#verify_clean row_defs
#verify_clean own_defs_names
#verify_clean defs_agree
#verify_clean defs_closed
#verify_clean requires_calls
#verify_clean row_calls
#verify_clean requires_printed
#verify_clean noise_rates
#verify_clean noise_idle
#verify_clean artifact_checked
#verify_clean quiet_lib
#verify_clean program_budget
#verify_clean program_requests
#verify_clean outcomes_on_data
#verify_clean noise_tables
#verify_clean noise_program
#verify_clean noise_fresh
#verify_clean artifact_meets_printed_spec

end FormalRV.Audit.AliceBob.Compilation
