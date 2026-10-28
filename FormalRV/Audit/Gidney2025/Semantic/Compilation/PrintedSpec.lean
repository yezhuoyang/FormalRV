import FormalRV.Audit.Gidney2025.Semantic.Compilation.ArtifactMeetsSpecCT
import FormalRV.Audit.Gidney2025.Semantic.Compilation.EndToEnd
import FormalRV.QParamSpecPPM.Surface.TraceNormSurface
import FormalRV.Descent.Passes.Budget.BitReadoutBudget
import FormalRV.Descent.Passes.CliffordT.CliffordTDepth
import FormalRV.QParamSpecPPM.Surface.NoiseSurface
import FormalRV.Descent.Passes.Noise.LocatedAdmit

/-!
# `Gidney2025.qppm` meets its own printed specification, on a machine with located logical errors

The artifact's global `noise` specification (`qppm_noise_def`) and its `spec program:` row
(`qppm_tracenorm_def`), read from the file, are

    noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)
            prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)
            idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)
            frame                      : Φ~ = Φ
            N_L = …        N_T = …        N_I = V        NL_g(…) = …        NT_g(…) = …

    requires  …                                  (the source row's, verbatim)
    assumes   {{ |0⟩_q[0, dim) }}
    ensures   {{ |0⟩ on the discrete-log rail ⊗ |0⟩ on the accumulator rail }}
              within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)
    outcomes  Pr[ ehGoodPair(…) ∧ c[cb, cb + mx) ≠ 0 ]  ≥  1/8 - E - (pL * N_L + pT * N_T + pI * N_I)

with `E = Σ rv_i < gradBits . synthEps[gradBits - (rv_i + 1) + 1]` the synthesis error of the
phase-gradient preparation, the only gadget that requests rotation synthesis, and
`pL * N_L + pT * N_T + pI * N_I` the located logical error: two separate terms.  The paper's own
source-level approximations are inside the source row (`TopRow4`) and its Assumption 2; they are
not counted in `E`.

`artifact_meets_printed_spec` proves the row, as parsed, for every located realisation of the
artifact (`LocatedGround`, `LocatedNoise.lean`) with at most `V` idle locations, under the
certified Clifford+T policy (`NoisyRow`), at every parameter point meeting the parsed
`requires`. Its hypotheses beyond the row's own are
the paper's Assumption 2 on the instance's ideal masked state (`Assumption2 u`,
  `Composition/TopAssumption2`: the paper does not prove it, nor does this audit) and the
  instance's numeric margin `SuccessMargin u` (the readout gap of theorem T7 is proved from the
  `requires`, `Composition/TopReadoutGap.readoutGap_of_top`, and is no hypothesis).
Admission comes from the gadget contracts (`EndToEnd`).

There is no trace-preservation hypothesis and no per-point check: the machine's run preserves
trace because the artifact passes the located checker `groundOKB` at every admitted, fitted point
(`artifact_checked`, from `groundOKB_of_admitted_with false .autoOpen`; Assumption 2 is not used
there).  `N_I = V` is a free quantity of the `.qppm`, which has no time; the schedule bounds it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025.Compilation

open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctEps_le_depth ctDepthL ctDepthT)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed

qppm_tracenorm_def g25Row from "FormalRV/Audit/Gidney2025/Gidney2025.qppm" for "program"
qppm_noise_def g25Noise from "FormalRV/Audit/Gidney2025/Gidney2025.qppm"

/-! ## The printed row -/

/-- The printed synthesis budget: one request per phase-gradient bit, of depth `g - i`. -/
abbrev gradBound : SExpr :=
  .sum "rv_i" (.var "gradBits")
    (.idx "synthEps" (.add (.sub (.var "gradBits") (.add (.var "rv_i") (.lit 1))) (.lit 1)))

/-- The artifact's row states the source row's clauses, text for text, and its outcome bound
relaxed by the synthesis budget, then by the located logical-error term. -/
theorem row_clauses :
    g25Row.requires = trow.requires ∧ g25Row.assumes = trow.assumes ∧
      g25Row.ensures = trow.ensures ∧ g25Row.qWidth = trow.qWidth ∧
      g25Row.outcomes = widen SpecText.programLterm (widen gradBound trow.outcomes) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- …against the source's `define` table. -/
theorem row_defs : g25Row_defs = gDefs := rfl

/-- The printed trace-norm bound is the gradient preparation's synthesis budget plus twice the
located logical-error term, and the row carries no other error suffix. -/
theorem row_bounds :
    g25Row_traceNormError = some (.add gradBound (.mul (.lit 2) SpecText.programLterm)) ∧
      g25Row_outcomeError = none :=
  ⟨rfl, rfl⟩

/-! ## The synthesis requests of the artifact -/

/-- The library outside the phase-gradient preparation requests no synthesis. -/
def quietGadgets : List String :=
  (g25Artifact.gadgets.map (·.name)).filter (fun n ↦ n != "gGradientPrep")

theorem quiet_lib : LibRotFree g25Artifact.gadgets quietGadgets = true := by
  qppm_kernel_rfl

/-- The phase-gradient preparation's requests: one per bit, of depth `g - (i + 1) + 1`. -/
def gradLoopR : ReqE :=
  .loop "i" (.lit 0) (.var "g")
    (.req (.add (.sub (.var "g") (.add (.var "i") (.lit 1))) (.lit 1)))

/-- The program's symbolic budget: the gradient preparation's, under its call. -/
theorem program_budgetR :
    (reqOf g25Artifact.gadgets quietGadgets 64 g25Artifact.prog).map ReqE.norm =
      some (.call ["g", "gradBase"] [.var "gradBits", .var "gradBase"] gradLoopR) := by
  qppm_kernel_rfl

/-- The program's symbolic request count: one per gradient bit. -/
theorem program_countE :
    (countOf g25Artifact.gadgets quietGadgets 64 g25Artifact.prog).map CountE.norm =
      some (.call ["g", "gradBase"] [.var "gradBits", .var "gradBase"]
        (.loop "i" (.lit 0) (.var "g") (.lit 1))) := by
  qppm_kernel_rfl

theorem gradLoopR_eval (w : Nat → ℝ) (ae : ArrEnv) (env : VarEnv) (g gb : Nat) :
    ReqE.eval w ae (.call ["g", "gradBase"] [.lit g, .lit gb] gradLoopR) env =
      ((List.range g).map (fun i ↦ w (g - (i + 1) + 1))).sum := by
  simp [ReqE.eval, gradLoopR, nexpr_eval]

/-- **The instantiated artifact's certified synthesis budget** is at most the certified error
of one request of each depth `g - i`, `i < gradBits`. -/
theorem program_budget (aenv : ArrEnv) (f : Nat) (env : VarEnv) (u : String → Nat)
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    {Gp : List QParamPPMAST} (hinst : inst g25Artifact.gadgets aenv f env g25Artifact.prog = some Gp) :
    budget (ctEps aenv) Gp ≤
      ((List.range (u "gradBits")).map (fun i ↦ ctDepthEps (u "gradBits" - (i + 1) + 1))).sum := by
  refine (budget_of_reqOf (ctEps aenv) quiet_lib ctDepthEps
    (fun q e he ↦ ctEps_le_depth aenv q e he) hinst program_budgetR).trans (le_of_eq ?_)
  have hg := hv "gradBits"
  have hb := hv "gradBase"
  simp only [nexpr_eval] at hg hb
  simp [ReqE.eval, gradLoopR, nexpr_eval, hg]

/-- **An artifact whose library outside the gradient preparation requests no synthesis and
whose program counts one request per gradient bit has `gradBits` synthesis requests**, once
instantiated. -/
theorem requests_of_countE (G : PPMGadgetEnv) (S : List String) (prog : QParamPPMAST)
    (hq : LibRotFree G S = true)
    (hc : (countOf G S 64 prog).map CountE.norm =
      some (.call ["g", "gradBase"] [.var "gradBits", .var "gradBase"]
        (.loop "i" (.lit 0) (.var "g") (.lit 1))))
    (aenv : ArrEnv) (f : Nat) (env : VarEnv) (u : String → Nat)
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    {Gp : List QParamPPMAST} (hinst : inst G aenv f env prog = some Gp) :
    countAll Gp = u "gradBits" := by
  rw [countAll_of_countOf hq hinst hc]
  have hg := hv "gradBits"
  simp only [nexpr_eval] at hg
  simp [CountE.eval, nexpr_eval, hg]

/-- **The instantiated artifact has `gradBits` synthesis requests.** -/
theorem program_requests (aenv : ArrEnv) (f : Nat) (env : VarEnv) (u : String → Nat)
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    {Gp : List QParamPPMAST} (hinst : inst g25Artifact.gadgets aenv f env g25Artifact.prog = some Gp) :
    countAll Gp = u "gradBits" :=
  requests_of_countE _ _ _ quiet_lib program_countE aenv f env u hv hinst

/-- The certified per-depth errors are at most the printed `E`, when the context's `synthEps`
table dominates them. -/
theorem gradBound_ge (de : DefEnv) (fuel : Nat) (c : Ctx) (g : Nat)
    (hg : c.lookupVar "gradBits" = (g : ℂ))
    (w : Nat → ℝ) (hsyn : ∀ k, w k ≤ (c.lookupArr "synthEps" k).re) :
    ((List.range g).map (fun i ↦ w (g - (i + 1) + 1))).sum ≤
      (SExpr.evalF de fuel c gradBound).re := by
  refine evalF_sum_re_ge _ _ _ _ _ _ g _
    (by rw [evalF_var_any, hg]; exact FormalRV.QParamSpec.BasisRail.toN_cast g) ?_
  intro i _
  set ci := c.withVar "rv_i" ((i : ℕ) : ℂ)
  have hi : ci.lookupVar "rv_i" = ((i : ℕ) : ℂ) := by simp [ci, lookupVar_withVar]
  have hgi : ci.lookupVar "gradBits" = (g : ℂ) := by
    simp only [ci, lookupVar_withVar]
    rw [if_neg (by decide), hg]
  have hi1 : SExpr.evalF de fuel ci (.add (.var "rv_i") (.lit 1)) = ((i + 1 : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hi]) (by rw [evalF_lit_any])
  have hidx : SExpr.evalF de fuel ci
      (.add (.sub (.var "gradBits") (.add (.var "rv_i") (.lit 1))) (.lit 1)) =
        ((g - (i + 1) + 1 : ℕ) : ℂ) := by
    by_cases hle : i + 1 ≤ g
    · exact evalF_add_nat _ _ _ _ _ _ _
        (evalF_sub_nat _ _ _ _ _ _ _ hle (by rw [evalF_var_any, hgi]) hi1)
        (by rw [evalF_lit_any])
    · exfalso; omega
  rw [evalF_idx_any, hidx, FormalRV.QParamSpec.BasisRail.toN_cast, lookupArr_withVar]
  exact hsyn _

/-! ## The outcome records are data -/

/-- The success event reads records below the data bound. -/
theorem outcomes_on_data (fuel : Nat) (c : Ctx) (u : String → Nat) (D : Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (hx : 1 ≤ u "mx") (hg : 1 ≤ u "gradBits")
    (hdata : u "top" + (u "cb" + u "mx" + (u "mx" - 1) * (u "gradBits" - 1) + u "my") ≤ D) :
    OutcomesOnData gDefs fuel c D trow.outcomes := by
  rw [t_outcomes]
  show c.recBase + eventWidth gDefs fuel c tPred ≤ D
  rw [t_source_event_width fuel c u hu hx hg, hrb]
  exact hdata

/-! ## The printed specification -/

/-- The context names the program's count expressions agree on: every name but `dim`. -/
def countS : List String := ["dim"]

/-- The tables the count expressions read. -/
def countA : List String := ["Tanf", "Tbar", "Pmod", "Pm1"]

/-- **The printed rate declarations** are the ones the theorem assumes. -/
theorem noise_rates : g25Noise.rates = NoiseSurface.paperRates := by decide

/-- **The printed count functions are the gadgets'**: the kernel renders every gadget's counts
and compares them with the noise block's definitions. -/
theorem noise_tables :
    tableOKB .L g25Artifact.gadgets g25Noise.defs countS countA = true ∧
      tableOKB .T g25Artifact.gadgets g25Noise.defs countS countA = true := by
  constructor <;> qppm_kernel_rfl

/-- **The printed `N_L`, `N_T` are the program's counts.** -/
theorem noise_program :
    (renderLin .L g25Artifact.prog).map Lin.toExpr = .ok g25Noise.nL ∧
      (renderLin .T g25Artifact.prog).map Lin.toExpr = .ok g25Noise.nT ∧
      pOK countS countA g25Artifact.prog = true := by
  refine ⟨?_, ?_, ?_⟩ <;> qppm_kernel_rfl

/-- **The printed `N_I` is the idle bound `V`**, a free name of the noise specification. -/
theorem noise_idle : g25Noise.nI = .var "V" := rfl

open FormalRV.QParamSpec.QParamSpec.CtxCongr in
/-- The row's clauses and definitions read no name of the noise specification. -/
theorem noise_fresh :
    DefEnvFresh g25Row_defs locNames ∧
      FreshOff locNames (stateVarsOf trow.assumes) ∧
      FreshOff locNames (stateVarsOf trow.ensures) ∧
      FreshOff locNames (outcomesVarsOf trow.outcomes) := by
  refine ⟨defEnvFresh_ofK ?_, stateFresh_ofK ?_, stateFresh_ofK ?_, outcomesFresh_ofK ?_⟩ <;>
    qppm_kernel_rfl

/-- The context the program's counts are read in agrees with the program's environment. -/
theorem count_agree (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (u : String → Nat) (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb)) :
    AgreeOff countS countA env aenv c := by
  refine ⟨fun s _ ↦ by rw [hu s, hv s], fun nm hn j ↦ ?_⟩
  simp only [countA, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · rw [ht]; rfl
  · rw [hb]; simp [nexpr_eval, hT]
  · rw [hPmA]; rfl
  · rw [hPm1A]; rfl

/-- **The artifact passes the located checker at every admitted, fitted point.**  From the
pins, the admission of the source program at every parameter point meeting the row's `requires`
(`Admission.main_admitCall_of_requires`) and the layout, with no per-point computation and without
Assumption 2.  With `locatedGround_trace_eq` it makes every located realisation of the artifact
trace preserving. -/
theorem artifact_checked
    (F : Nat) (c : Ctx) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hr : SProp'.holds gDefs (topFuel F u) c trow.requires)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    groundOKB (ctPolicy aenv) g25Artifact.gadgets f F' aenv (u "dim") ab mb ma env
      g25Artifact.prog = true := by
  -- admission, from the contracts
  have hadm := Admission.main_admitCall_of_requires D aenv (topFuel F u) c u hu hr env hv hdata
  -- the pins and the checker
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hg := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .autoOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .autoOpen g25SourceGadgets L :=
    libCompiledW_raw false .autoOpen g25SourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hfit' : groundFit (ctPolicy aenv) (printedLib L) f F' aenv ab mb ma env (printed T0) =
      some (sites, r) := by rw [hLp, hTp]; exact hfit
  have h := groundOKB_of_admitted_with false .autoOpen g25SourceGadgets L aenv (u "dim") D Bmax
    Rmax ab mb ma env
    g25SourceProgram T0 hlib hT0 hD hA hR hM _ hadm f F' sites r hfit' hsites hrec
  rw [hLp, hTp] at h
  exact h

/-- The value of the printed `2 * L`. -/
theorem twice_value (de : DefEnv) (F : Nat) (c : Ctx) (x : SExpr) :
    (SExpr.evalF de F c (.mul (.lit 2) x)).re = 2 * (SExpr.evalF de F c x).re := by
  simp [SExpr.evalF]

/-- **`Gidney2025.qppm` meets its own printed `spec program:` row on a machine with
located logical errors**, as parsed from the file, at every parameter point meeting the parsed
`requires`, under the paper's Assumption 2.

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
    (hreq : SProp'.holds g25Row_defs (topFuel F u) c g25Row.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst g25Artifact.gadgets aenv f₀ env g25Artifact.prog = some G₀ ∧
      f₀ ≤ topFuel F u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) g25Artifact.gadgets f F' aenv ab mb ma env
      g25Artifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom (u "dim"),
      groundDenote (ctPolicy aenv) g25Artifact.gadgets f F' aenv (u "dim") ab mb ma env
        g25Artifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N : Square (u "dim") → Square (u "dim")),
      LocatedGround rs (ctPolicy aenv) g25Artifact.gadgets f F' aenv (u "dim") ab mb ma env
        g25Artifact.prog N V →
      NoisyRow g25Row g25Row_defs (topFuel F u)
        (withLoc c rs.pL rs.pT rs.pI (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nL)
          (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nT) (V : ℂ))
        (u "dim") D (pool ma mb (mb + r)) g25Row_traceNormError N := by
  obtain ⟨hreqs, hassm, hens, -, hout⟩ := row_clauses
  rw [hreqs, row_defs] at hreq
  have hE := artifact_meets_spec_e2e F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hreq hA2
    hmargin D Bmax Rmax ab mb ma hdata hD hA hR hM
  refine ⟨hE.1, fun f F' sites r hfit hsites hrec ↦ ?_⟩
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ := hE.2 f F' sites r hfit hsites hrec
  have hok := artifact_checked F c u aenv env hu hv hreq D Bmax Rmax ab mb ma hdata hD hA hR hM
    f F' sites r hfit hsites hrec
  refine ⟨⟨actual, hden⟩, fun rs hrs V N hN ↦ ?_⟩
  set cN := withLoc c rs.pL rs.pT rs.pI (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nL)
    (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nT) (V : ℂ) with hcN
  have hagree := withLoc_agree c rs.pL rs.pT rs.pI
    (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nL)
    (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nT) (V : ℂ)
  obtain ⟨lpL, lpT, lpI, lxL, lxT, lxI⟩ := withLoc_lookups c rs.pL rs.pT rs.pI
    (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nL)
    (SExpr.evalF g25Noise.defs (topFuel F u) c g25Noise.nT) (V : ℂ)
  obtain ⟨hde, hfa, hfe, hfo⟩ := noise_fresh
  -- the synthesis error is at most the printed `E`, read in the noisy context
  have hvN : ∀ s, s ∉ locNames → cN.lookupVar s = (u s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hu s)
  have hsynN : ∀ k, ctDepthEps k ≤ (cN.lookupArr "synthEps" k).re := fun k ↦ hsyn k
  have hle : ε ≤ (SExpr.evalF g25Row_defs (topFuel F u) cN gradBound).re :=
    hε.trans ((program_budget aenv f env u hv hinst).trans
      (gradBound_ge _ _ cN (u "gradBits") (hvN "gradBits" (by decide)) ctDepthEps hsynN))
  -- the located error is at most twice the printed term
  obtain ⟨f₀, G₀, hf₀, hfe₀⟩ := hfuel
  obtain ⟨tL, tT⟩ := noise_tables
  obtain ⟨pL', pT', hpOK⟩ := noise_program
  cases hrL : renderLin .L g25Artifact.prog with
  | error e => rw [hrL] at pL'; cases pL'
  | ok lL =>
  cases hrT : renderLin .T g25Artifact.prog with
  | error e => rw [hrT] at pT'; cases pT'
  | ok lT =>
  rw [hrL] at pL'; rw [hrT] at pT'
  simp only [Except.map, Except.ok.injEq] at pL' pT'
  have hc := count_agree env aenv c u tb hu hv ht hb hPmA hPm1A hT
  obtain ⟨cNch, -, hclose⟩ := located_lsum_printed hrs hden hN (tableOK_of tL) (tableOK_of tT)
    hrL hrT hpOK hc hwL hwT (topFuel F u) f₀ G₀ hf₀ hfe₀ g25Row_defs (topFuel F u) cN _ _ _ lpL
    lpT lpI lxL lxT lxI (by rw [pL']) (by rw [pT']) (by simp)
  -- the outcome window, and the row
  have N0 := top_num _ c u hu hreq
  have hd := outcomes_on_data (topFuel F u) c u D hu hrb (by have := N0.mx1; omega)
    (by have := N0.g2; omega) (by have := N0.recs; have := N0.recTop; omega)
  have hdN := (outcomesOnData_congr g25Row_defs locNames hde (topFuel F u) cN c hagree D _
    hfo).mpr (by rw [row_defs]; exact hd)
  have hne : NoNe trow.outcomes := by rw [t_outcomes]; exact fun h ↦ nomatch h
  have hEt : ε + 2 * (SExpr.evalF g25Row_defs (topFuel F u) cN SpecText.programLterm).re ≤
      boundValue g25Row_defs (topFuel F u) cN g25Row_traceNormError := by
    rw [row_bounds.1]
    have h2 := twice_value g25Row_defs (topFuel F u) cN SpecText.programLterm
    simp only [boundValue]
    rw [evalF_add_any, Complex.add_re]
    linarith
  exact locatedRow_ext locNames hde hagree hfa hfe hfo happ cNch hclose
    (fun ρ _ _ _ ↦ locatedGround_trace_eq hrs hN hok ρ) (by omega) hassm hens hout hne hdN hEt
    hle le_rfl

#verify_clean row_clauses
#verify_clean row_bounds
#verify_clean noise_rates
#verify_clean noise_idle
#verify_clean artifact_checked
#verify_clean quiet_lib
#verify_clean program_budget
#verify_clean program_requests
#verify_clean gradBound_ge
#verify_clean outcomes_on_data
#verify_clean noise_tables
#verify_clean noise_program
#verify_clean noise_fresh
#verify_clean artifact_meets_printed_spec

end FormalRV.Audit.Gidney2025.Compilation
