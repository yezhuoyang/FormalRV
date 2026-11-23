import FormalRV.Audit.AliceBob.Semantic.Compilation.CatEndToEnd
import FormalRV.Audit.AliceBob.Semantic.Compilation.PrintedSpec

/-!
# `AliceBobCat.qppm` meets its own printed specification, on a machine with located logical errors

This module is `Compilation/PrintedSpec` for the cat-form stage. The `spec program:` row and the
`define` table printed in `AliceBobCat.qppm` are those of `AliceBob.qppm` (`cat_row`,
`cat_row_defs`, `cat_row_traceNormError`), and so are the `noise` block's rates, idle bound and
`faults`, `success` and `shots` lines (`cat_noise_lines`); the block's count functions differ,
because the AND form lays other templates (each Toffoli an AND through one `|CCZ>` and three
`|Y+>`, the six-quarter `CX` pairs, the `X`-coupled quarters).

* `cat_noise_tables`, `cat_noise_program`: the printed count functions are the gadgets' counts as
  the located-noise chain renders them (`tableOKB`), and the printed `N_L`, `N_T` are the program's
  (`renderLin`), by kernel reduction: the chain counts the AND form's templates as the OCaml compiler
  prints them.
* `cat_quiet_lib`, `cat_program_budget`, `cat_program_requests`: only the phase-gradient preparation
  requests rotation synthesis, `gradBits` requests.
* `cat_artifact_checked`: the artifact passes the located checker at every admitted, fitted point
  (`groundOKB_of_admitted_with false .andOpen`).
* `cat_artifact_meets_printed_spec`: the printed row holds of every located realisation of the
  artifact, as `artifact_meets_printed_spec` does for `AliceBob.qppm`, through
  `cat_artifact_meets_row_e2e` with the clean premise `source_ccx_clean`.

`Compilation/CatPrintedSuccess` reads the printed `success` and `shots` lines off it.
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

/-! ## The printed row and noise block -/

/-- The `spec program:` row of `AliceBobCat.qppm` is that of `AliceBob.qppm`. -/
theorem cat_row : catRow = abRow := by
  qppm_kernel_rfl

/-- The `define` table of `AliceBobCat.qppm` is that of `AliceBob.qppm`. -/
theorem cat_row_defs : catRow_defs = abRow_defs := by
  qppm_kernel_rfl

/-- The printed trace-norm bound of `AliceBobCat.qppm` is that of `AliceBob.qppm`. -/
theorem cat_row_traceNormError : catRow_traceNormError = abRow_traceNormError := by
  qppm_kernel_rfl

/-- The `noise` block of `AliceBobCat.qppm` has the rates, the idle bound and the `faults`,
`success` and `shots` lines of `AliceBob.qppm`'s, and `N_L`, `N_T` written alike over its own count
functions. -/
theorem cat_noise_lines :
    catNoise.rates = abNoise.rates ∧ catNoise.nI = abNoise.nI ∧ catNoise.nL = abNoise.nL ∧
      catNoise.nT = abNoise.nT ∧ catNoise.faults = abNoise.faults ∧
      catNoise.success = abNoise.success ∧ catNoise.shots = abNoise.shots := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> qppm_kernel_rfl

/-- **The printed rate declarations** are the ones the theorem assumes. -/
theorem cat_noise_rates : catNoise.rates = NoiseSurface.paperRates :=
  cat_noise_lines.1.trans noise_rates

/-- **The printed `N_I` is the idle bound `V`.** -/
theorem cat_noise_idle : catNoise.nI = .var "V" :=
  cat_noise_lines.2.1.trans noise_idle

/-- **The printed count functions are the gadgets'**: the kernel renders every gadget's counts,
the AND form's templates among them, and compares them with the noise block's definitions. -/
theorem cat_noise_tables :
    tableOKB .L catArtifact.gadgets catNoise.defs countS countA = true ∧
      tableOKB .T catArtifact.gadgets catNoise.defs countS countA = true := by
  constructor <;> qppm_kernel_rfl

/-- **The printed `N_L`, `N_T` are the program's counts.** -/
theorem cat_noise_program :
    (renderLin .L catArtifact.prog).map Lin.toExpr = .ok catNoise.nL ∧
      (renderLin .T catArtifact.prog).map Lin.toExpr = .ok catNoise.nT ∧
      pOK countS countA catArtifact.prog = true := by
  refine ⟨?_, ?_, ?_⟩ <;> qppm_kernel_rfl

/-! ## The synthesis requests -/

/-- No gadget of `AliceBobCat.qppm` outside the phase-gradient preparation requests a rotation
synthesis. -/
theorem cat_quiet_lib : LibRotFree catArtifact.gadgets quietGadgets = true := by
  qppm_kernel_rfl

/-- The program's symbolic budget: the gradient preparation's, under its call. -/
theorem cat_program_budgetR :
    (reqOf catArtifact.gadgets quietGadgets 64 catArtifact.prog).map ReqE.norm =
      some (.call ["g", "gradBase"] [.var "gradBits", .var "gradBase"] gradLoopR) := by
  qppm_kernel_rfl

/-- The program's symbolic request count: one per gradient bit. -/
theorem cat_program_countE :
    (countOf catArtifact.gadgets quietGadgets 64 catArtifact.prog).map CountE.norm =
      some (.call ["g", "gradBase"] [.var "gradBits", .var "gradBase"]
        (.loop "i" (.lit 0) (.var "g") (.lit 1))) := by
  qppm_kernel_rfl

/-- **The instantiated cat artifact's certified synthesis budget** is at most the certified error
of one request of each depth `g - i`, `i < gradBits`. -/
theorem cat_program_budget (aenv : ArrEnv) (f : Nat) (env : VarEnv) (u : String → Nat)
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    {Gp : List QParamPPMAST}
    (hinst : inst catArtifact.gadgets aenv f env catArtifact.prog = some Gp) :
    budget (ctEps aenv) Gp ≤
      ((List.range (u "gradBits")).map (fun i ↦ ctDepthEps (u "gradBits" - (i + 1) + 1))).sum := by
  refine (budget_of_reqOf (ctEps aenv) cat_quiet_lib ctDepthEps
    (fun q e he ↦ ctEps_le_depth aenv q e he) hinst cat_program_budgetR).trans (le_of_eq ?_)
  have hg := hv "gradBits"
  have hb := hv "gradBase"
  simp only [nexpr_eval] at hg hb
  simp [ReqE.eval, gradLoopR, nexpr_eval, hg]

/-- **The instantiated cat artifact has `gradBits` synthesis requests.** -/
theorem cat_program_requests (aenv : ArrEnv) (f : Nat) (env : VarEnv) (u : String → Nat)
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    {Gp : List QParamPPMAST}
    (hinst : inst catArtifact.gadgets aenv f env catArtifact.prog = some Gp) :
    countAll Gp = u "gradBits" :=
  requests_of_countE _ _ _ cat_quiet_lib cat_program_countE aenv f env u hv hinst

/-! ## The checker and the printed specification -/

/-- **`AliceBobCat.qppm` passes the located checker at every admitted, fitted point**, from the
pins of the cat stage and the admission of the source (`EndToEnd.source_admitted`), with no
per-point computation and without Assumption 2. -/
theorem cat_artifact_checked
    (F : Nat) (c : Ctx) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) catArtifact.gadgets f F' aenv ab mb ma env
      catArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    groundOKB (ctPolicy aenv) catArtifact.gadgets f F' aenv (u "dim") ab mb ma env
      catArtifact.prog = true := by
  have hadm := source_admitted D aenv (topFuel F u) c u hu hr env hv hdata
  have hT := cat_program_is_the_compilation
  rw [cat_source_program] at hT
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp hT
  have hg := cat_gadgets_are_the_compilation
  rw [cat_source_gadgets, compileGadgetsW_raw false .andOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .andOpen abSourceGadgets L :=
    libCompiledW_raw false .andOpen abSourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hfit' : groundFit (ctPolicy aenv) (printedLib L) f F' aenv ab mb ma env (printed T0) =
      some (sites, r) := by rw [hLp, hTp]; exact hfit
  have h := groundOKB_of_admitted_with false .andOpen abSourceGadgets L aenv (u "dim") D Bmax
    Rmax ab mb ma env abSourceProgram T0 hlib hT0 hD hA hR hM _ hadm f F' sites r hfit' hsites
    hrec
  rw [hLp, hTp] at h
  exact h

/-- **`AliceBobCat.qppm` meets its own printed `spec program:` row on a machine with located
logical errors**, as parsed from the file and read in the file's own `define` table, at every
parameter point meeting the parsed `requires`, under the paper's Assumption 2: the statement of
`artifact_meets_printed_spec` for the cat-form stage, with its own `noise` block. -/
theorem cat_artifact_meets_printed_spec
    (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hreq : SProp'.holds catRow_defs (topFuel F u) c catRow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst catArtifact.gadgets aenv f₀ env catArtifact.prog = some G₀ ∧
      f₀ ≤ topFuel F u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) catArtifact.gadgets f F' aenv ab mb ma env
      catArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) catArtifact.gadgets f F' aenv ab mb ma env
      catArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom (u "dim"),
      groundDenote (ctPolicy aenv) catArtifact.gadgets f F' aenv (u "dim") ab mb ma env
        catArtifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N : Square (u "dim") → Square (u "dim")),
      LocatedGround rs (ctPolicy aenv) catArtifact.gadgets f F' aenv (u "dim") ab mb ma env
        catArtifact.prog N V →
      NoisyRow catRow catRow_defs (topFuel F u)
        (withLoc c rs.pL rs.pT rs.pI (SExpr.evalF catNoise.defs (topFuel F u) c catNoise.nL)
          (SExpr.evalF catNoise.defs (topFuel F u) c catNoise.nT) (V : ℂ))
        (u "dim") D (pool ma mb (mb + r)) catRow_traceNormError N := by
  rw [cat_row_defs, cat_row] at hreq ⊢
  rw [cat_row_traceNormError]
  obtain ⟨-, hassm, hens, -, hout⟩ := row_clauses
  have hreq' : SProp'.holds gDefs (topFuel F u) c abtrow.requires :=
    (requires_printed (topFuel F u) c).mp hreq
  have hacalls : ∀ x ∈ stateAppsOf abtrow.assumes, x ∈ defNames :=
    fun x hx ↦ row_calls x (by simp only [rowAppsOf, List.mem_append]; exact Or.inl (Or.inl hx))
  -- the pass chain's contract under the AND form, with the source row and the clean premise read
  -- in the artifact's table
  have hE := cat_artifact_meets_row_e2e abtrow abRow_defs (topFuel F u) c (topFuel F u) c u aenv
    env hu hv hreq' D Bmax Rmax ab mb ma hdata hD hA hR hM
    (fun Cs hCs ↦ semanticAt_defEnv_congr gDefs abRow_defs defNames defs_agree defs_closed
      (topFuel F u) c abtrow Cs row_calls
      (source_semantic F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hreq' hA2 hmargin
        D 12 (by omega) (source_admitted D aenv (topFuel F u) c u hu hreq' env hv hdata) Cs hCs))
    (fun Cs hCs ↦ CcxClean.mono Cs (source_ccx_clean F c u aenv env hu hv hreq' Cs hCs)
      (fun ρ hρ ↦ ⟨hρ.1, (stateAssertionHolds_defEnv_congr gDefs abRow_defs defNames defs_agree
        defs_closed (topFuel F u) c abtrow.assumes hacalls ρ).mpr hρ.2⟩))
  refine ⟨hE.1, fun f F' sites r hfit hsites hrec ↦ ?_⟩
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ := hE.2 f F' sites r hfit hsites hrec
  have hok := cat_artifact_checked F c u aenv env hu hv hreq' D Bmax Rmax ab mb ma hdata hD hA hR
    hM f F' sites r hfit hsites hrec
  refine ⟨⟨actual, hden⟩, fun rs hrs V N hN ↦ ?_⟩
  set cN := withLoc c rs.pL rs.pT rs.pI (SExpr.evalF catNoise.defs (topFuel F u) c catNoise.nL)
    (SExpr.evalF catNoise.defs (topFuel F u) c catNoise.nT) (V : ℂ) with hcN
  have hagree := withLoc_agree c rs.pL rs.pT rs.pI
    (SExpr.evalF catNoise.defs (topFuel F u) c catNoise.nL)
    (SExpr.evalF catNoise.defs (topFuel F u) c catNoise.nT) (V : ℂ)
  obtain ⟨lpL, lpT, lpI, lxL, lxT, lxI⟩ := withLoc_lookups c rs.pL rs.pT rs.pI
    (SExpr.evalF catNoise.defs (topFuel F u) c catNoise.nL)
    (SExpr.evalF catNoise.defs (topFuel F u) c catNoise.nT) (V : ℂ)
  obtain ⟨hde, hfa, hfe, hfo⟩ := noise_fresh
  -- the synthesis error is at most the printed `E`, read in the noisy context
  have hvN : ∀ s, s ∉ locNames → cN.lookupVar s = (u s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hu s)
  have hsynN : ∀ k, ctDepthEps k ≤ (cN.lookupArr "synthEps" k).re := fun k ↦ hsyn k
  have hle : ε ≤ (SExpr.evalF abRow_defs (topFuel F u) cN gradBound).re :=
    hε.trans ((cat_program_budget aenv f env u hv hinst).trans
      (gradBound_ge _ _ cN (u "gradBits") (hvN "gradBits" (by decide)) ctDepthEps hsynN))
  -- the located error is at most twice the printed term
  obtain ⟨f₀, G₀, hf₀, hfe₀⟩ := hfuel
  obtain ⟨tL, tT⟩ := cat_noise_tables
  obtain ⟨pL', pT', hpOK⟩ := cat_noise_program
  cases hrL : renderLin .L catArtifact.prog with
  | error e => rw [hrL] at pL'; cases pL'
  | ok lL =>
  cases hrT : renderLin .T catArtifact.prog with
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

#verify_clean cat_row
#verify_clean cat_row_defs
#verify_clean cat_row_traceNormError
#verify_clean cat_noise_lines
#verify_clean cat_noise_rates
#verify_clean cat_noise_idle
#verify_clean cat_noise_tables
#verify_clean cat_noise_program
#verify_clean cat_quiet_lib
#verify_clean cat_program_budget
#verify_clean cat_program_requests
#verify_clean cat_artifact_checked
#verify_clean cat_artifact_meets_printed_spec

end FormalRV.Audit.AliceBob.Compilation
