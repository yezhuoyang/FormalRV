import FormalRV.Audit.Jacinto2026.Semantic.Compilation.EndToEnd
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.ReadBaseEvent
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.PrintedSpec
import FormalRV.Descent.Passes.Budget.SplitReadoutBudget

/-!
# `Jacinto2026.qppm` meets its own printed specification

The artifact's global `noise` specification (`qppm_noise_def`) and its `spec program:` row
(`qppm_tracenorm_def`), read from the file, are

    noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)
            prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)
            idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)
            frame                      : Φ~ = Φ
            N_L = NL_jcRecycled(bits + tBase)    N_T = NT_jcRecycled(bits + tBase)    N_I = V

    requires  …                                  (the source row's, verbatim)
    assumes   {{ |0⟩_q[0, dim) }}
    ensures   {{ … }}  within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)
    outcomes  Pr[ ehRecoverable(…) ]  ≥  (1 - ehTail(…) - 1/2^ehB) - E
                                           - (pL * N_L + pT * N_T + pI * N_I)

with `E` the synthesis error of the recycled-window readout, its last window apart
(`SplitReadoutBudget.splitBound`), and `pL * N_L + pT * N_T + pI * N_I` the located logical
error, two separate terms.

`artifact_meets_printed_spec` proves the row, as parsed, for every located realisation of the
artifact with at most `V` idle locations, under the certified Clifford+T synthesis policy, from the
row's premises alone: the source row is proved (`Driver.jc_top_semantic_full`) and carried to the
artifact (`EndToEnd.artifact_meets_spec_e2e`).  `success_probability_value` reads the outcome
clause: the run recovers the period's lattice pair with probability at least
`1 − ehTail − 2^{−ehB} − E − L`.

The proof is Zhou2025's (`Zhou2025/Semantic/Compilation/PrintedSpec.lean`) with Jacinto's budget
and counts: the readout's requests sit in the driver's full-window loop and its last window
(`splitLoopR`), and the count functions read the lookup table `T` and the coset tables `KC`,
`KCbar` (`count_agree`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctEps_le_depth ctDepthL ctDepthT)
open FormalRV.Audit.Jacinto2026.Semantic (jcDefs jcTop)
open FormalRV.Audit.Jacinto2026.Driver (JcReq jc_req_of_requires jacinto_resource_definitions)
open FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent (recBound recBound_value)
open FormalRV.Audit.ReadBaseEvent (eventRec eventWidth_value)
open FormalRV.Audit.GidneyEkera2021.Compilation (twice_value)

qppm_tracenorm_def jcRow from "FormalRV/Audit/Jacinto2026/Jacinto2026.qppm" for "program"
qppm_noise_def jcNoise from "FormalRV/Audit/Jacinto2026/Jacinto2026.qppm"

/-! ## The source outcome -/

/-- The source outcome: `Pr[ ehRecoverable(…) ] ≥ 1 - ehTail(…) - 1/2^ehB`, GE2021's bound. -/
theorem source_outcomes : jcTop.outcomes = .prPred eventRec .ge recBound := rfl

/-! ## The printed row -/

/-- The artifact's row states the source row's clauses, text for text, its quantum width in the
normaliser's order (`bits + tBase` for the source's `tBase + bits`), and its outcome bound relaxed
by the readout's synthesis budget, then by the located logical-error term. -/
theorem row_clauses :
    jcRow.requires = jcTop.requires ∧ jcRow.assumes = jcTop.assumes ∧
      jcRow.ensures = jcTop.ensures ∧
      jcRow.qWidth = some (.add (.var "bits") (.var "tBase")) ∧
      jcRow.outcomes = widen SpecText.programLterm (widen splitBound jcTop.outcomes) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- …against the source's `define` table. -/
theorem row_defs : jcRow_defs = jcDefs := rfl

/-- The printed trace-norm bound is the readout's synthesis budget plus twice the located
logical-error term, and the row carries no other error suffix. -/
theorem row_bounds :
    jcRow_traceNormError = some (.add splitBound (.mul (.lit 2) SpecText.programLterm)) ∧
      jcRow_outcomeError = none :=
  ⟨rfl, rfl⟩

/-- The printed width reads as the source's. -/
theorem record_of_row (F : Nat) (c : Ctx)
    (hrecord : ∃ width, jcRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcRow_defs (F + 6) c width)) :
    ∃ width, jcTop.qWidth = some width ∧ c.recBase = toN (SExpr.evalF jcDefs (F + 6) c width) := by
  obtain ⟨width, hw, hc⟩ := hrecord
  rw [row_clauses.2.2.2.1, Option.some.injEq] at hw
  subst hw
  refine ⟨.add (.var "tBase") (.var "bits"), rfl, ?_⟩
  rw [hc, row_defs, evalF_add_any, evalF_add_any, add_comm]

/-! ## The synthesis requests of the artifact -/

/-- The library outside the driver requests no synthesis. -/
def quietGadgets : List String :=
  (jcArtifact.gadgets.map (·.name)).filter (fun n ↦ n != "jcRecycled")

theorem quiet_lib : LibRotFree jcArtifact.gadgets quietGadgets = true := by
  qppm_kernel_rfl

/-- The program's symbolic budget, depth by depth: the driver's readout, under the call of
`jcRecycled` at the record base `bits + tBase`. -/
theorem program_budgetR :
    (reqOf jcArtifact.gadgets quietGadgets 64 jcArtifact.prog).map ReqE.norm =
      some (.call ["cb"] [.add (.var "bits") (.var "tBase")] splitLoopR) := by
  qppm_kernel_rfl

/-- **The instantiated artifact's certified synthesis budget, depth by depth**: at most
`splitWeight ctDepthEps` over the `ehL + nA` exponent bits, at every parameter point and fuel at
which it instantiates. -/
theorem program_budget (aenv : ArrEnv) (f : Nat) (env : VarEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    {Gp : List QParamPPMAST} (hinst : inst jcArtifact.gadgets aenv f env jcArtifact.prog = some Gp) :
    budget (ctEps aenv) Gp ≤
      splitWeight ctDepthEps (v "numFullExp") (v "wExp") (v "ehL" + v "nA") (v "nA") := by
  refine (budget_of_reqOf (ctEps aenv) quiet_lib ctDepthEps
    (fun q e he ↦ ctEps_le_depth aenv q e he) hinst program_budgetR).trans (le_of_eq ?_)
  rw [ReqE.eval]
  have e : ∀ s, s ≠ "dim" →
      (Option.map (fun x ↦ x.2) (List.find? (fun p ↦ p.1 == s) env)).getD 0 = v s :=
    fun s hs ↦ by simpa [nexpr_eval] using hargs s hs
  apply splitLoopR_eval
  all_goals simp [nexpr_eval, e "numFullExp" (by decide), e "wExp" (by decide),
    e "ehL" (by decide), e "nA" (by decide)]

/-! ## The outcome records are data -/

/-- The success event reads records below the data bound. -/
theorem outcomes_on_data (F : Nat) (c : Ctx) (v : String → Nat) (T : Nat → Nat) (D : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hbase : c.recBase = v "tBase" + v "bits") (Rq : JcReq v T)
    (hdata : v "tBase" + v "bits" + v "recSlots" ≤ D) :
    OutcomesOnData jcRow_defs (F + 6) c D jcTop.outcomes := by
  rw [source_outcomes]
  show c.recBase + eventWidth jcRow_defs (F + 6) c eventRec ≤ D
  rw [row_defs, jacinto_resource_definitions,
    eventWidth_value (F + 6) c (v "readBase") (v "nA") (v "ehL") (hv _) (hv _) (hv _), hbase]
  have := Rq.recS
  omega

/-! ## The printed specification -/

/-- The context names the program's count expressions agree on: every name but `dim`. -/
def countS : List String := ["dim"]

/-- The tables the count expressions read: the lookup table and the coset tables. -/
def countA : List String := ["T", "KC", "KCbar"]

/-- **The printed rate declarations** are the ones the theorem assumes. -/
theorem noise_rates : jcNoise.rates = NoiseSurface.paperRates := by decide

/-- **The printed count functions are the gadgets'**: the kernel renders every gadget's counts
and compares them with the noise block's definitions. -/
theorem noise_tables :
    tableOKB .L jcArtifact.gadgets jcNoise.defs countS countA = true ∧
      tableOKB .T jcArtifact.gadgets jcNoise.defs countS countA = true := by
  constructor <;> qppm_kernel_rfl

/-- **The printed `N_L`, `N_T` are the program's counts.** -/
theorem noise_program :
    (renderLin .L jcArtifact.prog).map Lin.toExpr = .ok jcNoise.nL ∧
      (renderLin .T jcArtifact.prog).map Lin.toExpr = .ok jcNoise.nT ∧
      pOK countS countA jcArtifact.prog = true := by
  refine ⟨?_, ?_, ?_⟩ <;> qppm_kernel_rfl

/-- **The printed `N_I` is the idle bound `V`**, a free name of the noise specification. -/
theorem noise_idle : jcNoise.nI = .var "V" := rfl

open FormalRV.QParamSpec.QParamSpec.CtxCongr in
/-- The row's clauses and definitions read no name of the noise specification. -/
theorem noise_fresh :
    DefEnvFresh jcRow_defs locNames ∧
      FreshOff locNames (stateVarsOf jcTop.assumes) ∧
      FreshOff locNames (stateVarsOf jcTop.ensures) ∧
      FreshOff locNames (outcomesVarsOf jcTop.outcomes) := by
  refine ⟨defEnvFresh_ofK ?_, stateFresh_ofK ?_, stateFresh_ofK ?_, outcomesFresh_ofK ?_⟩ <;>
    qppm_kernel_rfl

/-- The context the program's counts are read in agrees with the program's environment. -/
theorem count_agree (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hTT : ∀ r, FormalRV.Symbolic.tableOf aenv "T" r = T r)
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (hKCT : ∀ r, FormalRV.Symbolic.tableOf aenv "KC" r = KC r)
    (hKCbT : ∀ r, FormalRV.Symbolic.tableOf aenv "KCbar" r = KCbar r) :
    AgreeOff countS countA env aenv c := by
  refine ⟨fun s hs ↦ ?_, fun nm hn j ↦ ?_⟩
  · have : s ≠ "dim" := by simpa [countS] using hs
    rw [hv s, hargs s this]
  · simp only [countA, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hn
    rcases hn with rfl | rfl | rfl
    · rw [hT, ← hTT, FormalRV.Symbolic.NExpr.eval_idx]; rfl
    · rw [hKC, ← hKCT, FormalRV.Symbolic.NExpr.eval_idx]; rfl
    · rw [hKCb, ← hKCbT, FormalRV.Symbolic.NExpr.eval_idx]; rfl

/-- The row's record base is the quantum width, `tBase + bits`. -/
theorem record_base (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hrecord : ∃ width, jcTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcDefs (F + 6) c width)) :
    c.recBase = v "tBase" + v "bits" := by
  obtain ⟨width, hw, hc⟩ := hrecord
  rw [show jcTop.qWidth = some (.add (.var "tBase") (.var "bits")) from rfl,
    Option.some.injEq] at hw
  subst hw
  rw [hc, evalF_add_nat _ _ _ _ _ (v "tBase") (v "bits") (by rw [evalF_var_any, hv])
    (by rw [evalF_var_any, hv]), FormalRV.QParamSpec.BasisRail.toN_cast]

/-- No full window starts past the last exponent bit. -/
theorem windows_fit (v : String → Nat) (T : Nat → Nat) (Rq : JcReq v T) :
    v "numFullExp" * v "wExp" ≤ v "ehL" + v "nA" ∧
      v "ehL" + v "nA" ≤ v "numFullExp" * v "wExp" + v "wExp" := by
  have h1 := Rq.nM
  have h2 := Rq.nFE
  have h3 := Rq.wExp
  rw [h3] at h1 ⊢
  omega

/-- **`Jacinto2026.qppm` meets its own printed `spec program:` row on a machine with
located logical errors**, as parsed from the file, from the row's premises alone.

At every parameter point meeting the row's parsed `requires`, with the context's and the program's
tables agreeing (`T`, `KC`, `KCbar`), the context's `synthEps` table at least the certified error of
a request of each depth (`ctDepthEps`), its `synthBits` and `tSynth` tables at least the Clifford+T
policy's steps of each depth (`ctDepthL`, `ctDepthT`), and the row read at a fuel at which the
program instantiates, whenever the artifact's footprint fits the machine: the ideal program
denotes a channel, and for all rates `pL, pT, pI ≥ 0`, every idle bound `V` and every located
realisation `N` of the program with at most `V` idle locations, the row holds of `N` in the row's
context with the noise specification's names bound
(`ensures … within ||Tr_anc(.)||_1 <= E + 2·L`,
`outcomes Pr[ ehRecoverable(…) ] ≥ (1 - ehTail(…) - 1/2^ehB) - E - L`). -/
theorem artifact_meets_printed_spec
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T KC KCbar : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, jcRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF jcRow_defs (F + 6) c width))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hTT : ∀ r, FormalRV.Symbolic.tableOf aenv "T" r = T r)
    (hKC : ∀ r, c.lookupArr "KC" r = (KC r : ℂ))
    (hKCb : ∀ r, c.lookupArr "KCbar" r = (KCbar r : ℂ))
    (hKCT : ∀ r, FormalRV.Symbolic.tableOf aenv "KC" r = KC r)
    (hKCbT : ∀ r, FormalRV.Symbolic.tableOf aenv "KCbar" r = KCbar r)
    (hreq : SProp'.holds jcRow_defs (F + 6) c jcRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst jcArtifact.gadgets aenv f₀ env jcArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "tBase" + v "bits" + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) jcArtifact.gadgets f F' aenv ab mb ma env
      jcArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) jcArtifact.gadgets f F' aenv ab mb ma env
      jcArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom (v "dim"),
      groundDenote (ctPolicy aenv) jcArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        jcArtifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N : Square (v "dim") → Square (v "dim")),
      LocatedGround rs (ctPolicy aenv) jcArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        jcArtifact.prog N V →
      NoisyRow jcRow jcRow_defs (F + 6)
        (withLoc c rs.pL rs.pT rs.pI (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nL)
          (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nT) (V : ℂ))
        (v "dim") D (pool ma mb (mb + r)) jcRow_traceNormError N := by
  obtain ⟨hreqs, hassm, hens, -, hout⟩ := row_clauses
  rw [hreqs, row_defs] at hreq
  have hrecord := record_of_row F c hrecord
  have hE := artifact_meets_spec_e2e F env venv aenv c v T KC KCbar hv hargs hrecord hT hTT hKC hKCb
    hKCT hKCbT hreq D Bmax Rmax ab mb ma hdata hD hA hR hM
  refine ⟨hE.1, fun f F' sites r hfit hsites hrec ↦ ?_⟩
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ := hE.2 f F' sites r hfit hsites hrec
  have hok := artifact_checked F env aenv c v T hv hargs hT hreq D Bmax Rmax ab mb ma hdata hD hA hR
    hM f F' sites r hfit hsites hrec
  refine ⟨⟨actual, hden⟩, fun rs hrs V N hN ↦ ?_⟩
  set cN := withLoc c rs.pL rs.pT rs.pI (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nL)
    (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nT) (V : ℂ) with hcN
  have hagree := withLoc_agree c rs.pL rs.pT rs.pI (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nL)
    (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nT) (V : ℂ)
  obtain ⟨lpL, lpT, lpI, lxL, lxT, lxI⟩ := withLoc_lookups c rs.pL rs.pT rs.pI
    (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nL) (SExpr.evalF jcNoise.defs (F + 6) c jcNoise.nT)
    (V : ℂ)
  obtain ⟨hde, hfa, hfe, hfo⟩ := noise_fresh
  -- the synthesis error is at most the printed `E`, read in the noisy context
  have hvN : ∀ s, s ∉ locNames → cN.lookupVar s = (v s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hv s)
  have Rq := jc_req_of_requires F c v T hv hT hreq
  have hbudget := program_budget aenv f env v hargs hinst
  have hbound := splitBound_ge_weight jcRow_defs (F + 6) cN (v "numFullExp") (v "wExp") (v "ehL")
    (v "nA") ctDepthEps (hvN _ (by decide)) (hvN _ (by decide)) (hvN _ (by decide))
    (hvN _ (by decide)) (by have := Rq.nA; have := Rq.ehM; omega) (windows_fit v T Rq).1 hsyn
  have hle : ε ≤ (SExpr.evalF jcRow_defs (F + 6) cN splitBound).re :=
    hε.trans (hbudget.trans hbound)
  -- the located error is at most twice the printed term
  obtain ⟨f₀, G₀, hf₀, hfe₀⟩ := hfuel
  obtain ⟨tL, tT⟩ := noise_tables
  obtain ⟨pL', pT', hpOK⟩ := noise_program
  cases hrL : renderLin .L jcArtifact.prog with
  | error e => rw [hrL] at pL'; cases pL'
  | ok lL =>
  cases hrT : renderLin .T jcArtifact.prog with
  | error e => rw [hrT] at pT'; cases pT'
  | ok lT =>
  rw [hrL] at pL'; rw [hrT] at pT'
  simp only [Except.map, Except.ok.injEq] at pL' pT'
  have hc := count_agree env aenv c v T KC KCbar hv hargs hT hTT hKC hKCb hKCT hKCbT
  obtain ⟨cNch, -, hclose⟩ := located_lsum_printed hrs hden hN (tableOK_of tL) (tableOK_of tT)
    hrL hrT hpOK hc hwL hwT (F + 6) f₀ G₀ hf₀ hfe₀ jcRow_defs (F + 6) cN _ _ _ lpL lpT lpI lxL lxT
    lxI (by rw [pL']) (by rw [pT']) (by simp)
  -- the record base, the outcome window, and the row
  have hbase := record_base F c v hv hrecord
  have hd := outcomes_on_data F c v T D hv hbase Rq hdata
  have hdN := (outcomesOnData_congr jcRow_defs locNames hde (F + 6) cN c hagree D _ hfo).mpr hd
  have hne : NoNe jcTop.outcomes := by rw [source_outcomes]; exact fun h ↦ nomatch h
  have hEt : ε + 2 * (SExpr.evalF jcRow_defs (F + 6) cN SpecText.programLterm).re ≤
      boundValue jcRow_defs (F + 6) cN jcRow_traceNormError := by
    rw [row_bounds.1]
    have h2 := twice_value jcRow_defs (F + 6) cN SpecText.programLterm
    simp only [boundValue, SExpr.evalF, Complex.add_re] at h2 ⊢
    linarith
  exact locatedRow_ext locNames hde hagree hfa hfe hfo happ cNch hclose
    (fun ρ _ _ _ ↦ locatedGround_trace_eq hrs hN hok ρ) (by omega) hassm hens hout hne hdN hEt
    hle le_rfl

/-- What the printed row says of the success probability: on every admitted input, the outcome is
recoverable (`ehRecoverable(…)`) with probability at least the printed bound minus `E` and `L`. -/
theorem success_probability {dim D : Nat} {pool' : List Nat} {c : Ctx} {F : Nat}
    {N : Square dim → Square dim}
    (h : NoisyRow jcRow jcRow_defs (F + 6) c dim D pool' jcRow_traceNormError N)
    (ρ : DensityMat dim) (hv : ValidState ρ)
    (ha : StateAssertionHolds jcRow_defs (F + 6) c dim jcRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn dim pool' ρ) :
    (SExpr.evalF jcRow_defs (F + 6) c recBound).re -
        (SExpr.evalF jcRow_defs (F + 6) c splitBound).re -
        (SExpr.evalF jcRow_defs (F + 6) c SpecText.programLterm).re ≤
      (eventProb jcRow_defs (F + 6) c dim (N ρ) eventRec).re := by
  have h2 := (h.2.2 ρ hv ha hcl).2
  rw [row_clauses.2.2.2.2, source_outcomes] at h2
  simpa [widen, widenCmp, outcomesHolds, CmpOp.relR, SExpr.evalF] using h2

/-- **The printed success bound, evaluated**: the outcome is recoverable by Ekerå's lattice step
with probability at least `1 − ehTail(ℓ, m, A, r₀) − 2^{−B} − E − L`, the names `ehM, ehL, ehA,
ehR0, ehB` read in the row's context. -/
theorem success_probability_value {dim D : Nat} {pool' : List Nat} {c : Ctx} {F : Nat}
    {N : Square dim → Square dim}
    (h : NoisyRow jcRow jcRow_defs (F + 6) c dim D pool' jcRow_traceNormError N)
    (ρ : DensityMat dim) (hv : ValidState ρ)
    (ha : StateAssertionHolds jcRow_defs (F + 6) c dim jcRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn dim pool' ρ) (m ℓ A r B : Nat) (h5 : 5 ≤ ℓ + m)
    (hM : c.lookupVar "ehM" = (m : ℂ)) (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hA : c.lookupVar "ehA" = (A : ℂ)) (hR : c.lookupVar "ehR0" = (r : ℂ))
    (hB : c.lookupVar "ehB" = (B : ℂ)) :
    1 - FormalRV.Shor.EkeraHastad.Recover.ehTail ℓ m A r - 1 / 2 ^ B -
        (SExpr.evalF jcRow_defs (F + 6) c splitBound).re -
        (SExpr.evalF jcRow_defs (F + 6) c SpecText.programLterm).re ≤
      (eventProb jcRow_defs (F + 6) c dim (N ρ) eventRec).re := by
  have h1 := success_probability h ρ hv ha hcl
  rw [row_defs, jacinto_resource_definitions] at h1 ⊢
  rw [recBound_value (F + 5) c m ℓ A r B h5 hM hL hA hR hB] at h1
  exact h1

#verify_clean source_outcomes
#verify_clean row_clauses
#verify_clean row_bounds
#verify_clean quiet_lib
#verify_clean program_budgetR
#verify_clean program_budget
#verify_clean outcomes_on_data
#verify_clean noise_rates
#verify_clean noise_tables
#verify_clean noise_program
#verify_clean noise_idle
#verify_clean noise_fresh
#verify_clean artifact_meets_printed_spec
#verify_clean success_probability
#verify_clean success_probability_value

end FormalRV.Audit.Jacinto2026.Compilation
