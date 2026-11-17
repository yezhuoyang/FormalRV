import FormalRV.Audit.IonQ.Semantic.Compilation.EndToEnd
import FormalRV.Audit.IonQ.Semantic.Compilation.SpecText
import FormalRV.Audit.IonQ.Semantic.Compilation.Callees
import FormalRV.Descent.Passes.Budget.HeadReadoutBudget
import FormalRV.Descent.Passes.CliffordT.CliffordTDepth
import FormalRV.Descent.Passes.Noise.LocatedAdmit
import FormalRV.QParamSpecPPM.Surface.TraceNormSurface
import FormalRV.QParamSpecPPM.Surface.NoiseSurface

/-!
# `IonQ.qppm` meets its own printed specification

The artifact's global `noise` specification (`qppm_noise_def`) and its `spec program:` row
(`qppm_tracenorm_def`), read from the file, are

    noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)
            prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)
            idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)
            frame                      : Φ~ = Φ
            N_L = …    N_T = …    N_I = V

    requires  …                                  (the source row's, verbatim)
    assumes   {{ |0⟩_q[0,dim) }}
    ensures   {{ |0⟩_q[iqXw, iqXw + w0) }}  within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)
    outcomes  Pr[ iqGood(…) ]  ≥  pGoodNum/pGoodDen - E - (pL * N_L + pT * N_T + pI * N_I)

with `E` the synthesis error of the readout, its first window apart
(`HeadReadoutBudget.headBound`), and `pL * N_L + pT * N_T + pI * N_I` the located logical error,
two separate terms.

`artifact_meets_printed_spec` proves the row, as parsed, for every located realisation of the
artifact with at most `V` idle locations, under the certified Clifford+T synthesis policy.  It is
the other audits' proof with this program's budget and counts: the readout's requests sit in the
program body (`program_budgetR`), and the count functions read the tables `Tx`, `Ty`, `T3` and the
masks `Rp`, `Rn` (`count_agree`).  `success_probability_value` reads the outcome clause: under
the run's masks the records hold a good pair with probability at least
`pGoodNum/pGoodDen − E − L`.

The hypotheses are the bound `hgood` of `EndToEnd.artifact_meets_spec_e2e`, the row's premises,
and of the callees only that their windows read the exponent wires as controls (`hctl`,
`Contracts.WinCtl`).  The admission of the inlined program is no hypothesis: it follows from the
row's `requires` and the data width covering the records
(`Admission.main_admitCall_of_requires`); nor is the rest of the windows' `WinOK`: the callees
lower, to commands that preserve trace and avoid the readout's records (`Callees.iq_windows_ok`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisRail (valN_var)
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctEps_le_depth ctDepthL ctDepthT)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqDefs iqTop)
open FormalRV.Audit.IonQ.Driver (IqWindows WinCtl iqGoodProb IqReq iq_req_of_requires iqQ iqR0 iqRb
  iqNE iqNA iqEvent iqBound source_outcomes eventWidth_value eventProb_eq_band bound_value
  iqTop_qWidth)

qppm_tracenorm_def iqRow from "FormalRV/Audit/IonQ/IonQ.qppm" for "program"
qppm_noise_def iqNoise from "FormalRV/Audit/IonQ/IonQ.qppm"

/-! ## The printed row -/

/-- The artifact's row states the source row's clauses, text for text, its quantum width in the
normaliser's order, and its outcome bound relaxed by the readout's synthesis budget, then by the
located logical-error term. -/
theorem row_clauses :
    iqRow.requires = iqTop.requires ∧ iqRow.assumes = iqTop.assumes ∧
      iqRow.ensures = iqTop.ensures ∧
      iqRow.qWidth = some (.add (.add (.add (.mul (.lit 2) (.var "gM"))
        (.mul (.lit 3) (.var "nb"))) (.mul (.lit 2) (.var "w0"))) (.lit 10)) ∧
      iqRow.outcomes = widen SpecText.programLterm (widen headBound iqTop.outcomes) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- …against the source's `define` table. -/
theorem row_defs : iqRow_defs = iqDefs := rfl

/-- The printed trace-norm bound is the readout's synthesis budget plus twice the located
logical-error term, and the row carries no other error suffix. -/
theorem row_bounds :
    iqRow_traceNormError = some (.add headBound (.mul (.lit 2) SpecText.programLterm)) ∧
      iqRow_outcomeError = none :=
  ⟨rfl, rfl⟩

/-- The printed width reads as the source's. -/
theorem record_of_row (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hrecord : ∃ width, iqRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF iqRow_defs (F + 6) c width)) :
    ∃ width, iqTop.qWidth = some width ∧ c.recBase = toN (SExpr.evalF iqDefs (F + 6) c width) := by
  obtain ⟨width, hw, hc⟩ := hrecord
  rw [row_clauses.2.2.2.1, Option.some.injEq] at hw
  subst hw
  have x (s : String) := valN_var iqDefs (F + 6) c s (v s) (hv s)
  refine ⟨_, iqTop_qWidth, ?_⟩
  rw [hc, row_defs,
    evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _
          (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x "gM"))
          (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (x "nb")))
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x "w0")))
      (evalF_lit_any _ _ _ 10),
    evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _
          (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (x "nb")) (evalF_lit_any _ _ _ 10))
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x "gM")))
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (x "w0")),
    toN_natCast, toN_natCast]
  omega

/-! ## The synthesis requests of the artifact -/

/-- No gadget of the library requests a synthesis: the readout's rotations are in the program
body. -/
noncomputable def quietGadgets : List String := iqArtifact.gadgets.map (·.name)

theorem quiet_lib : LibRotFree iqArtifact.gadgets quietGadgets = true := by
  qppm_kernel_rfl

/-- The program's symbolic budget, depth by depth: the first window's readout and the other
windows'. -/
theorem program_budgetR :
    (reqOf iqArtifact.gadgets quietGadgets 64 iqArtifact.prog).map ReqE.norm = some headLoopR := by
  qppm_kernel_rfl

/-- **The instantiated artifact's certified synthesis budget, depth by depth**: at most
`headWeight ctDepthEps` over the `w0 + nWin·wWin` exponent bits, at every parameter point and
fuel at which it instantiates. -/
theorem program_budget (aenv : ArrEnv) (f : Nat) (env : VarEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    {Gp : List QParamPPMAST} (hinst : inst iqArtifact.gadgets aenv f env iqArtifact.prog = some Gp) :
    budget (ctEps aenv) Gp ≤
      headWeight ctDepthEps (v "nWin") (v "wWin") (v "w0") (v "nb" + 1) := by
  refine (budget_of_reqOf (ctEps aenv) quiet_lib ctDepthEps
    (fun q e he ↦ ctEps_le_depth aenv q e he) hinst program_budgetR).trans (le_of_eq ?_)
  exact headLoopR_eval ctDepthEps aenv env _ _ _ _ (hargs _ (by decide)) (hargs _ (by decide))
    (hargs _ (by decide)) (hargs _ (by decide))

/-! ## The outcome records are data -/

/-- The success event reads records below the data bound. -/
theorem outcomes_on_data (F : Nat) (c : Ctx) (v : String → Nat) (D : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hbase : c.recBase = iqQ v) (R : IqReq v) (hdata : iqR0 v + iqNE v ≤ D) :
    OutcomesOnData iqRow_defs (F + 6) c D iqTop.outcomes := by
  rw [source_outcomes]
  show c.recBase + eventWidth iqRow_defs (F + 6) c iqEvent ≤ D
  rw [row_defs, eventWidth_value (F + 6) c v hv R.layout.2.1, hbase]
  have hR : iqR0 v = iqQ v + iqRb v := rfl
  omega

/-! ## The printed specification -/

/-- The context names the program's count expressions agree on: every name but `dim`. -/
def countS : List String := ["dim"]

/-- The tables the count expressions read: the lookup tables and the masks. -/
def countA : List String := ["Tx", "Ty", "T3", "Rp", "Rn"]

/-- **The printed rate declarations** are the ones the theorem assumes. -/
theorem noise_rates : iqNoise.rates = NoiseSurface.paperRates := by decide

/-- **The printed count functions are the gadgets'**: the kernel renders every gadget's counts
and compares them with the noise block's definitions. -/
theorem noise_tables :
    tableOKB .L iqArtifact.gadgets iqNoise.defs countS countA = true ∧
      tableOKB .T iqArtifact.gadgets iqNoise.defs countS countA = true := by
  constructor <;> qppm_kernel_rfl

/-- **The printed `N_L`, `N_T` are the program's counts.** -/
theorem noise_program :
    (renderLin .L iqArtifact.prog).map Lin.toExpr = .ok iqNoise.nL ∧
      (renderLin .T iqArtifact.prog).map Lin.toExpr = .ok iqNoise.nT ∧
      pOK countS countA iqArtifact.prog = true := by
  refine ⟨?_, ?_, ?_⟩ <;> qppm_kernel_rfl

/-- **The printed `N_I` is the idle bound `V`**, a free name of the noise specification. -/
theorem noise_idle : iqNoise.nI = .var "V" := rfl

open FormalRV.QParamSpec.QParamSpec.CtxCongr in
/-- The row's clauses and definitions read no name of the noise specification. -/
theorem noise_fresh :
    DefEnvFresh iqRow_defs locNames ∧
      FreshOff locNames (stateVarsOf iqTop.assumes) ∧
      FreshOff locNames (stateVarsOf iqTop.ensures) ∧
      FreshOff locNames (outcomesVarsOf iqTop.outcomes) := by
  refine ⟨defEnvFresh_ofK ?_, stateFresh_ofK ?_, stateFresh_ofK ?_, outcomesFresh_ofK ?_⟩ <;>
    qppm_kernel_rfl

/-- The context the program's counts are read in agrees with the program's environment. -/
theorem count_agree (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (harr : ∀ nm, countA.contains nm = true → ∀ r,
      c.lookupArr nm r = (FormalRV.Symbolic.tableOf aenv nm r : ℂ)) :
    AgreeOff countS countA env aenv c := by
  refine ⟨fun s hs ↦ ?_, fun nm hn j ↦ ?_⟩
  · have : s ≠ "dim" := by simpa [countS] using hs
    rw [hv s, hargs s this]
  · rw [harr nm hn, FormalRV.Symbolic.NExpr.eval_idx]
    rfl

/-- **`IonQ.qppm` meets its own printed `spec program:` row on a machine with located logical
errors**, as parsed from the file.

At every parameter point meeting the row's parsed `requires`, with the context's and the
program's tables and masks agreeing, the context's `synthEps` table at least the certified error
of a request of each depth (`ctDepthEps`), its `synthBits` and `tSynth` tables at least the
Clifford+T policy's steps of each depth, and the row read at a fuel at which the program
instantiates, whenever the artifact's footprint fits the machine: the ideal program denotes a
channel, and for all rates `pL, pT, pI ≥ 0`, every idle bound `V` and every located realisation
`N` of the program with at most `V` idle locations, the row holds of `N` in the row's context
with the noise specification's names bound
(`ensures … within ||Tr_anc(.)||_1 <= E + 2·L`,
`outcomes Pr[ iqGood(…) ] ≥ pGoodNum/pGoodDen - E - L`). -/
theorem artifact_meets_printed_spec
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, iqRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF iqRow_defs (F + 6) c width))
    (harr : ∀ nm, countA.contains nm = true → ∀ r,
      c.lookupArr nm r = (FormalRV.Symbolic.tableOf aenv nm r : ℂ))
    (hreq : SProp'.holds iqRow_defs (F + 6) c iqRow.requires)
    (hctl : IqWindows (v "dim") aenv env v (fun _ M ↦ WinCtl v M))
    (hgood : ∀ Cs : BaseCom (v "dim"),
      GAt iqInlinedGadgets aenv (v "dim") env 0 iqInlinedProgram Cs →
      (v "pGoodNum" : ℝ) / (v "pGoodDen" : ℝ) ≤ iqGoodProb v Cs)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst iqArtifact.gadgets aenv f₀ env iqArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : iqR0 v + iqNE v ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) iqArtifact.gadgets f F' aenv ab mb ma env
      iqArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) iqArtifact.gadgets f F' aenv ab mb ma env
      iqArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom (v "dim"),
      groundDenote (ctPolicy aenv) iqArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        iqArtifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N : Square (v "dim") → Square (v "dim")),
      LocatedGround rs (ctPolicy aenv) iqArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        iqArtifact.prog N V →
      NoisyRow iqRow iqRow_defs (F + 6)
        (withLoc c rs.pL rs.pT rs.pI (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nL)
          (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nT) (V : ℂ))
        (v "dim") D (pool ma mb (mb + r)) iqRow_traceNormError N := by
  obtain ⟨hreqs, hassm, hens, -, hout⟩ := row_clauses
  rw [hreqs, row_defs] at hreq
  have hadm := Admission.main_admitCall_of_requires D aenv (F + 6) c v hv hreq env hargs hdata
  have hcon := Admission.iq_windows_ok (v "dim") aenv env v hargs
    (Admission.iq_adm_of_requires (F + 6) c v hv hreq) (by omega) hctl
  have hrecord := record_of_row F c v hv hrecord
  have hE := artifact_meets_spec_e2e F env aenv c v hv hargs hrecord hreq hcon hgood D
    Bmax Rmax ab mb ma _ hadm hD hA hR hM
  refine ⟨hE.1, fun f F' sites r hfit hsites hrec ↦ ?_⟩
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ := hE.2 f F' sites r hfit hsites hrec
  have hok := artifact_checked env aenv (v "dim") D Bmax Rmax ab mb ma _ hadm hD hA hR hM f F'
    sites r hfit hsites hrec
  refine ⟨⟨actual, hden⟩, fun rs hrs V N hN ↦ ?_⟩
  set cN := withLoc c rs.pL rs.pT rs.pI (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nL)
    (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nT) (V : ℂ) with hcN
  have hagree := withLoc_agree c rs.pL rs.pT rs.pI (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nL)
    (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nT) (V : ℂ)
  obtain ⟨lpL, lpT, lpI, lxL, lxT, lxI⟩ := withLoc_lookups c rs.pL rs.pT rs.pI
    (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nL) (SExpr.evalF iqNoise.defs (F + 6) c iqNoise.nT)
    (V : ℂ)
  obtain ⟨hde, hfa, hfe, hfo⟩ := noise_fresh
  -- the synthesis error is at most the printed `E`, read in the noisy context
  have hvN : ∀ s, s ∉ locNames → cN.lookupVar s = (v s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hv s)
  have Rq := iq_req_of_requires (F + 6) c v hv hreq
  have hbudget := program_budget aenv f env v hargs hinst
  have hbound := headBound_ge_weight iqRow_defs (F + 6) cN (v "nWin") (v "wWin") (v "w0") (v "nb")
    ctDepthEps (hvN _ (by decide)) (hvN _ (by decide)) (hvN _ (by decide)) (hvN _ (by decide)) hsyn
  have hle : ε ≤ (SExpr.evalF iqRow_defs (F + 6) cN headBound).re :=
    hε.trans (hbudget.trans hbound)
  -- the located error is at most twice the printed term
  obtain ⟨f₀, G₀, hf₀, hfe₀⟩ := hfuel
  obtain ⟨tL, tT⟩ := noise_tables
  obtain ⟨pL', pT', hpOK⟩ := noise_program
  cases hrL : renderLin .L iqArtifact.prog with
  | error e => rw [hrL] at pL'; cases pL'
  | ok lL =>
  cases hrT : renderLin .T iqArtifact.prog with
  | error e => rw [hrT] at pT'; cases pT'
  | ok lT =>
  rw [hrL] at pL'; rw [hrT] at pT'
  simp only [Except.map, Except.ok.injEq] at pL' pT'
  have hc := count_agree env aenv c v hv hargs harr
  obtain ⟨cNch, -, hclose⟩ := located_lsum_printed hrs hden hN (tableOK_of tL) (tableOK_of tT)
    hrL hrT hpOK hc hwL hwT (F + 6) f₀ G₀ hf₀ hfe₀ iqRow_defs (F + 6) cN _ _ _ lpL lpT lpI lxL lxT
    lxI (by rw [pL']) (by rw [pT']) (by simp)
  -- the record base, the outcome window, and the row
  have hbase := FormalRV.Audit.IonQ.Driver.record_base (F + 6) c v hv hrecord
  have hd := outcomes_on_data F c v D hv hbase Rq hdata
  have hdN := (outcomesOnData_congr iqRow_defs locNames hde (F + 6) cN c hagree D _ hfo).mpr hd
  have hne : NoNe iqTop.outcomes := by rw [source_outcomes]; exact fun h ↦ nomatch h
  have hEt : ε + 2 * (SExpr.evalF iqRow_defs (F + 6) cN SpecText.programLterm).re ≤
      boundValue iqRow_defs (F + 6) cN iqRow_traceNormError := by
    rw [row_bounds.1]
    have h2 := twice_value iqRow_defs (F + 6) cN SpecText.programLterm
    simp only [boundValue, SExpr.evalF, Complex.add_re] at h2 ⊢
    linarith
  have hDd : D ≤ v "dim" := by omega
  exact locatedRow_ext locNames hde hagree hfa hfe hfo happ cNch hclose
    (fun ρ _ _ _ ↦ locatedGround_trace_eq hrs hN hok ρ) hDd hassm hens hout hne hdN hEt
    hle le_rfl

/-- What the printed row says of the success probability: on every admitted input, the records
hold a good pair with probability at least the printed bound minus `E` and `L`. -/
theorem success_probability {dim D : Nat} {pool' : List Nat} {c : Ctx} {F : Nat}
    {N : Square dim → Square dim}
    (h : NoisyRow iqRow iqRow_defs (F + 6) c dim D pool' iqRow_traceNormError N)
    (ρ : DensityMat dim) (hv : ValidState ρ)
    (ha : StateAssertionHolds iqRow_defs (F + 6) c dim iqRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn dim pool' ρ) :
    (SExpr.evalF iqRow_defs (F + 6) c iqBound).re -
        (SExpr.evalF iqRow_defs (F + 6) c headBound).re -
        (SExpr.evalF iqRow_defs (F + 6) c SpecText.programLterm).re ≤
      (eventProb iqRow_defs (F + 6) c dim (N ρ) iqEvent).re := by
  have h2 := (h.2.2 ρ hv ha hcl).2
  rw [row_clauses.2.2.2.2, source_outcomes] at h2
  simpa [widen, widenCmp, outcomesHolds, CmpOp.relR, SExpr.evalF] using h2

#verify_clean row_clauses
#verify_clean row_bounds
#verify_clean record_of_row
#verify_clean quiet_lib
#verify_clean program_budgetR
#verify_clean program_budget
#verify_clean outcomes_on_data
#verify_clean noise_rates
#verify_clean noise_tables
#verify_clean noise_program
#verify_clean noise_idle
#verify_clean noise_fresh
#verify_clean count_agree
#verify_clean artifact_meets_printed_spec
#verify_clean success_probability

end FormalRV.Audit.IonQ.Compilation
