import FormalRV.Audit.Zhou2025.Semantic.Compilation.EndToEnd
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.PrintedSpec
import FormalRV.Descent.Passes.RecycledReadoutBudget

/-!
# `Zhou2025.qppm` meets its own printed specification, given the source contract

The artifact's global `noise` specification (`qppm_noise_def`) and its `spec program:` row
(`qppm_tracenorm_def`), read from the file, are

    noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)
            prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)
            idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)
            frame                      : Φ~ = Φ
            N_L = NL_zhRecycled(ctrl + 1)    N_T = NT_zhRecycled(ctrl + 1)    N_I = V

    requires  …                                  (the source row's, verbatim)
    assumes   {{ |0⟩_q[0, dim) }}
    ensures   {{ … }}  within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)
    outcomes  Pr[ ehRecoverable(…) ]  ≥  (1 - ehTail(…) - 1/2^ehB) - E
                                           - (pL * N_L + pT * N_T + pI * N_I)

with `E = Σ rv_m < numMults . Σ rv_i < min(wExp, ehL+nA-rv_m·wExp) . Σ rv_d < (rv_i+rv_m·wExp)%nA .
synthEps[rv_d+2]` the synthesis error of the recycled-window readout (`recycledBound`) and
`pL * N_L + pT * N_T + pI * N_I` the located logical error, two separate terms.

`artifact_meets_printed_spec` proves the row, as parsed, for every located realisation of the
artifact with at most `V` idle locations, under the certified Clifford+T synthesis policy, from
the source contract (`SourceContract`, the one premise not yet proved).  `success_probability_value`
reads the outcome clause: the run recovers the period's lattice pair with probability at least
`1 − ehTail − 2^{−ehB} − E − L`.

There is no trace-preservation hypothesis: the machine's run preserves trace because the artifact
passes the located checker at every admitted, fitted point (`artifact_checked`).  The proof is
GE2021's (`GidneyEkera2021/Semantic/Compilation/PrintedSpec.lean`) with Zhou's budget: the
readout's requests sit in the driver's window loop (`recycledLoopR`), one per earlier bit of the
register, at depth `d + 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Zhou2025.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctEps_le_depth ctDepthL ctDepthT)
open FormalRV.Shor.EkeraHastad.RecoverEvent (recoverableTest)
open FormalRV.Audit.Zhou2025.Semantic (zhDefs zhTop zhou_resource_definitions)
open FormalRV.Audit.GidneyEkera2021.HoareReadoutEvent (recBound recBound_value)
open FormalRV.Audit.GidneyEkera2021.Compilation (twice_value countS countA count_agree)

qppm_tracenorm_def zhRow from "FormalRV/Audit/Zhou2025/Zhou2025.qppm" for "program"
qppm_noise_def zhNoise from "FormalRV/Audit/Zhou2025/Zhou2025.qppm"

/-! ## The source outcome -/

/-- The first exponent register's records, `c[readBase, readBase + nA)`. -/
def firstWord : SExpr := .bandRead .c (.var "readBase") (.add (.var "readBase") (.var "nA")) (.lit 1)

/-- The second register's records, `c[readBase + nA, readBase + nA + ehL)`. -/
def secondWord : SExpr :=
  .bandRead .c (.add (.var "readBase") (.var "nA"))
    (.add (.add (.var "readBase") (.var "nA")) (.var "ehL")) (.lit 1)

/-- The recoverable event of Ekerå's lattice step on the two exponent words. -/
def eventRec : SProp' :=
  recoverableTest (.var "ehM") (.var "ehL") (.var "ehD") (.var "ehA") (.var "ehR0") firstWord
    secondWord

/-- The source outcome: `Pr[ ehRecoverable(…) ] ≥ 1 - ehTail(…) - 1/2^ehB`, GE2021's bound. -/
theorem source_outcomes : zhTop.outcomes = .prPred eventRec .ge recBound := rfl

/-- The event's observation window ends after the two exponent-record bands. -/
theorem eventWidth_value (fuel : Nat) (c : Ctx) (rb na nb : Nat)
    (hrb : c.lookupVar "readBase" = (rb : ℂ)) (hna : c.lookupVar "nA" = (na : ℂ))
    (hL : c.lookupVar "ehL" = (nb : ℂ)) :
    eventWidth zhDefs fuel c eventRec = rb + na + nb := by
  simp [eventWidth, eventRec, recoverableTest, firstWord, secondWord, SProp'.cBands,
    SExpr.cBands, evalF_add_any, evalF_var_any, hrb, hna, hL, ← Nat.cast_add,
    FormalRV.QParamSpec.BasisRail.toN_cast]

/-! ## The printed row -/

/-- The artifact's row states the source row's clauses, text for text, and its outcome bound
relaxed by the recycled readout's synthesis budget, then by the located logical-error term. -/
theorem row_clauses :
    zhRow.requires = zhTop.requires ∧ zhRow.assumes = zhTop.assumes ∧
      zhRow.ensures = zhTop.ensures ∧ zhRow.qWidth = zhTop.qWidth ∧
      zhRow.outcomes = widen lsumE (widen recycledBound zhTop.outcomes) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- …against the source's `define` table. -/
theorem row_defs : zhRow_defs = zhDefs := rfl

/-- The printed trace-norm bound is the readout's synthesis budget plus twice the located
logical-error term, and the row carries no other error suffix. -/
theorem row_bounds :
    zhRow_traceNormError = some (.add recycledBound (.mul (.lit 2) lsumE)) ∧
      zhRow_outcomeError = none :=
  ⟨rfl, rfl⟩

/-! ## The synthesis requests of the artifact -/

/-- The library outside the driver requests no synthesis. -/
def quietGadgets : List String :=
  (zhArtifact.gadgets.map (·.name)).filter (fun n ↦ n != "zhRecycled")

theorem quiet_lib : LibRotFree zhArtifact.gadgets quietGadgets = true := by
  qppm_kernel_rfl

/-- The program's symbolic budget, depth by depth: the driver's readout, under the call of
`zhRecycled` at the record base `ctrl + 1`. -/
theorem program_budgetR :
    (reqOf zhArtifact.gadgets quietGadgets 64 zhArtifact.prog).map ReqE.norm =
      some (.call ["cb"] [.add (.var "ctrl") (.lit 1)] recycledLoopR) := by
  qppm_kernel_rfl

/-- ★★ **The instantiated artifact's certified synthesis budget, depth by depth**: at most
`recycledWeight ctDepthEps` over the `ehL + nA` exponent bits, at every parameter point and fuel at
which it instantiates. -/
theorem program_budget (aenv : ArrEnv) (f : Nat) (env : VarEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    {Gp : List QParamPPMAST} (hinst : inst zhArtifact.gadgets aenv f env zhArtifact.prog = some Gp) :
    budget (ctEps aenv) Gp ≤
      recycledWeight ctDepthEps (v "numMults") (v "wExp") (v "ehL" + v "nA") (v "nA") := by
  refine (budget_of_reqOf (ctEps aenv) quiet_lib ctDepthEps
    (fun q e he ↦ ctEps_le_depth aenv q e he) hinst program_budgetR).trans (le_of_eq ?_)
  rw [ReqE.eval]
  have e : ∀ s, s ≠ "dim" →
      (Option.map (fun x ↦ x.2) (List.find? (fun p ↦ p.1 == s) env)).getD 0 = v s :=
    fun s hs ↦ by simpa [nexpr_eval] using hargs s hs
  apply recycledLoopR_eval
  all_goals simp [nexpr_eval, e "numMults" (by decide), e "wExp" (by decide),
    e "ehL" (by decide), e "nA" (by decide)]

/-! ## The outcome records are data -/

/-- The success event reads records below the data bound. -/
theorem outcomes_on_data (F : Nat) (c : Ctx) (v : String → Nat) (D : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hbase : c.recBase = v "ctrl" + 1) (Rq : ZhReq v)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D) :
    OutcomesOnData zhRow_defs (F + 6) c D zhTop.outcomes := by
  rw [source_outcomes]
  show c.recBase + eventWidth zhRow_defs (F + 6) c eventRec ≤ D
  rw [row_defs, eventWidth_value (F + 6) c (v "readBase") (v "nA") (v "ehL") (hv _) (hv _) (hv _),
    hbase]
  have := Rq.recS
  omega

/-! ## The printed specification -/

/-- ★ **The printed rate declarations** are the ones the theorem assumes. -/
theorem noise_rates : zhNoise.rates = NoiseSurface.paperRates := by decide

/-- ★ **The printed count functions are the gadgets'**: the kernel renders every gadget's counts
and compares them with the noise block's definitions. -/
theorem noise_tables :
    tableOKB .L zhArtifact.gadgets zhNoise.defs countS countA = true ∧
      tableOKB .T zhArtifact.gadgets zhNoise.defs countS countA = true := by
  constructor <;> qppm_kernel_rfl

/-- ★ **The printed `N_L`, `N_T` are the program's counts.** -/
theorem noise_program :
    (renderLin .L zhArtifact.prog).map Lin.toExpr = .ok zhNoise.nL ∧
      (renderLin .T zhArtifact.prog).map Lin.toExpr = .ok zhNoise.nT ∧
      pOK countS countA zhArtifact.prog = true := by
  refine ⟨?_, ?_, ?_⟩ <;> qppm_kernel_rfl

/-- ★ **The printed `N_I` is the idle bound `V`**, a free name of the noise specification. -/
theorem noise_idle : zhNoise.nI = .var "V" := rfl

open FormalRV.QParamSpec.QParamSpec.CtxCongr in
/-- The row's clauses and definitions read no name of the noise specification. -/
theorem noise_fresh :
    DefEnvFresh zhRow_defs locNames ∧
      FreshOff locNames (stateVarsOf zhTop.assumes) ∧
      FreshOff locNames (stateVarsOf zhTop.ensures) ∧
      FreshOff locNames (outcomesVarsOf zhTop.outcomes) := by
  refine ⟨defEnvFresh_ofK ?_, stateFresh_ofK ?_, stateFresh_ofK ?_, outcomesFresh_ofK ?_⟩ <;>
    qppm_kernel_rfl

/-- The row's record base is the quantum width, `ctrl + 1`. -/
theorem record_base (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hrecord : ∃ width, zhTop.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF zhDefs (F + 6) c width)) :
    c.recBase = v "ctrl" + 1 := by
  obtain ⟨width, hw, hc⟩ := hrecord
  rw [show zhTop.qWidth = some (.add (.var "ctrl") (.lit 1)) from rfl, Option.some.injEq] at hw
  subst hw
  rw [hc, evalF_add_nat _ _ _ _ _ (v "ctrl") 1 (by rw [evalF_var_any, hv])
    (by rw [evalF_lit_any]), FormalRV.QParamSpec.BasisRail.toN_cast]

/-- ★★★★★★★ **`Zhou2025.qppm` meets its own printed `spec program:` row on a machine with located
logical errors, given the source contract**, as parsed from the file.

At every parameter point meeting the row's parsed `requires`, with the context's `synthEps` table
at least the certified error of a request of each depth (`ctDepthEps`), its `synthBits` and
`tSynth` tables at least the Clifford+T policy's steps of each depth (`ctDepthL`, `ctDepthT`), and
the row read at a fuel at which the program instantiates, whenever the artifact's footprint fits
the machine: the ideal program denotes a channel, and for all rates `pL, pT, pI ≥ 0`, every idle
bound `V` and every located realisation `N` of the program with at most `V` idle locations, the
row holds of `N` in the row's context with the noise specification's names bound
(`ensures … within ||Tr_anc(.)||_1 <= E + 2·L`,
`outcomes Pr[ ehRecoverable(…) ] ≥ (1 - ehTail(…) - 1/2^ehB) - E - L`). -/
theorem artifact_meets_printed_spec
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, zhRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF zhRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds zhRow_defs (F + 6) c zhRow.requires)
    (hsrc : SourceContract F env aenv c (v "dim"))
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst zhArtifact.gadgets aenv f₀ env zhArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrl" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) zhArtifact.gadgets f F' aenv ab mb ma env
      zhArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) zhArtifact.gadgets f F' aenv ab mb ma env
      zhArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom (v "dim"),
      groundDenote (ctPolicy aenv) zhArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        zhArtifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N : Square (v "dim") → Square (v "dim")),
      LocatedGround rs (ctPolicy aenv) zhArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        zhArtifact.prog N V →
      LocatedRow zhRow zhRow_defs (F + 6)
        (withLoc c rs.pL rs.pT rs.pI (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nL)
          (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nT) (V : ℂ))
        (v "dim") D (pool ma mb (mb + r)) zhRow_traceNormError N := by
  obtain ⟨hreqs, hassm, hens, hwidth, hout⟩ := row_clauses
  rw [hreqs, row_defs] at hreq
  rw [hwidth, row_defs] at hrecord
  have hE := artifact_meets_spec_e2e F env aenv c v hv hargs hreq hsrc D Bmax Rmax ab mb ma hdata
    hD hA hR hM
  refine ⟨hE.1, fun f F' sites r hfit hsites hrec ↦ ?_⟩
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ := hE.2 f F' sites r hfit hsites hrec
  have hok := artifact_checked F env aenv c v hv hargs hreq D Bmax Rmax ab mb ma hdata hD hA hR hM
    f F' sites r hfit hsites hrec
  refine ⟨⟨actual, hden⟩, fun rs hrs V N hN ↦ ?_⟩
  set cN := withLoc c rs.pL rs.pT rs.pI (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nL)
    (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nT) (V : ℂ) with hcN
  have hagree := withLoc_agree c rs.pL rs.pT rs.pI (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nL)
    (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nT) (V : ℂ)
  obtain ⟨lpL, lpT, lpI, lxL, lxT, lxI⟩ := withLoc_lookups c rs.pL rs.pT rs.pI
    (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nL) (SExpr.evalF zhNoise.defs (F + 6) c zhNoise.nT)
    (V : ℂ)
  obtain ⟨hde, hfa, hfe, hfo⟩ := noise_fresh
  -- the synthesis error is at most the printed `E`, read in the noisy context
  have hvN : ∀ s, s ∉ locNames → cN.lookupVar s = (v s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hv s)
  have Rq := zh_req_of_requires F c v hv hreq
  have hbudget := program_budget aenv f env v hargs hinst
  have hfitW : ∀ m < v "numMults", m * v "wExp" ≤ v "ehL" + v "nA" := by
    intro m hm
    have h1 := Rq.nM
    have h2 := Rq.wExp
    have h3 : v "numMults" * v "wExp" ≤ v "nA" + v "ehL" + v "wExp" - 1 := by
      rw [h1]; exact Nat.div_mul_le_self _ _
    have h4 : m * v "wExp" + v "wExp" ≤ v "numMults" * v "wExp" :=
      FormalRV.Audit.GidneyEkera2021.Compilation.Admission.mul_step _ hm
    omega
  have hbound := recycledBound_ge_weight zhRow_defs (F + 6) cN (v "numMults") (v "wExp") (v "ehL")
    (v "nA") ctDepthEps (hvN _ (by decide)) (hvN _ (by decide)) (hvN _ (by decide))
    (hvN _ (by decide)) (by have := Rq.nA; have := Rq.ehM; omega) hfitW hsyn
  have hle : ε ≤ (SExpr.evalF zhRow_defs (F + 6) cN recycledBound).re :=
    hε.trans (hbudget.trans hbound)
  -- the located error is at most twice the printed term
  obtain ⟨f₀, G₀, hf₀, hfe₀⟩ := hfuel
  obtain ⟨tL, tT⟩ := noise_tables
  obtain ⟨pL', pT', hpOK⟩ := noise_program
  cases hrL : renderLin .L zhArtifact.prog with
  | error e => rw [hrL] at pL'; cases pL'
  | ok lL =>
  cases hrT : renderLin .T zhArtifact.prog with
  | error e => rw [hrT] at pT'; cases pT'
  | ok lT =>
  rw [hrL] at pL'; rw [hrT] at pT'
  simp only [Except.map, Except.ok.injEq] at pL' pT'
  have hc := count_agree env aenv c v T tb hv hargs hTT hTB hT hB
  obtain ⟨cNch, -, hclose⟩ := located_lsum_printed hrs hden hN (tableOK_of tL) (tableOK_of tT)
    hrL hrT hpOK hc hwL hwT (F + 6) f₀ G₀ hf₀ hfe₀ zhRow_defs (F + 6) cN _ _ _ lpL lpT lpI lxL lxT
    lxI (by rw [pL']) (by rw [pT']) (by simp)
  -- the record base, the outcome window, and the row
  have hbase := record_base F c v hv hrecord
  have hd := outcomes_on_data F c v D hv hbase Rq hdata
  have hdN := (outcomesOnData_congr zhRow_defs locNames hde (F + 6) cN c hagree D _ hfo).mpr hd
  have hne : NoNe zhTop.outcomes := by rw [source_outcomes]; exact fun h ↦ nomatch h
  have hEt : ε + 2 * (SExpr.evalF zhRow_defs (F + 6) cN lsumE).re ≤
      boundValue zhRow_defs (F + 6) cN zhRow_traceNormError := by
    rw [row_bounds.1]
    have h2 := twice_value zhRow_defs (F + 6) cN lsumE
    simp only [boundValue, SExpr.evalF, Complex.add_re] at h2 ⊢
    linarith
  exact locatedRow_ext locNames hde hagree hfa hfe hfo happ cNch hclose
    (fun ρ _ _ _ ↦ locatedGround_trace_eq hrs hN hok ρ) (by omega) hassm hens hout hne hdN hEt
    hle le_rfl

/-- What the printed row says of the success probability: on every admitted input, the outcome is
recoverable (`ehRecoverable(…)`) with probability at least the printed bound minus `E` and `L`. -/
theorem success_probability {dim D : Nat} {pool' : List Nat} {c : Ctx} {F : Nat}
    {N : Square dim → Square dim}
    (h : LocatedRow zhRow zhRow_defs (F + 6) c dim D pool' zhRow_traceNormError N)
    (ρ : DensityMat dim) (hv : ValidState ρ)
    (ha : StateAssertionHolds zhRow_defs (F + 6) c dim zhRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn dim pool' ρ) :
    (SExpr.evalF zhRow_defs (F + 6) c recBound).re -
        (SExpr.evalF zhRow_defs (F + 6) c recycledBound).re -
        (SExpr.evalF zhRow_defs (F + 6) c lsumE).re ≤
      (eventProb zhRow_defs (F + 6) c dim (N ρ) eventRec).re := by
  have h2 := (h.2.2 ρ hv ha hcl).2
  rw [row_clauses.2.2.2.2, source_outcomes] at h2
  simpa [widen, widenCmp, outcomesHolds, CmpOp.relR, SExpr.evalF] using h2

/-- ★★ **The printed success bound, evaluated**: the outcome is recoverable by Ekerå's lattice step
with probability at least `1 − ehTail(ℓ, m, A, r₀) − 2^{−B} − E − L`, the names `ehM, ehL, ehA,
ehR0, ehB` read in the row's context. -/
theorem success_probability_value {dim D : Nat} {pool' : List Nat} {c : Ctx} {F : Nat}
    {N : Square dim → Square dim}
    (h : LocatedRow zhRow zhRow_defs (F + 6) c dim D pool' zhRow_traceNormError N)
    (ρ : DensityMat dim) (hv : ValidState ρ)
    (ha : StateAssertionHolds zhRow_defs (F + 6) c dim zhRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn dim pool' ρ) (m ℓ A r B : Nat) (h5 : 5 ≤ ℓ + m)
    (hM : c.lookupVar "ehM" = (m : ℂ)) (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hA : c.lookupVar "ehA" = (A : ℂ)) (hR : c.lookupVar "ehR0" = (r : ℂ))
    (hB : c.lookupVar "ehB" = (B : ℂ)) :
    1 - FormalRV.Shor.EkeraHastad.Recover.ehTail ℓ m A r - 1 / 2 ^ B -
        (SExpr.evalF zhRow_defs (F + 6) c recycledBound).re -
        (SExpr.evalF zhRow_defs (F + 6) c lsumE).re ≤
      (eventProb zhRow_defs (F + 6) c dim (N ρ) eventRec).re := by
  have h1 := success_probability h ρ hv ha hcl
  rw [row_defs, zhou_resource_definitions] at h1 ⊢
  rw [recBound_value (F + 5) c m ℓ A r B h5 hM hL hA hR hB] at h1
  exact h1

#verify_clean source_outcomes
#verify_clean eventWidth_value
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

end FormalRV.Audit.Zhou2025.Compilation
