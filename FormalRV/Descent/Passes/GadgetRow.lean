import FormalRV.Descent.Passes.SpecText
import FormalRV.Descent.Passes.Noise.LocatedAdmit
import FormalRV.Descent.Passes.Ground.GroundSpec
import FormalRV.Descent.Passes.Noise.NoisyCongr
import FormalRV.Descent.Passes.CczLeaf.CliffordT

/-!
# A compiled gadget meets its printed located row

Every gadget row of a `.qppm` artifact states its own synthesis and logical error:

    ensures  A  within ||Tr_anc(.)||_1 <= E_g + 2 * (pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I)
    outcomes Pr[ P ] ≥ q - E_g - (pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I)

(`SpecText.transportRow` with `gadgetLterm g xs`; `E_g` absent when it is `0`; `=` outcomes split).
`gadget_row_located` proves that row for the gadget's ground program — the source call
`cg` of the gadget, compiled by the pass chain over the compiled library — on the located-noise
machine: at every parameter point where the source row holds (`SemanticAt`, the hypothesis the
papers' `EndToEnd` uses for the program), the call is admitted (`AdmitL`/`AdmitCall`, which
`AdmitContract.callK_admit` gives from the gadget's contract) and its footprint fits the layout,
every located realisation with at most `V` idle locations meets `NoisyRow` of the transported row,
the bound read through the gadget's own count functions `NL_g`, `NT_g` at its formals.

The row is read in one definition table `de`: the source row's `define`s and the noise block's count
functions (`TableOK` in `de`).  An instantiation builds `de` from the two tables and moves the
source row's proof onto it with the define-table congruence (`DefEnvCongr`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Descent.Passes.GadgetRow

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.SpecText
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthL ctDepthT ground_endpoint_ct)
open scoped ComplexOrder

variable {dim : Nat}

/-! ## The relaxed outcomes -/

theorem noNe_of_noNeB : ∀ o : Outcomes, noNeB o = true → NoNe o
  | .none, _ => trivial
  | .prCmp _ _ op _, h => by cases op <;> simp_all [noNeB, NoNe]
  | .prPred _ op _, h => by cases op <;> simp_all [noNeB, NoNe]
  | .and l r, h => by
      simp only [noNeB, Bool.and_eq_true] at h
      exact ⟨noNe_of_noNeB l h.1, noNe_of_noNeB r h.2⟩

theorem holds_widen_nestRight (de : DefEnv) (fuel : Nat) (c : Ctx) (ρ : DensityMat dim)
    (L : SExpr) : ∀ os : List Outcomes,
      outcomesHolds de fuel c dim ρ (widen L (nestRight os)) ↔
        ∀ o ∈ os, outcomesHolds de fuel c dim ρ (widen L o)
  | [] => by simp [nestRight, widen, outcomesHolds]
  | [o] => by simp [nestRight]
  | o :: o' :: os => by
      show outcomesHolds de fuel c dim ρ (widen L (.and o (nestRight (o' :: os)))) ↔ _
      simp only [widen, outcomesHolds, holds_widen_nestRight de fuel c ρ L (o' :: os),
        List.mem_cons, forall_eq_or_imp]

theorem holds_widen_conjuncts (de : DefEnv) (fuel : Nat) (c : Ctx) (ρ : DensityMat dim)
    (L : SExpr) : ∀ o : Outcomes,
      (∀ x ∈ conjuncts o, outcomesHolds de fuel c dim ρ (widen L x)) ↔
        outcomesHolds de fuel c dim ρ (widen L o)
  | .and l r => by
      simp only [conjuncts, List.mem_append, widen, outcomesHolds]
      rw [← holds_widen_conjuncts de fuel c ρ L l, ← holds_widen_conjuncts de fuel c ρ L r]
      constructor
      · intro h; exact ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩
      · rintro ⟨hl, hr⟩ x (hx | hx)
        exacts [hl x hx, hr x hx]
  | .none => by simp [conjuncts]
  | .prCmp _ _ _ _ => by simp [conjuncts]
  | .prPred _ _ _ => by simp [conjuncts]

/-- Relaxing a re-nested clause says what relaxing the clause says. -/
theorem holds_widen_renest (de : DefEnv) (fuel : Nat) (c : Ctx) (ρ : DensityMat dim)
    (L : SExpr) (o : Outcomes) :
    outcomesHolds de fuel c dim ρ (widen L (renest o)) ↔
      outcomesHolds de fuel c dim ρ (widen L o) := by
  rw [renest, holds_widen_nestRight, holds_widen_conjuncts]

/-- A relaxation by the literal `0` first changes nothing. -/
theorem holds_widen_zero (de : DefEnv) (fuel : Nat) (c : Ctx) (ρ : DensityMat dim)
    (L : SExpr) : ∀ o : Outcomes,
      outcomesHolds de fuel c dim ρ (widen L (widen (.lit 0) o)) →
        outcomesHolds de fuel c dim ρ (widen L o)
  | .none, h => h
  | .prCmp _ _ op _, h => by
      cases op <;> simpa [widen, widenCmp, outcomesHolds, SExpr.evalF] using h
  | .prPred _ op _, h => by
      cases op <;> simpa [widen, widenCmp, outcomesHolds, SExpr.evalF] using h
  | .and l r, h => ⟨holds_widen_zero de fuel c ρ L l h.1, holds_widen_zero de fuel c ρ L r h.2⟩

/-! ## What the transport of a row says -/

/-- **The transported row**: the source's `assumes` and `ensures`, the located bound, and the
outcomes relaxed by `E` (when there is a budget), then by `l`, re-nested. -/
theorem transportRow_spec {src : SpecBlock} {u : String} {E : Option SExpr} {l : SExpr}
    {r' : Row} (h : transportRow (Row.ofBlock src none) u E (some l) = some r') :
    r'.assumes = src.assumes ∧ r'.ensures = src.ensures ∧ r'.bound = some (locBound E l) ∧
      noNeB src.outcomes = true ∧
      r'.outcomes = (match E with
        | none => renest (widen l src.outcomes)
        | some e => renest (widen l (renest (widen e src.outcomes)))) := by
  unfold transportRow Row.ofBlock at h
  simp only at h
  cases hb : src.ensures.bind (·.err) with
  | some _ => simp [hb] at h
  | none =>
    simp only [hb] at h
    cases E with
    | none =>
      unfold relax at h
      by_cases hn : noNeB src.outcomes = true
      · simp only [hn, ite_true, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨rfl, rfl, rfl, hn, rfl⟩
      · simp [hn] at h
    | some e =>
      unfold relax at h
      by_cases hn : noNeB src.outcomes = true
      · simp only [hn, ite_true, Option.bind_some] at h
        by_cases hn' : noNeB (renest (widen e src.outcomes)) = true
        · simp only [hn', ite_true, Option.map_some, Option.some.injEq] at h
          subst h
          exact ⟨rfl, rfl, rfl, hn, rfl⟩
        · simp [hn'] at h
      · simp [hn] at h

/-! ## The value of the gadget's term -/

theorem varsOf_app_vars (f : String) (xs : List String) :
    SExpr.varsOf (.app f (xs.map SExpr.var)) = xs := by
  simp only [SExpr.varsOf, List.map_map]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [ih]
    simp [SExpr.varsOf]

/-- **The gadget's printed term is at least its located sum**, in a context binding the rates and
`N_I`, the count functions read at the formals. -/
theorem gadgetLterm_value (de : DefEnv) (F : Nat) (c : Ctx) (g : String) (xs : List String)
    (pL pT pI : ℝ) (xI : ℂ) (hL0 : 0 ≤ pL) (hT0 : 0 ≤ pT) (hI0 : 0 ≤ pI)
    (hpL : c.lookupVar "pL" = (pL : ℂ)) (hpT : c.lookupVar "pT" = (pT : ℂ))
    (hpI : c.lookupVar "pI" = (pI : ℂ)) (hxI : c.lookupVar "N_I" = xI)
    (nL nT v : Nat)
    (hL : (nL : ℝ) ≤ (SExpr.evalF de F c (.app ("NL_" ++ countIdent g) (xs.map SExpr.var))).re)
    (hT : (nT : ℝ) ≤ (SExpr.evalF de F c (.app ("NT_" ++ countIdent g) (xs.map SExpr.var))).re)
    (hI : (v : ℝ) ≤ xI.re) :
    pL * nL + pT * nT + pI * v ≤ (SExpr.evalF de F c (gadgetLterm g xs)).re := by
  have e : SExpr.evalF de F c (gadgetLterm g xs) =
      (pL : ℂ) * SExpr.evalF de F c (.app ("NL_" ++ countIdent g) (xs.map SExpr.var)) +
      (pT : ℂ) * SExpr.evalF de F c (.app ("NT_" ++ countIdent g) (xs.map SExpr.var)) +
      (pI : ℂ) * xI := by
    simp only [gadgetLterm, evalF_add_any, evalF_mul_any, evalF_var_any, hpL, hpT, hpI, hxI]
  rw [e]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  have a := mul_le_mul_of_nonneg_left hL hL0
  have b := mul_le_mul_of_nonneg_left hT hT0
  have d := mul_le_mul_of_nonneg_left hI hI0
  linarith

/-! ## The theorem -/

/-- **A compiled gadget meets its printed located row.**

`cg` is the gadget's source call (`call g(xs)`), `Tg` its compilation; the library `L` is the
source library compiled gadget by gadget.  At a parameter point where

* the source row `src` holds of the source call (`hsrc`), read in the definition table `de`, which
  also holds the noise block's count functions (`hTL`, `hTT`);
* the call is admitted to call depth `n` (`hadm`) and the layout is `D ≤ ab`, `ab + Bmax ≤ mb`,
  `mb + Rmax ≤ ma < dim`;
* the instantiated call's synthesis budget is at most the printed `E_g` (`hbud`), the context's
  `synthBits`/`tSynth` tables at least the Clifford+T policy's steps (`hwL`, `hwT`), and the row is
  read at a fuel at which the call instantiates (`hfuel`);
* the printed row is the transport of the source row (`hrow`) with the gadget's term
  `gadgetLterm g xs`, and the call's count expressions are `NL_g(xs)`, `NT_g(xs)` (`hcL`, `hcT`);

the call's footprint is computed, and at every fuel where it fits, for all rates `pL, pT, pI ≥ 0`,
every idle bound `V`, any values of `N_L`, `N_T`, and every located realisation `N` with at most `V`
idle locations, the printed row holds of `N` in the row's context with `pL`, `pT`, `pI`, `N_I = V`
bound (`withLoc`).  Every Toffoli form but `.andOpen` (`hand`), whose runs are sound against
`AndL` rather than the source's execution. -/
theorem gadget_row_located_with
    (ccz : Bool) (tof : TofForm)
    {gs : GadgetEnv} {L : PPMGadgetEnv} (hgs : GadgetsOK gs) (hlib : LibCompiledW ccz tof gs L)
    {cg : Circ} {Tg : QParamPPMAST} (hTg : compileKW ccz tof cg = some Tg)
    (hshift : rawShiftFree cg = true) {ae : ArrEnv} {D Bmax Rmax ab mb ma : Nat} {env : VarEnv}
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict cg = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R)
    {src : SpecBlock} {de : DefEnv} {F : Nat} {c : Ctx}
    (hsrc : ∀ Cs : BaseCom dim, GAt gs ae dim env 0 cg Cs → SemanticAt src de F c dim Cs)
    (hdata : OutcomesOnData de F c D src.outcomes)
    (hde : DefEnvFresh de locNames) (hfa : FreshOff locNames (stateVarsOf src.assumes))
    (hfe : FreshOff locNames (stateVarsOf src.ensures))
    (hfo : FreshOff locNames (outcomesVarsOf src.outcomes))
    {S A : List String} (hTL : TableOK .L (printedLib L) de S A)
    (hTT : TableOK .T (printedLib L) de S A)
    {lL lT : Lin} (hrL : renderLin .L (printed Tg) = .ok lL)
    (hrT : renderLin .T (printed Tg) = .ok lT)
    (hp : pOK S A (printed Tg) = true) (hc : AgreeOff S A env ae c)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst (printedLib L) ae f₀ env (printed Tg) = some G₀ ∧ f₀ ≤ F)
    {g : String} {xs : List String} {Eopt : Option SExpr} {r' : Row}
    (hrow : transportRow (Row.ofBlock src none) g Eopt (some (gadgetLterm g xs)) = some r')
    (hcL : lL.toExpr = .app ("NL_" ++ countIdent g) (xs.map SExpr.var))
    (hcT : lT.toExpr = .app ("NT_" ++ countIdent g) (xs.map SExpr.var))
    (hfx : FreshOff locNames xs)
    (hfE : FreshOff locNames ((Eopt.map SExpr.varsOf).getD []))
    (hbud : ∀ f Gp, inst (printedLib L) ae f env (printed Tg) = some Gp →
      budget (ctEps ae) Gp ≤ boundValue de F c Eopt)
    (row : SpecBlock) (hra : row.assumes = r'.assumes) (hre : row.ensures = r'.ensures)
    (hro : row.outcomes = r'.outcomes) (hand : tof ≠ .andOpen := by decide) :
    (∃ f F' sites r, groundFit (ctPolicy ae) (printedLib L) f F' ae ab mb ma env (printed Tg) =
      some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy ae) (printedLib L) f F' ae ab mb ma env (printed Tg) =
      some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (xL xT : ℂ) (N : Square dim → Square dim),
      LocatedGround rs (ctPolicy ae) (printedLib L) f F' ae dim ab mb ma env (printed Tg) N V →
      NoisyRow row de F (withLoc c rs.pL rs.pT rs.pI xL xT (V : ℂ)) dim D (pool ma mb (mb + r))
        r'.bound N := by
  have hE := CliffordT.ground_endpoint_ct_with ccz tof gs L ae dim D Bmax Rmax ab mb ma env cg Tg
    hgs hlib hTg hshift hD hA hR hM n hadm hand
  refine ⟨hE.1, fun f F' sites r hfit hsites hrec rs hrs V xL xT N hN ↦ ?_⟩
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    endpoint_spec hE hsrc f F' sites r hfit hsites hrec
  have hok := groundOKB_of_admitted_with ccz tof gs L ae dim D Bmax Rmax ab mb ma env cg Tg hlib hTg
    hD hA hR hM n hadm f F' sites r hfit hsites hrec
  -- the counts
  obtain ⟨f₀, G₀, hf₀, hfe₀⟩ := hfuel
  obtain ⟨cNch, -, nL, nT, sL, sT, hb⟩ := located_counts_printed hrs hden hN hTL hTT hrL hrT hp hc
    hwL hwT F f₀ G₀ hf₀ hfe₀
  set cN := withLoc c rs.pL rs.pT rs.pI xL xT (V : ℂ) with hcN
  have hagree := withLoc_agree c rs.pL rs.pT rs.pI xL xT (V : ℂ)
  obtain ⟨lpL, lpT, lpI, -, -, lxI⟩ := withLoc_lookups c rs.pL rs.pT rs.pI xL xT (V : ℂ)
  have hvx : FreshOff locNames
    (SExpr.varsOf (.app ("NL_" ++ countIdent g) (xs.map SExpr.var))) := by
    rw [varsOf_app_vars]; exact hfx
  have hvxT : FreshOff locNames
    (SExpr.varsOf (.app ("NT_" ++ countIdent g) (xs.map SExpr.var))) := by
    rw [varsOf_app_vars]; exact hfx
  have eL : SExpr.evalF de F cN (.app ("NL_" ++ countIdent g) (xs.map SExpr.var)) =
      SExpr.evalF de F c lL.toExpr := by
    rw [hcL]; exact evalF_congr_off de locNames hde F _ hvx cN c hagree
  have eT : SExpr.evalF de F cN (.app ("NT_" ++ countIdent g) (xs.map SExpr.var)) =
      SExpr.evalF de F c lT.toExpr := by
    rw [hcT]; exact evalF_congr_off de locNames hde F _ hvxT cN c hagree
  set lam : ℝ := rs.pL * nL + rs.pT * nT + rs.pI * V with hlam
  have hlg : lam ≤ (SExpr.evalF de F cN (gadgetLterm g xs)).re :=
    gadgetLterm_value de F cN g xs rs.pL rs.pT rs.pI (V : ℂ) hrs.1 hrs.2.1 hrs.2.2 lpL lpT lpI lxI
      nL nT V (by rw [eL]; exact sL) (by rw [eT]; exact sT) (by simp)
  -- the synthesis budget, read in the row's context
  have hbudN : ε ≤ boundValue de F cN Eopt := by
    refine (hε.trans (hbud f Gp hinst)).trans (le_of_eq ?_)
    cases Eopt with
    | none => rfl
    | some e =>
      simp only [boundValue]
      rw [evalF_congr_off de locNames hde F e (by simpa using hfE) cN c hagree]
  -- the transported row
  obtain ⟨ha, he, hbd, hne, ho⟩ := transportRow_spec hrow
  have hdim : D ≤ dim := by omega
  have hdN := (outcomesOnData_congr de locNames hde F cN c hagree D _ hfo).mpr hdata
  let E0 : SExpr := Eopt.getD (.lit 0)
  have hE0 : ε ≤ (SExpr.evalF de F cN E0).re := by
    cases Eopt with
    | none => simpa [E0, boundValue, SExpr.evalF] using hbudN
    | some e => simpa [E0, boundValue] using hbudN
  have hEt : ε + 2 * lam ≤ boundValue de F cN r'.bound := by
    rw [hbd]
    cases Eopt with
    | none =>
      have : ε ≤ 0 := by simpa [boundValue] using hbudN
      simp only [locBound, boundValue, evalF_mul_any, evalF_lit_any, Complex.mul_re]
      simp
      linarith
    | some e =>
      have h1 : ε ≤ (SExpr.evalF de F cN e).re := by simpa [boundValue] using hbudN
      simp only [locBound, boundValue, evalF_add_any, evalF_mul_any, evalF_lit_any, Complex.add_re,
        Complex.mul_re]
      simp
      linarith
  let row0 : SpecBlock :=
    { src with outcomes := widen (gadgetLterm g xs) (widen E0 src.outcomes) }
  have h0 : NoisyRow row0 de F cN dim D (pool ma mb (mb + r)) r'.bound N :=
    locatedRow_ext locNames hde hagree hfa hfe hfo happ cNch hb
      (fun ρ _ _ _ ↦ locatedGround_trace_eq hrs hN hok ρ) hdim rfl rfl rfl (noNe_of_noNeB _ hne)
      hdN hEt hE0 hlg
  refine ⟨by rw [hra, ha]; exact h0.1, by rw [hre, he]; exact h0.2.1, fun ρ hv hassm hcl ↦ ?_⟩
  rw [hra, ha] at hassm
  obtain ⟨hens, hout⟩ := h0.2.2 ρ hv hassm hcl
  refine ⟨by rw [hre, he]; exact hens, ?_⟩
  rw [hro, ho]
  cases Eopt with
  | none =>
    exact (renest_holds de F cN (N ρ) _).mpr
      (holds_widen_zero de F cN (N ρ) (gadgetLterm g xs) src.outcomes hout)
  | some e =>
    exact (renest_holds de F cN (N ρ) _).mpr
      ((holds_widen_renest de F cN (N ρ) (gadgetLterm g xs) _).mpr hout)

/-- `gadget_row_located_with` without the window rules (`S-CCZ`, `S-CCX` off). -/
theorem gadget_row_located
    {gs : GadgetEnv} {L : PPMGadgetEnv} (hgs : GadgetsOK gs) (hlib : LibCompiled gs L)
    {cg : Circ} {Tg : QParamPPMAST} (hTg : compileK cg = some Tg) (hshift : rawShiftFree cg = true)
    {ae : ArrEnv} {D Bmax Rmax ab mb ma : Nat} {env : VarEnv}
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict cg = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R)
    {src : SpecBlock} {de : DefEnv} {F : Nat} {c : Ctx}
    (hsrc : ∀ Cs : BaseCom dim, GAt gs ae dim env 0 cg Cs → SemanticAt src de F c dim Cs)
    (hdata : OutcomesOnData de F c D src.outcomes)
    (hde : DefEnvFresh de locNames) (hfa : FreshOff locNames (stateVarsOf src.assumes))
    (hfe : FreshOff locNames (stateVarsOf src.ensures))
    (hfo : FreshOff locNames (outcomesVarsOf src.outcomes))
    {S A : List String} (hTL : TableOK .L (printedLib L) de S A)
    (hTT : TableOK .T (printedLib L) de S A)
    {lL lT : Lin} (hrL : renderLin .L (printed Tg) = .ok lL)
    (hrT : renderLin .T (printed Tg) = .ok lT)
    (hp : pOK S A (printed Tg) = true) (hc : AgreeOff S A env ae c)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst (printedLib L) ae f₀ env (printed Tg) = some G₀ ∧ f₀ ≤ F)
    {g : String} {xs : List String} {Eopt : Option SExpr} {r' : Row}
    (hrow : transportRow (Row.ofBlock src none) g Eopt (some (gadgetLterm g xs)) = some r')
    (hcL : lL.toExpr = .app ("NL_" ++ countIdent g) (xs.map SExpr.var))
    (hcT : lT.toExpr = .app ("NT_" ++ countIdent g) (xs.map SExpr.var))
    (hfx : FreshOff locNames xs)
    (hfE : FreshOff locNames ((Eopt.map SExpr.varsOf).getD []))
    (hbud : ∀ f Gp, inst (printedLib L) ae f env (printed Tg) = some Gp →
      budget (ctEps ae) Gp ≤ boundValue de F c Eopt)
    (row : SpecBlock) (hra : row.assumes = r'.assumes) (hre : row.ensures = r'.ensures)
    (hro : row.outcomes = r'.outcomes) :
    (∃ f F' sites r, groundFit (ctPolicy ae) (printedLib L) f F' ae ab mb ma env (printed Tg) =
      some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy ae) (printedLib L) f F' ae ab mb ma env (printed Tg) =
      some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (xL xT : ℂ) (N : Square dim → Square dim),
      LocatedGround rs (ctPolicy ae) (printedLib L) f F' ae dim ab mb ma env (printed Tg) N V →
      NoisyRow row de F (withLoc c rs.pL rs.pT rs.pI xL xT (V : ℂ)) dim D (pool ma mb (mb + r))
        r'.bound N :=
  gadget_row_located_with false .off hgs ((libCompiledW_false gs L).2 hlib)
    ((compileKW_false _).trans hTg) hshift hD hA hR hM n hadm hsrc hdata hde hfa hfe hfo hTL hTT hrL
    hrT hp hc hwL hwT hfuel hrow hcL hcT hfx hfE hbud row hra hre hro

#verify_clean noNe_of_noNeB
#verify_clean holds_widen_renest
#verify_clean holds_widen_zero
#verify_clean transportRow_spec
#verify_clean gadgetLterm_value
#verify_clean gadget_row_located_with
#verify_clean gadget_row_located

end FormalRV.Descent.Passes.GadgetRow
