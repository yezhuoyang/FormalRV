import FormalRV.Descent.Passes.GadgetRow
import FormalRV.Descent.Passes.DefCongrExt
import FormalRV.QParamSpec.Hoare.SourceRows

/-!
# A compiled gadget meets its printed located row, record-conditioned rows included

`GadgetRow.gadget_row_located` reads a row through `SemanticAt`/`NoisyRow`, which ignore a
`given` clause.  A record-conditioned source row

    assumes  {{ A }}
    ensures  {{ B }}
    given    c[…] = m

means `SourceSemanticAt` (`Hoare/SourceRows.lean`): from every valid input meeting `A`, the output
is classical on the selected records and its branch selected by `c[…] = m` meets `B`
(`ConditionalPost`), and the full output meets the `outcomes` bounds.  This module states the
located row with the same reading:

* `RowPost b`: `ensures` (no `given`), or the `ConditionalPost` of `given` and `ensures`;
* `LocatedRowGiven`: `NoisyRow` with `RowPost` for the state the realisation is close to;
  `locatedRowGiven_none`: with no `given` it is `NoisyRow`;
* `gadget_row_located_given`: `gadget_row_located` from `SourceSemanticAt` to `LocatedRowGiven`,
  through the same pass chain (`Endpoint`), the same located bound, and the same transport
  (`transportRow` keeps the `given` clause, `transportRow_given`).

The defining-table congruence for `SourceSemanticAt` (`sourceSemanticAt_defEnv_congr`) is here too:
a library instantiation proves the source row in the source's `define` table and reads the printed
row in that table followed by the noise block's count functions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Descent.Passes.GadgetRowGiven

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.SpecText
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.CtxCongr
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthL ctDepthT ground_endpoint_ct)
open FormalRV.Descent.Passes.GadgetRow FormalRV.Descent.Passes.DefCongrExt
open scoped ComplexOrder

variable {dim : Nat}

/-! ## The post a row states -/

/-- **The post of a row**: its `ensures`, or with `given G` the `ConditionalPost` of `G` and
`ensures` (the selected record branch meets the assertion, the selected records are classical). -/
noncomputable def RowPost (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (σ : DensityMat dim) : Prop :=
  match b.given with
  | none => StateAssertionHolds de fuel c dim b.ensures σ
  | some g => ConditionalPost de fuel c dim g b.ensures σ

theorem rowPost_fields {b b' : SpecBlock} (he : b.ensures = b'.ensures) (hg : b.given = b'.given)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (σ : DensityMat dim) :
    RowPost b de fuel c dim σ ↔ RowPost b' de fuel c dim σ := by
  unfold RowPost; rw [he, hg]

/-- **The located row of a record-conditioned row**: `NoisyRow` with the row's post. -/
def LocatedRowGiven (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim D : Nat)
    (pool : List Nat) (E : Option SExpr) (N : Square dim → Square dim) : Prop :=
  ExactAssertion b.assumes ∧ ExactAssertion b.ensures ∧
    ∀ ρ : DensityMat dim, ValidState ρ → StateAssertionHolds de fuel c dim b.assumes ρ →
      FormalRV.QParamSpecPPM.Junk.CleanOn dim pool ρ →
      (∃ σ : DensityMat dim, ValidState σ ∧ RowPost b de fuel c dim σ ∧
        TraceNormLe (forgetRest dim (ancWires D dim) (N ρ - σ)) (boundValue de fuel c E)) ∧
      outcomesHolds de fuel c dim (N ρ) b.outcomes

/-- **With no `given`, the located row is `NoisyRow`.** -/
theorem locatedRowGiven_none {b : SpecBlock} (h : b.given = none) (de : DefEnv) (fuel : Nat)
    (c : Ctx) (D : Nat) (pool : List Nat) (E : Option SExpr) (N : Square dim → Square dim) :
    LocatedRowGiven b de fuel c dim D pool E N ↔ NoisyRow b de fuel c dim D pool E N := by
  simp only [LocatedRowGiven, NoisyRow, RowPost, h]

/-! ## The source row, uniformly -/

/-- `SourceSemanticAt`, the two cases read as one: exact assertions and an invariant triple whose
post is the row's post and its outcomes. -/
theorem sourceSemanticAt_iff (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx)
    (C : BaseCom dim) :
    SourceSemanticAt b de fuel c dim C ↔
      ExactAssertion b.assumes ∧ ExactAssertion b.ensures ∧
        InvariantTriple ValidState (StateAssertionHolds de fuel c dim b.assumes) C
          (fun ρ ↦ RowPost b de fuel c dim ρ ∧ outcomesHolds de fuel c dim ρ b.outcomes) := by
  unfold SourceSemanticAt RowPost
  cases hg : b.given with
  | none =>
    simp only [RecordRows.Semantic]
    rfl
  | some g =>
    simp only [RecordRows.Semantic]
    rfl

/-- `SourceSemanticAt` reads a block's `assumes`, `ensures`, `outcomes` and `given` only. -/
theorem sourceSemanticAt_fields {b b' : SpecBlock} (ha : b.assumes = b'.assumes)
    (he : b.ensures = b'.ensures) (ho : b.outcomes = b'.outcomes) (hg : b.given = b'.given)
    (de : DefEnv) (fuel : Nat) (c : Ctx) (C : BaseCom dim) :
    SourceSemanticAt b de fuel c dim C ↔ SourceSemanticAt b' de fuel c dim C := by
  rw [sourceSemanticAt_iff, sourceSemanticAt_iff]
  have hp : ∀ ρ, RowPost b de fuel c dim ρ ↔ RowPost b' de fuel c dim ρ :=
    fun ρ ↦ rowPost_fields he hg de fuel c ρ
  rw [ha, he, ho]
  simp only [hp]

/-! ## The approximate contract of a record-conditioned row -/

/-- **The approximate contract**, with the row's post: every valid input meeting `assumes`, clean
on the pool, runs to a state no data observable tells apart by more than `ε` from a valid state
meeting the row's post and outcomes. -/
def ApproxGiven (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) (dim D : Nat)
    (pool : List Nat) (ε : ℝ) (C : BaseCom dim) : Prop :=
  ExactAssertion b.assumes ∧ ExactAssertion b.ensures ∧
    ∀ ρ : DensityMat dim, ValidState ρ → StateAssertionHolds de fuel c dim b.assumes ρ →
      FormalRV.QParamSpecPPM.Junk.CleanOn dim pool ρ →
      ∃ σ : DensityMat dim, ValidState σ ∧
        (RowPost b de fuel c dim σ ∧ outcomesHolds de fuel c dim σ b.outcomes) ∧
        DClose D ε (c_eval C ρ) σ

/-- **Specification transport, record-conditioned rows included** (`SpecTransport.transport`). -/
theorem transportG {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {D M lo hi : Nat}
    {Cs Cp : BaseCom dim} {ε : ℝ} (hs : SourceSemanticAt b de fuel c dim Cs)
    (hcap : OCapsule dim D M lo hi Cp (c_eval Cs) ε) :
    ApproxGiven b de fuel c dim D (pool M lo hi) ε Cp := by
  obtain ⟨h1, h2, h3⟩ := (sourceSemanticAt_iff b de fuel c Cs).mp hs
  refine ⟨h1, h2, fun ρ hv ha hcl ↦ ?_⟩
  obtain ⟨hv', hpost⟩ := h3 ρ ⟨hv, ha⟩
  refine ⟨c_eval Cs ρ, hv', hpost, fun O hO ↦ ?_⟩
  have h := hcap.lowering ρ hcl hv.1 O hO
  rwa [hv.2, Complex.one_re, mul_one] at h

/-- **The printed artifact meets the source's row**, `given` included (`endpoint_spec`). -/
theorem endpoint_specG {gs : GadgetEnv} {policy : Synthesis.Policy}
    {eps : Synthesis.Request → ℝ} {genvC : PPMGadgetEnv} {ae : ArrEnv}
    {D Bmax Rmax ab mb ma : Nat} {env : VarEnv} {cc : Circ} {T : QParamPPMAST}
    (hE : Endpoint gs policy eps genvC ae dim D Bmax Rmax ab mb ma env cc T)
    {b : SpecBlock} {de : DefEnv} {fuel : Nat} {ctx : Ctx}
    (hsrc : ∀ Cs : BaseCom dim, GAt gs ae dim env 0 cc Cs → SourceSemanticAt b de fuel ctx dim Cs)
    (f F sites r : Nat)
    (hfit : groundFit policy (printedLib genvC) f F ae ab mb ma env (printed T) = some (sites, r))
    (hB : sites ≤ Bmax) (hR : r ≤ Rmax) :
    ∃ (actual : BaseCom dim) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote policy (printedLib genvC) f F ae dim ab mb ma env (printed T) = some actual ∧
      inst (printedLib genvC) ae f env (printed T) = some Gp ∧ ε ≤ budget eps Gp ∧
      ApproxGiven b de fuel ctx dim D (pool ma mb (mb + r)) ε actual := by
  obtain ⟨actual, Cs, ε, Gp, hden, hinst, hε, hs, hcap⟩ := hE.2 f F sites r hfit hB hR
  exact ⟨actual, ε, Gp, hden, hinst, hε, transportG (hsrc Cs hs) hcap⟩

/-! ## Context congruence of the post -/

/-- The names a `given` clause reads. -/
def givenVarsOf : Option (Band × SExpr) → List String
  | none => []
  | some g => g.1.varsOf ++ g.2.varsOf

/-- `givenVarsOf`, by the kernel's recursion. -/
def givenVarsK : Option (Band × SExpr) → List String
  | none => []
  | some g => FormalRV.Descent.Passes.bandK g.1 ++ FormalRV.Descent.Passes.svK g.2

theorem givenVarsK_eq (g : Option (Band × SExpr)) : givenVarsK g = givenVarsOf g := by
  cases g with
  | none => rfl
  | some g => simp [givenVarsK, givenVarsOf, FormalRV.Descent.Passes.bandK_eq,
      FormalRV.Descent.Passes.svK_eq]

theorem conditionalPost_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S)
    (fuel : Nat) (g : Band × SExpr) (post : Option Assertion)
    (hg : FreshOff S (g.1.varsOf ++ g.2.varsOf)) (hp : FreshOff S (stateVarsOf post))
    (c1 c2 : Ctx) (h : CtxAgreeOff S c1 c2) (ρ : DensityMat dim) :
    ConditionalPost de fuel c1 dim g post ρ ↔ ConditionalPost de fuel c2 dim g post ρ := by
  have hw := band_wires_congr de S hde fuel g.1 hg.appL c1 c2 h
  have hx := evalF_congr_off de S hde fuel g.2 hg.appR c1 c2 h
  have hsel : selectedRecord de fuel c1 dim g ρ = selectedRecord de fuel c2 dim g ρ := by
    simp only [selectedRecord, hw, hx]
  unfold ConditionalPost
  rw [hw, hsel, stateAssertionHolds_congr de S hde fuel post hp c1 c2 h]

theorem rowPost_congr (de : DefEnv) (S : List String) (hde : DefEnvFresh de S) (fuel : Nat)
    (b : SpecBlock) (he : FreshOff S (stateVarsOf b.ensures))
    (hg : FreshOff S (givenVarsOf b.given))
    (c1 c2 : Ctx) (h : CtxAgreeOff S c1 c2) (σ : DensityMat dim) :
    RowPost b de fuel c1 dim σ ↔ RowPost b de fuel c2 dim σ := by
  unfold RowPost
  cases hb : b.given with
  | none => exact stateAssertionHolds_congr de S hde fuel _ he c1 c2 h σ
  | some g =>
    rw [hb] at hg
    exact conditionalPost_congr de S hde fuel g _ hg he c1 c2 h σ

/-! ## Define-table congruence of the source row -/

/-- The `define` names a `given` clause calls. -/
def givenAppsOf : Option (Band × SExpr) → List String
  | none => []
  | some g => Band.appsOf g.1 ++ SExpr.appsOf g.2

/-- `givenAppsOf`, by the kernel's recursion. -/
def givenApK : Option (Band × SExpr) → List String
  | none => []
  | some g => bandApK g.1 ++ apK g.2

theorem givenApK_eq (g : Option (Band × SExpr)) : givenApK g = givenAppsOf g := by
  cases g with
  | none => rfl
  | some g => simp [givenApK, givenAppsOf, bandApK_eq, apK_eq]

section DefCongr

variable (de1 de2 : DefEnv) (S : List String) (hag : DefAgreeOn de1 de2 S)
  (hcl : DefClosedOn de1 S)

include hag hcl in
theorem conditionalPost_defEnv_congr (fuel : Nat) (c : Ctx) (g : Band × SExpr)
    (post : Option Assertion)
    (hg : ∀ x ∈ Band.appsOf g.1 ++ SExpr.appsOf g.2, x ∈ S) (hp : ∀ x ∈ stateAppsOf post, x ∈ S)
    (ρ : DensityMat dim) :
    ConditionalPost de1 fuel c dim g post ρ ↔ ConditionalPost de2 fuel c dim g post ρ := by
  have hw := band_wires_defEnv_congr de1 de2 S hag hcl fuel c g.1 (memL hg)
  have hx := evalF_defEnv_congr de1 de2 S hag hcl fuel g.2 (memR hg) c
  have hsel : selectedRecord de1 fuel c dim g ρ = selectedRecord de2 fuel c dim g ρ := by
    simp only [selectedRecord, hw, hx]
  unfold ConditionalPost
  rw [hw, hsel, stateAssertionHolds_defEnv_congr de1 de2 S hag hcl fuel c post hp]

include hag hcl in
/-- **A source row's record-conditioned contract moves to a larger table** that agrees on the
names the row reaches. -/
theorem sourceSemanticAt_defEnv_congr (fuel : Nat) (c : Ctx) (b : SpecBlock) (C : BaseCom dim)
    (hb : ∀ x ∈ rowAppsOf b ++ givenAppsOf b.given, x ∈ S) :
    SourceSemanticAt b de1 fuel c dim C → SourceSemanticAt b de2 fuel c dim C := by
  cases hgv : b.given with
  | none =>
    intro h
    rw [sourceSemanticAt_none _ _ _ _ _ _ hgv] at h ⊢
    exact semanticAt_defEnv_congr de1 de2 S hag hcl fuel c b C (memL hb) h
  | some g =>
    intro h
    rw [sourceSemanticAt_iff] at h ⊢
    have hr : ∀ x ∈ rowAppsOf b, x ∈ S := memL hb
    simp only [rowAppsOf] at hr
    have hgA : ∀ x ∈ Band.appsOf g.1 ++ SExpr.appsOf g.2, x ∈ S := by
      have := memR hb; rw [hgv] at this; simpa [givenAppsOf] using this
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, fun ρ hρ ↦ ?_⟩
    have ha := stateAssertionHolds_defEnv_congr (dim := dim) de1 de2 S hag hcl fuel c b.assumes
      (memL (memL hr))
    obtain ⟨hv, hpost, hout⟩ := h3 ρ ⟨hρ.1, (ha ρ).mpr hρ.2⟩
    refine ⟨hv, ?_, (outcomesHolds_defEnv_congr de1 de2 S hag hcl fuel c _ b.outcomes
      (memR hr)).mp hout⟩
    unfold RowPost at hpost ⊢
    rw [hgv] at hpost ⊢
    exact (conditionalPost_defEnv_congr de1 de2 S hag hcl fuel c g b.ensures hgA
      (memR (memL hr)) _).mp hpost

end DefCongr

/-! ## The located row from the pass chain, with the row's post -/

/-- `locatedRow_ext` with the row's post: the pass chain's contract `h` read in `c`, the
printed row in `c'`, which agrees with `c` off `S`. -/
theorem locatedRowGiven_ext {src row : SpecBlock} {de : DefEnv} {fuel : Nat} {c c' : Ctx}
    {D : Nat} {pool : List Nat} {ε lam : ℝ} {C : BaseCom dim} {N : Square dim → Square dim}
    {Et : Option SExpr} {E L : SExpr} (S : List String) (hde : DefEnvFresh de S)
    (hagree : CtxAgreeOff S c' c)
    (hfa : FreshOff S (stateVarsOf src.assumes)) (hfe : FreshOff S (stateVarsOf src.ensures))
    (hfo : FreshOff S (outcomesVarsOf src.outcomes)) (hfg : FreshOff S (givenVarsOf src.given))
    (h : ApproxGiven src de fuel c dim D pool ε C) (cN : Chan N)
    (hN : ∀ ρ : Square dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
      ‖(O * (N ρ - c_eval C ρ)).trace‖ ≤ 2 * lam * ρ.trace.re)
    (hT : ∀ ρ : DensityMat dim, ValidState ρ → StateAssertionHolds de fuel c dim src.assumes ρ →
      FormalRV.QParamSpecPPM.Junk.CleanOn dim pool ρ → Matrix.trace (N ρ) = Matrix.trace ρ)
    (hdim : D ≤ dim)
    (ha : row.assumes = src.assumes) (he : row.ensures = src.ensures)
    (hg : row.given = src.given)
    (ho : row.outcomes = widen L (widen E src.outcomes)) (hne : NoNe src.outcomes)
    (hd : OutcomesOnData de fuel c' D src.outcomes)
    (hEt : ε + 2 * lam ≤ boundValue de fuel c' Et) (hE : ε ≤ (SExpr.evalF de fuel c' E).re)
    (hL : lam ≤ (SExpr.evalF de fuel c' L).re) :
    LocatedRowGiven row de fuel c' dim D pool Et N := by
  refine ⟨ha ▸ h.1, he ▸ h.2.1, fun ρ hv hassm hcl ↦ ?_⟩
  rw [ha] at hassm
  have hassm' := (stateAssertionHolds_congr de S hde fuel _ hfa c' c hagree ρ).mp hassm
  obtain ⟨σ, hσ, hpost, hclose⟩ := h.2.2 ρ hv hassm' hcl
  have hens := (rowPost_congr de S hde fuel src hfe hfg c' c hagree σ).mpr hpost.1
  have hout := (outcomesHolds_congr de S hde fuel c' c hagree σ _ hfo).mpr hpost.2
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hclose 0 dObs_zero)
  have hclose' : DClose D (ε + 2 * lam) (N ρ) σ := fun O hO ↦ by
    have e : N ρ - σ = (N ρ - c_eval C ρ) + (c_eval C ρ - σ) := by abel
    have b1 := hN ρ hv.1 O hO.1
    rw [hv.2, Complex.one_re, mul_one] at b1
    rw [e, Matrix.mul_add, Matrix.trace_add]
    calc _ ≤ ‖(O * (N ρ - c_eval C ρ)).trace‖ + ‖(O * (c_eval C ρ - σ)).trace‖ := norm_add_le _ _
      _ ≤ 2 * lam + ε := add_le_add b1 (hclose O hO)
      _ = ε + 2 * lam := add_comm _ _
  have htr : Matrix.trace (N ρ) = Matrix.trace σ :=
    (hT ρ hv hassm' hcl).trans (hv.2.trans hσ.2.symm)
  have hH : (N ρ - σ).IsHermitian := (cN.psd ρ hv.1).isHermitian.sub hσ.1.isHermitian
  refine ⟨⟨σ, hσ, (rowPost_fields he hg de fuel c' σ).mpr hens,
    ((dClose_iff_traceNormLe hH (ε + 2 * lam)).mp hclose').mono hEt⟩, ?_⟩
  rw [ho]
  exact widen_widen_holds de fuel c' E L hE hL _ _ hne
    (outcomesWithin_mono (by linarith) _ _
      (outcomes_transport_half de fuel c' hdim hclose' htr _ hd hout))

/-! ## The transport keeps the `given` clause -/

theorem transportRow_given {src : SpecBlock} {u : String} {E : Option SExpr} {l : SExpr}
    {r' : Row} (h : transportRow (Row.ofBlock src none) u E (some l) = some r') :
    r'.given = src.given := by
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
        subst h; rfl
      · simp [hn] at h
    | some e =>
      unfold relax at h
      by_cases hn : noNeB src.outcomes = true
      · simp only [hn, ite_true, Option.bind_some] at h
        by_cases hn' : noNeB (renest (widen e src.outcomes)) = true
        · simp only [hn', ite_true, Option.map_some, Option.some.injEq] at h
          subst h; rfl
        · simp [hn'] at h
      · simp [hn] at h

/-! ## The theorem -/

/-- **A compiled gadget meets its printed located row, record-conditioned rows included.**

`gadget_row_located` with the source row read by `SourceSemanticAt` (`hsrc`) and the printed row by
`LocatedRowGiven`; with no `given` both are the readings of `gadget_row_located`
(`sourceSemanticAt_none`, `locatedRowGiven_none`).  The extra inputs: the `given` clause reads no
name of the noise specification (`hfg`), and the printed row's `given` is the transported one
(`hrg`).  Every Toffoli form but `.andOpen` (`hand`). -/
theorem gadget_row_located_given_with
    (ccz : Bool) (tof : TofForm)
    {gs : GadgetEnv} {L : PPMGadgetEnv} (hgs : GadgetsOK gs) (hlib : LibCompiledW ccz tof gs L)
    {cg : Circ} {Tg : QParamPPMAST} (hTg : compileKW ccz tof cg = some Tg)
    (hshift : rawShiftFree cg = true) {ae : ArrEnv} {D Bmax Rmax ab mb ma : Nat} {env : VarEnv}
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict cg = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R)
    {src : SpecBlock} {de : DefEnv} {F : Nat} {c : Ctx}
    (hsrc : ∀ Cs : BaseCom dim, GAt gs ae dim env 0 cg Cs → SourceSemanticAt src de F c dim Cs)
    (hdata : OutcomesOnData de F c D src.outcomes)
    (hde : DefEnvFresh de locNames) (hfa : FreshOff locNames (stateVarsOf src.assumes))
    (hfe : FreshOff locNames (stateVarsOf src.ensures))
    (hfo : FreshOff locNames (outcomesVarsOf src.outcomes))
    (hfg : FreshOff locNames (givenVarsOf src.given))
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
    (hro : row.outcomes = r'.outcomes) (hrg : row.given = r'.given)
    (hand : tof ≠ .andOpen := by decide) :
    (∃ f F' sites r, groundFit (ctPolicy ae) (printedLib L) f F' ae ab mb ma env (printed Tg) =
      some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy ae) (printedLib L) f F' ae ab mb ma env (printed Tg) =
      some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (xL xT : ℂ) (N : Square dim → Square dim),
      LocatedGround rs (ctPolicy ae) (printedLib L) f F' ae dim ab mb ma env (printed Tg) N V →
      LocatedRowGiven row de F (withLoc c rs.pL rs.pT rs.pI xL xT (V : ℂ)) dim D
        (pool ma mb (mb + r)) r'.bound N := by
  have hE := CliffordT.ground_endpoint_ct_with ccz tof gs L ae dim D Bmax Rmax ab mb ma env cg Tg
    hgs hlib hTg hshift hD hA hR hM n hadm hand
  refine ⟨hE.1, fun f F' sites r hfit hsites hrec rs hrs V xL xT N hN ↦ ?_⟩
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    endpoint_specG hE hsrc f F' sites r hfit hsites hrec
  have hok := groundOKB_of_admitted_with ccz tof gs L ae dim D Bmax Rmax ab mb ma env cg Tg hlib hTg
    hD hA hR hM n hadm f F' sites r hfit hsites hrec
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
  have hbudN : ε ≤ boundValue de F cN Eopt := by
    refine (hε.trans (hbud f Gp hinst)).trans (le_of_eq ?_)
    cases Eopt with
    | none => rfl
    | some e =>
      simp only [boundValue]
      rw [evalF_congr_off de locNames hde F e (by simpa using hfE) cN c hagree]
  obtain ⟨ha, he, hbd, hne, ho⟩ := transportRow_spec hrow
  have hgv := transportRow_given hrow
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
  have h0 : LocatedRowGiven row0 de F cN dim D (pool ma mb (mb + r)) r'.bound N :=
    locatedRowGiven_ext locNames hde hagree hfa hfe hfo hfg happ cNch hb
      (fun ρ _ _ _ ↦ locatedGround_trace_eq hrs hN hok ρ) hdim rfl rfl rfl rfl
      (noNe_of_noNeB _ hne) hdN hEt hE0 hlg
  refine ⟨by rw [hra, ha]; exact h0.1, by rw [hre, he]; exact h0.2.1, fun ρ hv hassm hcl ↦ ?_⟩
  rw [hra, ha] at hassm
  obtain ⟨⟨σ, hσ, hpost, htn⟩, hout⟩ := h0.2.2 ρ hv hassm hcl
  refine ⟨⟨σ, hσ, (rowPost_fields (b := row) (b' := row0) (by rw [hre, he]) (by rw [hrg, hgv])
    de F cN σ).mpr hpost, htn⟩, ?_⟩
  rw [hro, ho]
  cases Eopt with
  | none =>
    exact (renest_holds de F cN (N ρ) _).mpr
      (holds_widen_zero de F cN (N ρ) (gadgetLterm g xs) src.outcomes hout)
  | some e =>
    exact (renest_holds de F cN (N ρ) _).mpr
      ((holds_widen_renest de F cN (N ρ) (gadgetLterm g xs) _).mpr hout)

/-- `gadget_row_located_given_with` without the window rules (`S-CCZ`, `S-CCX` off). -/
theorem gadget_row_located_given
    {gs : GadgetEnv} {L : PPMGadgetEnv} (hgs : GadgetsOK gs) (hlib : LibCompiled gs L)
    {cg : Circ} {Tg : QParamPPMAST} (hTg : compileK cg = some Tg) (hshift : rawShiftFree cg = true)
    {ae : ArrEnv} {D Bmax Rmax ab mb ma : Nat} {env : VarEnv}
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict cg = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R)
    {src : SpecBlock} {de : DefEnv} {F : Nat} {c : Ctx}
    (hsrc : ∀ Cs : BaseCom dim, GAt gs ae dim env 0 cg Cs → SourceSemanticAt src de F c dim Cs)
    (hdata : OutcomesOnData de F c D src.outcomes)
    (hde : DefEnvFresh de locNames) (hfa : FreshOff locNames (stateVarsOf src.assumes))
    (hfe : FreshOff locNames (stateVarsOf src.ensures))
    (hfo : FreshOff locNames (outcomesVarsOf src.outcomes))
    (hfg : FreshOff locNames (givenVarsOf src.given))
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
    (hro : row.outcomes = r'.outcomes) (hrg : row.given = r'.given) :
    (∃ f F' sites r, groundFit (ctPolicy ae) (printedLib L) f F' ae ab mb ma env (printed Tg) =
      some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy ae) (printedLib L) f F' ae ab mb ma env (printed Tg) =
      some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (xL xT : ℂ) (N : Square dim → Square dim),
      LocatedGround rs (ctPolicy ae) (printedLib L) f F' ae dim ab mb ma env (printed Tg) N V →
      LocatedRowGiven row de F (withLoc c rs.pL rs.pT rs.pI xL xT (V : ℂ)) dim D
        (pool ma mb (mb + r)) r'.bound N :=
  gadget_row_located_given_with false .off hgs ((libCompiledW_false gs L).2 hlib)
    ((compileKW_false _).trans hTg) hshift hD hA hR hM n hadm hsrc hdata hde hfa hfe hfo hfg hTL hTT
    hrL hrT hp hc hwL hwT hfuel hrow hcL hcT hfx hfE hbud row hra hre hro hrg

#verify_clean locatedRowGiven_none
#verify_clean sourceSemanticAt_iff
#verify_clean sourceSemanticAt_fields
#verify_clean transportG
#verify_clean endpoint_specG
#verify_clean conditionalPost_congr
#verify_clean rowPost_congr
#verify_clean conditionalPost_defEnv_congr
#verify_clean sourceSemanticAt_defEnv_congr
#verify_clean locatedRowGiven_ext
#verify_clean transportRow_given
#verify_clean gadget_row_located_given_with
#verify_clean gadget_row_located_given

end FormalRV.Descent.Passes.GadgetRowGiven
