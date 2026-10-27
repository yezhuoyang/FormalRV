import FormalRV.Compile.Passes.SingleFamily.SingleFamily
import FormalRV.Compile.Passes.EndToEnd.EndToEndPassesM
import FormalRV.Compile.Passes.Select.SelectLayoutGlobal

/-!
# `Passes.compile_sound`, from the family-table theorem: the single family, fusions included

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §6.

`compile_sound_single` has the statement of `Passes.compile_sound` (`EndToEnd.lean`), hypothesis
for hypothesis and conclusion for conclusion, and is proved from `LayoutM.compile_soundMP` at the
one-family table: `fams = [fam]`, `N = Select.singlePoint fam k dc`, `ProtocolM.single π`,
`ck = fun _ ↦ n`.

What the old statement leaves implicit and the new one needs:

* every data factor of the program and of the called gadgets is in the family: a derivation of the
  layout rules says so (`lays_inFamF`; the fused rules carry `c.lfam = fam`, the leaf rules
  `portTarget fam`), including for the fused leaves the optional fusions produce;
* the point check `InFamilies` of the single layout in the program body
  (`Select.inFam_single_global`);
* the operand obligation of the called gadgets (`CallOKs`): the new one is about the gadgets that
  have a summary, which are the only ones a derivation calls.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (LTarget Prog)
open FormalRV.Compile.Passes.Desugar (desugar freshPlacements)
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.QecSemantics (Model Env run State)
open FormalRV.Compile.Passes.QecSemantics (FanOK FCallOK)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Layout

/-! ## §1. The data factors of a derivation are in the family -/

/-- The data factors of a leaf are in the family `fam`. -/
def leafInFam (fam : String) : VLeaf → Prop
  | .measure ops _ | .frame ops | .condFrame _ ops => ∀ o ∈ ops, o.inFam fam
  | .rotate _ ops _ _ _ _ _ _ => ∀ o ∈ ops, o.inFam fam
  | .prepare _ _ | .readout _ _ _ => True
  | .fused _ c t _ _ _ _ _ _ _ _ _ => c.lfam = fam ∧ t.lfam = fam
  | .fusedH c t _ _ _ => c.lfam = fam ∧ t.lfam = fam
  | .hadamard q _ _ => q.lfam = fam
  | .fusedPair c t u _ _ _ _ => c.lfam = fam ∧ t.lfam = fam ∧ u.lfam = fam
  | .ccz a b c _ _ => a.lfam = fam ∧ b.lfam = fam ∧ c.lfam = fam
  | .toffoli a b t _ _ _ _ _ _ => a.lfam = fam ∧ b.lfam = fam ∧ t.lfam = fam

/-- The data factors of a program are in the family `fam`. -/
def progInFam (fam : String) : VProg → Prop
  | .skip => True
  | .leaf l => leafInFam fam l
  | .seq a b => progInFam fam a ∧ progInFam fam b
  | .forRange _ _ _ b => progInFam fam b
  | .forDown _ _ b => progInFam fam b
  | .ite p a b => (∀ (σ : VarEnv) (aenv : ArrEnv), p.eval σ aenv = true → progInFam fam a) ∧
      (∀ (σ : VarEnv) (aenv : ArrEnv), p.eval σ aenv = false → progInFam fam b)
  | .guard _ b => progInFam fam b
  | .call _ _ _ => True

theorem portTarget_inFam {fam : String} {ports : List PEntry} :
    ∀ {ops : List Operand} {t : LTarget}, portTarget fam ports ops = some t →
      ∀ o ∈ ops, o.inFam fam
  | [], _, _, o, ho => absurd ho List.not_mem_nil
  | .data f :: ops, t, h, o, ho => by
      simp only [portTarget] at h
      split at h
      · rename_i hf
        rcases List.mem_cons.mp ho with rfl | ho
        · exact hf
        · cases hr : portTarget fam ports ops with
          | none => rw [hr] at h; cases h
          | some t' => exact portTarget_inFam hr o ho
      · cases h
  | .port e kind :: ops, t, h, o, ho => by
      simp only [portTarget] at h
      cases hp : plookup e ports with
      | none => rw [hp] at h; cases h
      | some patch =>
          rw [hp] at h
          rcases List.mem_cons.mp ho with rfl | ho
          · trivial
          · cases hr : portTarget fam ports ops with
            | none => rw [hr] at h; cases h
            | some t' => exact portTarget_inFam hr o ho

variable {fam : String} {π : Protocol} {n : Nat} {sums : String → Option GSum}

/-- **A derivation of the layout rules has every data factor in the family.** -/
theorem lays_inFamF {C : IdxExpr} {F : List Fact} {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Layout.Lays fam π n sums C F Γ v q Γ') : progInFam fam v := by
  induction h with
  | skip => trivial
  | seq _ _ iha ihb => exact ⟨iha, ihb⟩
  | measure width reserve ht hfree hdst hwidth _ hmir => exact portTarget_inFam ht
  | measureStore width reserve ht hfree hdst hwidth _ _ => exact portTarget_inFam ht
  | readout ht hfree hdst _ hw0 hmir => trivial
  | readoutStore ht hfree hdst _ hw0 _ => trivial
  | fused w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind hw₁ hw₂ _ _ _ hw0 hmir => exact ⟨hc, ht⟩
  | fusedH w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind hw₁ hw₂ _ _ _ hw0 hmir =>
      exact ⟨hc, ht⟩
  | fusedPair w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind hw₁ hw₂ _ _ _ hw0 hmir =>
      exact ⟨hc, ht, hu⟩
  | ccz wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres hwx hwz hwx0 hwz0 hmir =>
      exact ⟨ha, hb, hc⟩
  | hadamard w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree hrec hdist hports hkind hw₁ hw₂ hw₃ _ _ _ _ hw0
      hmir => exact hq
  | frame ht hfree => exact portTarget_inFam ht
  | condFrame ht hfree hs hread => exact portTarget_inFam ht
  | condFrameSrc ht hfree hs hmir => exact portTarget_inFam ht
  | toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir hbody ih => exact ⟨ha, hb, ht⟩
  | guard hs hread hbody ih => exact ih
  | guardSrc hs hmir hbody ih => exact ih
  | ite g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC ha hb hgv₁ hev₂ iha ihb =>
      exact ⟨fun _ _ _ ↦ iha, fun _ _ _ ↦ ihb⟩
  | iteTrue hp _ ih =>
      exact ⟨fun _ _ _ ↦ ih, fun σ aenv hf ↦ (by rw [hp σ aenv] at hf; cases hf)⟩
  | iteFalse hp _ ih =>
      exact ⟨fun σ aenv hf ↦ (by rw [hp σ aenv] at hf; cases hf), fun _ _ _ ↦ ih⟩
  | forRange W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC hbody hex hexn hpitch last hlast ih => exact ih
  | forDown W hvd hk' hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC hbody hpitch last hlast
      ih => exact ih
  | call hfind hlen hargs hδ hrank hmir => trivial
  | prepare hslot => trivial
  | rotate ht hfree hexp => exact portTarget_inFam ht
  | selfCall hfind hrec hlen hargs hδ hrank hpos hmir => trivial
  | conv _ hc ih => exact ih

/-! ## §2. The operand obligation over the one-family layout -/

variable {width : Nat} {M : Model (Fin (2 ^ width))} {dc lw k : Nat}

/-- The operand obligation, over the one-family layout, for a program whose data factors are
in the family (fused leaves included). -/
theorem leavesOK_singleF {callOK callOK' : VContext → String → List IdxExpr → IdxExpr → Prop}
    (hcall : ∀ vctx g args δ, callOK vctx g args δ → callOK' vctx g args δ) :
    ∀ (v : VProg) (vctx : VContext), progInFam fam v →
      Layout.LeavesOK dc lw k callOK vctx v →
      LeavesOK (singlePoint fam k dc) dc lw callOK' vctx v := by
  intro v
  induction v with
  | skip => intro _ _ _; trivial
  | leaf l =>
      intro vctx hin h
      cases l with
      | measure ops dst =>
          simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx ops hin] using h
      | frame ops => simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx ops hin] using h
      | condFrame site ops =>
          simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx ops hin] using h
      | rotate ng ops exp magic al ah cl ch =>
          simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx ops hin] using h
      | prepare sp slot => exact h
      | readout e kind dst =>
          have hp : ∀ o ∈ [Operand.port e kind], o.inFam fam := by simp [Operand.inFam]
          simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx _ hp] using h
      | fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
          have hp : ∀ o ∈ [Operand.data c, Operand.data t], o.inFam fam := by
            simp [Operand.inFam, hin.1, hin.2]
          simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx _ hp] using h
      | fusedH c t h₁ p h₂ =>
          have hp : ∀ o ∈ [Operand.data c, Operand.data t], o.inFam fam := by
            simp [Operand.inFam, hin.1, hin.2]
          simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx _ hp] using h
      | hadamard q xFirst h₁ =>
          have hq : q.lfam = fam := hin
          have hp : ∀ o ∈ [Operand.data q], o.inFam fam := by simp [Operand.inFam, hq]
          simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx _ hp] using h
      | fusedPair c t u p a₃ r₆ r₇ =>
          have hp : ∀ o ∈ [Operand.data c, Operand.data t, Operand.data u], o.inFam fam := by
            simp [Operand.inFam, hin.1, hin.2.1, hin.2.2]
          simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx _ hp] using h
      | ccz a b c us ns =>
          have hp : ∀ o ∈ [Operand.data a, Operand.data b, Operand.data c], o.inFam fam := by
            simp [Operand.inFam, hin.1, hin.2.1, hin.2.2]
          simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx _ hp] using h
      | toffoli a b t pre x₁ us ns x₂ post =>
          have hp : ∀ o ∈ [Operand.data a, Operand.data b, Operand.data t], o.inFam fam := by
            simp [Operand.inFam, hin.1, hin.2.1, hin.2.2]
          simpa only [LeavesOK, Layout.LeavesOK, vWordsL_single vctx _ hp] using h
  | seq a b iha ihb =>
      intro vctx hin h
      exact ⟨iha vctx hin.1 h.1, ihb vctx hin.2 h.2⟩
  | forRange x lo hi b ih =>
      intro vctx hin h i hi'
      exact ih _ hin (h i hi')
  | forDown x hi b ih =>
      intro vctx hin h i hi'
      exact ih _ hin (h i hi')
  | ite p a b iha ihb =>
      intro vctx hin h
      simp only [LeavesOK, Layout.LeavesOK] at h ⊢
      split
      · rename_i hp; rw [if_pos hp] at h; exact iha vctx (hin.1 _ _ hp) h
      · rename_i hp; rw [if_neg hp] at h
        exact ihb vctx (hin.2 _ _ (by simpa using hp)) h
  | guard site b ih =>
      intro vctx hin h
      exact ih vctx hin h
  | call g args δ =>
      intro vctx _ h
      exact hcall vctx g args δ h

/-- The called gadgets' operand obligation: the old one gives the new one, at every budget, for
the gadgets that have a summary. -/
theorem callOKs_single {P : VarEnv} {vgs : List VGadget} {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    {rd : String → List String} (hlaid : Layout.GadgetsLaid fam π n sums rd vgs qgs) :
    ∀ (m : Nat) (vctx : VContext) (g : String) (args : List IdxExpr) (δ : IdxExpr),
      Layout.CallOK dc lw k P vgs m vctx g args δ →
      CallOKs sums (singlePoint fam k dc) dc lw P vgs m vctx g args δ
  | 0, _, _, _, _, _ => trivial
  | m + 1, vctx, g, args, δ, h => by
      intro ⟨sg, hsg⟩ vg hvg
      obtain ⟨vg', qg, hv', -, -, -, ⟨q, hlays, -⟩, -⟩ := hlaid g sg hsg
      have hvv : vg' = vg := Option.some.inj (hv'.symm.trans hvg)
      subst hvv
      exact leavesOK_singleF (callOKs_single hlaid m) vg'.body _ (lays_inFamF hlays) (h vg' hvg)

/-! ## §3. The front end over the one-family layout -/

theorem frontGadgetPL_single (k dc : Nat) (el : Layout.FrontOpts) (g : PPMGadget) :
    frontGadgetPL (singleLayout fam k dc) (fun _ _ ↦ some fam) (singleModes fam) el g =
      frontGadget fam k el g := by
  have e : selectL (singleLayout fam k dc) (fun _ _ ↦ some fam) (singleModes fam)
      (singleModes fam g.name) [] (singleModes fam g.name).base (desugar g.body) =
      select fam k (.var rvDatabase) (desugar g.body) :=
    select_single (fun bs w ↦ famOf_single_placed fam k dc _ bs w)
      (fun _ _ ↦ by simp [callAdm, singleModes]) _ _ _
  simp only [frontGadgetPL, frontGadgetL, frontGadget, frontGadget₀, e, Option.map_map]

theorem frontBodyPL_single (k dc : Nat) (el : Layout.FrontOpts) (p : QParamPPMAST) :
    frontBodyPL (singleLayout fam k dc) (fun _ _ ↦ some fam) (singleModes fam) el p =
      frontBody fam k el p := by
  have e : selectL (singleLayout fam k dc) (fun _ _ ↦ some fam) (singleModes fam) .global []
      (.lit 0) (desugar p) = select fam k (.lit 0) (desugar p) :=
    select_single (fun bs w ↦ famOf_single_global fam k dc bs w)
      (fun _ _ ↦ by simp [callAdm, singleModes]) _ _ _
  simp only [frontBodyPL, frontBodyL, frontBody, e]

/-! ## §4. The theorem -/

variable {rd : String → List String}

/-- **The compiled `.qec` program implements the source `.qppm` program**: `Passes.compile_sound`,
hypothesis for hypothesis, from the family-table theorem at the one-family table. -/
theorem compile_sound_single (hM : M.Laws) (E : Layout.Encoding M fam dc lw k)
    (hfam : fam ≠ "LogicalAncilla")
    (hchecks : ∀ b, (M.checks b).length = n) (hR : 0 < π.rounds) (hk : 0 < k)
    {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadget fam k π.eligible g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget}
    (hlaid : Layout.GadgetsLaid fam π n sums rd vgs qgs) (hclosed : VClosed rd vgs)
    (hRg : ∀ g, ∀ x ∈ rd g, reserved x = false ∧ x ≠ rvDatabase) (fuel : Nat)
    (p : QParamPPMAST) (v : VProg) (q : FormalRV.QParamQEC.Syntax.Prog)
    (hv : frontBody fam k π.eligible p = some v)
    (hfresh : freshPlacements p = true) (hfree : reservedFree p = true)
    (cur : Cursors) {C : IdxExpr} {Γ' : LState} {mir : List CReg}
    (hlays : Layout.Lays fam π n sums C [] ⟨cur, [], [], 0, mir⟩ v q Γ')
    (hbind : ∀ x ∈ vbinders v, x ∉ vbelow rd v)
    (env : VarEnv) (aenv : ArrEnv)
    (hok : Layout.LeavesOK dc lw k (Layout.CallOK dc lw k env vgs fuel)
      { env := env, aenv := aenv, base := 0 } v)
    (hq : QOK M (QCallOK M qgs fuel) (qenv { env := env, aenv := aenv, base := 0 }) q)
    (hC : (qenv { env := env, aenv := aenv, base := 0 }).eval C ≤ fuel)
    (R : Density lw) (src : CReg → Nat → Bool) (r y : Nat → Bool) :
    ∃ S T, eval (CanonicalPreparation.sourceLeaf dc lw) gs fuel { env := env, aenv := aenv } p
          ⟨(dataWiring dc lw).view R, src⟩ = .ok S ∧
      run M qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) q
          ⟨Layout.encoded E R, r, y, .idle, src⟩ = .ok T ∧
      Layout.Sim E (qenv { env := env, aenv := aenv, base := 0 }) Γ' S T := by
  have hg' : List.Forall₂ (fun g vg ↦ frontGadgetPL (singleLayout fam k dc) (fun _ _ ↦ some fam)
      (singleModes fam) π.eligible g = some vg ∧ freshPlacements g.body = true ∧
        reservedFree g.body = true) gs vgs := by
    refine List.Forall₂.imp (fun g vg hh ↦ ?_) hg
    rwa [frontGadgetPL_single]
  have hv' : frontBodyPL (singleLayout fam k dc) (fun _ _ ↦ some fam) (singleModes fam)
      π.eligible p = some v := by rw [frontBodyPL_single]; exact hv
  have hfan : FanOK M (wireOf (singlePoint fam k dc) dc lw k)
      (FCallOK M (wireOf (singlePoint fam k dc) dc lw k) qgs fuel)
      (qenv { env := env, aenv := aenv, base := 0 }) q :=
    lays_single_fanOK hlays M _ _ (fcallOK_single hlaid M _ fuel) _
  obtain ⟨S, T, h1, h2, h3⟩ := compile_soundMP (fams := [fam]) (ck := fun _ ↦ n)
    (πm := ProtocolM.single π) (L := singleLayout fam k dc) (sel := fun _ _ ↦ some fam)
    (μ := singleModes fam) (N := singlePoint fam k dc) hM (Encoding.ofSingle E)
    (fun F hF ↦ by rw [List.mem_singleton.mp hF]; exact hfam) hchecks hR hk hg'
    (gadgetsLaid_single hlaid) hclosed hRg fuel p v q hv' hfresh hfree cur
    (lays_of_single hlays) hbind env aenv
    (inFam_single_global fam k dc _ fuel _ [] _ _)
    (leavesOK_singleF (callOKs_single hlaid fuel) v _ (lays_inFamF hlays) hok) hq hfan hC R src r y
  exact ⟨S, T, h1, h2, sim_single E h3⟩

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean lays_inFamF
open FormalRV.Compile.Passes.LayoutM in
#verify_clean leavesOK_singleF
open FormalRV.Compile.Passes.LayoutM in
#verify_clean callOKs_single
open FormalRV.Compile.Passes.LayoutM in
#verify_clean compile_sound_single
