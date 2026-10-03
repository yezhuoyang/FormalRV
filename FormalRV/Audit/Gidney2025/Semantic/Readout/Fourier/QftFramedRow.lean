import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.QftFramedParse

/-!
★ The spectator-framed `gQftMeasure` given row at its lowered body. The stage calls are read
through the framed `gQftStage` row and the adder calls through the placed `gidneyAddNoCarry`
row, each at its call's arguments; the kickback cells are the unit's own body. The parsed
`assumes` is the canonical family of no stage, the unit ends in the canonical family of `w`
stages (`run`), and its branch `r` is the parsed `ensures` once the adders' records are forgotten.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.QftMeasureFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open ResourceProof (gDefs)
open HoareQftMeasureState (Inst Geo dataW)
open HoareQftMeasureLowering (adderRec)
open HoareLoop3Coherent (keyBranch)

/-! ### The callee rows at any dimension name -/

theorem stage_source_d (F : Nat) (v : String → Nat) (c : Ctx)
    (hc : HoareQftStageContract.RowCtx v c) (dim : Nat) (hd : v "dim" = dim) :
    SourceRow QftStageFramed.row gDefs F c dim
      (HoareQftStageContract.stageCom dim (v "base" + v "k") (v "mb")) := by
  subst hd
  exact QftStageFramed.source_row F v c hc

theorem stage_pair_d (F : Nat) (v : String → Nat) (c : Ctx)
    (hc : HoareQftStageContract.RowCtx v c) (hg : HoareQftStageContract.Geometry v) (dim : Nat)
    (hd : v "dim" = dim) (C : BaseCom dim) (hrow : SourceRow QftStageFramed.row gDefs F c dim C)
    (k : Nat) (hk : k < 2) (f g : Nat → Bool) (hf : f (v "mb") = false)
    (hg' : g (v "mb") = false) :
    keyBranch dim [v "mb"] k (c_eval C (outerOf dim f g)) =
      (sφ (v "base" + v "k") k f * star (sφ (v "base" + v "k") k g)) •
        outerOf dim (sπ (v "base" + v "k") (v "mb") k f)
          (sπ (v "base" + v "k") (v "mb") k g) := by
  subst hd
  exact stage_pair F v c hc hg C hrow k hk f g hf hg'

theorem stage_classical_d (F : Nat) (v : String → Nat) (c : Ctx)
    (hc : HoareQftStageContract.RowCtx v c) (hg : HoareQftStageContract.Geometry v) (dim : Nat)
    (hd : v "dim" = dim) (C : BaseCom dim) (hrow : SourceRow QftStageFramed.row gDefs F c dim C)
    (f g : Nat → Bool) (hf : f (v "mb") = false) (hg' : g (v "mb") = false) :
    ClassicalOnWires dim [v "mb"] (c_eval C (outerOf dim f g)) := by
  subst hd
  exact stage_classical F v c hc hg C hrow f g hf hg'

/-! ### The stage calls -/

/-- the stage call's values at trip `u`, read from the unit's values -/
def stV (v : String → Nat) (w u cb : Nat) : String → Nat := fun s ↦
  if s = "k" then w - 1 - u else if s = "mb" then cb + u else v s

def stC (c : Ctx) (w u cb : Nat) : Ctx :=
  (c.withVar "k" ((w - 1 - u : Nat) : ℂ)).withVar "mb" ((cb + u : Nat) : ℂ)

theorem stV_base (v : String → Nat) (w u cb : Nat) : stV v w u cb "base" = v "base" := by
  simp [stV]
theorem stV_k (v : String → Nat) (w u cb : Nat) : stV v w u cb "k" = w - 1 - u := by simp [stV]
theorem stV_mb (v : String → Nat) (w u cb : Nat) : stV v w u cb "mb" = cb + u := by simp [stV]
theorem stV_dim (v : String → Nat) (w u cb : Nat) : stV v w u cb "dim" = v "dim" := by
  simp [stV]
theorem stV_top (v : String → Nat) (w u cb : Nat) : stV v w u cb "top" = v "top" := by
  simp [stV]

theorem stC_row (v : String → Nat) (c : Ctx) (hc : HoareQftMeasureValues.RowCtx v c)
    (w u cb : Nat) : HoareQftStageContract.RowCtx (stV v w u cb) (stC c w u cb) := by
  have hv (s : String) (hs : s ∈ HoareQftMeasureValues.names) := hc.values s hs
  refine ⟨fun name hn ↦ ?_, ?_⟩
  · simp only [HoareQftStageContract.names, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · rw [stV_base, stC, lookupVar_withVar_ne' _ _ _ _ (by decide),
        lookupVar_withVar_ne' _ _ _ _ (by decide)]
      exact hv "base" (by simp [HoareQftMeasureValues.names])
    · rw [stV_k, stC, lookupVar_withVar_ne' _ _ _ _ (by decide), lookupVar_withVar_shadows]
    · rw [stV_mb, stC, lookupVar_withVar_shadows]
    · rw [stV_dim, stC, lookupVar_withVar_ne' _ _ _ _ (by decide),
        lookupVar_withVar_ne' _ _ _ _ (by decide)]
      exact hv "dim" (by simp [HoareQftMeasureValues.names])
    · rw [stV_top, stC, lookupVar_withVar_ne' _ _ _ _ (by decide),
        lookupVar_withVar_ne' _ _ _ _ (by decide)]
      exact hv "top" (by simp [HoareQftMeasureValues.names])
  · rw [stV_top]
    exact hc.record_base

theorem stage_rows (F : Nat) (v : String → Nat) (c : Ctx)
    (hc : HoareQftMeasureValues.RowCtx v c) (r : Nat)
    (G : Geo (HoareQftMeasureValues.inst v r)) (htc : v "top" ≤ v "cb") (u : Nat)
    (hu : u < v "w") :
    StageRows (HoareQftMeasureValues.inst v r) u
      (HoareQftStageContract.stageCom (v "dim") (v "base" + (v "w" - 1 - u)) (v "cb" + u)) := by
  have hgb := G.grad_base; have hbc := G.base_cb; have hcd := G.cb_dim
  simp only [HoareQftMeasureValues.inst] at hgb hbc hcd
  have hcu := stC_row v c hc (v "w") u (v "cb")
  have hgu : HoareQftStageContract.Geometry (stV v (v "w") u (v "cb")) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [stV_base, stV_k, stV_mb, stV_dim, stV_top] <;> omega
  have hd : stV v (v "w") u (v "cb") "dim" = v "dim" := stV_dim _ _ _ _
  have hrow := stage_source_d F _ _ hcu (v "dim") hd
  rw [stV_base, stV_k, stV_mb] at hrow
  have hq : stV v (v "w") u (v "cb") "base" + stV v (v "w") u (v "cb") "k" =
      dataW (HoareQftMeasureValues.inst v r) u := by
    rw [stV_base, stV_k]; rfl
  have hmb : stV v (v "w") u (v "cb") "mb" = (HoareQftMeasureValues.inst v r).cb + u := by
    rw [stV_mb]; rfl
  refine ⟨fun f g hf hg ↦ ?_, fun k hk f g hf hg ↦ ?_⟩
  · have e := stage_classical_d F _ _ hcu hgu (v "dim") hd _ hrow f g
      (by rw [hmb]; exact hf) (by rw [hmb]; exact hg)
    rw [hmb] at e
    exact e
  · have e := stage_pair_d F _ _ hcu hgu (v "dim") hd _ hrow k hk f g
      (by rw [hmb]; exact hf) (by rw [hmb]; exact hg)
    rw [hmb, hq] at e
    exact e


/-! ### The adder calls -/

theorem adder_rows_q (F : Nat) (c : Ctx) (Q : Inst) (G : Geo Q) (u : Nat) (hu : 1 ≤ u)
    (huw : u < Q.w) :
    AdderRows Q u (ConstAdders.addNoCarryComAt Q.dim Q.gradBase Q.g (adderRec Q.w Q.g Q.cb u)) := by
  refine ⟨fun f g hf hg ↦ ?_⟩
  have hg2 := G.g2; have hgb := G.grad_base; have hbc := G.base_cb
  have htop := adderRec_top Q G u hu huw
  have hge := adderRec_ge Q G u
  set cb := adderRec Q.w Q.g Q.cb u with hcbdef
  set ctx := ((c.withVar "n" (Q.g : ℂ)).withVar "cb" (cb : ℂ)).withVar "dim" (Q.dim : ℂ)
    with hctx
  have hn : ctx.lookupVar "n" = (Q.g : ℂ) := by
    rw [hctx, lookupVar_withVar_ne' _ _ _ _ (by decide), lookupVar_withVar_ne' _ _ _ _ (by decide),
      lookupVar_withVar_shadows]
  have hcb : ctx.lookupVar "cb" = (cb : ℂ) := by
    rw [hctx, lookupVar_withVar_ne' _ _ _ _ (by decide), lookupVar_withVar_shadows]
  have hd : ctx.lookupVar "dim" = (Q.dim : ℂ) := lookupVar_withVar_shadows _ _ _
  have hvals : HoareAddNoCarryRow.Vals ctx Q.dim (Q.g - 2 + 2) cb :=
    ⟨hd, by rw [show Q.g - 2 + 2 = Q.g by omega]; exact hn, hcb⟩
  exact HoareLoop1Coherent.adder_label_pair F Q.dim (Q.g - 2) cb Q.gradBase ctx hvals
    (fun off ↦ ConstAdders.addNoCarryComAt Q.dim off Q.g cb)
    (HoareAddNoCarry.block F Q.dim Q.g cb ctx hn hcb hd) (by omega)
    (by rw [show Q.g - 2 + 2 = Q.g by omega]; omega) (by omega) f g hf hg

/-! ### The row -/

/-- the parsed post from the invariant after the unit -/
theorem post_of_inv (Q : Inst) (G : Geo Q) (F : Nat) (cc : Ctx) (hQV : QV Q cc) (r : Nat)
    (hrw : r < 2 ^ Q.w) (hrv : cc.lookupVar "r" = (r : ℂ))
    (htop : cc.lookupVar "top" = (cc.recBase : ℂ)) (hrec : cc.recBase ≤ Q.cb)
    (Y : DensityMat Q.dim)
    (I : HoareLoop3Coherent.BrInv (Wr Q Q.w) (Bn Q (Q.w - 1)) (SS Q Q.w)
      (camp Q (cc.lookupAmp "α") Q.w) (clab Q Q.w) Y) :
    ConditionalPost gDefs (F + 2) cc Q.dim (HoareQftMeasureValues.slotB, .var "r")
      mrow.ensures Y := by
  have hslot : Band.wires gDefs (F + 2) cc HoareQftMeasureValues.slotB = Wr Q Q.w :=
    HoareQftMeasureValues.slot_wires Q (F + 2) cc hQV.w hQV.cb htop hrec
  refine ⟨⟨_, mrow_ensures, rfl⟩, ?_, ?_⟩
  · rw [hslot]; exact I.cl
  · have hsel : selectedRecord gDefs (F + 2) cc Q.dim (HoareQftMeasureValues.slotB, .var "r") Y =
        keyBranch Q.dim (Wr Q Q.w) r Y := by
      simp only [selectedRecord, keyBranch, hslot, valN_toN (valN_var _ _ _ _ _ hrv)]
    rw [hsel, mrow_ensures]
    refine ⟨?_, fun p hp ↦ (List.not_mem_nil hp).elim⟩
    change satisfiesKetStab gDefs (F + 2) cc Q.dim outKet _
    unfold satisfiesKetStab
    dsimp only
    rw [GEWordContract.forgetRest_perm _ (rest_perm Q G F cc hQV),
      GEWordContract.forgetRest_perm _ (rest_perm Q G F cc hQV),
      I.br r (by rw [Wr_length]; exact hrw), vec_out Q G F cc hQV r hrw hrv,
      FormalRV.QParamSpec.BasisTransport.superOf_eq_ket]

/-- ★★ The spectator-framed `gQftMeasure` given row at its lowered body. -/
theorem gqft_source_row (F : Nat) (v : String → Nat) (c : Ctx)
    (hc : HoareQftMeasureValues.RowCtx v c) :
    SourceRow mrow gDefs (F + 2) c (v "dim")
      (HoareQftMeasureLowering.command (v "dim") (v "base") (v "w") (v "gradBase") (v "g")
        (v "cb")) := by
  unfold SourceRow RecordRows.Row
  rw [mrow_binders]
  intro r hr α hreq
  have hcr : HoareQftMeasureValues.RowCtx v
      { c.withVar "r" ((r : Nat) : ℂ) with
        amps := ("α", α) :: (c.withVar "r" ((r : Nat) : ℂ)).amps } :=
    let h := hc.bind "r" (by simp [HoareQftMeasureValues.names]) ((r : Nat) : ℂ)
    ⟨h.values, h.record_base⟩
  have hvv (s : String) (hs : s ∈ HoareQftMeasureValues.names) :=
    HoareQftMeasureValues.hv (F + 2) v _ hcr s hs
  have hrw : r < 2 ^ v "w" := by
    rwa [valN_toN (valN_pow gDefs (F + 2) c _ _ 2 (v "w") (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (hc.values "w" (by simp [HoareQftMeasureValues.names]))))] at hr
  have G := HoareQftMeasureValues.geo_of_requires (F + 2) v _ hcr r hrw hreq
  have hreq' := hreq
  change SProp'.holds gDefs (F + 2) _ ResourceProof.gQftReq.requires at hreq'
  rw [HoareQftMeasureValues.requires_shape] at hreq'
  obtain ⟨_, _, h3, _, _, _, _, h8⟩ := hreq'
  have hgb0 : v "gradBase" = 0 := eq_of_holds _ _ _ _ _ _ _
    (hvv "gradBase" (by simp [HoareQftMeasureValues.names])) (valN_lit _ _ _ _) h3
  have htc : v "top" ≤ v "cb" := le_of_holds _ _ _ _ _ _ _
    (hvv "top" (by simp [HoareQftMeasureValues.names]))
    (hvv "cb" (by simp [HoareQftMeasureValues.names])) h8
  have hQV : QV (HoareQftMeasureValues.inst v r)
      { c.withVar "r" ((r : Nat) : ℂ) with
        amps := ("α", α) :: (c.withVar "r" ((r : Nat) : ℂ)).amps } :=
    ⟨hcr.values "w" (by simp [HoareQftMeasureValues.names]),
      hcr.values "g" (by simp [HoareQftMeasureValues.names]),
      hcr.values "gradBase" (by simp [HoareQftMeasureValues.names]),
      hcr.values "base" (by simp [HoareQftMeasureValues.names]),
      hcr.values "cb" (by simp [HoareQftMeasureValues.names]),
      hcr.values "dim" (by simp [HoareQftMeasureValues.names])⟩
  have hrv : ({ c.withVar "r" ((r : Nat) : ℂ) with
      amps := ("α", α) :: (c.withVar "r" ((r : Nat) : ℂ)).amps } : Ctx).lookupVar "r" =
        (r : ℂ) := by
    simp [Ctx.withVar, Ctx.lookupVar]
  have htop : ({ c.withVar "r" ((r : Nat) : ℂ) with
      amps := ("α", α) :: (c.withVar "r" ((r : Nat) : ℂ)).amps } : Ctx).lookupVar "top" =
        (({ c.withVar "r" ((r : Nat) : ℂ) with
          amps := ("α", α) :: (c.withVar "r" ((r : Nat) : ℂ)).amps } : Ctx).recBase : ℂ) := by
    rw [hcr.values "top" (by simp [HoareQftMeasureValues.names]), hcr.record_base]
  have hrec : ({ c.withVar "r" ((r : Nat) : ℂ) with
      amps := ("α", α) :: (c.withVar "r" ((r : Nat) : ℂ)).amps } : Ctx).recBase ≤ v "cb" := by
    rw [hcr.record_base]; exact htc
  have hcmd : HoareQftMeasureLowering.command (v "dim") (v "base") (v "w") (v "gradBase") (v "g")
      (v "cb") = commandG (HoareQftMeasureValues.inst v r)
        (fun u ↦ ConstAdders.addNoCarryComAt (v "dim") (v "gradBase") (v "g")
          (adderRec (v "w") (v "g") (v "cb") u))
        (fun u ↦ HoareQftStageContract.stageCom (v "dim") (v "base" + (v "w" - 1 - u))
          (v "cb" + u)) := rfl
  rw [mrow_given, hcmd]
  refine ⟨⟨_, mrow_assumes, rfl⟩, fun ρ hρ ↦ ?_⟩
  have hin := hρ.1
  rw [mrow_assumes] at hin
  change satisfiesKetStab gDefs (F + 2) _ _ inKet ρ at hin
  replace hin := (satisfiesKetStab_eq_full _ _ _ _ _ _ (wires_in _ F _ hQV)).mp hin
  rw [vec_in _ G F _ hQV] at hin
  have hpos : ρ.PosSemidef := by rw [hin]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have h0 := hin.trans (FormalRV.QParamSpec.BasisTransport.superOf_eq_ket _ _ _ _).symm
  have I := run _ G _ hgb0 _ _ (fun u hu1 hu2 ↦ adder_rows_q (F + 2) c _ G u hu1 hu2)
    (fun u hu ↦ stage_rows (F + 2) v _ hcr r G htc u hu) ρ hpos h0
  exact post_of_inv _ G F _ hQV r hrw hrv htop hrec _ I

#verify_clean stage_rows
#verify_clean adder_rows_q
#verify_clean post_of_inv
#verify_clean gqft_source_row

end FormalRV.Audit.Gidney2025.QftMeasureFramed
