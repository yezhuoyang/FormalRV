import FormalRV.Descent.Passes.SynthWitness
import FormalRV.Descent.Passes.Ground.GroundAdmit
import FormalRV.Descent.Passes.CliffordT.CliffordTEndpoint

/-!
# Mixed runs

The leaf rule of the pass chain admitted a maximal straight-line run in two cases: every merged
rotation an exact template (`pend_sound`, error zero), or every merged rotation a synthesis
request (`synth_sound`, error `Σ eps`).  This module proves the general rule: any mix.

P5 decides each merged rotation by its depth (`select`): a closed depth of at most three is an
exact template, anything else is a synthesis request (`select_cases`).  So a run needs no
admission beyond the run check (`MixedOK`).  The rotations are threaded one at a time
(`mixed_acc`), from the scoper state and the allocator cursor the previous one left:

* a synthesis request is a capsule within `eps` of the request, by the certified policy
  (`SynthCert`), as in `synth_acc`;
* an exact template is a capsule with error zero for its own rotation (`rotsSound_exact`).  Its
  layout, its zero-error certificate and its junk are the existing ones, for the one-rotation
  list (`ScopedRunIntervals.of_intervals`, `PrimitiveItemsCertificate.certificate`,
  `invis_primJunk`); the ideal side is the rotation's unitary (`OCapsule.of_exact_unitary`), where
  the whole-run rule had the source run's command.

Errors add (`OCapsule.seq`), so the run is within `Σ eps` over its synthesis requests only.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.PendingApproximation (idealRotations idealRotations_append)
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.QParamSpecPPM.SymbolicPauliExchange (DataAxis wire)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool mem_pool pool_bounds)
open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt)
open FormalRV.QParamSpecPPM.ExactRunComposition (commandFrom junkFrom cleanPool)
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation (stages)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open Matrix
open scoped ComplexOrder

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-! ## P5 decides every rotation -/

/-- **Selection is total**: a rotation is an exact template (closed depth at most three), or a
synthesis request. -/
theorem select_cases (r : RotSym) :
    (closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) ∨ select r = .synth r := by
  by_cases hc : closedE r.exp = true
  · by_cases hd : PrimitiveRotation.depth r ≤ 3
    · exact Or.inl ⟨hc, hd⟩
    · right
      simp only [PrimitiveRotation.depth] at hd
      obtain ⟨k, hk⟩ : ∃ k, r.exp.eval [] [] = k + 4 := ⟨r.exp.eval [] [] - 4, by omega⟩
      simp [select, hc, hk]
  · right
    simp [select, hc]

/-! ## An exact capsule against a unitary on the data -/

section Unitary

variable {dim : Nat}

/-- **An exact lowering of a unitary on the data is an observable capsule with error zero**,
when its junk is invisible to data observables and keeps future resources clean.  The ideal side
is the unitary itself; no source command is needed. -/
theorem OCapsule.of_exact_unitary {D M lo hi : Nat} {Cp : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} (U : Square dim) (hU : Uᴴ * U = 1)
    (hcomm : ∀ w, D ≤ w → CommutesAt U w) (hlo : lo ≤ hi) (hD : D ≤ lo) (hhi : hi ≤ M)
    (hM : M < dim)
    (hlow : ∀ ρ, CleanOn dim (pool M lo hi) ρ → c_eval Cp ρ = J (U * ρ * Uᴴ))
    (hJ : Invis D J)
    (hfut : ∀ a b, hi ≤ a → b ≤ M → ∀ ρ, CleanOn dim (pool M a b) ρ →
      CleanOn dim (pool M a b) (J ρ)) :
    OCapsule dim D M lo hi Cp (fun ρ ↦ U * ρ * Uᴴ) 0 := by
  have hclean : ∀ a b, D ≤ a → b ≤ M → ∀ ρ : DensityMat dim, CleanOn dim (pool M a b) ρ →
      CleanOn dim (pool M a b) (U * ρ * Uᴴ) := fun a b ha hb ρ hρ w hw ↦ by
    have hDw : D ≤ w := by
      rw [mem_pool] at hw; omega
    exact FormalRV.QParamPPM.MeasureResetCore.suppAt_conj U ((hcomm w hDw).proj false) (hρ w hw)
  refine {
    ordered := hlo, record_after := hD, record_before := hhi, syndrome_lt := hM
    lowering := fun ρ hρ _ O hO ↦ by
      rw [hlow ρ hρ, Matrix.mul_sub, trace_sub, hJ O hO.2, sub_self]; simp
    ideal_clean := hclean
    command_preserves := fun a b ha hb ρ hρ hV ↦ by
      rw [hlow ρ hρ]
      exact hfut a b ha hb _ (hclean a b (by omega) hb ρ hV)
    target_psd := fun ρ _ hp ↦ c_eval_psd_preserving Cp ρ hp
    target_trace := fun ρ hρ _ ↦ le_of_eq ?_
    ideal := fun O hO ↦ ⟨Uᴴ * O * U, ⟨obs_conj hO.1 U hU, fun w hw ↦
        commutesAt_mul (commutesAt_mul (commutesAt_ct (hcomm w hw)) (hO.2 w hw)) (hcomm w hw)⟩,
      fun X _ ↦ trace_mul_conj O U X⟩
    error_nonneg := le_rfl }
  rw [hlow ρ hρ]
  have h1 := hJ 1 (fun w _ ↦ commutesAt_one w) (U * ρ * Uᴴ)
  rw [Matrix.one_mul, Matrix.one_mul] at h1
  rw [h1, trace_mul_comm (U * ρ) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

open scoped Matrix.Norms.L2Operator in
/-- A zero-error certificate is an equation. -/
theorem cert_exact {env : VarEnv} {ae : ArrEnv} {off : Nat} {rs : List RotSym} {W : List Nat}
    {Cp : BaseCom dim} {J : DensityMat dim → DensityMat dim}
    (h : FlushCertificate.Certificate dim env ae off rs W Cp J 0) (ρ : DensityMat dim)
    (hρ : CleanOn dim W ρ) : c_eval Cp ρ = J (idealRotations dim env ae off rs ρ) := by
  have h0 : ‖c_eval Cp ρ - J (idealRotations dim env ae off rs ρ)‖ ≤ 0 := by
    simpa using h.sound ρ hρ
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))

/-- **Laid-out exact rotations are an observable capsule for their unitary**, with error
zero.  The layout is the existing one (`ScopedRunIntervals.Layout`); the command is the existing
run command; the ideal side is the rotations' unitary, given as `U`. -/
theorem layout_capsule (cfg : Placement) (st : ACursor) (env : VarEnv) (ae : ArrEnv) (D : Nat)
    (base : GExpr) (rs : List RotSym)
    (hl : ScopedRunIntervals.Layout cfg st env ae dim D base rs)
    (U : Square dim) (hU : Uᴴ * U = 1) (hcomm : ∀ w, D ≤ w → CommutesAt U w)
    (hideal : ∀ ρ, idealRotations dim env ae (cfg.dataOff.eval env ae) rs ρ = U * ρ * Uᴴ)
    (hD : D ≤ ScopedRunIntervals.recordStart cfg st env ae)
    (hhi : ScopedRunIntervals.recordStart cfg st env ae +
      3 * ScopedRunAllocation.preparationCount rs ≤ cfg.measAnc.eval env ae)
    (hM : cfg.measAnc.eval env ae < dim) :
    OCapsule dim D (cfg.measAnc.eval env ae) (ScopedRunIntervals.recordStart cfg st env ae)
      (ScopedRunIntervals.recordStart cfg st env ae + 3 * ScopedRunAllocation.preparationCount rs)
      (commandFrom (stages cfg env ae dim (ScopedRunAllocation.items cfg base st rs)) Com.cskip)
      (fun ρ ↦ U * ρ * Uᴴ) 0 := by
  have hc := PrimitiveItemsCertificate.certificate cfg env ae dim
    (ScopedRunAllocation.items cfg base st rs) (List.range D) hl.ready
  rw [ScopedRunAllocation.rotations_items] at hc
  refine OCapsule.of_exact_unitary
    (J := junkFrom (stages cfg env ae dim (ScopedRunAllocation.items cfg base st rs)) id) U hU
    hcomm (Nat.le_add_right _ _) hD hhi hM (fun ρ hρ ↦ ?_) ?_ ?_
  · rw [← hideal]
    refine cert_exact hc ρ (cleanOn_mono (fun w hw ↦ ?_) hρ)
    obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hs
    exact hl.clean i hi' w hw
  · refine invis_junkFrom _ _ (fun s hs ↦ ?_) invis_id
    simp only [FormalRV.QParamSpecPPM.PrimitiveRunAllocation.stages, List.mem_map] at hs
    obtain ⟨i, hi', rfl⟩ := hs
    exact invis_primJunk _ _ _ _ _ _ (fun w hw ↦ by
      have := hl.touched i hi' w hw
      exact ⟨this.1, by omega⟩)
  · intro a b ha hb
    apply PrimitiveRunRegion.fold_preserves (pool (cfg.measAnc.eval env ae) a b) _ ?_ id
      (fun _ h ↦ h)
    intro s hs
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hs
    apply PrimitiveRotation.junk_preserves_clean cfg i.before env ae i.site dim i.rotation
      (hl.ready.primitive i hi').2 (hl.ready.resources i hi')
      (pool (cfg.measAnc.eval env ae) a b) (pool_bounds dim _ a b hb hM)
    intro w hw htw
    rw [mem_pool] at hw
    have := (hl.touched i hi' w htw).2
    omega

end Unitary

/-! ## Rotations, threaded -/

/-- **The claim for a list of rotations** at a parameter point: their resolved ground
instructions `G'` scope and allocate from any state; once the end state fits the layout, the
target is one observable capsule for the product of the rotations, within the synthesis budget of
their ground instructions `G`.  It is the body of `Sound`, with the rotations as the ideal. -/
def RotsSound (genv : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax : Nat)
    (eps : Synthesis.Request → ℝ) (cfg : Placement) (env : VarEnv) (G G' : List QParamPPMAST)
    (rs : List RotSym) : Prop :=
  ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
    ∃ (outs : List QParamPPMAST) (bb' : Nat) (am' : AMap) (st' : ACursor),
      (∃ F0, ∀ F, F0 ≤ F → scopeL genv F (.lit bb) am G' = some (outs, .lit bb', am')) ∧
      ClosedE ae st'.base ∧ bb ≤ bb' ∧ st.base.eval [] ae ≤ st'.base.eval [] ae ∧
      (∃ Cp0 : BaseCom dim, AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp0) ∧
      (bb' ≤ Bmax → st'.base.eval [] ae ≤ Rmax →
        ∃ (Cp : BaseCom dim) (ε : ℝ), ε ≤ budget eps G ∧
          AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp ∧
          OCapsule dim D (cfg.measAnc.eval [] ae) (cfg.mBase.eval [] ae + st.base.eval [] ae)
            (cfg.mBase.eval [] ae + st'.base.eval [] ae) Cp
            (idealRotations dim env ae (cfg.dataOff.eval [] ae) rs) ε)

variable {gs : GadgetEnv} {genv : PPMGadgetEnv} {ae : ArrEnv} {dim D Bmax Rmax : Nat}
variable {pol : Synthesis.Policy} {eps : Synthesis.Request → ℝ}

/-- No rotation. -/
theorem RotsSound.nil (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) :
    RotsSound genv ae dim D Bmax Rmax eps cfg env [] [] [] :=
  fun st bb am hst ↦ ⟨[], bb, am, st, ⟨0, fun _ _ ↦ rfl⟩, hst, le_rfl, le_rfl,
    ⟨Com.cskip, AllocatedAs.nop cfg st ae dim []⟩, fun _ hR ↦
      ⟨Com.cskip, 0, by simp, AllocatedAs.nop cfg st ae dim [],
        (OCapsule.skip _ (by have := hL.data; have := hL.anc; omega)
          (by have := hL.recs; omega) hL.meas).ideal_congr (fun ρ ↦ by simp [c_eval])⟩⟩

/-- **Sequence: the errors add**, the ideal is the product. -/
theorem RotsSound.append {cfg : Placement} {env : VarEnv} {G1 G1' G2 G2' : List QParamPPMAST}
    {rs1 rs2 : List RotSym}
    (h1 : RotsSound genv ae dim D Bmax Rmax eps cfg env G1 G1' rs1)
    (h2 : RotsSound genv ae dim D Bmax Rmax eps cfg env G2 G2' rs2) :
    RotsSound genv ae dim D Bmax Rmax eps cfg env (G1 ++ G2) (G1' ++ G2') (rs1 ++ rs2) := by
  intro st bb am hst
  obtain ⟨o1, b1, a1, s1, ⟨F1, hs1⟩, hc1, hb1, hr1, ⟨Q1, hq1⟩, hg1⟩ := h1 st bb am hst
  obtain ⟨o2, b2, a2, s2, ⟨F2, hs2⟩, hc2, hb2, hr2, ⟨Q2, hq2⟩, hg2⟩ := h2 s1 b1 a1 hc1
  refine ⟨o1 ++ o2, b2, a2, s2, ⟨max F1 F2, fun F hF ↦ ?_⟩, hc2, by omega, by omega,
    ⟨_, QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ hq1 hq2⟩, fun hB hR ↦ ?_⟩
  · exact scopeL_append genv F _ _ _ _ _ _ _ _ _ _ (hs1 F (le_of_max_le_left hF))
      (hs2 F (le_of_max_le_right hF))
  · obtain ⟨P1, e1, he1, ha1, hcap1⟩ := hg1 (by omega) (by omega)
    obtain ⟨P2, e2, he2, ha2, hcap2⟩ := hg2 hB hR
    refine ⟨Com.useq P1 P2, e1 + e2, by rw [budget_append]; linarith, QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ ha1 ha2,
      (hcap1.seq hcap2).ideal_congr (fun ρ ↦ ?_)⟩
    rw [idealRotations_append]
    rfl

/-- The claim sees the rotations only through their product. -/
theorem RotsSound.congr {cfg : Placement} {env : VarEnv} {G G' : List QParamPPMAST}
    {rs rs' : List RotSym} (h : RotsSound genv ae dim D Bmax Rmax eps cfg env G G' rs)
    (he : ∀ ρ, idealRotations dim env ae (cfg.dataOff.eval [] ae) rs' ρ =
      idealRotations dim env ae (cfg.dataOff.eval [] ae) rs ρ) :
    RotsSound genv ae dim D Bmax Rmax eps cfg env G G' rs' := by
  intro st bb am hst
  obtain ⟨outs, bb', am', st', hs, hc, hb, hr, ha0, hg⟩ := h st bb am hst
  refine ⟨outs, bb', am', st', hs, hc, hb, hr, ha0, fun hB hR ↦ ?_⟩
  obtain ⟨Cp, ε, hε, ha, hcap⟩ := hg hB hR
  exact ⟨Cp, ε, hε, ha, hcap.ideal_congr he⟩

/-- **A synthesis request**, by the certified policy. -/
theorem rotsSound_synth (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (r : RotSym)
    (hax : DataAxis D env ae (cfg.dataOff.eval env ae) r.axis) :
    ∃ body, rsv pol ([(groundReq env ae r).ast].map measNorm) = some [body] ∧
      RotsSound genv ae dim D Bmax Rmax eps cfg env [(groundReq env ae r).ast] [body] [r] := by
  have hoff : cfg.dataOff.eval env ae = cfg.dataOff.eval [] ae := hL.closed.data env
  obtain ⟨body, hbody, hrun⟩ := hcert (groundReq env ae r) cfg hL (reqOK_groundReq (hoff ▸ hax))
  refine ⟨body, ?_, fun st bb am hst ↦ ?_⟩
  · have hm := measNorm_reqs env ae [r]
    simp only [List.map_cons, List.map_nil] at hm
    rw [List.map_cons, List.map_nil, hm]
    exact (rsv_cons pol _ _ _).mpr ⟨body, [], by simpa using hbody, rfl, rfl⟩
  · obtain ⟨outs, bb', am', st', hs, hc, hb, hr, ha0, hg⟩ := hrun st bb am hst
    refine ⟨outs, bb', am', st', hs, hc, hb, hr, ha0, fun hB hR ↦ ?_⟩
    obtain ⟨Cp, ε, hε, ha, hcap⟩ := hg hB hR
    refine ⟨Cp, ε, ?_, ha, hcap.ideal_congr (fun ρ ↦ (ideal_groundReq dim env ae _ r ρ).symm)⟩
    have hbud := budget_reqs eps env ae [r]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hbud
    rw [hbud]
    exact hε

/-- **An exact template**: one quarter, injection, frame or phase template, scoped from any
state and allocated from any cursor, is a capsule for its own rotation with error zero. -/
theorem rotsSound_exact (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (σ : Cursor) (n mn : Nat) (r : RotSym)
    (hp : closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3)
    (hax : DataAxis D env ae (cfg.dataOff.eval env ae) r.axis) :
    RotsSound genv ae dim D Bmax Rmax eps cfg env (groundBlock env ae σ n mn [r])
      (groundBlock env ae σ n mn [r]) [r] := by
  intro st bb am hst
  have hoff : cfg.dataOff.eval env ae = cfg.dataOff.eval [] ae := hL.closed.data env
  have hp' : ∀ x ∈ [r], closedE x.exp = true ∧ PrimitiveRotation.depth x ≤ 3 := fun x hx ↦ by
    rw [List.mem_singleton] at hx; subst hx; exact hp
  have hq : ∀ x ∈ [r], ∀ f ∈ x.axis, f.reg = .q := fun x hx ↦ by
    rw [List.mem_singleton] at hx; subst hx; exact hax.quantum
  have hb := blockAfter_base env ae cfg σ.recd [] [r] st mn hp'
  have hall := groundBlock_allocated env ae cfg hL.closed dim σ.recd [r] bb mn st st (.lit bb) hp'
    rfl (by rw [hL.closed.mrec env, hst env])
  refine ⟨scopedBlock env ae σ.recd bb mn [r], bb + ScopedRunAllocation.preparationCount [r],
    ScopedRunAllocation.finalMap am [r], blockAfter env ae cfg σ.recd st mn [r],
    ⟨17, fun F hF ↦ ?_⟩, blockAfter_closed env ae cfg σ.recd _ st mn hp' hst, by omega, by omega,
    ⟨_, hall⟩, fun hB hR ↦ ?_⟩
  · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 17 := ⟨F - 17, by omega⟩
    exact scopeL_block env ae genv F σ [r] n mn bb am hp' hq
  · rw [hb] at hR
    have hD : D ≤ dim := by
      have := hL.data; have := hL.anc; have := hL.recs; have := hL.meas; omega
    have hl := ScopedRunIntervals.of_intervals cfg st env ae dim D (.lit bb) [r] hp'
      (fun x hx ↦ by
        rw [List.mem_singleton] at hx; subst hx
        exact ScopedCheckedRunIntervals.data_valid cfg env ae D x hax)
      (by simp only [ScopedRunIntervals.ancStart, nexpr_eval, hL.closed.anc env]
          have := hL.data; omega)
      (by simp only [ScopedRunIntervals.ancStart, ScopedRunIntervals.recordStart, nexpr_eval,
            hL.closed.anc env, hL.closed.mrec env, hst env]
          have := hL.anc; omega)
      (by simp only [ScopedRunIntervals.recordStart, hL.closed.mrec env, hst env,
            hL.closed.meas env]
          have := hL.recs; omega)
      (by rw [hL.closed.meas env]; exact hL.meas)
    have hok : ReqOK D ae (cfg.dataOff.eval [] ae) (groundReq env ae r) :=
      reqOK_groundReq (hoff ▸ hax)
    have key := layout_capsule cfg st env ae D (.lit bb) [r] hl
      (reqU dim ae (cfg.dataOff.eval [] ae) (groundReq env ae r))
      (ideal_unitary hD hok.axis) (ideal_commutes hD hok.axis)
      (fun ρ ↦ by rw [hoff, ← ideal_groundReq]; rfl)
      (by simp only [ScopedRunIntervals.recordStart, hL.closed.mrec env, hst env]
          have := hL.data; have := hL.anc; omega)
      (by simp only [ScopedRunIntervals.recordStart, hL.closed.mrec env, hst env,
            hL.closed.meas env]
          have := hL.recs; omega)
      (by rw [hL.closed.meas env]; exact hL.meas)
    simp only [ScopedRunIntervals.recordStart, hL.closed.mrec env, hst env,
      hL.closed.meas env] at key
    rw [hb, ← Nat.add_assoc]
    exact ⟨_, 0, by rw [budget_free eps _ (free_groundBlock env ae σ n mn [r])],
      hall.congr fun ρ ↦ PrimitiveRunAllocation.commandFrom_channel _ Com.cskip ρ,
      key.ideal_congr (fun ρ ↦ by rw [← ideal_groundReq]; rfl)⟩

/-- **The rotations of a run, threaded**: each one, exact template or synthesis request,
from the state the previous one left.  The run's P6 block instantiates and resolves, and is one
capsule for the product of its rotations, within the sum of `eps` over its synthesis requests —
the budget of its ground instructions; the exact templates cost nothing. -/
theorem mixed_acc (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) :
    ∀ (rs : List RotSym) (n mn : Nat),
      (∀ r ∈ rs, DataAxis D env ae (cfg.dataOff.eval env ae) r.axis) →
      ∃ G, Inst genv ae env (QParamPPMAST.seqAll (blockList σ n mn (rs.map select))) G ∧
        ∃ G', rsv pol (G.map measNorm) = some G' ∧
          RotsSound genv ae dim D Bmax Rmax eps cfg env G G' rs
  | [], _, _, _ => ⟨[], ⟨1, rfl⟩, [], rfl, RotsSound.nil cfg hL env⟩
  | r :: rs, n, mn, hax => by
      obtain ⟨G2, hi2, G2', hv2, h2⟩ := mixed_acc hcert cfg hL env σ rs (n + (select r).anc)
        (mn + (select r).recs) (fun x hx ↦ hax x (by simp [hx]))
      have hr := hax r (by simp)
      simp only [List.map_cons, blockList]
      rcases select_cases r with hp | hs
      · have hi1 := inst_block env ae genv σ [r] n mn (fun x hx ↦ by
          rw [List.mem_singleton] at hx; subst hx; exact hp)
        simp only [List.map_cons, List.map_nil, blockList, QParamPPMAST.seqAll] at hi1
        exact ⟨_, Inst.seqAll_cons hi1 hi2, _,
          by rw [List.map_append, measNorm_groundBlock]
             exact rsv_append pol (rsv_free pol _ (free_groundBlock env ae σ n mn [r])) hv2,
          (rotsSound_exact cfg hL env σ n mn r hp hr).append h2⟩
      · obtain ⟨body, hv1, h1⟩ := rotsSound_synth hcert cfg hL env r hr
        have hi1 : Inst genv ae env
            ((select r).inst (.add σ.anc (.lit n)) (.add σ.recd (.lit mn)))
            [(groundReq env ae r).ast] := by
          rw [hs]; exact ⟨1, inst_synth genv ae 0 env r⟩
        exact ⟨_, Inst.seqAll_cons hi1 hi2, _,
          by rw [List.map_append]; exact rsv_append pol hv1 hv2, h1.append h2⟩

/-- **A mixed run at a parameter point.**  A checked source run, whatever P5 makes of its
merged rotations, compiled and resolved by a certified policy, is sound against the source run
within the sum of `eps` over its synthesis requests. -/
theorem mixed_sound (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) (n mn : Nat) (c : Circ)
    (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base)
    (hcheck : check D env ae (cfg.dataOff.eval env ae) c = true) :
    Sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am c
      (QParamPPMAST.seqAll (blockList σ n mn ((merged c).map select))) := by
  have hoff : cfg.dataOff.eval env ae = cfg.dataOff.eval [] ae := hL.closed.data env
  have hax := ScopedCheckedRunIntervals.merged_axes D env ae _ c hcheck
  obtain ⟨G, hi, G', hv, hrun⟩ := mixed_acc hcert cfg hL env σ (merged c) n mn
    (fun r hr ↦ hax r hr)
  obtain ⟨outs, bb', am', st', hs, hc, hb, hr, ha0, hg⟩ := hrun st bb am hst
  refine ⟨G, hi, G', hv, outs, bb', am', st', hs, hc, hb, hr, ha0, fun hB hR ↦ ?_⟩
  obtain ⟨Cp, ε, hε, ha, hcap⟩ := hg hB hR
  have hDd : D ≤ dim := by
    have := hL.data; have := hL.anc; have := hL.recs; have := hL.meas; omega
  have hdim := CheckedRunFreshness.check_mono hDd hcheck
  have hadmit := RunCertificateProducer.checked dim env ae _ c hdim
  obtain ⟨Cs, hCs⟩ := hadmit.produce_named
  obtain ⟨hgood, hcomm⟩ := CheckedRunCompilation.merge_inputs dim env ae _ c hdim
  refine ⟨Cp, Cs, ε, hε,
    ⟨run_gat gs ae dim env _ c Cs hdim
      (hadmit.execution gs (FormalRV.QParam.depth c) le_rfl Cs hCs.source_denote), ha,
      hcap.ideal_congr (fun ρ ↦ ?_)⟩⟩
  rw [← hCs.ideal_eq ρ, ← FlushCertificate.ideal_merge dim env ae _ _ _ _ hgood hcomm ρ, hoff]
  rfl

/-! ## Admission -/

/-- **The admission of a run, exact, synthesised or mixed**: the run check.  It asks nothing
of the individual rotations, because P5 decides each one (`select_cases`): a closed depth of at
most three is laid out as an exact template, anything else is a synthesis request. -/
def MixedOK (D : Nat) (ae : ArrEnv) (c : Circ) (env : VarEnv) (off : Nat) : Prop :=
  check D env ae off c = true

/-- A synthesised run is a mixed run. -/
theorem mixedOK_of_synthOK {D : Nat} {ae : ArrEnv} {c : Circ} {env : VarEnv} {off : Nat}
    (h : SynthOK D ae c env off) : MixedOK D ae c env off := h.1

/-- An exact run is a mixed run. -/
theorem mixedOK_of_runOK {D : Nat} {ae : ArrEnv} {c : Circ} {env : VarEnv} {off : Nat}
    (h : RunOK D env ae off c) : MixedOK D ae c env off := h.1

/-- **The run rule, discharged** from a certified policy, for every checked run. -/
theorem mixedSound_of_cert (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) :
    SynthSound gs genv ae dim D Bmax Rmax pol eps (MixedOK D ae) :=
  fun cfg env σ n mn c st bb am hL hst h ↦
    mixed_sound hcert cfg hL env σ n mn c st bb am hst h

/-- The mixed-run check, executable. -/
def mixedOKB (D : Nat) (ae : ArrEnv) (c : Circ) (env : VarEnv) (off : Nat) : Bool :=
  check D env ae off c

theorem mixedOK_of_b {D : Nat} {ae : ArrEnv} {c : Circ} {env : VarEnv} {off : Nat}
    (h : mixedOKB D ae c env off = true) : MixedOK D ae c env off := h

/-- The executable synthesised-run check implies the mixed-run check. -/
theorem mixedOKB_of_synthOKB {D : Nat} {ae : ArrEnv} {c : Circ} {env : VarEnv} {off : Nat}
    (h : synthOKB D ae c env off = true) : mixedOKB D ae c env off = true := by
  simp only [synthOKB, Bool.and_eq_true] at h
  exact h.1

/-- The executable exact-run check implies the mixed-run check. -/
theorem mixedOKB_of_runOKB {D : Nat} {ae : ArrEnv} {c : Circ} {env : VarEnv} {off : Nat}
    (h : runOKB D env ae off c = true) : mixedOKB D ae c env off = true := by
  simp only [runOKB, Bool.and_eq_true] at h
  exact h.1

/-- **Admission of a program body, by evaluation**: with mixed runs and calls. -/
theorem admit_mixed_of_b (gs : GadgetEnv) (n : Nat) (env : VarEnv) (off : Nat)
    (R : List (Item Run))
    (h : admitLB D ae (admitCallB gs D ae (mixedOKB D ae) n) (mixedOKB D ae) env off R = true) :
    AdmitL (AdmitCall gs (MixedOK D ae) D ae n) (MixedOK D ae) D ae env off R :=
  admitLB_sound (fun g as m env off h ↦ admitCallB_sound gs (fun _ _ _ h ↦ mixedOK_of_b h)
    n g as m env off h) (fun _ _ _ h ↦ mixedOK_of_b h) env off R h

/-! ## The endpoint -/

/-- **The pass chain's endpoint, with mixed runs.**  As `ground_endpoint_synth`, with
every checked run admitted (`MixedOK`), whatever the mix of exact templates and synthesis
requests among its merged rotations: the artifact's channel is within `Σ eps` of its synthesis
requests of the source's, in the observable (trace-distance) sense, up to junk on fresh
resources. -/
theorem ground_endpoint_mixed (gs : GadgetEnv) (policy : Synthesis.Policy)
    (eps : Synthesis.Request → ℝ) (genvC : PPMGadgetEnv) (ae : ArrEnv)
    (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (hcert : SynthCert genvC ae dim D Bmax Rmax policy eps)
    (hgs : GadgetsOK gs) (hlibC : LibCompiled gs genvC)
    (hT : compileK c = some T) (hshift : rawShiftFree c = true)
    (hpol : ∀ q b, policy q = some b → CallFree b = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (MixedOK D ae) D ae n) (MixedOK D ae) D ae env 0 R) :
    Endpoint gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T :=
  ground_endpoint_calls gs policy eps genvC ae dim D Bmax Rmax ab mb ma env c T (MixedOK D ae)
    (mixedSound_of_cert hcert) hgs hlibC hT hshift hpol hD hA hR hM n hadm

#verify_clean select_cases
#verify_clean OCapsule.of_exact_unitary
#verify_clean layout_capsule
#verify_clean RotsSound.append
#verify_clean rotsSound_synth
#verify_clean rotsSound_exact
#verify_clean mixed_acc
#verify_clean mixed_sound
#verify_clean mixedSound_of_cert
#verify_clean mixedOK_of_b
#verify_clean admit_mixed_of_b
#verify_clean ground_endpoint_mixed

end FormalRV.Descent.Passes

namespace FormalRV.Descent.Passes.CliffordT

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.Descent.Passes

/-- **The pass chain's endpoint under the Clifford+T policy, with mixed runs**, and no
synthesis hypothesis: once admitted and fitted, the printed artifact denotes a channel within
`budget (ctEps ae)` — at most `2·10⁻⁹` per synthesis request, nothing for an exact template — of
the source's, in the observable (trace-distance) sense, up to junk on fresh resources. -/
theorem ground_endpoint_mixed_ct (gs : GadgetEnv) (genvC : PPMGadgetEnv) (ae : ArrEnv)
    (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (hgs : GadgetsOK gs) (hlibC : LibCompiled gs genvC)
    (hT : compileK c = some T) (hshift : rawShiftFree c = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (MixedOK D ae) D ae n) (MixedOK D ae) D ae env 0 R) :
    Endpoint gs (ctPolicy ae) (ctEps ae) genvC ae dim D Bmax Rmax ab mb ma env c T :=
  ground_endpoint_mixed gs (ctPolicy ae) (ctEps ae) genvC ae dim D Bmax Rmax ab mb ma env c T
    (ct_cert_checked genvC ae dim D Bmax Rmax) hgs hlibC hT hshift (ctPolicy_callFree ae) hD hA hR
    hM n hadm

#verify_clean ground_endpoint_mixed_ct

end FormalRV.Descent.Passes.CliffordT
