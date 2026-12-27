import FormalRV.Descent.Passes.SynthWitness
import FormalRV.Descent.Passes.PauliQuat

/-!
# A block of primitive rotations is a capsule for their product

`block_capsule`: the scoped block of a list of primitive rotations on data axes lowers the product
of the rotations exactly, as an observable capsule (`OCapsule`, error zero).  Unlike `run_gp` it
needs no source circuit: the ideal is the rotations' own product, a unitary on the data.

`OCapsule.of_unitary` builds a capsule from an exact lowering to a data unitary up to invisible
junk; `OCapsule.swap_unitary` replaces the ideal unitary by another at the cost of their distance
as seen by observables.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK c_eval_trace_preserving c_eval_psd_preserving)
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.PendingApproximation (idealRotations)
open FormalRV.QParamSpecPPM.SymbolicPauliExchange (DataAxis wire)
open FormalRV.QParamSpecPPM.GateDictionary (pauliMatrix rotSym_axis_dictionary)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool mem_pool)
open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt commutesAt_one)
open FormalRV.PauliRotation (rotOf rotOf_cancel)
open Matrix
open scoped ComplexOrder

variable {dim : Nat}

/-- **A capsule against a data unitary**, from an exact lowering up to invisible junk. -/
theorem OCapsule.of_unitary {D M lo hi : Nat} {Cp : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} (U : Square dim) (hU : Uᴴ * U = 1)
    (hcomm : ∀ w, D ≤ w → CommutesAt U w) (hlo : lo ≤ hi) (hD : D ≤ lo) (hhi : hi ≤ M)
    (hM : M < dim)
    (hlow : ∀ ρ, CleanOn dim (pool M lo hi) ρ → c_eval Cp ρ = J (U * ρ * Uᴴ))
    (hJ : Invis D J)
    (hfut : ∀ a b, hi ≤ a → b ≤ M → ∀ ρ, CleanOn dim (pool M a b) ρ →
      CleanOn dim (pool M a b) (J ρ)) :
    OCapsule dim D M lo hi Cp (fun ρ ↦ U * ρ * Uᴴ) 0 where
  ordered := hlo
  record_after := hD
  record_before := hhi
  syndrome_lt := hM
  lowering := fun ρ hρ _ O hO ↦ by
    rw [hlow ρ hρ, Matrix.mul_sub, trace_sub, hJ O hO.2, sub_self]; simp
  ideal_clean := fun a b ha hb ρ hρ w hw ↦ by
    have hDw : D ≤ w := by rw [mem_pool] at hw; omega
    exact FormalRV.QParamPPM.MeasureResetCore.suppAt_conj U ((hcomm w hDw).proj false) (hρ w hw)
  command_preserves := fun a b ha hb ρ hρ hV ↦ by
    rw [hlow ρ hρ]
    refine hfut a b ha hb _ (fun w hw ↦ ?_)
    have hDw : D ≤ w := by rw [mem_pool] at hw; omega
    exact FormalRV.QParamPPM.MeasureResetCore.suppAt_conj U ((hcomm w hDw).proj false) (hV w hw)
  target_psd := fun ρ _ hp ↦ c_eval_psd_preserving Cp ρ hp
  target_trace := fun ρ hρ _ ↦ by
    rw [hlow ρ hρ]
    have h1 := hJ 1 (fun w _ ↦ commutesAt_one w) (U * ρ * Uᴴ)
    rw [Matrix.one_mul, Matrix.one_mul] at h1
    rw [h1, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  ideal := fun O hO ↦ ⟨Uᴴ * O * U, ⟨obs_conj hO.1 U hU, fun w hw ↦
      commutesAt_mul (commutesAt_mul (commutesAt_ct (hcomm w hw)) (hO.2 w hw)) (hcomm w hw)⟩,
    fun X _ ↦ trace_mul_conj O U X⟩
  error_nonneg := le_rfl

/-- **Replacing the ideal unitary** by another costs their distance as seen by observables. -/
theorem OCapsule.swap_unitary {D M lo hi : Nat} {Cp : BaseCom dim} {ε δ : ℝ} (U V : Square dim)
    (h : OCapsule dim D M lo hi Cp (fun ρ ↦ U * ρ * Uᴴ) ε) (hV : Vᴴ * V = 1)
    (hcomm : ∀ w, D ≤ w → CommutesAt V w) (hδ : 0 ≤ δ)
    (hclose : ∀ ρ : DensityMat dim, ρ.PosSemidef → ∀ O : Square dim, Obs O →
      ‖(O * (U * ρ * Uᴴ - V * ρ * Vᴴ)).trace‖ ≤ δ * ρ.trace.re) :
    OCapsule dim D M lo hi Cp (fun ρ ↦ V * ρ * Vᴴ) (ε + δ) where
  ordered := h.ordered
  record_after := h.record_after
  record_before := h.record_before
  syndrome_lt := h.syndrome_lt
  lowering := fun ρ hρ hp O hO ↦ by
    have e : (O * (c_eval Cp ρ - V * ρ * Vᴴ)).trace =
        (O * (c_eval Cp ρ - U * ρ * Uᴴ)).trace + (O * (U * ρ * Uᴴ - V * ρ * Vᴴ)).trace := by
      rw [← trace_add, ← Matrix.mul_add]; congr 2; abel
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.lowering ρ hρ hp O hO) (hclose ρ hp O hO.1))
  ideal_clean := fun a b ha hb ρ hρ w hw ↦ by
    have := h.record_after; have := h.ordered; have := h.record_before
    have hDw : D ≤ w := by rw [mem_pool] at hw; omega
    exact FormalRV.QParamPPM.MeasureResetCore.suppAt_conj V ((hcomm w hDw).proj false) (hρ w hw)
  command_preserves := h.command_preserves
  target_psd := h.target_psd
  target_trace := h.target_trace
  ideal := fun O hO ↦ ⟨Vᴴ * O * V, ⟨obs_conj hO.1 V hV, fun w hw ↦
      commutesAt_mul (commutesAt_mul (commutesAt_ct (hcomm w hw)) (hO.2 w hw)) (hcomm w hw)⟩,
    fun X _ ↦ trace_mul_conj O V X⟩
  error_nonneg := add_nonneg h.error_nonneg hδ

/-! ## The product of a list of rotations -/

/-- The request of a rotation. -/
def rotReq (r : RotSym) : Synthesis.Request :=
  ⟨r.neg, r.axis, r.exp, .lit 0, .lit 0, .lit 0, .lit 0, .lit 0⟩

theorem reqRot_rotReq (r : RotSym) : reqRot (rotReq r) = r := rfl

/-- The unitary of a list of rotations, the first acting first. -/
noncomputable def rotsU (dim : Nat) (ae : ArrEnv) (off : Nat) (rs : List RotSym) : Square dim :=
  Dictionary.revPerm dim * RotN.denoteSeq dim (rs.map (RotSym.eval [] ae off)) *
    Dictionary.revPerm dim

theorem idealRotations_rotsU (ae : ArrEnv) (off : Nat) (rs : List RotSym) (ρ : Square dim) :
    idealRotations dim [] ae off rs ρ = rotsU dim ae off rs * ρ * (rotsU dim ae off rs)ᴴ := rfl

theorem rotsU_nil (ae : ArrEnv) (off : Nat) : rotsU dim ae off [] = 1 := by
  simp [rotsU, RotN.denoteSeq, Dictionary.revPerm_mul_self]

theorem rotsU_cons (ae : ArrEnv) (off : Nat) (r : RotSym) (rs : List RotSym) :
    rotsU dim ae off (r :: rs) = rotsU dim ae off rs * reqU dim ae off (rotReq r) := by
  simp only [rotsU, reqU, List.map_cons, RotN.denoteSeq, List.map_nil, Matrix.one_mul,
    reqRot_rotReq]
  rw [Dictionary.revPerm_conj_mul]

theorem rotsU_unitary {D : Nat} (hD : D ≤ dim) (ae : ArrEnv) (off : Nat) :
    ∀ rs : List RotSym, (∀ r ∈ rs, DataAxis D [] ae off r.axis) →
      (rotsU dim ae off rs)ᴴ * rotsU dim ae off rs = 1
  | [], _ => by rw [rotsU_nil]; simp
  | r :: rs, h => by
    rw [rotsU_cons, conjTranspose_mul]
    have h1 := rotsU_unitary hD ae off rs (fun x hx ↦ h x (by simp [hx]))
    have h2 := ideal_unitary hD (q := rotReq r) (h r (by simp))
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (rotsU dim ae off rs)ᴴ, h1, Matrix.one_mul, h2]

theorem rotsU_commutes {D : Nat} (hD : D ≤ dim) (ae : ArrEnv) (off : Nat) :
    ∀ rs : List RotSym, (∀ r ∈ rs, DataAxis D [] ae off r.axis) →
      ∀ w, D ≤ w → CommutesAt (rotsU dim ae off rs) w
  | [], _, w, _ => by rw [rotsU_nil]; exact commutesAt_one w
  | r :: rs, h, w, hw => by
    rw [rotsU_cons]
    exact commutesAt_mul (rotsU_commutes hD ae off rs (fun x hx ↦ h x (by simp [hx])) w hw)
      (ideal_commutes hD (q := rotReq r) (h r (by simp)) w hw)

/-! ## The block capsule -/

open FormalRV.QParamSpecPPM.ScopedRunIntervals (ancStart recordStart)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount items)
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation (stages)
open FormalRV.QParamSpecPPM.ExactRunComposition (commandFrom junkFrom cleanPool)

open scoped Matrix.Norms.L2Operator in
/-- **A block of primitive rotations on data axes is a capsule for their product**, with no
error and no source circuit. -/
theorem block_capsule (cfg : Placement) (st : FormalRV.QParamSpecPPM.ContextualAllocation.Cursor)
    (ae : ArrEnv) (D : Nat) (base : GExpr) (rs : List RotSym)
    (hp : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3)
    (hd : ∀ r ∈ rs, DataAxis D [] ae (cfg.dataOff.eval [] ae) r.axis)
    (hda : D ≤ ancStart cfg [] ae base)
    (har : ancStart cfg [] ae base + preparationCount rs ≤ recordStart cfg st [] ae)
    (hrm : recordStart cfg st [] ae + 3 * preparationCount rs ≤ cfg.measAnc.eval [] ae)
    (hm : cfg.measAnc.eval [] ae < dim) :
    OCapsule dim D (cfg.measAnc.eval [] ae) (recordStart cfg st [] ae)
      (recordStart cfg st [] ae + 3 * preparationCount rs)
      (commandFrom (stages cfg [] ae dim (items cfg base st rs)) Com.cskip)
      (idealRotations dim [] ae (cfg.dataOff.eval [] ae) rs) 0 := by
  have hDdim : D ≤ dim := by unfold ancStart at hda har; omega
  set M := cfg.measAnc.eval [] ae
  set lo := recordStart cfg st [] ae
  set hi := recordStart cfg st [] ae + 3 * preparationCount rs
  have hl := FormalRV.QParamSpecPPM.ScopedRunIntervals.of_intervals cfg st [] ae dim D base rs hp
    (fun r hr ↦ FormalRV.QParamSpecPPM.ScopedCheckedRunIntervals.data_valid cfg [] ae D r
      (hd r hr)) hda har hrm hm
  have hf := FormalRV.QParamSpecPPM.PrimitiveItemsCertificate.certificate cfg [] ae dim
    (items cfg base st rs) (List.range D) hl.ready
  rw [FormalRV.QParamSpecPPM.ScopedRunAllocation.rotations_items] at hf
  have hlow : ∀ ρ, CleanOn dim (pool M lo hi) ρ →
      c_eval (commandFrom (stages cfg [] ae dim (items cfg base st rs)) Com.cskip) ρ =
        junkFrom (stages cfg [] ae dim (items cfg base st rs)) id
          (rotsU dim ae (cfg.dataOff.eval [] ae) rs * ρ *
            (rotsU dim ae (cfg.dataOff.eval [] ae) rs)ᴴ) := by
    intro ρ hρ
    have hc : CleanOn dim (cleanPool (stages cfg [] ae dim (items cfg base st rs))) ρ := by
      refine cleanOn_mono ?_ hρ
      intro w hw
      obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hs
      exact hl.clean i hi' w hw
    have h0 := hf.sound ρ hc
    have hz : ‖c_eval (commandFrom (stages cfg [] ae dim (items cfg base st rs)) Com.cskip) ρ -
        junkFrom (stages cfg [] ae dim (items cfg base st rs)) id
          (idealRotations dim [] ae (cfg.dataOff.eval [] ae) rs ρ)‖ ≤ 0 := by simpa using! h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))
  have hJ : Invis D (junkFrom (stages cfg [] ae dim (items cfg base st rs)) id) := by
    refine invis_junkFrom _ _ (fun s hs ↦ ?_) invis_id
    simp only [stages, List.mem_map] at hs
    obtain ⟨i, hi', rfl⟩ := hs
    exact invis_primJunk _ _ _ _ _ _ (fun w hw ↦ by
      have := hl.touched i hi' w hw; exact ⟨this.1, by omega⟩)
  have hfut : ∀ a b, hi ≤ a → b ≤ M → ∀ ρ, CleanOn dim (pool M a b) ρ →
      CleanOn dim (pool M a b) (junkFrom (stages cfg [] ae dim (items cfg base st rs)) id ρ) := by
    intro a b ha hb ρ hρ
    refine FormalRV.QParamSpecPPM.PrimitiveRunRegion.fold_preserves (pool M a b) _ ?_ id
      (fun _ h ↦ h) ρ hρ
    intro s hs
    simp only [stages, List.mem_map] at hs
    obtain ⟨i, hi', rfl⟩ := hs
    apply FormalRV.QParamSpecPPM.PrimitiveRotation.junk_preserves_clean cfg i.before [] ae
      i.site dim i.rotation (hl.ready.primitive i hi').2 (hl.ready.resources i hi') (pool M a b)
      (FormalRV.QParamSpecPPM.RegionComposition.pool_bounds dim M a b hb hm)
    intro w hw htw
    rw [mem_pool] at hw
    have := (hl.touched i hi' w htw).2
    omega
  have hcap := OCapsule.of_unitary (rotsU dim ae (cfg.dataOff.eval [] ae) rs)
    (rotsU_unitary hDdim ae _ rs hd) (rotsU_commutes hDdim ae _ rs hd) (by omega)
    (by unfold ancStart at hda har; omega) hrm hm hlow hJ hfut
  exact hcap.ideal_congr (fun ρ ↦ idealRotations_rotsU ae _ rs ρ)

/-! ## A block as the body of a synthesis request -/

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-- The origin of a policy body's block. -/
def blockOrigin : Cursor := ⟨GExpr.lit 0, GExpr.lit 0⟩

/-- A block of rotations as one instruction. -/
def blockBody (ae : ArrEnv) (rs : List RotSym) : QParamPPMAST :=
  QParamPPMAST.seqAll (groundBlock [] ae blockOrigin 0 0 rs)

/-- **A block body satisfies the synthesis certificate's obligations** for any ideal its
exact capsule converts to. -/
theorem block_synth (genv : PPMGadgetEnv) (ae : ArrEnv) {D Bmax Rmax : Nat} (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (rs : List RotSym)
    (hp : ∀ r ∈ rs, closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3)
    (hd : ∀ r ∈ rs, DataAxis D [] ae (cfg.dataOff.eval [] ae) r.axis)
    (I : DensityMat dim → DensityMat dim) (ε : ℝ)
    (hI : ∀ {M lo hi : Nat} {Cp : BaseCom dim},
      OCapsule dim D M lo hi Cp (idealRotations dim [] ae (cfg.dataOff.eval [] ae) rs) 0 →
        OCapsule dim D M lo hi Cp I ε)
    (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base) :
    ∃ (outs : List QParamPPMAST) (bb' : Nat) (am' : AMap) (st' : ACursor),
      (∃ F0, ∀ F, F0 ≤ F → scopeL genv F (.lit bb) am [blockBody ae rs] =
        some (outs, .lit bb', am')) ∧
      ClosedE ae st'.base ∧ bb ≤ bb' ∧ st.base.eval [] ae ≤ st'.base.eval [] ae ∧
      (∃ Cp0 : BaseCom dim, AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp0) ∧
      (bb' ≤ Bmax → st'.base.eval [] ae ≤ Rmax →
        ∃ (Cp : BaseCom dim) (ε' : ℝ), ε' ≤ ε ∧
          AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp ∧
          OCapsule dim D (cfg.measAnc.eval [] ae) (cfg.mBase.eval [] ae + st.base.eval [] ae)
            (cfg.mBase.eval [] ae + st'.base.eval [] ae) Cp I ε') := by
  have hq : ∀ r ∈ rs, ∀ f ∈ r.axis, f.reg = .q := fun r hr ↦ (hd r hr).quantum
  set G := groundBlock [] ae blockOrigin 0 0 rs
  set S := scopedBlock [] ae blockOrigin.recd bb 0 rs
  set st' := blockAfter [] ae cfg blockOrigin.recd st 0 rs
  have hsc := fun F ↦ scopeL_block [] ae genv F blockOrigin rs 0 0 bb am hp hq
  have hbase := blockAfter_base [] ae cfg blockOrigin.recd [] rs st 0 hp
  have ha := groundBlock_allocated [] ae cfg hL.closed dim blockOrigin.recd rs bb 0 st st
    (.lit bb) hp rfl rfl
  refine ⟨[QParamPPMAST.seqAll S], bb + ScopedRunAllocation.preparationCount rs,
    ScopedRunAllocation.finalMap am rs, st', ⟨G.length + 18, fun F hF ↦ ?_⟩,
    blockAfter_closed [] ae cfg blockOrigin.recd rs st 0 hp hst, by omega,
    (by show _ ≤ (blockAfter [] ae cfg blockOrigin.recd st 0 rs).base.eval [] ae
        rw [hbase]; omega),
    ⟨_, by simpa [QParamPPMAST.seqAll] using! ha⟩, fun hB hR ↦ ?_⟩
  · obtain ⟨F', rfl⟩ : ∃ F', F = F' + 17 + G.length + 1 := ⟨F - (18 + G.length), by omega⟩
    have hs := inlineAt_seqAll genv (F' + 17) G S (.lit bb)
      (.lit (bb + ScopedRunAllocation.preparationCount rs)) am
      (ScopedRunAllocation.finalMap am rs) (hsc F')
    have h1 := scopeL_cons genv (.lit bb) am (ps := []) hs
    rw [scopeL_nil] at h1
    simpa [blockBody] using! h1
  · rw [hbase] at hR
    have hcap := block_capsule cfg st ae D (.lit bb) rs hp hd
      (by simp only [ScopedRunIntervals.ancStart, nexpr_eval, hL.closed.anc []]
          have := hL.data; omega)
      (by simp only [ScopedRunIntervals.ancStart, ScopedRunIntervals.recordStart, nexpr_eval]
          have := hL.anc; omega)
      (by simp only [ScopedRunIntervals.recordStart]; have := hL.recs; omega) hL.meas
    refine ⟨commandFrom (stages cfg [] ae dim (items cfg (.lit bb) st rs)) Com.cskip, ε, le_rfl,
      ?_, ?_⟩
    · simpa [QParamPPMAST.seqAll] using!
        ha.congr fun ρ ↦ PrimitiveRunAllocation.commandFrom_channel _ Com.cskip ρ
    · have h' := hI hcap
      rw [hbase]
      simpa [ScopedRunIntervals.recordStart, Nat.add_assoc] using! h'

#verify_clean block_capsule
#verify_clean block_synth

end FormalRV.Descent.Passes
