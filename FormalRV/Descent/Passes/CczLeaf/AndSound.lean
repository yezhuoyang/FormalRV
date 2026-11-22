import FormalRV.Descent.Passes.CczLeaf.AndChannel
import FormalRV.Descent.Passes.CczLeaf.CcxSound

/-!
# The S-AND template at one parameter point: one capsule for "reset the target, then the window"

`OCapsule.of_reset_unitary`: a command that every data observable sees as the measured reset of
a data wire followed by a data unitary, and that keeps later pool wires clean, is an observable
capsule with error zero against that ideal.

`RotsSoundI` is the claim `RotsSound` with any ideal map in place of the product of the run's
rotations (`rotsSoundI_iff`).  `rotsSound_and`: from any scoper base and allocator state the
S-AND template scopes (twelve sites) and allocates (36 records), and once the end state fits the
layout its command is one capsule, with error zero, for the measured reset of the target followed
by the Toffoli window `ccxWindow a b t … fneg`, for both signs `fneg` of the window's middle
rotation, as the leaf of `S-ACCX` and `S-ACCX-OPEN` is stated.  `and_capsule_clean`: on an input whose
target is `|0⟩` the reset is the identity, so the capsule's error bound is against the window
itself.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.PendingApproximation (idealRotations)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool mem_pool pool_bounds)
open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt commutesAt_one)
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamPPM.CczTeleport
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK c_eval_psd_preserving
  c_eval_trace_preserving)
open Matrix
open FormalRV.QParamSpec.QParamSpec.Meaning (resetAt)
open scoped ComplexOrder

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

theorem fresh_resetAt {dim w t : Nat} (h : w ≠ t) : ComFresh w (resetAt dim t : BaseCom dim) := by
  simp only [resetAt, ComFresh, BaseUCom.X, BaseUCom.is_fresh, and_true]
  exact ⟨h, h⟩

/-- **A capsule against "reset a data wire, then a data unitary"**, from the statement on data
observables. -/
theorem OCapsule.of_reset_unitary {dim D M lo hi : Nat} {Cp : BaseCom dim} (U : Square dim)
    (hU : Uᴴ * U = 1) (hcomm : ∀ w, D ≤ w → CommutesAt U w) (t : Nat) (ht : t < D)
    (hlo : lo ≤ hi) (hD : D ≤ lo) (hhi : hi ≤ M) (hM : M < dim)
    (hobs : ∀ ρ, CleanOn dim (pool M lo hi) ρ → ∀ O : Square dim,
      (∀ w, D ≤ w → CommutesAt O w) →
        (O * c_eval Cp ρ).trace = (O * (U * c_eval (resetAt dim t) ρ * Uᴴ)).trace)
    (hfut : ∀ a b, hi ≤ a → b ≤ M → ∀ ρ, CleanOn dim (pool M lo hi) ρ →
      CleanOn dim (pool M a b) ρ → CleanOn dim (pool M a b) (c_eval Cp ρ)) :
    OCapsule dim D M lo hi Cp (fun ρ ↦ U * c_eval (resetAt dim t) ρ * Uᴴ) 0 where
  ordered := hlo
  record_after := hD
  record_before := hhi
  syndrome_lt := hM
  lowering := fun ρ hρ _ O hO ↦ by
    rw [Matrix.mul_sub, trace_sub, hobs ρ hρ O hO.2, sub_self]; simp
  ideal_clean := fun a b ha hb ρ hρ w hw ↦ by
    have hDw : D ≤ w := by rw [mem_pool] at hw; omega
    have hwd : w < dim := pool_bounds dim M a b hb hM w hw
    exact suppAt_conj U ((hcomm w hDw).proj false)
      (suppAt_c_eval_of_fresh hwd _ (fresh_resetAt (by omega)) (hρ w hw))
  command_preserves := hfut
  target_psd := fun ρ _ hp ↦ c_eval_psd_preserving Cp ρ hp
  target_trace := fun ρ hρ _ ↦ by
    have h1 := hobs ρ hρ 1 (fun w _ ↦ commutesAt_one w)
    rw [Matrix.one_mul, Matrix.one_mul] at h1
    rw [h1, Matrix.trace_mul_cycle, hU, Matrix.one_mul, resetAt,
      c_eval_trace_preserving (comOK_clean1 (by omega)) ρ]
  ideal := fun O hO ↦ ⟨dualC (resetAt dim t) (Uᴴ * O * U),
    dObs_dualC (comOK_clean1 (by omega)) (fun w hw ↦ fresh_resetAt (by omega))
      ⟨obs_conj hO.1 U hU, fun w hw ↦
        commutesAt_mul (commutesAt_mul (commutesAt_ct (hcomm w hw)) (hO.2 w hw)) (hcomm w hw)⟩,
    fun X _ ↦ by rw [trace_mul_conj O U, trace_dualC]⟩
  error_nonneg := le_rfl

/-- **On an input whose reset wire is `|0⟩`**, a capsule against "reset the wire, then `I`" bounds
the distance to `I` itself. -/
theorem OCapsule.reset_clean {dim D M lo hi : Nat} {Cp : BaseCom dim}
    {I : DensityMat dim → DensityMat dim} {t : Nat} {ε : ℝ}
    (h : OCapsule dim D M lo hi Cp (fun ρ ↦ I (c_eval (resetAt dim t) ρ)) ε) (ρ : DensityMat dim)
    (hρ : CleanOn dim (pool M lo hi) ρ) (hp : ρ.PosSemidef) (hρt : SuppAt dim t false ρ)
    (O : Square dim) (hO : DObs D O) :
    ‖(O * (c_eval Cp ρ - I ρ)).trace‖ ≤ ε * ρ.trace.re := by
  have h1 := h.lowering ρ hρ hp O hO
  simp only [resetAt_clean hρt] at h1
  exact h1

theorem free_and (s m : Nat → GExpr) (a b t : GExpr) :
    ∀ x ∈ andList s m a b t, ReqFree x = true := by
  simp [andList, andMeasList, andXI, andKI, andOn, cnotList, NamedQuarterAllocation.instructions,
    ReqFree, QParamPPMAST.seqAll]

/-- **The claim `RotsSound` against any ideal map `I`**: the ground instructions `G'` scope and
allocate from any state; once the end state fits the layout, the target is one observable capsule
for `I`, within the synthesis budget of `G`. -/
def RotsSoundI (genv : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax : Nat)
    (eps : Synthesis.Request → ℝ) (cfg : Placement) (G G' : List QParamPPMAST)
    (I : DensityMat dim → DensityMat dim) : Prop :=
  ∀ (st : ACursor) (bb : Nat) (am : AMap), ClosedE ae st.base →
    ∃ (outs : List QParamPPMAST) (bb' : Nat) (am' : AMap) (st' : ACursor),
      (∃ F0, ∀ F, F0 ≤ F → scopeL genv F (.lit bb) am G' = some (outs, .lit bb', am')) ∧
      ClosedE ae st'.base ∧ bb ≤ bb' ∧ st.base.eval [] ae ≤ st'.base.eval [] ae ∧
      (∃ Cp0 : BaseCom dim, AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp0) ∧
      (bb' ≤ Bmax → st'.base.eval [] ae ≤ Rmax →
        ∃ (Cp : BaseCom dim) (ε : ℝ), ε ≤ budget eps G ∧
          AllocatedAs cfg st st' ae dim [] (QParamPPMAST.seqAll outs) Cp ∧
          OCapsule dim D (cfg.measAnc.eval [] ae) (cfg.mBase.eval [] ae + st.base.eval [] ae)
            (cfg.mBase.eval [] ae + st'.base.eval [] ae) Cp I ε)

/-- `RotsSound` is `RotsSoundI` at the product of the rotations. -/
theorem rotsSoundI_iff {genv : PPMGadgetEnv} {ae : ArrEnv} {dim D Bmax Rmax : Nat}
    {eps : Synthesis.Request → ℝ} {cfg : Placement} {env : VarEnv} {G G' : List QParamPPMAST}
    {rs : List RotSym} :
    RotsSound genv ae dim D Bmax Rmax eps cfg env G G' rs ↔
      RotsSoundI genv ae dim D Bmax Rmax eps cfg G G'
        (idealRotations dim env ae (cfg.dataOff.eval [] ae) rs) :=
  Iff.rfl

variable {genv : PPMGadgetEnv} {ae : ArrEnv} {dim D Bmax Rmax : Nat}
variable {eps : Synthesis.Request → ℝ}

set_option maxHeartbeats 1600000 in
/-- **The S-AND template is one capsule for "reset the target, then the Toffoli window"**, with
error zero, from any scoper base and allocator state: twelve sites, 36 records.  `fneg` is the
sign of the window's middle rotation, as in the leaf of `S-ACCX` and `S-ACCX-OPEN`. -/
theorem rotsSound_and (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (A K : Nat) (a b t : GExpr)
    (ha : cfg.dataOff.eval env ae + a.eval env ae < D)
    (hb : cfg.dataOff.eval env ae + b.eval env ae < D)
    (ht : cfg.dataOff.eval env ae + t.eval env ae < D)
    (hab : a.eval env ae ≠ b.eval env ae) (hat : a.eval env ae ≠ t.eval env ae)
    (hbt : b.eval env ae ≠ t.eval env ae)
    (e₁ e₂ e₃ e₄ e₅ : GExpr) (fneg : Bool)
    (h₁ : e₁.eval env ae = 2) (h₂ : e₂.eval env ae = 2) (h₃ : e₃.eval env ae = 1)
    (h₄ : e₄.eval env ae = 2) (h₅ : e₅.eval env ae = 2) :
    RotsSoundI genv ae dim D Bmax Rmax eps cfg
      (andList (litFrom A) (litFrom K) (litE env ae a) (litE env ae b) (litE env ae t))
      (andList (litFrom A) (litFrom K) (litE env ae a) (litE env ae b) (litE env ae t))
      (fun ρ ↦ idealRotations dim env ae (cfg.dataOff.eval [] ae)
        (ccxWindow a b t e₁ e₂ e₃ e₄ e₅ fneg)
        (c_eval (resetAt dim (cfg.dataOff.eval [] ae + t.eval env ae)) ρ)) := by
  intro st bb am hst
  have hoff : cfg.dataOff.eval env ae = cfg.dataOff.eval [] ae := hL.closed.data env
  have hm : Function.Injective (litFrom K) := fun i j h ↦ by simpa [litFrom] using h
  have hbase : (andAfter cfg st (litFrom K)).base.eval [] ae = st.base.eval [] ae + 36 :=
    andAfter_base cfg ae [] st _ _ rfl
  have hclosed : ClosedE ae (andAfter cfg st (litFrom K)).base := fun e ↦ by
    rw [andAfter_base cfg ae e st _ _ rfl, hbase, hst e]
  obtain ⟨C0, hC0, -⟩ := and_raw_allocated cfg st ae dim [] (litFrom K) (litFrom bb)
    (litE env ae a) (litE env ae b) (litE env ae t) hm
  refine ⟨andList (litFrom bb) (litFrom K) (litE env ae a) (litE env ae b) (litE env ae t),
    bb + 12, [], andAfter cfg st (litFrom K), ⟨64, fun F hF ↦ ?_⟩, hclosed,
    by omega, by omega, ⟨_, hC0⟩, fun hB hR ↦ ?_⟩
  · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 64 := ⟨F - 64, by omega⟩
    exact scopeL_and genv F bb A am _ _ _ _
  · rw [hbase] at hR
    have hdata := hL.data
    have hanc := hL.anc
    have hrecs := hL.recs
    have hmeas := hL.meas
    have ha' : cfg.dataOff.eval [] ae + a.eval env ae < D := hoff ▸ ha
    have hb' : cfg.dataOff.eval [] ae + b.eval env ae < D := hoff ▸ hb
    have ht' : cfg.dataOff.eval [] ae + t.eval env ae < D := hoff ▸ ht
    let W : Fin 9 → Fin dim := fun k ↦
      ⟨if k.val = 0 then cfg.dataOff.eval [] ae + a.eval env ae
        else if k.val = 1 then cfg.dataOff.eval [] ae + b.eval env ae
        else if k.val = 2 then cfg.dataOff.eval [] ae + t.eval env ae
        else cfg.ancBase.eval [] ae + (bb + (k.val - 3)), by
          have := k.isLt
          split_ifs <;> omega⟩
    have e0 : (W 0 : Nat) = cfg.dataOff.eval [] ae + a.eval env ae := rfl
    have e1 : (W 1 : Nat) = cfg.dataOff.eval [] ae + b.eval env ae := rfl
    have e2 : (W 2 : Nat) = cfg.dataOff.eval [] ae + t.eval env ae := rfl
    have nab : W 0 ≠ W 1 := fun e ↦ hab (by have := congrArg Fin.val e; omega)
    have nat : W 0 ≠ W 2 := fun e ↦ hat (by have := congrArg Fin.val e; omega)
    have nbt : W 1 ≠ W 2 := fun e ↦ hbt (by have := congrArg Fin.val e; omega)
    have hall := and_placed_allocated cfg ae dim [] st (litFrom K) (litFrom bb) (litE env ae a)
      (litE env ae b) (litE env ae t) hm (st.base.eval [] ae) bb rfl (fun _ ↦ rfl) W rfl rfl rfl
      rfl rfl rfl rfl rfl rfl
    refine ⟨_, 0, by rw [budget_free eps _ (free_and _ _ _ _ _)], hall, ?_⟩
    rw [hbase, ← Nat.add_assoc]
    refine (OCapsule.of_reset_unitary (ccxP (W 0) (W 1) (W 2)) (ccxP_unitary nab nat nbt)
      (fun w hw ↦ ccxP_within (W 0) (W 1) (W 2) w (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
      (W 2) (by omega) (Nat.le_add_right _ _) (by omega) (by omega) hmeas
      (fun ρ hρ O hO ↦ and_lowering_observable cfg ae dim [] st (litFrom K) (litFrom bb)
        (litE env ae a) (litE env ae b) (litE env ae t) (st.base.eval [] ae) bb rfl (fun _ ↦ rfl)
        W rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hmeas D hdata ρ hρ O hO)
      (fun lo hi hlo hhi ρ hρ hV w hw ↦ ?_)).ideal_congr (fun ρ ↦ ?_)
    · have hwp := (mem_pool _ _ _ _).mp hw
      exact and_placed_supp cfg ae dim [] st (litFrom K) (litFrom bb)
        (litE env ae a) (litE env ae b) (litE env ae t) (st.base.eval [] ae) bb rfl (fun _ ↦ rfl)
        W rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hmeas ρ hρ (by omega) (by omega)
        (hV w hw)
    · rw [ccxWindow, ccx_ideal env ae (cfg.dataOff.eval [] ae) a b t (W 0) (W 1) (W 2) rfl rfl
        rfl nab nat nbt e₁ e₂ e₃ e₄ e₅ fneg h₁ h₂ h₃ h₄ h₅, ← ccxP_eq (W 0) (W 1) (W 2) nat nbt]
      rfl

#verify_clean OCapsule.of_reset_unitary
#verify_clean OCapsule.reset_clean
#verify_clean rotsSound_and

end FormalRV.Descent.Passes
