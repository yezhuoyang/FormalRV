import FormalRV.Descent.Passes.CczLeaf.CcxChannel
import FormalRV.Descent.Passes.CczLeaf.Sound
import FormalRV.Descent.Passes.Ground.GroundMixed

/-!
# The S-CCX template is a capsule for the Toffoli window

At a parameter point the ground S-CCX template, from any scoper and allocator state, is one
observable capsule with error zero for the six-step Toffoli window
`Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t)` (`rotsSound_ccx`).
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
open FormalRV.QParamSpecPPM.RegionComposition (pool mem_pool)
open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt)
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.CczTeleport
open Matrix

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

theorem free_ccx (s m : Nat → GExpr) (a b c : GExpr) :
    ∀ x ∈ ccxList s m a b c, ReqFree x = true := by
  simp [ccxList, cnotList, czList, NamedQuarterAllocation.instructions, ReqFree,
    QParamPPMAST.seqAll]

theorem measNorm_ccx (s m : Nat → GExpr) (a b c : GExpr) :
    (ccxList s m a b c).map measNorm = ccxList s m a b c := by
  simp [ccxList, cnotList, czList, NamedQuarterAllocation.instructions, measNorm,
    QParamPPMAST.seqAll]

/-- The Toffoli window S-CCX replaces. -/
def ccxWindow (a b c e₁ e₂ e₃ e₄ e₅ : GExpr) (fneg : Bool) : List RotSym :=
  ([⟨false, e₁, [⟨c, .z, .q⟩]⟩, ⟨false, e₂, [⟨c, .x, .q⟩]⟩, ⟨fneg, e₃, [⟨c, .z, .q⟩]⟩] :
      List RotSym) ++
    (cczRotsSym a b c ++ ([⟨false, e₄, [⟨c, .x, .q⟩]⟩, ⟨false, e₅, [⟨c, .z, .q⟩]⟩] :
      List RotSym))

variable {genv : PPMGadgetEnv} {ae : ArrEnv} {dim D Bmax Rmax : Nat}
variable {eps : Synthesis.Request → ℝ}

set_option maxHeartbeats 1600000 in
/-- ★★★ **The S-CCX template is one capsule for the Toffoli window**, with error zero, from
any scoper base and allocator state: twelve sites, 36 records. -/
theorem rotsSound_ccx (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
    (A K : Nat) (a b c : GExpr)
    (ha : cfg.dataOff.eval env ae + a.eval env ae < D)
    (hb : cfg.dataOff.eval env ae + b.eval env ae < D)
    (hc : cfg.dataOff.eval env ae + c.eval env ae < D)
    (hab : a.eval env ae ≠ b.eval env ae) (hac : a.eval env ae ≠ c.eval env ae)
    (hbc : b.eval env ae ≠ c.eval env ae)
    (e₁ e₂ e₃ e₄ e₅ : GExpr) (fneg : Bool)
    (h₁ : e₁.eval env ae = 2) (h₂ : e₂.eval env ae = 2) (h₃ : e₃.eval env ae = 1)
    (h₄ : e₄.eval env ae = 2) (h₅ : e₅.eval env ae = 2) :
    RotsSound genv ae dim D Bmax Rmax eps cfg env
      (ccxList (litFrom A) (litFrom K) (litE env ae a) (litE env ae b) (litE env ae c))
      (ccxList (litFrom A) (litFrom K) (litE env ae a) (litE env ae b) (litE env ae c))
      (ccxWindow a b c e₁ e₂ e₃ e₄ e₅ fneg) := by
  intro st bb am hst
  have hoff : cfg.dataOff.eval env ae = cfg.dataOff.eval [] ae := hL.closed.data env
  have hm : Function.Injective (litFrom K) := fun i j h ↦ by simpa [litFrom] using h
  have hbase : (cczAfter cfg st (litFrom K)).base.eval [] ae = st.base.eval [] ae + 36 :=
    cczAfter_base cfg ae [] st _ _ rfl
  have hclosed : ClosedE ae (cczAfter cfg st (litFrom K)).base := fun e ↦ by
    rw [cczAfter_base cfg ae e st _ _ rfl, hbase, hst e]
  have hall := ccx_allocated cfg st ae dim [] (litFrom K) (litFrom bb) (litE env ae a)
    (litE env ae b) (litE env ae c) hm
  refine ⟨ccxList (litFrom bb) (litFrom K) (litE env ae a) (litE env ae b) (litE env ae c),
    bb + 12, [], cczAfter cfg st (litFrom K), ⟨24, fun F hF ↦ ?_⟩, hclosed, by omega,
    by omega, ⟨_, hall⟩, fun hB hR ↦ ?_⟩
  · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 24 := ⟨F - 24, by omega⟩
    exact scopeL_ccx genv F bb A am _ _ _ _
  · rw [hbase] at hR
    have hdata := hL.data
    have hanc := hL.anc
    have hrecs := hL.recs
    have hmeas := hL.meas
    rw [hoff] at ha hb hc
    have hs : ∀ i, (litFrom bb i).eval [] ae = bb + i := fun _ ↦ rfl
    have ea : (litE env ae a).eval [] ae = a.eval env ae := rfl
    have eb : (litE env ae b).eval [] ae = b.eval env ae := rfl
    have ec : (litE env ae c).eval [] ae = c.eval env ae := rfl
    let qa : Fin dim := ⟨cfg.dataOff.eval [] ae + a.eval env ae, by omega⟩
    let qb : Fin dim := ⟨cfg.dataOff.eval [] ae + b.eval env ae, by omega⟩
    let qc : Fin dim := ⟨cfg.dataOff.eval [] ae + c.eval env ae, by omega⟩
    let x : Fin dim := ⟨cfg.ancBase.eval [] ae + bb, by omega⟩
    let y : Fin dim := ⟨cfg.ancBase.eval [] ae + (bb + 1), by omega⟩
    let z : Fin dim := ⟨cfg.ancBase.eval [] ae + (bb + 2), by omega⟩
    have nab : qa ≠ qb := fun e ↦ hab (by have := congrArg Fin.val e; simp only [qa, qb] at this; omega)
    have nac : qa ≠ qc := fun e ↦ hac (by have := congrArg Fin.val e; simp only [qa, qc] at this; omega)
    have nbc : qb ≠ qc := fun e ↦ hbc (by have := congrArg Fin.val e; simp only [qb, qc] at this; omega)
    have hlow := ccx_lowering cfg ae dim [] st (litFrom K) (litFrom bb) (litE env ae a)
      (litE env ae b) (litE env ae c) (st.base.eval [] ae) bb rfl hs qa qb qc x y z
      (by rw [ea]) (by rw [eb]) (by rw [ec]) rfl rfl rfl
      (by simp only [qa]; omega) (by simp only [qb]; omega) (by simp only [qc]; omega)
      nab nac nbc (by omega) (by omega) hmeas
    refine ⟨_, 0, by rw [budget_free eps _ (free_ccx _ _ _ _ _)], hall, ?_⟩
    rw [hbase, ← Nat.add_assoc]
    refine (OCapsule.of_exact_unitary (ccxP qa qb qc) (ccxP_unitary nab nac nbc)
      (fun w hw ↦ ccxP_within qa qb qc w (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, qa, qb, qc]; omega))
      (Nat.le_add_right _ _) (by omega) (by omega) hmeas (fun ρ hρ ↦ hlow ρ hρ)
      (invis_ccxJunk qc x y z _ _ _ _ _ _ _ _ _ _ _ _ (by simp only [qc]; omega) <|
       invis_cczJunk x y z _ _ _ _ _ _ _ _ _ _ _ _
        (invis_czJ (by omega) (by omega) (by omega) (by omega))
        (invis_czJ (by omega) (by omega) (by omega) (by omega))
        (invis_czJ (by omega) (by omega) (by omega) (by omega))
        (fun q hq ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> simp only [x, y, z] <;> omega)
        (fun e ↦ by have := congrArg Fin.val e; simp only [x, y] at this; omega)
        (fun e ↦ by have := congrArg Fin.val e; simp only [x, z] at this; omega)
        (fun e ↦ by have := congrArg Fin.val e; simp only [y, z] at this; omega)
        (fun r hr ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega)
        (fun r hr ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false, x, y, z] at hr ⊢; omega)
        (by omega))
      (fun lo hi hlo hhi ρ hρ w hw ↦ ?_)).ideal_congr (fun ρ ↦ ?_)
    · have hwp := (mem_pool _ _ _ _).mp hw
      refine ccxJunk_supp qc x y z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (localJ_czJ dim _ _)
        (localJ_czJ dim _ _) (localJ_czJ dim _ _) (by omega) (by simp only [qc]; omega)
        ?_ ?_ ?_ ?_ (hρ w hw)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, x, y, z]; omega
      · simp only [czTouched, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; omega
      · simp only [czTouched, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; omega
      · simp only [czTouched, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; omega
    · rw [ccxWindow, ccx_ideal env ae (cfg.dataOff.eval [] ae) a b c qa qb qc rfl rfl rfl nab nac nbc
        e₁ e₂ e₃ e₄ e₅ fneg h₁ h₂ h₃ h₄ h₅, ← ccxP_eq qa qb qc nac nbc]
      rfl

#verify_clean rotsSound_ccx

end FormalRV.Descent.Passes
