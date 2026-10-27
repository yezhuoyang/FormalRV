import FormalRV.Descent.Passes.CczLeaf.AccxChannel
import FormalRV.Descent.Passes.CczLeaf.CcxSound
import FormalRV.QParamPPM.CczTeleport.Auto.AutoCcxFacts

/-!
# The S-ACCX template is a capsule for the Toffoli window

At a parameter point the ground S-ACCX template (the Toffoli window through one `|AutoCCZ>`),
from any scoper and allocator state, is one observable capsule with error zero for the same
six-step Toffoli window `ccxWindow` S-CCX replaces (`rotsSound_accx`): nine sites, 27 records
(9 resets, 6 surgeries and readouts, 4 per routing pair).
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

theorem free_accx (s m : Nat → GExpr) (a b c : GExpr) :
    ∀ x ∈ accxList s m a b c, ReqFree x = true := by
  simp [accxList, accxHead, accxPairList, accxTail, ReqFree, QParamPPMAST.seqAll]

theorem measNorm_accx (s m : Nat → GExpr) (a b c : GExpr) :
    (accxList s m a b c).map measNorm = accxList s m a b c := by
  simp [accxList, accxHead, accxPairList, accxTail, measNorm, QParamPPMAST.seqAll]

/-- The nine sites lie below the record base. -/
theorem accx_sites_lt (A S B : Nat) (hB : A + S + 9 ≤ B) :
    ∀ w ∈ [A + S, A + (S + 1), A + (S + 2), A + (S + 3), A + (S + 4), A + (S + 5),
      A + (S + 6), A + (S + 7), A + (S + 8)], w < B := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  omega

/-- A wire at or above the end of the template's records is none of its sites and records. -/
theorem accx_junk_not_mem (A S B n w : Nat) (hS : A + S + 9 ≤ B) (hw : B + n + 27 ≤ w) :
    w ∉ [A + S, A + (S + 1), A + (S + 2), A + (S + 3), A + (S + 4), A + (S + 5), A + (S + 6),
      A + (S + 7), A + (S + 8), B + n, B + (n + 1), B + (n + 2), B + (n + 3), B + (n + 4),
      B + (n + 5), B + (n + 6), B + (n + 7), B + (n + 8), B + (n + 9), B + (n + 10),
      B + (n + 11), B + (n + 12), B + (n + 13), B + (n + 14), B + (n + 15), B + (n + 16),
      B + (n + 17), B + (n + 18), B + (n + 19), B + (n + 20), B + (n + 21), B + (n + 22),
      B + (n + 23), B + (n + 24), B + (n + 25), B + (n + 26)] := by
  intro h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

variable {genv : PPMGadgetEnv} {ae : ArrEnv} {dim D Bmax Rmax : Nat}
variable {eps : Synthesis.Request → ℝ}

set_option maxHeartbeats 3200000 in
/-- ★★★ **The S-ACCX template is one capsule for the Toffoli window**, with error zero, from any
scoper base and allocator state: nine sites, 27 records. -/
theorem rotsSound_accx (cfg : Placement) (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv)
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
      (accxList (litFrom A) (litFrom K) (litE env ae a) (litE env ae b) (litE env ae c))
      (accxList (litFrom A) (litFrom K) (litE env ae a) (litE env ae b) (litE env ae c))
      (ccxWindow a b c e₁ e₂ e₃ e₄ e₅ fneg) := by
  intro st bb am hst
  have hoff : cfg.dataOff.eval env ae = cfg.dataOff.eval [] ae := hL.closed.data env
  have hm : Function.Injective (litFrom K) := fun i j h ↦ by simpa [litFrom] using h
  have hbase : (accxAfter cfg st (litFrom K)).base.eval [] ae = st.base.eval [] ae + 27 :=
    accxAfter_base cfg ae [] st _ _ rfl
  have hclosed : ClosedE ae (accxAfter cfg st (litFrom K)).base := fun e ↦ by
    rw [accxAfter_base cfg ae e st _ _ rfl, hbase, hst e]
  have hall := accx_allocated cfg st ae dim [] (litFrom K) (litFrom bb) (litE env ae a)
    (litE env ae b) (litE env ae c) hm
  refine ⟨accxList (litFrom bb) (litFrom K) (litE env ae a) (litE env ae b) (litE env ae c),
    bb + 9, [], accxAfter cfg st (litFrom K), ⟨32, fun F hF ↦ ?_⟩, hclosed,
    by omega, by omega, ⟨_, hall⟩, fun hB hR ↦ ?_⟩
  · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 32 := ⟨F - 32, by omega⟩
    exact scopeL_accx genv F bb A am _ _ _ _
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
    let p1 : Fin dim := ⟨cfg.ancBase.eval [] ae + (bb + 3), by omega⟩
    let q1 : Fin dim := ⟨cfg.ancBase.eval [] ae + (bb + 4), by omega⟩
    let p2 : Fin dim := ⟨cfg.ancBase.eval [] ae + (bb + 5), by omega⟩
    let q2 : Fin dim := ⟨cfg.ancBase.eval [] ae + (bb + 6), by omega⟩
    let p3 : Fin dim := ⟨cfg.ancBase.eval [] ae + (bb + 7), by omega⟩
    let q3 : Fin dim := ⟨cfg.ancBase.eval [] ae + (bb + 8), by omega⟩
    have nab : qa ≠ qb := fun e ↦ hab (by have := congrArg Fin.val e; simp only [qa, qb] at this; omega)
    have nac : qa ≠ qc := fun e ↦ hac (by have := congrArg Fin.val e; simp only [qa, qc] at this; omega)
    have nbc : qb ≠ qc := fun e ↦ hbc (by have := congrArg Fin.val e; simp only [qb, qc] at this; omega)
    have hlow := accx_lowering cfg ae dim [] st (litFrom K) (litFrom bb) (litE env ae a)
      (litE env ae b) (litE env ae c) (st.base.eval [] ae) bb rfl hs qa qb qc x y z p1 q1 p2 q2
      p3 q3 (by rw [ea]) (by rw [eb]) (by rw [ec]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp only [qa]; omega) (by simp only [qb]; omega) (by simp only [qc]; omega)
      nab nac nbc (by omega) (by omega) hmeas
    refine ⟨_, 0, by rw [budget_free eps _ (free_accx _ _ _ _ _)], hall, ?_⟩
    rw [hbase, ← Nat.add_assoc]
    refine (OCapsule.of_exact_unitary (ccxP qa qb qc) (ccxP_unitary nab nac nbc)
      (fun w hw ↦ ccxP_within qa qb qc w (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, qa, qb, qc]; omega))
      (Nat.le_add_right _ _) (by omega) (by omega) hmeas (fun ρ hρ ↦ hlow ρ hρ)
      (invis_autoJunkX qc x y z p1 q1 p2 q2 p3 q3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ (by simp only [qc]; omega) <|
       invis_autoJunk x y z p1 q1 p2 q2 p3 q3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _
        (accx_sites_nodup (x := x) (y := y) (z := z) (p1 := p1) (q1 := q1) (p2 := p2)
          (q2 := q2) (p3 := p3) (q3 := q3) (cfg.ancBase.eval [] ae) bb rfl rfl rfl rfl rfl rfl
          rfl rfl rfl)
        (accx_recs27_nodup (cfg.mBase.eval [] ae) (st.base.eval [] ae))
        (fun r hr hmem ↦ by
          have h1 := accx_recs27_mem hr
          have h2 := accx_sites_lt (cfg.ancBase.eval [] ae) bb (cfg.mBase.eval [] ae) (by omega)
            r hmem
          omega)
        (fun r hr ↦ by have h1 := accx_recs27_mem hr; omega)
        (fun q hq ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [x, y, z, p1, q1, p2, q2, p3, q3] <;> omega)
        (fun r hr ↦ by have h1 := accx_recs27_mem hr; omega))
      (fun lo hi hlo hhi ρ hρ w hw ↦ ?_)).ideal_congr (fun ρ ↦ ?_)
    · have hwp := (mem_pool _ _ _ _).mp hw
      refine autoJunkX_supp qc x y z p1 q1 p2 q2 p3 q3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ (by omega) (by simp only [qc]; omega) ?_ (hρ w hw)
      exact accx_junk_not_mem (cfg.ancBase.eval [] ae) bb (cfg.mBase.eval [] ae)
        (st.base.eval [] ae) w (by omega) (by omega)
    · rw [ccxWindow, ccx_ideal env ae (cfg.dataOff.eval [] ae) a b c qa qb qc rfl rfl rfl nab nac
        nbc e₁ e₂ e₃ e₄ e₅ fneg h₁ h₂ h₃ h₄ h₅, ← ccxP_eq qa qb qc nac nbc]
      rfl

#verify_clean rotsSound_accx

end FormalRV.Descent.Passes
