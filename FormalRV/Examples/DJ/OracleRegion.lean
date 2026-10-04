import FormalRV.Examples.DJ.OracleLocality
import FormalRV.QParamSpecPPM.Regions.RegionComposition

/-! The locally certified DJ oracle as a reusable interval-resource capsule. Its source
register may include quantum data and embedded output records; every retained subset below
the boundary receives the same applied-frame guarantee. -/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.OracleRegion

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition
open FormalRV.Examples.DJ.OracleLoopCertificate

noncomputable def command (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) : BaseCom dim :=
  (List.range (nval env ae)).foldl (fun C k => Com.useq C (F env ae dim AB MB M k)) Com.cskip

noncomputable def source (env : VarEnv) (ae : ArrEnv) (dim : Nat) : BaseCom dim :=
  (List.range (nval env ae)).foldl (fun C k => Com.useq C (S env ae dim k)) Com.cskip

noncomputable def junk (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat) :
    DensityMat dim → DensityMat dim :=
  junkFoldL (J env ae dim AB MB M) (List.range (nval env ae)) id

theorem clean_subset (env : VarEnv) (ae : ArrEnv) (AB MB M : Nat) :
    ∀ w ∈ clean env ae AB MB M, w ∈ pool M MB (MB+9*nval env ae) := by
  intro w hw
  obtain ⟨k, hk, hw⟩ := List.mem_flatMap.mp hw
  have hk := List.mem_range.mp hk
  rw [clean_mem] at hw
  rw [mem_pool]
  omega

theorem source_fresh (env : VarEnv) (ae : ArrEnv) (dim D : Nat)
    (hnD : nval env ae < D) (w : Nat) (hw : D ≤ w) :
    ComFresh w (source env ae dim) := by
  apply ResourceCommutation.fresh_foldl (List.range (nval env ae)) (S env ae dim) Com.cskip
    (show ComFresh w Com.cskip from trivial)
  intro k hk
  have hk := List.mem_range.mp hk
  unfold S
  split
  · simp only [ComFresh, BaseUCom.CNOT, BaseUCom.is_fresh]
    exact ⟨by omega, by omega⟩
  · trivial

theorem capsule (env : VarEnv) (ae : ArrEnv) (dim D AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M)
    (hnD : nval env ae < D) (hDA : D ≤ AB) (hDM : D ≤ MB) :
    Capsule dim D M MB (MB+9*nval env ae)
      (command env ae dim AB MB M) (source env ae dim) (junk env ae dim AB MB M) := by
  refine ⟨by omega, hDM, h.rec_before, h.syndrome_lt, ?_, source_fresh env ae dim D hnD,
    ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    exact OracleLoopCertificate.lowering env ae dim AB MB M h ρ
      (cleanOn_mono (clean_subset env ae AB MB M) hρ)
  · intro C hC
    exact OracleResources.commutes_above env ae dim AB MB M h C
      (fun w hw => hC w (hDA.trans hw))
  · intro a b ha hb
    apply OracleResources.preserves_outside env ae dim AB MB M h (pool M a b)
      (pool_bounds dim M a b hb h.syndrome_lt)
    intro w hw
    rw [mem_pool] at hw
    have hAR := h.anc_before
    have hRM := h.rec_before
    constructor <;> omega
  · intro data hdata ρ hρ
    exact OracleResources.frame_below env ae dim AB MB M h data
      (fun w hw => (hdata w hw).trans_le hDA) ρ
      (cleanOn_mono (clean_subset env ae AB MB M) hρ)
  · intro U hU
    exact OracleResources.resource_local env ae dim AB MB M h U
      (fun w hw => hU w (hDA.trans hw))

#verify_clean FormalRV.Examples.DJ.OracleRegion.clean_subset
#verify_clean FormalRV.Examples.DJ.OracleRegion.source_fresh
#verify_clean FormalRV.Examples.DJ.OracleRegion.capsule

end FormalRV.Examples.DJ.OracleRegion
