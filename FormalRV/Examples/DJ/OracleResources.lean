import FormalRV.Examples.DJ.OracleLoopCertificate
import FormalRV.QParamSpecPPM.Capsules.JunkFoldSupport

/-! The oracle's composed resource map preserves retained data and all subsequent fresh
resource pools. These properties follow from its local CX resource maps. -/

set_option autoImplicit false

namespace FormalRV.Examples.DJ.OracleResources

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.Examples.DJ.OracleCompilerCertificate FormalRV.Examples.DJ.OracleLoopCertificate

theorem cell_preserves (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (k : Nat) (hk : k < nval env ae)
    (W : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hf : ∀ p < 3, ∀ w ∈ W, w ∉ CXCompilerCertificate.privateWires
      (placement AB MB M) (cursor k) (envAt env k) ae (branchSite cellSite) p)
    (ρ : DensityMat dim) (hρ : CleanOn dim W ρ) :
    CleanOn dim W (J env ae dim AB MB M k ρ) := by
  unfold J
  split
  · exact CXCompilerCertificate.junk_preserves _ _ _ _ _ _ _ _
      (cell_valid env ae dim AB MB M h k hk) W hW hf ρ hρ
  · exact hρ

theorem cell_frame (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (k : Nat) (hk : k < nval env ae)
    (data : List Nat)
    (hf : ∀ p < 3, ∀ w ∈ CXCompilerCertificate.privateWires
      (placement AB MB M) (cursor k) (envAt env k) ae (branchSite cellSite) p, w ∉ data) :
    FrameClosedOn dim data (cellClean env ae AB MB M k) (J env ae dim AB MB M k) := by
  unfold J
  split
  · exact CXCompilerCertificate.frame_closed _ _ _ _ _ _ _ _
      (cell_valid env ae dim AB MB M h k hk) data hf
  · intro ρ _; rfl

theorem frame_closed (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (data : List Nat)
    (hf : ∀ k < nval env ae, ∀ p < 3, ∀ w ∈ CXCompilerCertificate.privateWires
      (placement AB MB M) (cursor k) (envAt env k) ae (branchSite cellSite) p, w ∉ data) :
    FrameClosedOn dim data (clean env ae AB MB M)
      (junkFoldL (J env ae dim AB MB M) (List.range (nval env ae)) id) := by
  apply JunkFoldSupport.frame_closed data (clean env ae AB MB M) (cellClean env ae AB MB M)
  · intro k hk
    exact cell_frame env ae dim AB MB M h k (List.mem_range.mp hk) data
      (hf k (List.mem_range.mp hk))
  · have aux : ∀ xs : List Nat, xs.Nodup → (∀ k ∈ xs, k < nval env ae) →
        xs.Pairwise (fun i j => ∀ ρ, CleanOn dim (cellClean env ae AB MB M j) ρ →
          CleanOn dim (cellClean env ae AB MB M j) (J env ae dim AB MB M i ρ)) := by
      intro xs
      induction xs with
      | nil => intros; simp
      | cons k xs ih =>
        intro hnd hlt
        rw [List.pairwise_cons]
        refine ⟨?_, ih (List.nodup_cons.mp hnd).2 (fun j hj => hlt j (by simp [hj]))⟩
        intro j hj
        have hk := hlt k (by simp)
        have hjn := hlt j (by simp [hj])
        have hjk : j ≠ k := by intro he; subst j; exact (List.nodup_cons.mp hnd).1 hj
        exact cell_preserves env ae dim AB MB M h k hk _
          (clean_bounds env ae dim AB MB M h j hjn)
          (fun p hp => cross_private env ae dim AB MB M h k j p hk hjn hjk hp)
    exact aux _ List.nodup_range (fun _ hk => List.mem_range.mp hk)
  · intro k hk w hw
    exact List.mem_flatMap.mpr ⟨k, hk, hw⟩

theorem data_frame_closed (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) :
    FrameClosedOn dim (List.range (nval env ae+1)) (clean env ae AB MB M)
      (junkFoldL (J env ae dim AB MB M) (List.range (nval env ae)) id) := by
  apply frame_closed env ae dim AB MB M h
  intro k hk p hp w hw
  have hd := private_data env ae dim AB MB M h k p w hw
  simp only [List.mem_range]
  omega

theorem preserves_clean (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (W : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hf : ∀ k < nval env ae, ∀ p < 3, ∀ w ∈ W, w ∉ CXCompilerCertificate.privateWires
      (placement AB MB M) (cursor k) (envAt env k) ae (branchSite cellSite) p) :
    ∀ ρ, CleanOn dim W ρ →
      CleanOn dim W (junkFoldL (J env ae dim AB MB M) (List.range (nval env ae)) id ρ) := by
  apply JunkFoldSupport.preserves_clean W _ _ _ id (fun _ hρ => hρ)
  intro k hk
  exact cell_preserves env ae dim AB MB M h k (List.mem_range.mp hk) W hW
    (hf k (List.mem_range.mp hk))

theorem cell_commutes (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (k : Nat) (hk : k < nval env ae)
    (C : BaseCom dim)
    (hf : ∀ p < 3, ∀ w ∈ CXCompilerCertificate.privateWires
      (placement AB MB M) (cursor k) (envAt env k) ae (branchSite cellSite) p, ComFresh w C) :
    JunkCommutesWith (J env ae dim AB MB M k) C := by
  unfold J
  split
  · have hi (p : Nat) (hp : p < 3) : JunkCommutesWith
        (CXCompilerCertificate.leafJunk (placement AB MB M) (cursor k) (envAt env k) ae dim
          (branchSite cellSite) p) C := by
      exact ResourceCommutation.quarter_commutes
        (fun w hw => private_bounds env ae dim AB MB M h k p w hk hp hw) C (hf p hp)
    exact junkCommutesWith_comp (junkCommutesWith_comp (hi 0 (by decide)) (hi 1 (by decide)))
      (hi 2 (by decide))
  · exact junkCommutesWith_id C

theorem commutes (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (C : BaseCom dim)
    (hf : ∀ k < nval env ae, ∀ p < 3, ∀ w ∈ CXCompilerCertificate.privateWires
      (placement AB MB M) (cursor k) (envAt env k) ae (branchSite cellSite) p, ComFresh w C) :
    JunkCommutesWith (junkFoldL (J env ae dim AB MB M) (List.range (nval env ae)) id) C := by
  exact JunkFoldSupport.commutes _ _ C (fun k hk => cell_commutes env ae dim AB MB M h k
    (List.mem_range.mp hk) C (hf k (List.mem_range.mp hk))) id (junkCommutesWith_id C)

theorem source_compilation (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) :
    Circ.toQParamPPMAST source = some rawTarget := by
  obtain ⟨tp, hp, he⟩ := (OracleLoopCertificate.closed env ae dim AB MB M h).graph
  exact (toQParamPPMAST_iff_derivation _ _).mpr ⟨tp, _, hp, he⟩

theorem private_region (env : VarEnv) (ae : ArrEnv) (AB MB M k p w : Nat)
    (hk : k < nval env ae) (hp : p < 3)
    (hw : w ∈ CXCompilerCertificate.privateWires (placement AB MB M) (cursor k)
      (envAt env k) ae (branchSite cellSite) p) :
    (AB ≤ w ∧ w < AB+3*nval env ae) ∨ (MB ≤ w ∧ w < MB+9*nval env ae) := by
  rw [private_mem] at hw
  omega

theorem frame_below (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (data : List Nat)
    (hd : ∀ w ∈ data, w < AB) :
    FrameClosedOn dim data (clean env ae AB MB M)
      (junkFoldL (J env ae dim AB MB M) (List.range (nval env ae)) id) := by
  apply frame_closed env ae dim AB MB M h data
  intro k hk p hp w hw hdw
  have hr := private_region env ae AB MB M k p w hk hp hw
  have hlt := hd w hdw
  have ha := h.anc_before
  omega

theorem commutes_above (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (C : BaseCom dim)
    (hC : ∀ w, AB ≤ w → ComFresh w C) :
    JunkCommutesWith (junkFoldL (J env ae dim AB MB M) (List.range (nval env ae)) id) C := by
  apply commutes env ae dim AB MB M h C
  intro k hk p hp w hw
  have hr := private_region env ae AB MB M k p w hk hp hw
  have ha := h.anc_before
  exact hC w (by omega)

theorem preserves_outside (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (W : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hs : ∀ w ∈ W, (w < AB ∨ AB+3*nval env ae ≤ w) ∧
      (w < MB ∨ MB+9*nval env ae ≤ w)) :
    ∀ ρ, CleanOn dim W ρ →
      CleanOn dim W (junkFoldL (J env ae dim AB MB M) (List.range (nval env ae)) id ρ) := by
  apply preserves_clean env ae dim AB MB M h W hW
  intro k hk p hp w hw hpw
  have hr := private_region env ae AB MB M k p w hk hp hpw
  have hw' := hs w hw
  omega

theorem command_preserves (env : VarEnv) (ae : ArrEnv) (dim AB MB M : Nat)
    (h : Regions dim (nval env ae) AB MB M) (W : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hs : ∀ w ∈ W, (w < AB ∨ AB+3*nval env ae ≤ w) ∧
      (w < MB ∨ MB+9*nval env ae ≤ w))
    (hd : ∀ w ∈ W, nval env ae < w)
    (ρ : DensityMat dim) (hρ : CleanOn dim (clean env ae AB MB M) ρ)
    (hV : CleanOn dim W ρ) :
    CleanOn dim W (c_eval ((List.range (nval env ae)).foldl
      (fun C k => Com.useq C (F env ae dim AB MB M k)) Com.cskip) ρ) := by
  rw [OracleLoopCertificate.lowering env ae dim AB MB M h ρ hρ]
  apply preserves_outside env ae dim AB MB M h W hW hs
  intro w hw
  apply suppAt_c_eval_of_fresh (hW w hw) _ ?_ (hV w hw)
  apply ResourceCommutation.fresh_foldl (List.range (nval env ae)) (S env ae dim) Com.cskip
    (show ComFresh w Com.cskip from trivial)
  intro k hk
  unfold S
  split
  · have hk' := List.mem_range.mp hk
    have hw' := hd w hw
    simp only [ComFresh, BaseUCom.CNOT, BaseUCom.is_fresh]
    exact ⟨by omega, by omega⟩
  · trivial

#verify_clean FormalRV.Examples.DJ.OracleResources.frame_closed
#verify_clean FormalRV.Examples.DJ.OracleResources.data_frame_closed
#verify_clean FormalRV.Examples.DJ.OracleResources.preserves_clean
#verify_clean FormalRV.Examples.DJ.OracleResources.commutes
#verify_clean FormalRV.Examples.DJ.OracleResources.source_compilation
#verify_clean FormalRV.Examples.DJ.OracleResources.commutes_above
#verify_clean FormalRV.Examples.DJ.OracleResources.frame_below
#verify_clean FormalRV.Examples.DJ.OracleResources.preserves_outside
#verify_clean FormalRV.Examples.DJ.OracleResources.command_preserves

end FormalRV.Examples.DJ.OracleResources
