import FormalRV.QParamSpecPPM.Regions.HRegion
import FormalRV.QParamSpecPPM.Capsules.JunkFoldSupport

/-!
# Exact parametric H layers in contiguous VM regions

This module gives exact parametric H layers with fresh contiguous VM regions. `Regions` is the layout
side condition, `cellClean`, `clean`, `F`, `S`, `J`, `command`, `source` and `junk` describe the layer,
and `lowering`, `preserves_clean`, `commutes` and `frame_closed` are its exact contract.
-/
set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.HLoopRegion
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation

structure Regions (dim n Q AB MB M : Nat) : Prop where
  data_before : Q+n ≤ AB
  anc_before : AB+3*n ≤ MB
  rec_before : MB+9*n ≤ M
  syndrome_lt : M < dim

def cellClean (MB M k : Nat) : List Nat := HRegion.clean M (MB+9*k)
def clean (n MB M : Nat) : List Nat := (List.range n).flatMap (cellClean MB M)
noncomputable def F (dim Q AB MB M k : Nat) : BaseCom dim :=
  HRegion.command dim (Q+k) (AB+3*k) (MB+9*k) M
noncomputable def S (dim Q k : Nat) : BaseCom dim := Com.embedU (BaseUCom.H (Q+k))
noncomputable def J (dim AB MB k : Nat) : DensityMat dim → DensityMat dim :=
  HRegion.junk dim (AB+3*k) (MB+9*k)
noncomputable def command (dim n Q AB MB M : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc k => Com.useq acc (F dim Q AB MB M k)) Com.cskip
noncomputable def source (dim n Q : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc k => Com.useq acc (S dim Q k)) Com.cskip
noncomputable def junk (dim n AB MB : Nat) : DensityMat dim → DensityMat dim :=
  junkFoldL (J dim AB MB) (List.range n) id

theorem clean_mem (MB M k w : Nat) :
    w ∈ cellClean MB M k ↔ w=M ∨ MB+9*k ≤ w ∧ w<MB+9*k+9 := by
  simp only [cellClean, HRegion.clean, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem private_mem (AB MB k p w : Nat) :
    w ∈ HRegion.privateWires (AB+3*k) (MB+9*k) p ↔
      w=AB+3*k+p ∨ MB+9*k+3*p ≤ w ∧ w<MB+9*k+3*p+3 := by
  simp only [HRegion.privateWires, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem cell_lowering (dim n Q AB MB M : Nat) (h : Regions dim n Q AB MB M)
    (k : Nat) (hk : k<n) : LowersUpToJunkOn (cellClean MB M k)
      (F dim Q AB MB M k) (S dim Q k) (J dim AB MB k) := by
  have hd := h.data_before; have ha := h.anc_before
  have hr := h.rec_before; have hm := h.syndrome_lt
  exact HRegion.lowering dim (Q+k) (AB+3*k) (MB+9*k) M
    (by omega) (by omega) (by omega) hm

theorem clean_bounds (dim n Q AB MB M : Nat) (h : Regions dim n Q AB MB M)
    (k : Nat) (hk : k<n) (w : Nat) (hw : w ∈ cellClean MB M k) : w<dim := by
  rw [clean_mem] at hw
  have hr := h.rec_before; have hm := h.syndrome_lt
  omega

theorem cell_junk_preserves (dim n Q AB MB M : Nat) (h : Regions dim n Q AB MB M)
    (k j : Nat) (hk : k<n) (hj : j<n) (hne : j≠k)
    (ρ : DensityMat dim) (hρ : CleanOn dim (cellClean MB M j) ρ) :
    CleanOn dim (cellClean MB M j) (J dim AB MB k ρ) := by
  have ha := h.anc_before; have hr := h.rec_before; have hm := h.syndrome_lt
  apply HRegion.junk_preserves dim (AB+3*k) (MB+9*k) (by omega)
    _ (clean_bounds dim n Q AB MB M h j hj) ?_ ρ hρ
  intro p hp w hw
  rw [private_mem]
  rw [clean_mem] at hw
  omega

theorem cell_source_fresh (dim n Q AB MB M : Nat) (h : Regions dim n Q AB MB M)
    (k j w : Nat) (hk : k<n) (hw : w ∈ cellClean MB M j) :
    ComFresh w (S dim Q k) := by
  rw [clean_mem] at hw
  have hd := h.data_before; have ha := h.anc_before; have hr := h.rec_before
  change w ≠ Q+k
  omega

theorem cell_preserves (dim n Q AB MB M : Nat) (h : Regions dim n Q AB MB M)
    (k j : Nat) (hk : k<n) (hj : j<n) (hne : j≠k)
    (ρ : DensityMat dim) (hρ : CleanOn dim (cellClean MB M k) ρ)
    (hV : CleanOn dim (cellClean MB M j) ρ) :
    CleanOn dim (cellClean MB M j) (c_eval (F dim Q AB MB M k) ρ) := by
  rw [cell_lowering dim n Q AB MB M h k hk ρ hρ]
  apply cell_junk_preserves dim n Q AB MB M h k j hk hj hne
  exact cleanOn_c_eval_of_fresh (clean_bounds dim n Q AB MB M h j hj)
    (S dim Q k) (fun w hw => cell_source_fresh dim n Q AB MB M h k j w hk hw) hV

theorem commutes (dim n Q AB MB M : Nat) (h : Regions dim n Q AB MB M)
    (C : BaseCom dim)
    (hfresh : ∀ k<n, ∀ p<3, ∀ w ∈ HRegion.privateWires (AB+3*k) (MB+9*k) p,
      ComFresh w C) : JunkCommutesWith (junk dim n AB MB) C := by
  apply JunkFoldSupport.commutes _ _ C ?_ id (junkCommutesWith_id C)
  intro k hk
  have hk := List.mem_range.mp hk
  have ha := h.anc_before; have hr := h.rec_before; have hm := h.syndrome_lt
  exact HRegion.junk_commutes dim (AB+3*k) (MB+9*k) (by omega) (by omega) C (hfresh k hk)

theorem lowering (dim n Q AB MB M : Nat) (h : Regions dim n Q AB MB M) :
    LowersUpToJunkOn (clean n MB M) (command dim n Q AB MB M)
      (source dim n Q) (junk dim n AB MB) := by
  apply lowersUpToJunkOn_foldl (F dim Q AB MB M) (S dim Q) (J dim AB MB)
    (cellClean MB M) (List.range n) List.nodup_range
    (fun k hk => cell_lowering dim n Q AB MB M h k (List.mem_range.mp hk)) ?_ ?_
    Com.cskip Com.cskip id (clean n MB M) (lowersUpToJunkOn_refl _ Com.cskip)
    (fun _ _ => junkCommutesWith_id _) ?_
  · intro k hk j hj
    have hk := List.mem_range.mp hk; have hj := List.mem_range.mp hj
    have hd := h.data_before; have ha := h.anc_before
    have hr := h.rec_before; have hm := h.syndrome_lt
    apply HRegion.junk_commutes dim (AB+3*k) (MB+9*k) (by omega) (by omega) (S dim Q j)
    intro p hp w hw
    rw [private_mem] at hw
    change w ≠ Q+j
    omega
  · intro k hk j hj hne
    exact cell_preserves dim n Q AB MB M h k j (List.mem_range.mp hk) (List.mem_range.mp hj) hne
  · intro j hj ρ hρ
    exact cleanOn_mono (fun w hw => List.mem_flatMap.mpr ⟨j,hj,hw⟩) hρ

theorem preserves_clean (dim n Q AB MB M : Nat) (h : Regions dim n Q AB MB M)
    (W : List Nat) (hW : ∀ w ∈ W, w<dim)
    (hs : ∀ k<n, ∀ p<3, ∀ w ∈ W, w ∉ HRegion.privateWires (AB+3*k) (MB+9*k) p)
    (ρ : DensityMat dim) (hρ : CleanOn dim W ρ) : CleanOn dim W (junk dim n AB MB ρ) := by
  apply JunkFoldSupport.preserves_clean W _ _ ?_ id (fun _ h => h) ρ hρ
  intro k hk
  have hk := List.mem_range.mp hk
  have hr := h.rec_before; have hm := h.syndrome_lt
  exact HRegion.junk_preserves dim (AB+3*k) (MB+9*k) (by omega) W hW (hs k hk)

theorem frame_closed (dim n Q AB MB M : Nat) (h : Regions dim n Q AB MB M)
    (data : List Nat)
    (hs : ∀ k<n, ∀ p<3, ∀ w ∈ HRegion.privateWires (AB+3*k) (MB+9*k) p, w ∉ data) :
    FrameClosedOn dim data (clean n MB M) (junk dim n AB MB) := by
  apply JunkFoldSupport.frame_closed data (clean n MB M) (cellClean MB M)
    (J dim AB MB) (List.range n) ?_ ?_ ?_
  · intro k hk
    have hk := List.mem_range.mp hk
    have ha := h.anc_before; have hr := h.rec_before; have hm := h.syndrome_lt
    exact HRegion.frame_closed dim (AB+3*k) (MB+9*k) M (by omega) (by omega) hm data (hs k hk)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp only [List.getElem_range]
    exact cell_junk_preserves dim n Q AB MB M h i j
      (by simpa using! hi) (by simpa using! hj) (by omega)
  · intro k hk w hw
    exact List.mem_flatMap.mpr ⟨k,hk,hw⟩

#verify_clean lowering
#verify_clean commutes
#verify_clean preserves_clean
#verify_clean frame_closed
end FormalRV.QParamSpecPPM.HLoopRegion
