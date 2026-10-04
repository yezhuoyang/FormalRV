import FormalRV.QParamSpecPPM.PrimitiveRuns.CZCompilerCertificate
import FormalRV.QParamSpecPPM.Capsules.CXCompilerResources
import FormalRV.QParamSpecPPM.AllocatorTransport.NamedCXAllocation

/-! Concrete finite resource obligations for the CZ run used by both branches of Grover's
mcz gadget. This reuses the existing three-quarter allocator and region discipline. -/

set_option autoImplicit false

namespace FormalRV.Examples.Grover.CZLocal

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.Descent FormalRV.QParamPPM
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation

def r0 (a : GExpr) : RotSym := ⟨true, .add (.lit 0) (.lit 2), [⟨a, .z, .q⟩]⟩
def r1 (b : GExpr) : RotSym := ⟨true, .add (.lit 0) (.lit 2), [⟨b, .z, .q⟩]⟩
def r2 (a b : GExpr) : RotSym := ⟨false, .add (.lit 0) (.lit 2), [⟨a, .z, .q⟩, ⟨b, .z, .q⟩]⟩

theorem rotations_eq (a b : GExpr) : CZCompilerCertificate.rotations a b = [r0 a, r1 b, r2 a b] := rfl

theorem merge_eq (a b : GExpr) (hab : a ≠ b) :
    RotMerge.mergeCliffords [] (CZCompilerCertificate.rotations a b) =
      CZCompilerCertificate.rotations a b := by
  simp [RotMerge.mergeCliffords, RotMerge.mergeRotsAtDepth, RotMerge.mergeRotsAux,
    RotMerge.mergeableAt, RotMerge.findPartner, CZCompilerCertificate.rotations,
    cpRungSym, closedE, nexpr_eval, beq_iff_eq, hab, Ne.symm hab]

theorem items_eq (cfg : Placement) (st : Cursor) (site a b : GExpr) :
    items cfg site 0 st (CZCompilerCertificate.rotations a b) =
      [⟨r0 a, .add site (.lit 0), CXCompilerCertificate.stage cfg st 0⟩,
       ⟨r1 b, .add site (.lit 1), CXCompilerCertificate.stage cfg st 1⟩,
       ⟨r2 a b, .add site (.lit 2), CXCompilerCertificate.stage cfg st 2⟩] := by
  rfl

theorem for_items (cfg : Placement) (st : Cursor) (site a b : GExpr) (P : Item → Prop)
    (h : ∀ k < 3, ∀ r ∈ CZCompilerCertificate.rotations a b,
      P ⟨r, .add site (.lit k), CXCompilerCertificate.stage cfg st k⟩) :
    ∀ i ∈ items cfg site 0 st (CZCompilerCertificate.rotations a b), P i := by
  rw [items_eq]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact h 0 (by decide) _ (by simp [rotations_eq])
  · exact h 1 (by decide) _ (by simp [rotations_eq])
  · exact h 2 (by decide) _ (by simp [rotations_eq])

theorem depth_eq (a b : GExpr) (r : RotSym) (hr : r ∈ CZCompilerCertificate.rotations a b) :
    PrimitiveRotation.depth r = 2 := by
  simp only [rotations_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> rfl

theorem clean_eq (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (a b : GExpr) (k : Nat) (r : RotSym) (hr : r ∈ CZCompilerCertificate.rotations a b) :
    PrimitiveRotation.clean cfg (CXCompilerCertificate.stage cfg st k) env ae r =
      CXCompilerCertificate.pool cfg st env ae k := by
  simp only [PrimitiveRotation.clean, depth_eq a b r hr, CXCompilerCertificate.pool,
    CXCompilerCertificate.record_value, PrimitiveRotation.slot, CXCompilerCertificate.stage_base,
    Nat.add_assoc]

theorem touched_eq (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site a b : GExpr) (k : Nat) (r : RotSym) (hr : r ∈ CZCompilerCertificate.rotations a b) :
    PrimitiveRotation.touched cfg (CXCompilerCertificate.stage cfg st k) env ae
      (.add site (.lit k)) r = CXCompilerCertificate.privateWires cfg st env ae site k := by
  simp only [PrimitiveRotation.touched, depth_eq a b r hr, CXCompilerCertificate.privateWires,
    CXCompilerCertificate.record_value, PrimitiveRotation.slot, CXCompilerCertificate.stage_base,
    PrimitiveRotation.ancilla, CXCompilerCertificate.ancilla, Nat.add_zero, Nat.add_assoc]

theorem data_valid (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) (h : CXCompilerCertificate.Valid cfg st env ae dim site a b)
    (r : RotSym) (hr : r ∈ CZCompilerCertificate.rotations a b) :
    PrimitiveRotation.DataValid cfg env ae dim r := by
  have ha := h.control_lt
  have hb := h.target_lt
  have hab := h.distinct
  simp only [rotations_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  all_goals constructor
  all_goals simp [r0, r1, r2, PrimitiveRotation.dataWires, ha, hb, hab]

theorem data_within (cfg : Placement) (env : VarEnv) (ae : ArrEnv) (a b : GExpr)
    (r : RotSym) (hr : r ∈ CZCompilerCertificate.rotations a b) :
    ∀ w ∈ PrimitiveRotation.dataWires cfg env ae r,
      w ∈ [cfg.dataOff.eval env ae+a.eval env ae, cfg.dataOff.eval env ae+b.eval env ae] := by
  simp only [rotations_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [r0, r1, r2, PrimitiveRotation.dataWires]

theorem resources_ready (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) (h : CXCompilerCertificate.Valid cfg st env ae dim site a b)
    (k : Nat) (hk : k < 3) (r : RotSym) (hr : r ∈ CZCompilerCertificate.rotations a b) :
    PrimitiveRotation.ResourcesReady cfg (CXCompilerCertificate.stage cfg st k) env ae
      (.add site (.lit k)) dim r := by
  simp only [PrimitiveRotation.ResourcesReady, depth_eq a b r hr]
  constructor
  · simpa only [PrimitiveRotation.ancilla, PrimitiveRotation.slot,
      CXCompilerCertificate.ancilla, CXCompilerCertificate.record_value,
      CXCompilerCertificate.stage_base, Nat.add_zero, Nat.add_assoc] using h.resources k hk
  · intro w hw hdw
    have hs : w ∈ cfg.measAnc.eval env ae :: CXCompilerCertificate.privateWires cfg st env ae site k := by
      simp only [CXCompilerCertificate.privateWires, PrimitiveRotation.ancilla, PrimitiveRotation.slot,
        CXCompilerCertificate.ancilla, CXCompilerCertificate.record_value,
        CXCompilerCertificate.stage_base, Nat.add_zero, Nat.add_assoc,
        List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      tauto
    have hn := h.data_separate k hk w hs
    have hdw := data_within cfg env ae a b r hr w hdw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdw
    exact hdw.elim hn.1 hn.2

theorem outside (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) (h : CXCompilerCertificate.Valid cfg st env ae dim site a b)
    (k : Nat) (hk : k < 3) (w : Nat)
    (hw : w ∈ cfg.measAnc.eval env ae :: CXCompilerCertificate.privateWires cfg st env ae site k) :
    w ∉ [cfg.dataOff.eval env ae+a.eval env ae, cfg.dataOff.eval env ae+b.eval env ae] := by
  have hn := h.data_separate k hk w hw
  simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using hn

theorem pool_resources (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site : GExpr) (k w : Nat) (hw : w ∈ CXCompilerCertificate.pool cfg st env ae k) :
    w ∈ cfg.measAnc.eval env ae :: CXCompilerCertificate.privateWires cfg st env ae site k := by
  simp only [CXCompilerCertificate.pool, CXCompilerCertificate.privateWires,
    List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
  tauto

theorem ready (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (site a b : GExpr) (h : CXCompilerCertificate.Valid cfg st env ae dim site a b) :
    PrimitiveRunCertificate.Ready cfg st env ae dim site (CZCompilerCertificate.rotations a b)
      [cfg.dataOff.eval env ae+a.eval env ae, cfg.dataOff.eval env ae+b.eval env ae] := by
  refine ⟨?_, data_valid cfg st env ae dim site a b h, data_within cfg env ae a b,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [rotations_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, by change 2 ≤ 3; decide⟩
  · exact for_items cfg st site a b _ (resources_ready cfg st env ae dim site a b h)
  · apply for_items cfg st site a b
    intro k hk r hr w hw
    rw [touched_eq cfg st env ae site a b k r hr] at hw
    exact outside cfg st env ae dim site a b h k hk w (List.mem_cons_of_mem _ hw)
  · apply for_items cfg st site a b
    intro k hk r hr w hw
    rw [clean_eq cfg st env ae a b k r hr] at hw
    exact outside cfg st env ae dim site a b h k hk w (pool_resources cfg st env ae site k w hw)
  · apply for_items cfg st site a b
    intro k hk r hr w hw
    rw [clean_eq cfg st env ae a b k r hr] at hw
    exact h.pool_bounds k hk w hw
  · have sep (i j : Nat) (hi : i<3) (hj : j<3) (hij : i<j)
        (r s : RotSym) (hr : r ∈ CZCompilerCertificate.rotations a b)
        (hs : s ∈ CZCompilerCertificate.rotations a b) :
        ∀ w ∈ PrimitiveRotation.clean cfg (CXCompilerCertificate.stage cfg st j) env ae s,
          w ∉ PrimitiveRotation.touched cfg (CXCompilerCertificate.stage cfg st i) env ae
            (.add site (.lit i)) r := by
      rw [clean_eq cfg st env ae a b j s hs, touched_eq cfg st env ae site a b i r hr]
      exact h.future i hi j hj hij
    rw [items_eq, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, by simp⟩
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact sep 0 1 (by decide) (by decide) (by decide) _ _
          (by simp [rotations_eq]) (by simp [rotations_eq])
      · exact sep 0 2 (by decide) (by decide) (by decide) _ _
          (by simp [rotations_eq]) (by simp [rotations_eq])
    · intro i hi
      obtain rfl := List.mem_singleton.mp hi
      exact sep 1 2 (by decide) (by decide) (by decide) _ _
        (by simp [rotations_eq]) (by simp [rotations_eq])

#verify_clean FormalRV.Examples.Grover.CZLocal.merge_eq
#verify_clean FormalRV.Examples.Grover.CZLocal.items_eq
#verify_clean FormalRV.Examples.Grover.CZLocal.data_valid
#verify_clean FormalRV.Examples.Grover.CZLocal.ready

end FormalRV.Examples.Grover.CZLocal
