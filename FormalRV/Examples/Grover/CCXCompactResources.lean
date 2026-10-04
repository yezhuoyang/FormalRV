import FormalRV.Examples.Grover.CCXCompact
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveInterval
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveItemsCertificate

/-! Compact CCX placement is discharged from scalar intervals. The two positive-T
preparations are counted exactly, so the whole cell fits its declared 21 sites. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace FormalRV.Examples.Grover.CCXCompact
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.PrimitiveRotation FormalRV.QParamSpecPPM.PrimitiveInterval
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation FormalRV.QParamSpecPPM.ExactRunComposition

structure Valid (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site a b t : GExpr) : Prop where
  a_data : cfg.dataOff.eval env ae+a.eval env ae<D
  b_data : cfg.dataOff.eval env ae+b.eval env ae<D
  t_data : cfg.dataOff.eval env ae+t.eval env ae<D
  ab : a.eval env ae≠b.eval env ae
  at_ : a.eval env ae≠t.eval env ae
  bt : b.eval env ae≠t.eval env ae
  data_anc : D≤ancilla cfg env ae site 0
  anc_rec : ancilla cfg env ae site 0+21≤slot cfg st env ae 0
  rec_meas : slot cfg st env ae 0+63≤cfg.measAnc.eval env ae
  meas_dim : cfg.measAnc.eval env ae<dim

theorem layout_bounds (a b t : GExpr) (x : RotSym×Nat×Nat) (hx : x∈layout a b t) :
    closedE x.1.exp=true ∧ depth x.1≤3 ∧
    x.2.1+preps x.1≤21 ∧ x.2.2+records x.1≤63 := by
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [qz,qx,fz,tz,depth,preps,records,closedE,nexpr_eval]

theorem layout_order (a b t : GExpr) :
    (layout a b t).Pairwise (fun x y => x.2.2+records x.1≤y.2.2) := by
  simp [layout,List.pairwise_cons,qz,qx,fz,tz,depth,preps,records,nexpr_eval]

theorem row_anc (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site : GExpr) (x : RotSym×Nat×Nat) :
    ancilla cfg env ae (item st site x).site 0=ancilla cfg env ae site 0+x.2.1 := by
  simp [ancilla,item,nexpr_eval,Nat.add_assoc]

theorem row_slot (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site : GExpr) (x : RotSym×Nat×Nat) :
    slot cfg (item st site x).before env ae 0=slot cfg st env ae 0+x.2.2 := by
  simp [slot,item,cursor,nexpr_eval,Nat.add_assoc]

theorem row_data (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site a b t : GExpr) (h : Valid cfg st env ae dim D site a b t)
    (x : RotSym×Nat×Nat) (hx : x∈layout a b t) :
    ∀ w∈dataWires cfg env ae x.1, w<D := by
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [dataWires,qz,qx,fz,tz,h.a_data,h.b_data,h.t_data]

theorem row_valid (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site a b t : GExpr) (h : Valid cfg st env ae dim D site a b t)
    (x : RotSym×Nat×Nat) (hx : x∈layout a b t) : DataValid cfg env ae dim x.1 := by
  have hD : D<dim := by have := h.data_anc; have := h.anc_rec; have := h.rec_meas; have := h.meas_dim; omega
  have ha : cfg.dataOff.eval env ae+a.eval env ae<dim := lt_trans h.a_data hD
  have hb : cfg.dataOff.eval env ae+b.eval env ae<dim := lt_trans h.b_data hD
  have ht : cfg.dataOff.eval env ae+t.eval env ae<dim := lt_trans h.t_data hD
  simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    constructor <;> simp [qz,qx,fz,tz,dataWires,ha,hb,ht,h.ab,h.at_,h.bt]

theorem row_resources (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site a b t : GExpr) (h : Valid cfg st env ae dim D site a b t)
    (x : RotSym×Nat×Nat) (hx : x∈layout a b t) :
    ResourcesReady cfg (item st site x).before env ae (item st site x).site dim x.1 := by
  obtain ⟨hc,hd,hA,hR⟩ := layout_bounds a b t x hx
  apply PrimitiveInterval.ready cfg _ env ae dim D _ x.1 hd
    (row_data cfg st env ae dim D site a b t h x hx)
  · rw [row_anc]; have := h.data_anc; omega
  · rw [row_anc,row_slot]; have := h.anc_rec; omega
  · rw [row_slot]; have := h.rec_meas; omega
  · exact h.meas_dim

theorem row_clean (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site a b t : GExpr) (x : RotSym×Nat×Nat) (hx : x∈layout a b t)
    (w : Nat) (hw : w∈PrimitiveRotation.clean cfg (item st site x).before env ae x.1) :
    w=cfg.measAnc.eval env ae ∨ slot cfg st env ae 0≤w ∧ w<slot cfg st env ae 0+63 := by
  have hh := PrimitiveInterval.clean_bounds cfg (item st site x).before env ae x.1 w hw
  rw [row_slot] at hh
  have := (layout_bounds a b t x hx).2.2.2
  omega

theorem row_touched (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site a b t : GExpr) (x : RotSym×Nat×Nat) (hx : x∈layout a b t)
    (w : Nat) (hw : w∈touched cfg (item st site x).before env ae (item st site x).site x.1) :
    (ancilla cfg env ae site 0≤w ∧ w<ancilla cfg env ae site 0+21) ∨
    (slot cfg st env ae 0≤w ∧ w<slot cfg st env ae 0+63) := by
  have hh := PrimitiveInterval.touched_bounds cfg (item st site x).before env ae
    (item st site x).site x.1 w hw
  rw [row_anc,row_slot] at hh
  obtain ⟨_,_,ha,hr⟩ := layout_bounds a b t x hx
  omega

theorem support (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site a b t : GExpr) (h : Valid cfg st env ae dim D site a b t) :
    PrimitiveItemsRegion.Support cfg env ae dim (items cfg st site a b t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact (layout_bounds a b t x hx).2.1
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact row_resources cfg st env ae dim D site a b t h x hx
  · intro i hi w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have hh := row_clean cfg st env ae site a b t x hx w hw
    have := h.rec_meas; have := h.meas_dim; omega
  · apply PrimitiveRunCertificate.pairwise_map_of_mem _ _ _ _ _ (layout_order a b t)
    intro x hx y hy hxy w hw htw
    have hcw := PrimitiveInterval.clean_bounds cfg (item st site y).before env ae y.1 w hw
    have htw' := PrimitiveInterval.touched_bounds cfg (item st site x).before env ae
      (item st site x).site x.1 w htw
    rw [row_slot] at hcw
    rw [row_slot,row_anc] at htw'
    obtain ⟨_,_,hxa,hxr⟩ := layout_bounds a b t x hx
    have := h.anc_rec; have := h.rec_meas
    omega

#verify_clean layout_bounds
#verify_clean layout_order
#verify_clean support
end FormalRV.Examples.Grover.CCXCompact

