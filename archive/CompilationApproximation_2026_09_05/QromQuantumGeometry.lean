import FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceCallFacts
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromSourceLeaf

/-! Scalar geometry for recursively composing the saved Lookup quantum blocks. These
conditions separate address, reusable data scratch, destination, public outcome, and private
allocator regions. The two actual recursive argument substitutions preserve the conditions. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumGeometry

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open QromTargetParameters QromSourceCallFacts

def wire (p : Parameters) (k : Nat) : Nat :=
  value p.pos + value p.segStride*((value p.width-1-k)/value p.segLen) +
    value p.stride*((value p.width-1-k)%value p.segLen)

theorem wire_eval (p : Parameters) (k : Nat) (env : VarEnv) (ae : ArrEnv) :
    (QromSourceLeaf.wire p).eval (("j",k)::env) ae = wire p k := by
  simp [QromSourceLeaf.wire, QromSourceLeaf.index, nexpr_eval, wire, eval_index]

structure Geometry (dataEnd D : Nat) (p : Parameters) : Prop where
  addr_anc : value p.addr + value p.depth ≤ value p.anc
  anc_ctl : value p.anc + value p.depth ≤ value p.ctl
  anc_pos : value p.anc + value p.depth ≤ value p.pos
  ctl_bound : value p.ctl < dataEnd
  wire_bound : ∀ k < value p.width, wire p k < dataEnd
  wire_control : ∀ k < value p.width, value p.ctl ≠ wire p k
  public_start : dataEnd ≤ value p.cb
  public_end : value p.cb + (2^value p.depth-1) ≤ D

theorem high_depth (p : Parameters) (d : Nat) (hd : value p.depth = d+1) :
    value p.high.depth = d := by
  change value p.depth - 1 = d
  omega

theorem low_depth (p : Parameters) (d : Nat) (hd : value p.depth = d+1) :
    value p.low.depth = d := high_depth p d hd

theorem high_geometry {dataEnd D : Nat} {p : Parameters} (h : Geometry dataEnd D p)
    (d : Nat) (hd : value p.depth = d+1) : Geometry dataEnd D p.high := by
  have ha := h.addr_anc
  have hc := h.anc_ctl
  have hp := h.anc_pos
  have hb := h.ctl_bound
  have he := h.public_end
  have hpow : 0 < 2^d := by positivity
  rw [hd, pow_succ] at he
  constructor
  · change value p.addr + (value p.depth-1) ≤ value p.anc
    omega
  · change value p.anc + (value p.depth-1) ≤ value p.anc + (value p.depth-1)
    exact le_rfl
  · change value p.anc + (value p.depth-1) ≤ value p.pos
    omega
  · change value p.anc + (value p.depth-1) < dataEnd
    omega
  · exact h.wire_bound
  · intro k hk
    change value p.anc + (value p.depth-1) ≠ wire p k
    unfold wire
    omega
  · exact h.public_start
  · change value p.cb + (2^value p.high.depth-1) ≤ D
    rw [high_depth p d hd]
    omega

theorem low_geometry {dataEnd D : Nat} {p : Parameters} (h : Geometry dataEnd D p)
    (d : Nat) (hd : value p.depth = d+1) : Geometry dataEnd D p.low := by
  have hh := high_geometry h d hd
  have hs := h.public_start
  have he := h.public_end
  have hpow : 0 < 2^d := by positivity
  rw [hd, pow_succ] at he
  refine ⟨hh.addr_anc, hh.anc_ctl, hh.anc_pos, hh.ctl_bound, hh.wire_bound,
    hh.wire_control, ?_, ?_⟩
  · change dataEnd ≤ value p.cb + 2^(value p.depth-1)-1
    rw [hd]
    simp only [Nat.add_sub_cancel]
    omega
  · change (value p.cb + 2^(value p.depth-1)-1) + (2^value p.low.depth-1) ≤ D
    rw [low_depth p d hd, hd]
    simp only [Nat.add_sub_cancel]
    omega

theorem source_fits {dataEnd D : Nat} {p : Parameters} (h : Geometry dataEnd D p) :
    QromSourceSupport.Fits dataEnd (value p.depth) (supportParameters p) := by
  have ha := h.addr_anc
  have hc := h.anc_ctl
  have hb := h.ctl_bound
  exact ⟨by change value p.addr + value p.depth ≤ dataEnd; omega,
    by change value p.anc + value p.depth ≤ dataEnd; omega, hb, h.wire_bound⟩

theorem local_wires {dataEnd D : Nat} {p : Parameters} (h : Geometry dataEnd D p)
    (d : Nat) (hd : value p.depth = d+1) (env : VarEnv) (ae : ArrEnv) :
    p.ctl.1.eval env ae < dataEnd ∧
    (QromSourceSpine.address p).eval env ae < dataEnd ∧
    (QromSourceSpine.scratch p).eval env ae < dataEnd ∧
    p.ctl.1.eval env ae ≠ (QromSourceSpine.address p).eval env ae ∧
    p.ctl.1.eval env ae ≠ (QromSourceSpine.scratch p).eval env ae ∧
    (QromSourceSpine.address p).eval env ae ≠ (QromSourceSpine.scratch p).eval env ae := by
  have ha := h.addr_anc
  have hc := h.anc_ctl
  have hb := h.ctl_bound
  simp only [QromSourceSpine.address, QromSourceSpine.scratch, nexpr_eval, eval_index]
  omega

theorem outcome_eval (p : Parameters) (d : Nat) (hd : value p.depth = d+1)
    (env : VarEnv) (ae : ArrEnv) :
    (QromSourceSpine.outcome p).eval env ae = value p.cb + (2^(d+1)-2) := by
  have hp : 0 < 2^d := by positivity
  simp only [QromSourceSpine.outcome, nexpr_eval, eval_index, hd, pow_succ]
  omega

#verify_clean wire_eval
#verify_clean high_depth
#verify_clean low_depth
#verify_clean high_geometry
#verify_clean low_geometry
#verify_clean source_fits
#verify_clean local_wires
#verify_clean outcome_eval

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromQuantumGeometry
