import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutProduction

/-! Symbolic placement for the actual Gidney2025 readout gadgets. Data and public records
may appear in either order or interleave, provided their bands are disjoint. Private VM
windows are placed after both bands; no contiguous-data specialization is assumed. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutLayout

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open GidneyReadoutProduction (source target scopedTarget)

structure Layout where
  width : Nat
  base : Nat
  stride : Nat
  recordBase : Nat
  dataEnd : Nat
  stride_pos : 0 < stride
  data_fit : base + stride*width ≤ dataEnd
  record_fit : recordBase + width ≤ dataEnd
  separate : ∀ i < width, ∀ j < width, base + stride*i ≠ recordBase+j

def Layout.values (p : Layout) : VarEnv :=
  [("W",p.width),("base",p.base),("stride",p.stride),("cb",p.recordBase)]

def Layout.syndrome (p : Layout) : Nat := p.dataEnd + 12*p.width

theorem Layout.data_point (p : Layout) (k : Nat) (hk : k < p.width) :
    p.base+p.stride*k < p.dataEnd :=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hk p.stride_pos) p.base).trans_le p.data_fit

theorem Layout.record_point (p : Layout) (k : Nat) (hk : k < p.width) :
    p.recordBase+k < p.dataEnd := (Nat.add_lt_add_left hk _).trans_le p.record_fit

def context (dim : Nat) (p : Layout) (ae : ArrEnv) : ProductionDraft.Context :=
  ⟨[],[],[],Synthesis.truncate,128,ae,dim,p.dataEnd,p.syndrome,
    .lit p.dataEnd,.lit (p.dataEnd+3*p.width),.lit p.syndrome⟩

noncomputable def generated (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    ClosedProductionFrontend.Generated (context dim p ae) 8 (source xBasis) [] (target xBasis) :=
  (ClosedProductionFrontend.build (context dim p ae) 8 (source xBasis) [] (target xBasis)).get
    (by cases xBasis <;> qppm_kernel_rfl)

theorem output_pin (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    (generated xBasis dim p ae).target.out = scopedTarget xBasis := by
  cases xBasis <;> qppm_kernel_rfl

theorem conditions (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv)
    (hfit : p.syndrome < dim) : (generated xBasis dim p ae).draft.conditions p.values := by
  have hd := p.data_point
  have hr := p.record_point
  have hs := p.separate
  have hspos := p.stride_pos
  have hdb := p.data_fit
  have hrb := p.record_fit
  cases xBasis <;> qppm_prepare_closed [context,Layout.values,Layout.syndrome]
  all_goals grind

theorem error_zero (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) (env : VarEnv) :
    ((generated xBasis dim p ae).draft.bounds env).error = 0 := by
  apply (generated xBasis dim p ae).draft.error_zero
  cases xBasis <;> qppm_kernel_rfl

theorem record_interval (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    (generated xBasis dim p ae).draft.lo p.values = p.dataEnd+3*p.width ∧
    (generated xBasis dim p ae).draft.hi p.values =
      p.dataEnd+3*p.width+(if xBasis then 9 else 0)*p.width := by
  cases xBasis <;> constructor <;> qppm_kernel_rfl

theorem guards_pin (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    (generated xBasis dim p ae).draft.guards p.values = [] := by
  cases xBasis <;> qppm_kernel_rfl

def origin (p : Layout) : SSAReservation.Register → Nat
  | .c => p.recordBase
  | _ => 0

def capacity (xBasis : Bool) (p : Layout) : SSAReservation.Register → Nat
  | .c => p.recordBase+p.width
  | r => GidneyReadoutProduction.capacity xBasis p.width r

theorem access (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    AccessSummary.Verified (generated xBasis dim p ae).target.out p.values ae := by
  rw [output_pin]
  apply SymbolicAccess.check_sound
  cases xBasis <;> qppm_kernel_rfl

theorem ssa (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv)
    (r : SSAReservation.Register) :
    SSAReservation.conditions r p.values ae (origin p r)
      (generated xBasis dim p ae).target.out := by
  rw [output_pin]
  cases xBasis <;> cases r <;> unfold Layout.values origin <;> qppm_solve_scoped_ssa

theorem admitted (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    AccessCapacity.AdmittedAt (generated xBasis dim p ae).target.out p.values ae
      (origin p) (capacity xBasis p) := by
  refine ⟨access xBasis dim p ae,ssa xBasis dim p ae,?_⟩
  intro r
  rw [output_pin]
  cases xBasis <;> cases r <;> qppm_reduce_resource_syntax
  all_goals simp [SSAReservation.width,SSAReservation.destination,ToCirc.recordPitch,
    FormalRV.QParam.ExprBounds.upperBound,FormalRV.Symbolic.NExpr.freeVars,nexpr_eval,Layout.values,origin,
    capacity,GidneyReadoutProduction.capacity,scopedTarget]
  all_goals omega

theorem records (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) :
    ClosedProductionFrontend.RecordInputs (generated xBasis dim p ae) p.values p.recordBase := by
  apply ClosedProductionFrontend.RecordInputs.of_output (generated xBasis dim p ae)
    (scopedTarget xBasis) (output_pin xBasis dim p ae) p.values p.recordBase
  · cases xBasis <;> qppm_kernel_rfl
  · exact (output_pin xBasis dim p ae) ▸ ssa xBasis dim p ae .c
  · have h := p.record_fit
    cases xBasis <;> qppm_reduce_resource_syntax
    all_goals simp [SSAReservation.width,SSAReservation.destination,ToCirc.recordPitch,
      FormalRV.QParam.ExprBounds.upperBound,FormalRV.Symbolic.NExpr.freeVars,nexpr_eval,Layout.values,context,
      scopedTarget]
    all_goals omega
  · cases xBasis <;> qppm_reduce_resource_syntax
    all_goals simp [ToCirc.mWidth,ToCirc.recordPitch,FormalRV.QParam.ExprBounds.upperBound,
      FormalRV.Symbolic.NExpr.freeVars,nexpr_eval,Layout.values,context,Layout.syndrome,scopedTarget]
    all_goals omega

#verify_clean Layout.data_point
#verify_clean Layout.record_point
#verify_clean generated
#verify_clean output_pin
#verify_clean conditions
#verify_clean error_zero
#verify_clean record_interval
#verify_clean guards_pin
#verify_clean access
#verify_clean ssa
#verify_clean admitted
#verify_clean records

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutLayout
