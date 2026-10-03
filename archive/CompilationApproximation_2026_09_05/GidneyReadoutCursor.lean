import FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCalls

/-! A retained readout may enter after other allocations, with an existing classical
binding map. Its loop returns that map and advances the private record cursor. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCursor

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open GidneyReadoutCallData
open GidneyReadoutLayout (Layout)
open ContextualAllocation

def site : GExpr := .var "__readout_site"
def cursor (cm : ToCirc.CMap) : Cursor := ⟨.var "__readout_record",cm⟩

def values (p : Layout) (a r : Nat) : VarEnv :=
  [("__readout_site",a),("__readout_record",r)] ++ p.values

def context (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv) (a r : Nat) :
    ProductionDraft.Context :=
  { GidneyReadoutCalls.context xBasis dim p ae with
    M := p.dataEnd+a+12*p.width+r,
    mb := .lit (p.dataEnd+a+3*p.width), ma := .lit (p.dataEnd+a+12*p.width+r) }

def scopedCallResult (xBasis : Bool) : ScopedCalls.Result :=
  (ClosedBranchScoping.inlineAt [savedG xBasis] 128 site [] (savedCall xBasis)).get
    (by cases xBasis <;> qppm_kernel_rfl)

noncomputable def draft (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv)
    (a r : Nat) (cm : ToCirc.CMap) :
    GuardedProductionDraft.Draft (context xBasis dim p ae a r) 9 (cursor cm)
      (sourceCall xBasis) :=
  (ClosedProductionFrontend.buildDraft (context xBasis dim p ae a r) 9 (cursor cm) site
    (sourceCall xBasis)
    (some ((scopedCallResult xBasis).1,(scopedCallResult xBasis).2.1))).get
      (by cases xBasis <;> qppm_kernel_rfl)

theorem output_pin (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv)
    (a r : Nat) (cm : ToCirc.CMap) :
    (draft xBasis dim p ae a r cm).out = (scopedCallResult xBasis).1 := by
  cases xBasis <;> qppm_kernel_rfl

theorem conditions (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv)
    (a r : Nat) (cm : ToCirc.CMap) (hfit : p.dataEnd+a+12*p.width+r < dim) :
    (draft xBasis dim p ae a r cm).conditions (values p a r) := by
  have hd := p.data_point
  have hr := p.record_point
  have hs := p.separate
  have hspos := p.stride_pos
  have hdb := p.data_fit
  have hrb := p.record_fit
  cases xBasis <;> qppm_prepare_closed [context,GidneyReadoutCalls.context,
    GidneyReadoutLayout.context,Layout.values,values,site,cursor]
  all_goals grind

theorem returns_map (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv)
    (a r : Nat) (cm : ToCirc.CMap) : (draft xBasis dim p ae a r cm).after.cmap = cm := by
  cases xBasis <;> qppm_kernel_rfl

theorem next_record (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv)
    (a r : Nat) (cm : ToCirc.CMap) :
    (draft xBasis dim p ae a r cm).after.base.eval (values p a r) ae =
      r+(if xBasis then 9 else 0)*p.width := by
  cases xBasis <;> qppm_expose_compiler_syntax <;>
    simp [nexpr_eval,values,Layout.values,Nat.mul_comm]

theorem next_ancilla (xBasis : Bool) (p : Layout) (ae : ArrEnv) (a r : Nat) :
    (scopedCallResult xBasis).2.1.eval (values p a r) ae =
      a+(if xBasis then 3 else 0)*p.width := by
  cases xBasis <;> qppm_expose_compiler_syntax <;>
    simp [nexpr_eval,values,Layout.values,Nat.mul_comm]

theorem error_zero (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv)
    (a r : Nat) (cm : ToCirc.CMap) (env : VarEnv) :
    ((draft xBasis dim p ae a r cm).bounds env).error = 0 := by
  apply (draft xBasis dim p ae a r cm).error_zero
  cases xBasis <;> qppm_kernel_rfl

theorem packet (xBasis : Bool) (dim : Nat) (p : Layout) (ae : ArrEnv)
    (a r : Nat) (cm : ToCirc.CMap) (hfit : p.dataEnd+a+12*p.width+r < dim) :
    let d := draft xBasis dim p ae a r cm
    let ctx := context xBasis dim p ae a r
    let env := values p a r
    ∃ P S : BaseCom dim, ∃ J : DensityMat dim → DensityMat dim,
      ScopedGuardedPacket.Packet ctx.gs 9 ctx.cfg (cursor cm) d.after ae dim env 0
        ctx.D ctx.M (d.lo env) (d.hi env) (d.guards env) (sourceCall xBasis) d.out P S J
        0 (d.bounds env).targetAmp (d.bounds env).idealAmp (d.bounds env).junkAmp := by
  obtain ⟨P,S,J,h⟩ := (draft xBasis dim p ae a r cm).produced (values p a r)
    (conditions xBasis dim p ae a r cm hfit)
  exact ⟨P,S,J,by simpa only [error_zero] using h⟩

#verify_clean output_pin
#verify_clean conditions
#verify_clean returns_map
#verify_clean next_record
#verify_clean next_ancilla
#verify_clean error_zero
#verify_clean packet

end FormalRV.Audit.CompilationApproximation_2026_09_05.GidneyReadoutCursor
