import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRotation

/-!
# Scalar interval bounds for primitive resource obligations

This module discharges the concrete primitive resource obligations from scalar interval bounds. `preps`
counts the preparations of a rotation (positive T uses two actual preparations, negative T three) and
`records` the corresponding record count; `quarter_resources`, `ready`, `clean_bounds` and `touched_bounds`
are the resulting obligations.
-/
set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.PrimitiveInterval
open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.PrimitiveRotation
open FormalRV.QParamPPM.GenericQuarterProduction

def preps (r : RotSym) : Nat := match depth r with
  | 2 => 1
  | 3 => if r.neg then 3 else 2
  | _ => 0
def records (r : RotSym) : Nat := 3*preps r

theorem quarter_resources (dim A M R : Nat) (ha : A<R) (hr : R+3≤M) (hm : M<dim) :
    Resources dim A M R (R+1) (R+2) := by constructor <;> omega

theorem ready (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D : Nat) (site : GExpr) (r : RotSym) (hd : depth r≤3)
    (hdata : ∀ w ∈ dataWires cfg env ae r, w<D)
    (ha : D≤HCompilation.ancilla cfg env ae site 0)
    (har : HCompilation.ancilla cfg env ae site 0+preps r≤HCompilation.record cfg st env ae 0)
    (hr : HCompilation.record cfg st env ae 0+records r≤cfg.measAnc.eval env ae)
    (hm : cfg.measAnc.eval env ae<dim) : ResourcesReady cfg st env ae site dim r := by
  have hd' : depth r=0 ∨ depth r=1 ∨ depth r=2 ∨ depth r=3 := by omega
  rcases hd' with hd' | hd' | hd' | hd'
  · simp [ResourcesReady,hd']
  · simp [ResourcesReady,hd']
  · simp only [preps,records,hd'] at har hr
    simp only [ResourcesReady,hd',HCompilation.ancilla,HCompilation.record,Nat.add_zero,Nat.add_assoc] at ha har hr ⊢
    refine ⟨quarter_resources dim _ _ _ (by omega) (by omega) hm,?_⟩
    intro w hw hdw
    have hh := hdata w hdw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    omega
  · cases hn : r.neg
    all_goals simp only [preps,records,hd',hn,Bool.false_eq_true,ite_false,ite_true] at har hr
    all_goals simp only [ResourcesReady,hd',hn,Bool.false_eq_true,ite_false,ite_true,
      HCompilation.ancilla,HCompilation.record,Nat.add_zero,Nat.add_assoc] at ha har hr ⊢
    all_goals refine ⟨quarter_resources dim _ _ _ (by omega) (by omega) hm,
      ?_, ?_, ?_⟩
    all_goals try exact (by
      simpa only [Nat.add_assoc] using! (quarter_resources dim
        (cfg.ancBase.eval env ae+(site.eval env ae+1)) (cfg.measAnc.eval env ae)
        (cfg.mBase.eval env ae+(st.base.eval env ae+3)) (by omega) (by omega) hm))
    all_goals try exact (by
      intro w hw hw'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw hw'
      omega)
    all_goals try exact (by
      intro w hw hdw
      have hh := hdata w hdw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      omega)
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [Nat.add_assoc] using! (quarter_resources dim
        (cfg.ancBase.eval env ae+(site.eval env ae+2)) (cfg.measAnc.eval env ae)
        (cfg.mBase.eval env ae+(st.base.eval env ae+6)) (by omega) (by omega) hm)
    · intro w hw hdw
      have hh := hdata w hdw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      omega
    all_goals intro w hw hw'
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hw hw'
    all_goals omega
theorem clean_bounds (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (r : RotSym) (w : Nat) (hw : w ∈ PrimitiveRotation.clean cfg st env ae r) :
    w=cfg.measAnc.eval env ae ∨ HCompilation.record cfg st env ae 0≤w ∧ w<HCompilation.record cfg st env ae 0+records r := by
  unfold PrimitiveRotation.clean at hw
  split at hw
  · rename_i he
    simp only [records,preps,he,HCompilation.record,Nat.add_zero,Nat.add_assoc]
    simp only [HCompilation.record,Nat.add_zero,Nat.add_assoc,List.mem_cons,List.not_mem_nil,or_false] at hw
    omega
  · rename_i he
    cases hn : r.neg <;>
      simp only [records,preps,he,hn,Bool.false_eq_true,ite_false,ite_true,
        HCompilation.record,Nat.add_zero,Nat.add_assoc] at hw ⊢ <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw <;> omega
  · simp at hw
theorem touched_bounds (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (site : GExpr) (r : RotSym) (w : Nat)
    (hw : w ∈ touched cfg st env ae site r) :
    (HCompilation.ancilla cfg env ae site 0≤w ∧ w<HCompilation.ancilla cfg env ae site 0+preps r) ∨
    (HCompilation.record cfg st env ae 0≤w ∧ w<HCompilation.record cfg st env ae 0+records r) := by
  unfold touched at hw
  split at hw
  · rename_i he
    simp only [records,preps,he,HCompilation.ancilla,HCompilation.record,Nat.add_zero,Nat.add_assoc]
    simp only [HCompilation.ancilla,HCompilation.record,Nat.add_zero,Nat.add_assoc,List.mem_cons,List.not_mem_nil,or_false] at hw
    omega
  · rename_i he
    cases hn : r.neg <;>
      simp only [records,preps,he,hn,Bool.false_eq_true,ite_false,ite_true,
        HCompilation.ancilla,HCompilation.record,Nat.add_zero,Nat.add_assoc] at hw ⊢ <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw <;> omega
  · simp at hw
#verify_clean ready
#verify_clean clean_bounds
#verify_clean touched_bounds
end FormalRV.QParamSpecPPM.PrimitiveInterval

