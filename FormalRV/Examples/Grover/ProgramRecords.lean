import FormalRV.Examples.Grover.ProgramAllocated
import FormalRV.Examples.Grover.ProgramSites

/-! Numeric values of the actual nested record cursor. These equations include both
statically reserved parameter branches and the reset records of compact T injections. -/

set_option autoImplicit false

namespace FormalRV.Examples.Grover.ProgramRecords

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.Examples.Grover.OuterAllocated FormalRV.Examples.Grover.ProgramAllocated
open FormalRV.Examples.Grover.ProgramSites

theorem ccx_after (cfg : Placement) (st : Cursor) (d : Bool) (w : Fin 4)
    (env : VarEnv) (ae : ArrEnv) :
    (ccxAfter cfg st d w).base.eval env ae = st.base.eval env ae+63 :=
  CCXAllocated.after_base cfg st _ env ae

theorem cz_after (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv) :
    (czAfter cfg st).base.eval env ae = st.base.eval env ae+9 := by
  simp only [czAfter, NamedCXAllocation.after, NamedQuarterAllocation.after,
    NamedQuarterAllocation.afterJoint, GenericRotationAllocation.afterPrep, nexpr_eval]

theorem chain_after (st : Cursor) (d : Bool) (w : Fin 4) (env : VarEnv) (ae : ArrEnv) :
    (chainAfter st d w).base.eval env ae = st.base.eval env ae+63*(value env ae "n"-3) := by
  simp only [chainAfter, loopAfter, nexpr_eval, ccx_width, value, Nat.sub_sub]
  omega

theorem chain_before (st : Cursor) (d : Bool) (w : Fin 4) (env : VarEnv) (ae : ArrEnv) :
    (chainBefore st d w).base.eval env ae = st.base.eval env ae+63*(value env ae "j"-1) := by
  simp only [chainBefore, loopBefore, nexpr_eval, ccx_width, value]
  omega

theorem large_after (cfg : Placement) (st : Cursor) (d : Bool) (env : VarEnv) (ae : ArrEnv) :
    (afterLarge cfg st d).base.eval env ae = st.base.eval env ae+135+126*(value env ae "n"-3) := by
  simp only [afterLarge, afterReverse, afterCentral, afterForward, afterHead,
    ccx_after, chain_after, cz_after]
  omega

theorem mcz_after (cfg : Placement) (st : Cursor) (d : Bool) (env : VarEnv) (ae : ArrEnv) :
    (mczAfter cfg st d).base.eval env ae = st.base.eval env ae+3*width (value env ae "n") := by
  simp only [mczAfter, cz_after, beforeSmall, large_after, width]
  omega

theorem iterate_after (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv) :
    (iterateAfter cfg st).base.eval env ae = st.base.eval env ae+3*pitch (value env ae "n") := by
  simp only [iterateAfter, afterX3, afterDiffuser, afterX2, afterH1, afterX1,
    afterOracle, afterX0, h_after_base, x_after_base, mcz_after, nval, value, width, pitch]
  omega

theorem first_after (env : VarEnv) (ae : ArrEnv) :
    afterFirst.base.eval env ae = 9*value env ae "n" := by
  rw [afterFirst, h_after_base]
  simp [start, nexpr_eval, nval, value]

theorem iterate_before (env : VarEnv) (ae : ArrEnv) :
    (iterateBefore afterFirst).base.eval env ae =
      9*value env ae "n"+3*(value env ae "r"*pitch (value env ae "n")) := by
  simp only [iterateBefore, loopBefore, nexpr_eval, iterate_width, first_after,
    Nat.sub_zero, value]
  ring

theorem mcz_start (AB MB M : Nat) (env : VarEnv) (ae : ArrEnv) (d : Bool) :
    (if d then afterX2 (placement AB MB M) (iterateBefore afterFirst)
      else afterX0 (iterateBefore afterFirst)).base.eval env ae =
      3*mczBase env ae d := by
  cases d <;>
    simp only [Bool.false_eq_true, ↓reduceIte, afterX2, afterH1, afterX1, afterOracle,
      afterX0, x_after_base, h_after_base, mcz_after, iterate_before,
      mczBase, iterateBase, value, nval] <;> ring

#verify_clean ccx_after
#verify_clean chain_before
#verify_clean large_after
#verify_clean mcz_after
#verify_clean iterate_after
#verify_clean mcz_start

end FormalRV.Examples.Grover.ProgramRecords
