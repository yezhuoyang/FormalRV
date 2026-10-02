import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromPins
import FormalRV.QParamSpecPPM.SymbolicAccess
import FormalRV.QParamSpecPPM.FreshRecordConsumption
import FormalRV.QParamSpecPPM.KernelSyntax
import FormalRV.QParamSpecPPM.ResourceInputScope

/-! VM access and reservation checks on the independently parsed, scoped non-base QROM.
These proofs quantify over word width and array data. Printed call-local m names and actual
fresh interpreter records are kept distinct; private reset records count toward capacity. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromResources

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM ClosedQromData ClosedQromGenerated

theorem symbolic_access : SymbolicAccess.check cached_targetOut = true := by decide +kernel

theorem access (env : VarEnv) (ae : ArrEnv) :
    AccessSummary.Verified cached_targetOut env ae := SymbolicAccess.check_sound symbolic_access env ae

theorem read_before_write (env : VarEnv) (ae : ArrEnv) (choose : List Nat → Bool) :
    AccessSummary.Safe [] (AccessSummary.trace choose env ae cached_targetOut) :=
  (access env ae).read_before_write choose

theorem record_width (env : VarEnv) (ae : ArrEnv) :
    (mWidth cached_targetOut).eval env ae = 18 * (.var "W" : GExpr).eval env ae + 117 := by
  qppm_reduce_resource_syntax
  simp only [nexpr_eval]
  omega

theorem ancilla_width (env : VarEnv) (ae : ArrEnv) :
    (SSAReservation.width .anc cached_targetOut).eval env ae =
      6 * (.var "W" : GExpr).eval env ae + 39 := by
  qppm_reduce_resource_syntax
  simp only [nexpr_eval]
  omega

theorem classical_width (env : VarEnv) (ae : ArrEnv) :
    (SSAReservation.width .c cached_targetOut).eval env ae = 1 := by
  qppm_reduce_resource_syntax
  simp [nexpr_eval]

def allocation (dim W : Nat) (ae : ArrEnv) : Circ × GExpr × CMap :=
  (allocCircAt (context dim W ae).ab (context dim W ae).mb (context dim W ae).ma
    (.lit 0) (.lit 0) [] cached_targetOut).get (by qppm_kernel_rfl)

theorem allocation_pin (dim W : Nat) (ae : ArrEnv) :
    allocCircAt (context dim W ae).ab (context dim W ae).mb (context dim W ae).ma
      (.lit 0) (.lit 0) [] cached_targetOut = some (allocation dim W ae) :=
  (Option.some_get _).symm

theorem allocated_capacity (dim W : Nat) (ae : ArrEnv) :
    (context dim W ae).mb.eval (parameters W) ae +
      (allocation dim W ae).2.1.eval (parameters W) ae ≤ (context dim W ae).M := by
  have h := FreshRecordConsumption.from_zero (context dim W ae).ab (context dim W ae).mb
    (context dim W ae).ma cached_targetOut (allocation dim W ae).1 (allocation dim W ae).2.1
    (allocation dim W ae).2.2 (allocation_pin dim W ae) (parameters W) ae
  rw [h, record_width]
  simp [context, parameters, nexpr_eval]
  omega

theorem reject_short_capacity (dim W capacity : Nat) (ae : ArrEnv)
    (hshort : capacity < (context dim W ae).mb.eval (parameters W) ae + 18*W+117) :
    ¬ ((context dim W ae).mb.eval (parameters W) ae +
      (allocation dim W ae).2.1.eval (parameters W) ae ≤ capacity) := by
  have h := FreshRecordConsumption.from_zero (context dim W ae).ab (context dim W ae).mb
    (context dim W ae).ma cached_targetOut (allocation dim W ae).1 (allocation dim W ae).2.1
    (allocation dim W ae).2.2 (allocation_pin dim W ae) (parameters W) ae
  rw [h, record_width]
  simp [parameters, nexpr_eval] at *
  omega

#verify_clean symbolic_access
#verify_clean access
#verify_clean read_before_write
#verify_clean record_width
#verify_clean ancilla_width
#verify_clean classical_width
#verify_clean allocation_pin
#verify_clean allocated_capacity
#verify_clean reject_short_capacity

end FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromResources
