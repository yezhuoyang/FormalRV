import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromSSA
import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromRecordData

/-! Record uniqueness for the actual allocated QROM circuit. Public output records and
private reset/measurement records are checked separately before proving physical separation. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromRecordSSA

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ClosedQromResources ClosedQromGenerated

theorem private_conditions (dim W : Nat) (ae : ArrEnv) :
    SSAReservation.conditions .m (parameters W) ae 0 (recordView dim W ae) := by
  rw [view_pin]
  qppm_solve_scoped_ssa

theorem public_conditions (dim W : Nat) (ae : ArrEnv) :
    SSAReservation.conditions .c (parameters W) ae (W+3) (recordView dim W ae) := by
  rw [view_pin]
  unfold parameters
  qppm_solve_scoped_ssa

theorem private_width (dim W : Nat) (ae : ArrEnv) :
    (SSAReservation.width .m (recordView dim W ae)).eval (parameters W) ae =
      18*W+117 := by
  rw [view_pin]
  qppm_reduce_resource_syntax
  simp only [nexpr_eval, parameters, List.find?_cons, beq_self_eq_true,
    Option.map_some, Option.getD_some, Nat.zero_add, Nat.add_zero, Nat.zero_mul,
    Nat.mul_zero, Nat.one_mul, Nat.mul_one]
  omega

theorem public_width (dim W : Nat) (ae : ArrEnv) :
    (SSAReservation.width .c (recordView dim W ae)).eval (parameters W) ae = 1 := by
  rw [view_pin]
  qppm_reduce_resource_syntax
  simp only [nexpr_eval, parameters, List.find?_cons, beq_self_eq_true,
    Option.map_some, Option.getD_some, Nat.zero_add, Nat.add_zero, Nat.zero_mul,
    Nat.mul_zero, Nat.one_mul, Nat.mul_one]

theorem distinct (dim W : Nat) (ae : ArrEnv) :
    (CircuitRecordSSA.writes (parameters W) ae (allocation dim W ae).1).Nodup := by
  apply CircuitRecordSSA.distinct (W+4+100*(W+1)) (W+3) (parameters W) ae
    (allocation dim W ae).1 (private_conditions dim W ae) (public_conditions dim W ae)
  change W+3 + (SSAReservation.width .c (recordView dim W ae)).eval (parameters W) ae ≤ _
  rw [public_width]
  omega

theorem capacity (dim W : Nat) (ae : ArrEnv) :
    ∀ r ∈ CircuitRecordSSA.writes (parameters W) ae (allocation dim W ae).1,
      r < (context dim W ae).M := by
  apply CircuitRecordSSA.bounded (W+4+100*(W+1)) (W+3) (context dim W ae).M
    (parameters W) ae (allocation dim W ae).1
    (private_conditions dim W ae) (public_conditions dim W ae)
  · change W+3 + (SSAReservation.width .c (recordView dim W ae)).eval (parameters W) ae ≤ _
    rw [public_width]
    omega
  · change W+4+100*(W+1) +
      (SSAReservation.width .m (recordView dim W ae)).eval (parameters W) ae ≤ _
    rw [private_width]
    simp only [context]
    omega

#verify_clean private_conditions
#verify_clean public_conditions
#verify_clean private_width
#verify_clean public_width
#verify_clean distinct
#verify_clean capacity

end FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromRecordSSA
