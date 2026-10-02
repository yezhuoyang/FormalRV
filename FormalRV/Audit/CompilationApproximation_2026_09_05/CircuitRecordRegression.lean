import FormalRV.QParamSpecPPM.CircuitRecordSSA
import FormalRV.QParamSpecPPM.KernelSyntax

/-! Actual allocator regression: repeated local names, preparation reset records, and
symbolic loops. These checks concern records; they do not assert a quantum specification. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CircuitRecordRegression

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM

def input : QParamPPMAST :=
  .app (.forRange "j" (.lit 0) (.var "N")
    (.app (.prepMagic .yState (.var "j"))
      (.app (.measP [] ⟨.lit 0, .m⟩) (.measP [] ⟨.lit 0, .m⟩))))
    (.meas (.lit 0) (.lit 0))

def allocation (mb : Nat) : Circ × GExpr × CMap :=
  (allocCircAt (.lit 1) (.lit mb) (.add (.lit mb) (.add (.mul (.lit 3) (.var "N")) (.lit 1)))
    (.lit 0) (.lit 0) [] input).get
    (by qppm_kernel_rfl)

theorem allocated (mb : Nat) :
    allocCircAt (.lit 1) (.lit mb) (.add (.lit mb) (.add (.mul (.lit 3) (.var "N")) (.lit 1)))
      (.lit 0) (.lit 0) [] input =
      some (allocation mb) := (Option.some_get _).symm

theorem conditions (mb : Nat) (env : VarEnv) (ae : ArrEnv) (r : SSAReservation.Register) :
    SSAReservation.conditions r env ae 0 (CircuitRecordSSA.view mb (allocation mb).1) := by
  cases r <;>
    simp [allocation, input, allocCircAt, recordLayoutOK, recordPitch, mWidth,
      FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, prepCirc, Circ.mzInto,
      sGate, sdgGate, zGate, measPCircAtWire, CircuitRecordSSA.view, CircuitRecordSSA.site,
      SSAReservation.conditions, SSAReservation.width, SSAReservation.destination,
      nexpr_eval]

theorem public_width (mb : Nat) (env : VarEnv) (ae : ArrEnv) :
    (SSAReservation.width .c (CircuitRecordSSA.view mb (allocation mb).1)).eval env ae = 1 := by
  simp [allocation, input, allocCircAt, recordLayoutOK, recordPitch, mWidth,
    FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, prepCirc, Circ.mzInto,
    sGate, sdgGate, zGate, measPCircAtWire, CircuitRecordSSA.view, CircuitRecordSSA.site,
    SSAReservation.width, SSAReservation.destination, nexpr_eval]

theorem distinct (mb : Nat) (env : VarEnv) (ae : ArrEnv) (hmb : 0 < mb) :
    (CircuitRecordSSA.writes env ae (allocation mb).1).Nodup := by
  apply CircuitRecordSSA.distinct mb 0 env ae (allocation mb).1
    (conditions mb env ae .m) (conditions mb env ae .c)
  rw [public_width]
  omega

theorem private_width (mb : Nat) (env : VarEnv) (ae : ArrEnv) :
    (SSAReservation.width .m (CircuitRecordSSA.view mb (allocation mb).1)).eval env ae =
      3 * (.var "N" : GExpr).eval env ae := by
  simp [allocation, input, allocCircAt, recordLayoutOK, recordPitch, mWidth,
    FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, prepCirc, Circ.mzInto,
    sGate, sdgGate, zGate, measPCircAtWire, CircuitRecordSSA.view, CircuitRecordSSA.site,
    SSAReservation.width, SSAReservation.destination, nexpr_eval, Nat.mul_comm]

theorem capacity (mb capacity : Nat) (env : VarEnv) (ae : ArrEnv) (hmb : 0 < mb)
    (hfit : mb + 3 * (.var "N" : GExpr).eval env ae ≤ capacity) :
    ∀ r ∈ CircuitRecordSSA.writes env ae (allocation mb).1, r < capacity := by
  apply CircuitRecordSSA.bounded mb 0 capacity env ae (allocation mb).1
    (conditions mb env ae .m) (conditions mb env ae .c)
  · rw [public_width]; omega
  · rwa [private_width]

/-- Private reset zero and public output zero really collide when their pools overlap. -/
theorem reject_alias (ae : ArrEnv) :
    ¬ (CircuitRecordSSA.writes [("N", 1)] ae (allocation 0).1).Nodup := by
  simp [CircuitRecordSSA.writes, allocation, input, allocCircAt, recordLayoutOK,
    recordPitch, mWidth, FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars,
    prepCirc, Circ.mzInto, sGate, sdgGate, zGate, measPCircAtWire, nexpr_eval]

#verify_clean allocated
#verify_clean conditions
#verify_clean public_width
#verify_clean distinct
#verify_clean private_width
#verify_clean capacity
#verify_clean reject_alias

end FormalRV.Audit.CompilationApproximation_2026_09_05.CircuitRecordRegression
