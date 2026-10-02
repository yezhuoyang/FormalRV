import FormalRV.QParamSpecPPM.AllocatorRecordAdmission

/-! Positive parametric tests and concrete rejection controls for automatic record admission.
The failures are measured on the actual allocated circuit, not just on checker flags. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.AllocatorRecordRegression

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM

def body : QParamPPMAST := .app (.prepMagic .yState (.var "i")) (.measP [] ⟨.lit 0, .m⟩)
def loop (n : Nat) : QParamPPMAST := .forRange "i" (.lit 0) (.lit n) body
def headLoop (n : Nat) : QParamPPMAST := .forRangeH "i" (.lit 0) (.lit n) body
def downLoop (n : Nat) : QParamPPMAST := .forRangeDown "i" (.lit n) body

def output (p : QParamPPMAST) (h : (allocCircAt (.lit 2) (.lit 10) (.lit 1)
    (.lit 0) (.lit 0) [] p).isSome) : Circ × GExpr × CMap :=
  (allocCircAt (.lit 2) (.lit 10) (.lit 1) (.lit 0) (.lit 0) [] p).get h

theorem all_orders (n : Nat) (p : QParamPPMAST)
    (hp : p = loop n ∨ p = headLoop n ∨ p = downLoop n) :
    ∃ c next cm, allocCircAt (.lit 2) (.lit 10) (.lit 1) (.lit 0) (.lit 0) [] p =
      some (c,next,cm) ∧ (CircuitRecordSSA.writes [] [] c).Nodup ∧
        ∀ r ∈ CircuitRecordSSA.writes [] [] c, r < 10+2*n := by
  have hsome : (allocCircAt (.lit 2) (.lit 10) (.lit 1) (.lit 0) (.lit 0) [] p).isSome := by
    rcases hp with rfl | rfl | rfl <;> rfl
  let result := output p hsome
  have pin : allocCircAt (.lit 2) (.lit 10) (.lit 1) (.lit 0) (.lit 0) [] p =
      some result := (Option.some_get _).symm
  refine ⟨result.1, result.2.1, result.2.2, pin, ?_⟩
  apply AllocatorRecordAdmission.admitted _ _ _ _ _ _ _ [] [] 0 (10+2*n) pin
  · rcases hp with rfl | rfl | rfl <;> rfl
  · rcases hp with rfl | rfl | rfl <;>
      simp [loop, headLoop, downLoop, body, SSAReservation.conditions,
        SSAReservation.destination, SSAReservation.width, recordPitch,
        FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval]
  · rcases hp with rfl | rfl | rfl <;>
      simp [loop, headLoop, downLoop, body, SSAReservation.width,
        SSAReservation.destination, recordPitch, FormalRV.QParam.ExprBounds.upperBound,
        FormalRV.Symbolic.NExpr.freeVars, nexpr_eval]
  · rcases hp with rfl | rfl | rfl <;>
      simp [loop, headLoop, downLoop, body, mWidth, recordPitch,
        FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval, Nat.mul_comm]

def oneRecord : QParamPPMAST := .forRange "i" (.lit 0) (.lit 2) (.measP [] ⟨.lit 0,.m⟩)
def capturedBase : GExpr := .sub (.lit 1) (.var "i")
def captured : Circ × GExpr × CMap :=
  (allocCircAt (.lit 2) (.lit 10) (.lit 1) (.lit 0) capturedBase [] oneRecord).get
    (by decide +kernel)

theorem captured_base_aliases : CircuitRecordSSA.writes [] [] captured.1 = [11,11] := by
  decide +kernel

theorem captured_base_not_ssa : ¬(CircuitRecordSSA.writes [] [] captured.1).Nodup := by
  rw [captured_base_aliases]
  simp

theorem captured_base_rejected :
    AllocatorRecordLayout.check (.add (.lit 10) capturedBase) oneRecord = false := by
  decide +kernel

def colliding : QParamPPMAST := .app (.meas (.lit 0) (.lit 10)) (.prepMagic .yState (.lit 0))
def collision := output colliding (by decide +kernel)

theorem public_private_collision : CircuitRecordSSA.writes [] [] collision.1 = [10,10] := by
  decide +kernel

theorem collision_not_ssa : ¬(CircuitRecordSSA.writes [] [] collision.1).Nodup := by
  rw [public_private_collision]
  simp

#verify_clean all_orders
#verify_clean captured_base_aliases
#verify_clean captured_base_not_ssa
#verify_clean captured_base_rejected
#verify_clean public_private_collision
#verify_clean collision_not_ssa

end FormalRV.Audit.CompilationApproximation_2026_09_05.AllocatorRecordRegression
