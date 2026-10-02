import FormalRV.QParamSpecPPM.SymbolicAccess
import FormalRV.QParamSpecPPM.KernelSyntax
import FormalRV.QParamSpecPPM.ClosedProductionConditions

/-! Negative controls for cached kernel equality and symbolic definite assignment. An access
proof alone deliberately does not certify write uniqueness or physical capacity. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedCertificateRegression

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM

theorem open_equality (n : Nat) : (some (.lit n : GExpr)).isSome = true := by qppm_kernel_rfl

theorem false_equality_rejected (n : Nat) : True := by
  fail_if_success have : n+1 = n := by qppm_kernel_rfl
  trivial

theorem kernel_split : ∀ n : Nat, n = n ∧ True := by
  qppm_split_closed
  rfl

theorem false_split_rejected : True := by
  fail_if_success have : ∀ n : Nat, n+1 = n := by qppm_split_closed; omega
  trivial

def m0 : CSite := ⟨.lit 0, .m⟩
def m1 : CSite := ⟨.lit 1, .m⟩
def frame : QParamPPMAST := .frameP [⟨.lit 0, .x, .q⟩]

theorem repeated_read : SymbolicAccess.check
    (.app (.measP [] m0) (.app (.cond m0 frame) (.cond m0 frame))) = true := by decide

theorem skipped_write : SymbolicAccess.check
    (.app (.measP [] m0) (.app (.cond m0 (.measP [] m1)) (.cond m1 frame))) = false := by decide

theorem wrong_namespace : SymbolicAccess.check
    (.app (.meas (.lit 0) (.lit 0)) (.cond m0 frame)) = false := by decide

def localLoop : QParamPPMAST := .forRange "j" (.lit 0) (.var "N")
  (.app (.measP [] ⟨.var "j", .m⟩) (.cond ⟨.var "j", .m⟩ frame))

theorem symbolic_loop : SymbolicAccess.check localLoop = true := by decide

theorem symbolic_loop_safe (env : VarEnv) (ae : ArrEnv) (choose : List Nat → Bool) :
    AccessSummary.Safe [] (AccessSummary.trace choose env ae localLoop) :=
  (SymbolicAccess.check_sound symbolic_loop env ae).read_before_write choose

def duplicateWrite : QParamPPMAST := .app (.measP [] m0) (.measP [] m0)

theorem access_is_not_ssa : SymbolicAccess.check duplicateWrite = true ∧
    ¬ SSAReservation.Verified duplicateWrite [] [] := by
  constructor
  · decide
  · intro h
    have hm := h.2 SSAReservation.Register.m
    norm_num [duplicateWrite, SSAReservation.conditions, SSAReservation.width,
      SSAReservation.destination, m0, nexpr_eval] at hm

#verify_clean open_equality
#verify_clean false_equality_rejected
#verify_clean kernel_split
#verify_clean false_split_rejected
#verify_clean repeated_read
#verify_clean skipped_write
#verify_clean wrong_namespace
#verify_clean symbolic_loop
#verify_clean symbolic_loop_safe
#verify_clean access_is_not_ssa

end FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedCertificateRegression
