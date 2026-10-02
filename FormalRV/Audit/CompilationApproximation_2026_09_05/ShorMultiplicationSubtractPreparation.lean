import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCompareContracts

/-! Masked subtraction preparation at the actual multiplication comparison exit. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def operands : ShorMaskedInstance.Operands :=
  ⟨.var "bits", .lit 2, ShorModSubtract.complement, .lit 1, .var "__cw", .var "__anc"⟩

theorem operand_hygiene : ShorMaskedInstance.Hygiene operands := by
  simp [ShorMaskedInstance.Hygiene, ShorMaskedInstance.args, operands,
    ShorModSubtract.complement, FormalRV.Symbolic.NExpr.freeVars]

def prepArgs : List GExpr := ShorMaskedInstance.args operands

def prepSource : Circ := .call "!ctl!prepMasked" prepArgs MapExpr.idM
def prepTarget : QParamPPMAST := .call "!ctl!prepMasked" prepArgs MapExpr.idM

noncomputable def prior (dim D R M : Nat) (cmap : ToCirc.CMap) :=
  ShorMultiplicationCompare.called dim D R M cmap

def prepCapacity (cmap : ToCirc.CMap) : ShorMaskedInstance.Capacity where
  sf := 20
  tf := 130
  cmap := cmap
  runScope := by intro op site; qppm_kernel_rfl
  skipScope := by intro site; qppm_kernel_rfl

noncomputable def prepFirst (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 23 133
      (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
      prepSource prepTarget :=
  CitedPacketDraft.atEntry
    (ShorMaskedInstance.called (prepCapacity (prior dim D R M cmap).records.cmap)
      operands dim D R M (.var "offset")
      (prior dim D R M cmap).after.next (prior dim D R M cmap).records.base
      (by qppm_kernel_rfl) operand_hygiene
      (by exact of_decide_eq_true (by qppm_kernel_rfl)))
    (by qppm_kernel_rfl) (by qppm_kernel_rfl)

#verify_clean operand_hygiene
#verify_clean prior
#verify_clean prepCapacity
#verify_clean prepFirst

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract
