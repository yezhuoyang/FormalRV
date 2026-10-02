import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstanceCall

/-! Numeric admission for symbolic masked-preparation cells at live caller entries. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstance

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)

def targetWire (op : Operands) : GExpr :=
  .add (.add op.base (.mul (.lit 2) (.var "b"))) (.lit 2)

theorem preparation_count (op : Operands) :
    ScopedRunAllocation.preparationCount (ScopedCheckedRun.merged (cell op)) = 21 := by
  rw [merged_cell]
  qppm_kernel_rfl

theorem run_conditions (cap : Capacity) (op : Operands) (dim D R M : Nat)
    (off site record : GExpr) (env : VarEnv) (hf : 1 ≤ cap.sf)
    (hc : off.eval env [] + op.control.eval env [] < D)
    (hm : off.eval env [] + op.mask.eval env [] < D)
    (ht : off.eval env [] + (targetWire op).eval env [] < D)
    (hcm : op.control.eval env [] ≠ op.mask.eval env [])
    (hct : op.control.eval env [] ≠ (targetWire op).eval env [])
    (hmt : op.mask.eval env [] ≠ (targetWire op).eval env [])
    (hanc : D + site.eval env [] + 21 ≤ R)
    (hrec : R + record.eval env [] + 63 ≤ M) (hfit : M < dim) :
    (run cap op dim D R M off site record).conditions env := by
  change (ProductionDraft.run (context dim D R M) cap.sf ⟨record, cap.cmap⟩ off site
      (cell op)).conditions env ∧
    D + site.eval env [] +
      ScopedRunAllocation.preparationCount (ScopedCheckedRun.merged (cell op)) ≤ R ∧
    R ≤ R + record.eval env []
  refine ⟨?_, ?_, by omega⟩
  · dsimp only [ProductionDraft.run]
    rw [preparation_count]
    refine ⟨hf, ?_, ?_, ?_, ?_, ?_, rfl, hfit⟩
    · change decide (off.eval env [] + op.control.eval env [] < D ∧
        off.eval env [] + op.mask.eval env [] < D ∧
        off.eval env [] + (targetWire op).eval env [] < D ∧
        op.control.eval env [] ≠ op.mask.eval env [] ∧
        op.control.eval env [] ≠ (targetWire op).eval env [] ∧
        op.mask.eval env [] ≠ (targetWire op).eval env []) = true
      exact decide_eq_true ⟨hc, hm, ht, hcm, hct, hmt⟩
    · exact backend_check op
    · change D ≤ D + site.eval env []
      omega
    · change D + site.eval env [] + 21 ≤ R + record.eval env []
      omega
    · exact hrec
  · simpa only [preparation_count] using hanc

#verify_clean preparation_count
#verify_clean run_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMaskedInstance
