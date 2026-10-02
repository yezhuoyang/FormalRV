import FormalRV.QParamSpecPPM.SourceWriteSupport

/-! Regression checks for source-side retained-record admission. Inputs may be read many
times. Quantum wires above an input record are valid, but a write to that record is rejected.
Placement moves data operands and leaves explicit public record destinations unchanged. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.SourceSupportRegression

open FormalRV.Shor.Program.GateLang FormalRV.QParamSpecPPM
open SourceWriteSupport

def guarded : Circ := .cif (.lit 0) (.H (.add (.var "i") (.lit 1)))

theorem loop_support (gs : GadgetEnv) (dim n : Nat) (ae : ArrEnv) :
    Supported gs 3 ae dim [] 0 (.forRange "i" (.lit 0) (.lit n) guarded) (0 < ·) := by
  apply Supported.forRange
  intro k hk
  apply Supported.cif
  apply h
  simp [nexpr_eval]

theorem descending_support (gs : GadgetEnv) (dim n : Nat) (ae : ArrEnv) :
    Supported gs 3 ae dim [] 0 (.forRangeDown "i" (.lit n) guarded) (0 < ·) := by
  apply Supported.forRangeDown
  intro k hk
  apply Supported.cif
  apply h
  simp [nexpr_eval]

theorem repeated_input_reads (gs : GadgetEnv) (dim n : Nat) (ae : ArrEnv) :
    ClassicalRead.ReadOnly 0 (ScopedProductionCore.sourceCommand gs 3 ae dim [] 0
      (.forRange "i" (.lit 0) (.lit n) guarded)) :=
  (loop_support gs dim n ae).readOnly 0 (by omega)

theorem write_rejected (gs : GadgetEnv) (sf dim : Nat) (ae : ArrEnv) :
    ¬Supported gs (sf+1) ae dim [] 0 (.cif (.lit 0) (.X (.lit 0))) (0 < ·) := by
  intro hs
  have hro := hs.readOnly 0 (by omega)
  cases sf with
  | zero =>
    simp [ScopedProductionCore.sourceCommand, FormalRV.QParam.elabAt, Circ.instantiate,
      Circ.toBaseCom, nexpr_eval, ClassicalRead.ReadOnly,
      FormalRV.Framework.BaseUCom.X, FormalRV.Framework.BaseUCom.is_fresh] at hro
  | succ sf =>
    simp [ScopedProductionCore.sourceCommand, FormalRV.QParam.elabAt, Circ.instantiate,
      Circ.toBaseCom, nexpr_eval, ClassicalRead.ReadOnly,
      FormalRV.Framework.BaseUCom.X, FormalRV.Framework.BaseUCom.is_fresh] at hro

def measureGadget : GadgetDef :=
  { name := "record", params := [], body := .measure (.lit 2) (.lit 0) }

theorem placed_record (dim : Nat) (ae : ArrEnv) :
    Supported [measureGadget] 2 ae dim [] 0
      (.call "record" [] (MapExpr.shift (.lit 7))) (· = 0) := by
  apply Supported.call_placed "record" [] measureGadget (MapExpr.shift (.lit 7))
    (.measure (.add (.lit 7) (.lit 2)) (.lit 0)) rfl rfl rfl rfl rfl
  exact measure _ _ rfl

theorem record_is_not_shifted (dim : Nat) (ae : ArrEnv) :
    ClassicalRead.ReadOnly 7 (ScopedProductionCore.sourceCommand [measureGadget] 2 ae dim [] 0
      (.call "record" [] (MapExpr.shift (.lit 7)))) :=
  (placed_record dim ae).readOnly 7 (by omega)

#verify_clean loop_support
#verify_clean descending_support
#verify_clean repeated_input_reads
#verify_clean write_rejected
#verify_clean placed_record
#verify_clean record_is_not_shifted

end FormalRV.Audit.CompilationApproximation_2026_09_05.SourceSupportRegression
