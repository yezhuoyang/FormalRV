import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlledComparisonUnitPacket
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulModularContracts

/-! Unit amplification through the actual guarded modular-addition call at multiplication's
symbolic entry. Stronger comparison packets reuse all existing scalar admission proofs. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ShorMultiplicationMasked (parameters)
open ScopedProductionCore

attribute [local irreducible] ShorMultiplicationCondAdd.called
  ShorMultiplicationCompare.called ShorMultiplicationCompare.unitCalled
  ShorMultiplicationSubtract.called ShorMultiplicationCtrlCompare.called
  ShorMultiplicationCtrlCompare.unitCalled copyFlag

noncomputable def unitCompare (dim D R M : Nat) (cmap : ToCirc.CMap) :=
  CitedPacketDraft.replaceBounds (ShorMultiplicationCompare.called dim D R M cmap)
    (ShorMultiplicationCompare.unitCalled dim D R M cmap)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (fun env h ↦ (congrFun (ShorMultiplicationCompare.unit_conditions dim D R M cmap) env).mpr h)

noncomputable def unitCtrlCompare (dim D R M : Nat) (cmap : ToCirc.CMap) :=
  CitedPacketDraft.replaceBounds (ShorMultiplicationCtrlCompare.called dim D R M cmap)
    (ShorMultiplicationCtrlCompare.unitCalled dim D R M cmap)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)
    (fun env h ↦
      (congrFun (ShorMultiplicationCtrlCompare.unit_conditions dim D R M cmap) env).mpr h)

noncomputable def unitWork (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 29 140
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset") workSource workTarget :=
  CitedPacketDraft.seqFourRightSuffix (ShorMultiplicationCondAdd.called dim D R M cmap)
    (unitCompare dim D R M cmap)
    (ShorMultiplicationSubtract.called dim D R M cmap)
    (unitCtrlCompare dim D R M cmap)
    (copyFlag dim D R M cmap)

noncomputable def unitDraft (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 30 141
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset") source target :=
  CitedPacketDraft.ite guard (CitedPacketDraft.ofDraft (empty dim D R M cmap))
    (unitWork dim D R M cmap)

noncomputable def unitCalled (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 31 142
      ⟨.var "site", []⟩ ⟨.var "record", cmap⟩ (.var "offset")
      ShorMultiplication.addSource ShorMultiplication.addTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorModAdd.caller) (pg := ShorModAdd.targetCaller)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (unitDraft dim D R M cmap)
    rfl rfl source_body_pin target_body_pin

theorem unit_work_bounds (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (unitWork dim D R M cmap).bounds env = Bounds.exact := by
  have shape : (unitWork dim D R M cmap).bounds env =
      ((ShorMultiplicationCondAdd.called dim D R M cmap).bounds env).seq
        (((ShorMultiplicationCompare.unitCalled dim D R M cmap).bounds env).seq
          (((ShorMultiplicationSubtract.called dim D R M cmap).bounds env).seq
            (((ShorMultiplicationCtrlCompare.unitCalled dim D R M cmap).bounds env).seq
              ((copyFlag dim D R M cmap).bounds env)))) := by qppm_kernel_rfl
  rw [shape, ShorMultiplicationCondAdd.called_bounds_exact, ShorMultiplicationCompare.unit_bounds,
    ShorMultiplicationSubtract.unit_bounds, ShorMultiplicationCtrlCompare.unit_bounds,
    copy_bounds_exact, Bounds.exact_seq, Bounds.exact_seq, Bounds.exact_seq, Bounds.exact_seq]

theorem unit_bounds (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (unitCalled dim D R M cmap).bounds env = Bounds.exact := by
  have shape : (unitCalled dim D R M cmap).bounds env =
      (if guard.eval env [] then Bounds.exact else (unitWork dim D R M cmap).bounds env) := by
    qppm_kernel_rfl
  rw [shape, unit_work_bounds]
  split <;> rfl

theorem unit_conditions_eq (dim D R M : Nat) (cmap : ToCirc.CMap) :
    (unitCalled dim D R M cmap).conditions = (called dim D R M cmap).conditions := by
  qppm_kernel_rfl

theorem unit_metadata (dim D R M : Nat) (cmap : ToCirc.CMap) :
    (unitCalled dim D R M cmap).after = (called dim D R M cmap).after ∧
    (unitCalled dim D R M cmap).records = (called dim D R M cmap).records ∧
    (unitCalled dim D R M cmap).lo = (called dim D R M cmap).lo ∧
    (unitCalled dim D R M cmap).hi = (called dim D R M cmap).hi := by
  exact ⟨by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl, by qppm_kernel_rfl⟩

theorem unit_conditions (dim D R M bits N a control scratch w offset site record : Nat)
    (cmap : ToCirc.CMap) (hw : w < bits) (hdata : offset + 3 * bits + 3 ≤ D)
    (hc : offset + control < D) (hs : offset + scratch < D)
    (hcontrol : control < 2 ∨ 3 * bits + 2 < control)
    (hscratch : scratch < 2 ∨ 2 * bits + 2 < scratch)
    (hcs : control ≠ scratch) (hfc : control ≠ 1)
    (hanc : D + site + 956 * bits + 63 ≤ R)
    (hrec : R + record + 2868 * bits + 189 ≤ M) (hfit : M < dim) :
    (unitCalled dim D R M cmap).conditions
      (parameters bits N a control scratch w offset site record) := by
  rw [unit_conditions_eq]
  exact conditions dim D R M bits N a control scratch w offset site record cmap
    hw hdata hc hs hcontrol hscratch hcs hfc hanc hrec hfit

/-- This actual modular-addition prefix leaves every field of a following budget unchanged. -/
theorem unit_prefix_bounds (dim D R M : Nat) (cmap : ToCirc.CMap) (src : Circ)
    (target : QParamPPMAST)
    (suffix : CitedPacketDraft.Draft (context dim D R M) 31 142
      (unitCalled dim D R M cmap).after (unitCalled dim D R M cmap).records
      (.var "offset") src target) (env : VarEnv) :
    (CitedPacketDraft.seq (unitCalled dim D R M cmap) suffix).bounds env = suffix.bounds env :=
  CitedPacketDraft.seq_exact_prefix_bounds _ _ env (unit_bounds dim D R M cmap env)

#verify_clean unitCompare
#verify_clean unitCtrlCompare
#verify_clean unitWork
#verify_clean unitDraft
#verify_clean unitCalled
#verify_clean unit_work_bounds
#verify_clean unit_bounds
#verify_clean unit_conditions_eq
#verify_clean unit_metadata
#verify_clean unit_conditions
#verify_clean unit_prefix_bounds

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationModular
