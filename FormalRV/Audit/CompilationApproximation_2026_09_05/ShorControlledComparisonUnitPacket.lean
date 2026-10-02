import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorSubtractionUnitBounds
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMulCtrlCompareContracts
import FormalRV.QParamSpecPPM.CitedContractiveForward
import FormalRV.QParamSpecPPM.CitedPacketReplacement

/-! Unit bounds for the actual multiplication controlled comparison, retaining its original
admission and allocation interface. The CCX copy uses the proved primitive-run packet. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ShorLocalCallees (context)
open ScopedProductionCore

attribute [local irreducible] prepFirst majority copyFlag inverse prepLast

noncomputable def unitCopyNative (dim D R M : Nat) (cmap : ToCirc.CMap) :=
  CitedContractiveForward.runAt (context dim D R M) 21 131
    (majority dim D R M cmap).after (copyFlag dim D R M cmap).after
    (majority dim D R M cmap).records (.var "offset") (majority dim D R M cmap).after.next
    copySource copyTarget (by qppm_kernel_rfl) (by qppm_kernel_rfl)

noncomputable def unitCopy (dim D R M : Nat) (cmap : ToCirc.CMap) :=
  CitedPacketDraft.replaceBounds (CitedPacketDraft.ofDraft (copyFlag dim D R M cmap))
    (unitCopyNative dim D R M cmap) rfl (by qppm_kernel_rfl)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by
      intro env h
      have same : (copyFlag dim D R M cmap).conditions env =
          (unitCopyNative dim D R M cmap).conditions env := by qppm_kernel_rfl
      exact same.mp h)

noncomputable def unitDraft (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 24 135
      (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
      source target :=
  CitedPacketDraft.seq (prepFirst dim D R M cmap)
    (CitedPacketDraft.seq (CitedPacketDraft.ofDraft (majority dim D R M cmap))
      (CitedPacketDraft.seqRightLeft (unitCopy dim D R M cmap)
        (CitedPacketDraft.ofDraft (inverse dim D R M cmap)) (prepLast dim D R M cmap)))

noncomputable def unitCalled (dim D R M : Nat) (cmap : ToCirc.CMap) :
    CitedPacketDraft.Draft (context dim D R M) 25 136
      (prior dim D R M cmap).after (prior dim D R M cmap).records (.var "offset")
      parentSource parentTarget :=
  CitedPacketDraft.callWithEntryBodies (g := ShorModCtrlCompare.gadget)
    (pg := ShorModCtrlCompare.targetGadget)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (unitDraft dim D R M cmap)
    (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl) (by qppm_kernel_rfl)

theorem prepFirst_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (prepFirst dim D R M cmap).bounds env = Bounds.exact := by
  simp only [prepFirst, CitedPacketDraft.atEntry_bounds, ShorMaskedInstance.called_bounds_exact]

theorem majority_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (majority dim D R M cmap).bounds env = Bounds.exact := by
  simp only [majority, CitedCallDraft.callWithEntryBodies_bounds,
    ShorMultiplicationCarry.ascending_bounds_exact]

theorem inverse_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (inverse dim D R M cmap).bounds env = Bounds.exact := by
  simp only [inverse, CitedCallDraft.ofBackward_bounds,
    CitedBackwardDraft.callWithEntryBodies_bounds,
    ShorMultiplicationCarry.descending_bounds_exact]

theorem prepLast_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (prepLast dim D R M cmap).bounds env = Bounds.exact := by
  simp only [prepLast, CitedPacketDraft.atEntry_bounds, ShorMaskedInstance.called_bounds_exact]

theorem unit_bounds (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (unitCalled dim D R M cmap).bounds env = Bounds.exact := by
  change ((prepFirst dim D R M cmap).bounds env).seq
    (((majority dim D R M cmap).bounds env).seq
      (Bounds.exact.seq (((inverse dim D R M cmap).bounds env).seq
        ((prepLast dim D R M cmap).bounds env)))) = Bounds.exact
  rw [prepFirst_bounds_exact, majority_bounds_exact, inverse_bounds_exact,
    prepLast_bounds_exact, Bounds.exact_seq, Bounds.exact_seq, Bounds.exact_seq,
    Bounds.exact_seq]

theorem unit_conditions (dim D R M : Nat) (cmap : ToCirc.CMap) :
    (unitCalled dim D R M cmap).conditions = (called dim D R M cmap).conditions := by
  qppm_kernel_rfl

#verify_clean unitCopyNative
#verify_clean unitCopy
#verify_clean unitDraft
#verify_clean unitCalled
#verify_clean prepFirst_bounds_exact
#verify_clean majority_bounds_exact
#verify_clean inverse_bounds_exact
#verify_clean prepLast_bounds_exact
#verify_clean unit_bounds
#verify_clean unit_conditions

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCtrlCompare
