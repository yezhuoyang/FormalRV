import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorComparisonUnitPacket
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtractContracts

/-! Complete unit bounds for the existing multiplication subtraction packet, including
both preparations and both retained call levels. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore

attribute [local irreducible] prior prepFirst majority unmajority middle prepLast

theorem prepFirst_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (prepFirst dim D R M cmap).bounds env = Bounds.exact := by
  simp only [prepFirst, CitedPacketDraft.atEntry_bounds, ShorMaskedInstance.called_bounds_exact]

theorem majority_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (majority dim D R M cmap).bounds env = Bounds.exact := by
  simp only [majority, CitedCallDraft.callWithEntryBodies_bounds,
    ShorMultiplicationCarry.ascending_bounds_exact]

theorem unmajority_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (unmajority dim D R M cmap).bounds env = Bounds.exact := by
  simp only [unmajority, CitedCallDraft.ofBackward_bounds,
    CitedBackwardDraft.callWithEntryBodies_bounds,
    ShorMultiplicationCarry.descending_bounds_exact]

theorem middle_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (middle dim D R M cmap).bounds env = Bounds.exact := by
  simp only [middle, CitedCallDraft.callWithEntryBodies_bounds, CitedCallDraft.seq,
    majority_bounds_exact, unmajority_bounds_exact, Bounds.exact_seq]

theorem prepLast_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (prepLast dim D R M cmap).bounds env = Bounds.exact := by
  simp only [prepLast, CitedPacketDraft.atEntry_bounds, ShorMaskedInstance.called_bounds_exact]

theorem unit_bounds (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (called dim D R M cmap).bounds env = Bounds.exact := by
  have shape : (called dim D R M cmap).bounds env =
      ((prepFirst dim D R M cmap).bounds env).seq
        (((middle dim D R M cmap).bounds env).seq
          ((prepLast dim D R M cmap).bounds env)) := by qppm_kernel_rfl
  rw [shape, prepFirst_bounds_exact, middle_bounds_exact, prepLast_bounds_exact,
    Bounds.exact_seq, Bounds.exact_seq]

#verify_clean prepFirst_bounds_exact
#verify_clean majority_bounds_exact
#verify_clean unmajority_bounds_exact
#verify_clean middle_bounds_exact
#verify_clean prepLast_bounds_exact
#verify_clean unit_bounds

end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationSubtract
