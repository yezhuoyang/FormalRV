import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorPreparationUnitBounds
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorCarryUnitBounds
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorMultiplicationCondAddContracts

/-! Complete quantitative summaries for the actual multiplication adder and conditional
adder. These compose the established retained packets and keep their admission proofs. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedProductionCore

namespace ShorMultiplicationAdder

theorem majority_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (majority dim D R M cmap).bounds env = Bounds.exact := by
  simp only [majority, CitedCallDraft.callWithEntryBodies_bounds,
    ShorMultiplicationCarry.ascending_bounds_exact]

theorem unmajority_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (unmajority dim D R M cmap).bounds env = Bounds.exact := by
  simp only [unmajority, CitedCallDraft.ofBackward_bounds,
    CitedBackwardDraft.callWithEntryBodies_bounds,
    ShorMultiplicationCarry.descending_bounds_exact]

theorem bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (draft dim D R M cmap).bounds env = Bounds.exact := by
  simp only [draft, CitedCallDraft.callWithEntryBodies_bounds, CitedCallDraft.seq,
    majority_bounds_exact, unmajority_bounds_exact, Bounds.exact_seq]

#verify_clean majority_bounds_exact
#verify_clean unmajority_bounds_exact
#verify_clean bounds_exact

end ShorMultiplicationAdder

namespace ShorMultiplicationCondAdd

theorem prepFirst_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (prepFirst dim D R M cmap).bounds env = Bounds.exact := by
  simp only [prepFirst, ShorMultiplicationMasked.draft, ShorMaskedInstance.called_bounds_exact]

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

theorem bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (draft dim D R M cmap).bounds env = Bounds.exact := by
  simp only [draft, CitedPacketDraft.seq, CitedPacketDraft.ofDraft,
    prepFirst_bounds_exact, middle_bounds_exact, prepLast_bounds_exact, Bounds.exact_seq]

theorem called_bounds_exact (dim D R M : Nat) (cmap : ToCirc.CMap) (env : VarEnv) :
    (called dim D R M cmap).bounds env = Bounds.exact := bounds_exact dim D R M cmap env

#verify_clean prepFirst_bounds_exact
#verify_clean majority_bounds_exact
#verify_clean unmajority_bounds_exact
#verify_clean middle_bounds_exact
#verify_clean prepLast_bounds_exact
#verify_clean bounds_exact
#verify_clean called_bounds_exact

end ShorMultiplicationCondAdd

end FormalRV.Audit.CompilationApproximation_2026_09_05
