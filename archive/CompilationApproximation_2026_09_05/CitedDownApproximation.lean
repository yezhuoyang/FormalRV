import FormalRV.QParamSpecPPM.CitedBackwardPacket
import FormalRV.QParamSpecPPM.CitedAllocationSummary
import FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallApproximation

/-! A descending retained-call loop with a positive compiler error and actual library pins.
Unit amplification is proved by the local truncation theorem, so the total is the finite sum. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedDownApproximation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.QParamSpecPPM.CitedBackwardPacket
open CitedCallApproximation (phase sourceGs rawGs targetPhase targetGs library_resolved cfg)

def s0 : Scope := ⟨.lit 0, []⟩
def r0 : Cursor := ⟨.lit 0, []⟩
def src : Circ := .call "phase" [.lit 1, .var "i"] MapExpr.idM
def target : QParamPPMAST := .call "phase" [.lit 1, .var "i"] MapExpr.idM

def summary : CitedScopeSummary.Summary targetGs 2 s0 target :=
  CitedScopeSummary.Summary.call (pg := targetPhase) rfl rfl
    (CitedScopeSummary.Summary.local (out := .nop) (after := s0) rfl rfl)

def layout (n : Nat) : DownLayout targetGs 2 cfg s0 r0 "i" (.lit n) target :=
  CitedAllocationSummary.downLayout summary (.lit 0) rfl rfl summary rfl
    ⟨.skip, ⟨.add (.lit 0) (.mul (.var "i") (.lit 0)), []⟩, rfl⟩

noncomputable def bound (k : Nat) : ScopedProductionCore.Bounds :=
  ⟨RzTruncationPacket.error k, 1, 1, 1⟩

theorem child (n k : Nat) :
    Packet sourceGs targetGs 2 2 cfg (layout n).inside (layout n).bodyScope
      (layout n).recordInside (layout n).bodyAfter [] 4 [("i", k)] 0 2 2 3 2 2
      src target Com.cskip (RzTruncationPacket.sourceCommand 4 1 k) id (bound k) := by
  apply Packet.call (g := phase) (pg := targetPhase) rfl rfl rfl rfl rfl rfl rfl (by decide)
  exact truncatedRz sourceGs targetGs 0 0 cfg (layout n).inside (layout n).recordInside
    [] 4 [("i", k)] 2 2 3 2 (.lit 1) (.var "i")
    (by norm_num [cfg, nexpr_eval]) (le_refl 2) (le_refl 2) (by decide) (by decide)

theorem descending (n : Nat) :
    Packet sourceGs targetGs 3 3 cfg s0 (layout n).after r0 (layout n).recordAfter [] 4 []
      0 2 2 3 2 (2 + 0 * n) (.forRangeDown "i" (.lit n) src)
      (.forRangeDown "i" (.lit n) target)
      ((List.range n).reverse.foldl (fun C _ ↦ Com.useq C Com.cskip) Com.cskip)
      ((List.range n).reverse.foldl
        (fun C k ↦ Com.useq C (RzTruncationPacket.sourceCommand 4 1 k)) Com.cskip)
      (Junk.junkFoldL (fun _ ↦ id) (List.range n).reverse id)
      (ScopedProductionCore.Bounds.down bound n) := by
  apply Packet.forRangeDown (layout n) (fun _ ↦ Com.cskip)
    (RzTruncationPacket.sourceCommand 4 1) (fun _ ↦ id) bound
    (le_refl 2) (le_refl 2) (by simp) (by decide)
  intro k hk
  simpa only [Nat.zero_mul, Nat.add_zero] using child n k

noncomputable def compiled (n : Nat) :
    CitedCompile.At Synthesis.truncate (.forRangeDown "i" (.lit n) src) :=
  (CitedCompile.compile Synthesis.truncate (.forRangeDown "i" (.lit n) src)).get
    (by qppm_kernel_rfl)

theorem error_sum (n : Nat) : (ScopedProductionCore.Bounds.down bound n).error =
    ((List.range n).map RzTruncationPacket.error).sum := by
  rw [show bound = (fun k ↦ ⟨RzTruncationPacket.error k, 1, 1, 1⟩) from rfl,
    ScopedProductionCore.Bounds.down_unit]

theorem one_error_positive : 0 < (ScopedProductionCore.Bounds.down bound 1).error := by
  simpa [error_sum] using RzTruncationPacket.error_pos 0

theorem compiler_correct (n : Nat) : ∃ actual : BaseCom 4,
    ScopedInterpretation.denote Synthesis.truncate rawGs 3 [] 4
      (.lit 2) (.lit 2) (.lit 3) [] (compiled n).raw = some actual ∧
    Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 3 2 (2 + 0 * n)) actual
      ((List.range n).reverse.foldl
        (fun C k ↦ Com.useq C (RzTruncationPacket.sourceCommand 4 1 k)) Com.cskip)
      (Junk.junkFoldL (fun _ ↦ id) (List.range n).reverse id)
      ((List.range n).map RzTruncationPacket.error).sum := by
  rw [← error_sum]
  exact ((descending n).correct (compiled n) library_resolved).2.2

#verify_clean child
#verify_clean descending
#verify_clean compiled
#verify_clean error_sum
#verify_clean one_error_positive
#verify_clean compiler_correct

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedDownApproximation
