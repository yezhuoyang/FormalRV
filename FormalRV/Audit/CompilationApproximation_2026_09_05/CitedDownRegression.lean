import FormalRV.QParamSpecPPM.CitedBackwardPacket
import FormalRV.QParamSpecPPM.CitedAllocationSummary
import FormalRV.QParamSpecPPM.RetainedFramePacket
import FormalRV.QParamSpecPPM.KernelSyntax

/-! Descending retained calls use the real reverse execution order and the actual compiler.
The symbolic trip bound admits each frame; no algorithm-specific specification is assumed. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedDownRegression

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.QParamSpecPPM.CitedBackwardPacket

def sg : GadgetDef := ⟨"x", ["wire"], .X (.var "wire"), ""⟩
def pg : PPMGadget := ⟨"x", ["wire"], .frameP [⟨.var "wire", .x, .q⟩]⟩
def cfg : Placement := ⟨.lit 5, .lit 6, .lit 7, .lit 0⟩
def s0 : Scope := ⟨.lit 0, []⟩
def r0 : Cursor := ⟨.lit 0, []⟩
def src : Circ := .call "x" [.var "i"] MapExpr.idM
def target : QParamPPMAST := .call "x" [.var "i"] MapExpr.idM

def summary : CitedScopeSummary.Summary [pg] 2 s0 target :=
  CitedScopeSummary.Summary.call (pg := pg) rfl rfl
    (CitedScopeSummary.Summary.local (out := .frameP [⟨.var "i", .x, .q⟩])
      (after := s0) rfl rfl)

def layout (n : Nat) : DownLayout [pg] 2 cfg s0 r0 "i" (.lit n) target :=
  CitedAllocationSummary.downLayout summary (.lit 0) rfl rfl summary rfl
    ⟨ToCirc.frameCirc cfg.ancBase cfg.dataOff [⟨.var "i", .x, .q⟩],
      ⟨.add (.lit 0) (.mul (.var "i") (.lit 0)), []⟩, rfl⟩

noncomputable def command (k : Nat) : BaseCom 8 := Com.embedU (BaseUCom.X k)
noncomputable def bound (k : Nat) : ScopedProductionCore.Bounds :=
  ⟨0, ExactChannelBounds.factor (command k), ExactChannelBounds.factor (command k), 1⟩

theorem child (n k : Nat) (hk : k < 5) :
    Packet [sg] [pg] 2 2 cfg (layout n).inside (layout n).bodyScope
      (layout n).recordInside (layout n).bodyAfter [] 8 [("i", k)] 0 5 6 7 6 6
      src target (command k) (command k) id (bound k) := by
  apply Packet.call (g := sg) (pg := pg) rfl rfl rfl rfl rfl rfl rfl (by decide)
  apply Packet.of_exact_id (zero := rfl) (hD := by decide) (hR := le_refl 6)
  apply CitedCallPacket.Packet.of_scoped (out := .frameP [⟨.var "i", .x, .q⟩]) rfl rfl
  simpa [RetainedFramePacket.Recipe.source, RetainedFramePacket.Recipe.target,
    RetainedFramePacket.Recipe.command, cfg, nexpr_eval, command, bound] using
    RetainedFramePacket.packet (.x (.var "i")) [sg] 1 cfg (layout n).recordInside
      [] 8 [("i", k)] 5 7 6 (by decide)
      (by simpa [RetainedFramePacket.Recipe.within, cfg, nexpr_eval] using hk)
      (by decide) (by decide) (by decide)

theorem descending (n : Nat) (hn : n ≤ 5) :
    Packet [sg] [pg] 3 3 cfg s0 (layout n).after r0 (layout n).recordAfter [] 8 []
      0 5 6 7 6 (6 + 0 * n) (.forRangeDown "i" (.lit n) src)
      (.forRangeDown "i" (.lit n) target)
      ((List.range n).reverse.foldl (fun C k ↦ Com.useq C (command k)) Com.cskip)
      ((List.range n).reverse.foldl (fun C k ↦ Com.useq C (command k)) Com.cskip)
      (Junk.junkFoldL (fun _ ↦ id) (List.range n).reverse id)
      (ScopedProductionCore.Bounds.down bound n) := by
  apply Packet.forRangeDown (layout n) command command (fun _ ↦ id) bound
    (by decide) (le_refl 6) (by simp) (by decide)
  intro k hk
  simpa only [Nat.zero_mul, Nat.add_zero] using child n k (by exact lt_of_lt_of_le hk hn)

noncomputable def compiled (n : Nat) :
    CitedCompile.At Synthesis.truncate (.forRangeDown "i" (.lit n) src) :=
  (CitedCompile.compile Synthesis.truncate (.forRangeDown "i" (.lit n) src)).get
    (by qppm_kernel_rfl)

theorem compiler_correct (n : Nat) (hn : n ≤ 5) :
    ∃ actual : BaseCom 8,
      ScopedInterpretation.denote Synthesis.truncate [pg] 3 [] 8
        (.lit 5) (.lit 6) (.lit 7) [] (compiled n).raw = some actual ∧
      Junk.ApproxLowersUpToJunkOn (RegionComposition.pool 7 6 (6 + 0 * n)) actual
        ((List.range n).reverse.foldl (fun C k ↦ Com.useq C (command k)) Com.cskip)
        (Junk.junkFoldL (fun _ ↦ id) (List.range n).reverse id)
        (ScopedProductionCore.Bounds.down bound n).error :=
  ((descending n hn).correct (compiled n) rfl).2.2

theorem exact_error (n : Nat) : (ScopedProductionCore.Bounds.down bound n).error = 0 :=
  ScopedProductionCore.Bounds.down_error_zero bound n (fun _ ↦ rfl)

theorem zero_trip_missing_refused (fuel : Nat) (C : BaseCom 8) :
    ¬ Denotes [] [] 8 fuel (.lit 5) (.lit 6) (.lit 7) []
      (.forRangeDown "i" (.lit 0) (.call "missing" [] MapExpr.idM)) C := by
  rintro ⟨s, r, h⟩
  obtain ⟨out, hs, _⟩ := h.sound
  cases fuel with
  | zero => simp [ScopedCalls.inlineAt] at hs
  | succ fuel => cases fuel <;> simp [ScopedCalls.inlineAt] at hs

#verify_clean child
#verify_clean descending
#verify_clean compiled
#verify_clean compiler_correct
#verify_clean exact_error
#verify_clean zero_trip_missing_refused

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedDownRegression
