import FormalRV.QParamSpecPPM.ScopedPackets.ScopedCheckedRunIntervals
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedStructuralCall
import FormalRV.QParamSpecPPM.ScopedPackets.RzTruncationPacket

/-!
# Shared building blocks for structural production

This module gives the shared building blocks for syntax-indexed structural production. Source commands
are read from the elaborator (`sourceCommand`), and successful local certificates prove that this read
succeeds (`source_eq`). The four scalar summaries in `Bounds` (`Bounds.exact`, `Bounds.seq`,
`Bounds.loop`) stay explicit, so enclosing structure can compute its budget; `Produced`, `run` and `skip`
are the basic packets. No client supplies a target channel equation, child packet or resource-map proof.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedProductionCore

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParam
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged target command junk runFactor)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.ScopedRunIntervals
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateRegionComposition

structure Bounds where
  error : ℝ
  targetAmp : ℝ
  idealAmp : ℝ
  junkAmp : ℝ

def Bounds.exact : Bounds := ⟨0, 1, 1, 1⟩

def Bounds.seq (a b : Bounds) : Bounds :=
  ⟨b.idealAmp * a.error + b.error * a.targetAmp,
    b.targetAmp * a.targetAmp, b.idealAmp * a.idealAmp, b.junkAmp * a.junkAmp⟩

def Bounds.loop (b : Nat → Bounds) (n : Nat) : Bounds :=
  ⟨errorFoldL (fun k ↦ (b k).error) (fun k ↦ (b k).idealAmp)
      (fun k ↦ (b k).targetAmp) (List.range n) 0 1,
    ampFoldL (fun k ↦ (b k).targetAmp) (List.range n) 1,
    ampFoldL (fun k ↦ (b k).idealAmp) (List.range n) 1,
    ampFoldL (fun k ↦ (b k).junkAmp) (List.range n) 1⟩

noncomputable def sourceCommand (gs : GadgetEnv) (sf : Nat) (ae : ArrEnv) (dim : Nat)
    (env : VarEnv) (off : Nat) (c : Circ) : BaseCom dim :=
  ((elabAt gs ae sf env c).toBaseCom ae dim env off).getD Com.cskip

theorem source_eq {gs : GadgetEnv} {sf : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {off : Nat} {c : Circ} {C : BaseCom dim}
    (h : SourceExecution.At gs sf ae dim env off c C) :
    sourceCommand gs sf ae dim env off c = C := by
  unfold sourceCommand
  rw [h env]
  rfl

noncomputable def runBounds (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (base : GExpr) (c : Circ) : Bounds :=
  ⟨0, ExactChannelBounds.factor (command cfg st env ae dim base c),
    runFactor cfg st env ae dim base c *
      ExactChannelBounds.factor (sourceCommand gs sf ae dim env (cfg.dataOff.eval env ae) c),
    runFactor cfg st env ae dim base c⟩

abbrev Produced (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (s0 s1 : Cursor)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (off D M lo hi : Nat)
    (src : Circ) (out : QParamPPMAST) (b : Bounds) : Prop :=
  ∃ P S : BaseCom dim, ∃ J : DensityMat dim → DensityMat dim,
    Packet gs sf cfg s0 s1 ae dim env off D M lo hi src out P S J
      b.error b.targetAmp b.idealAmp b.junkAmp

theorem run (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor) (ae : ArrEnv)
    (dim D : Nat) (env : VarEnv) (base : GExpr) (c : Circ)
    (hf : depth c ≤ sf)
    (hc : RunCertificateProducer.check D env ae (cfg.dataOff.eval env ae) c = true)
    (hb : ScopedCheckedRunIntervals.backendCheck c = true)
    (hda : D ≤ ancStart cfg env ae base)
    (har : ancStart cfg env ae base + preparationCount (merged c) ≤ recordStart cfg st env ae)
    (hrm : recordStart cfg st env ae + 3 * preparationCount (merged c) ≤
      cfg.measAnc.eval env ae) (hm : cfg.measAnc.eval env ae < dim) :
    Produced gs sf cfg st (PrimitiveRunAllocation.after cfg st (merged c)) ae dim env
      (cfg.dataOff.eval env ae) D (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
      (recordStart cfg st env ae + 3 * preparationCount (merged c)) c (target base c)
      (runBounds gs sf cfg st ae dim env base c) := by
  have hl := ScopedCheckedRunIntervals.layout cfg st env ae dim D base c hc hb hda har hrm hm
  obtain ⟨S, _, _, pk⟩ := ScopedCheckedRun.packet gs sf [] ((merged c).length + 16)
    cfg st env ae dim D (cfg.measAnc.eval env ae) (recordStart cfg st env ae)
    (recordStart cfg st env ae + 3 * preparationCount (merged c)) base (.lit 0) [] c
    (List.range D) hf le_rfl hc hl.ready (by omega) (by omega) hrm hm hl.clean hl.touched
  refine ⟨command cfg st env ae dim base c, S, junk cfg st env ae dim base c, ?_⟩
  simpa only [runBounds, source_eq pk.source] using! pk

theorem skip (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (st : Cursor) (ae : ArrEnv)
    (dim : Nat) (env : VarEnv) (off D M r : Nat)
    (hD : D ≤ r) (hr : r ≤ M) (hM : M < dim) :
    Produced gs (sf + 1) cfg st st ae dim env off D M r r .skip .nop Bounds.exact :=
  ⟨Com.cskip, Com.cskip, id, SourceExecution.At.skip gs sf ae dim env off,
    AllocatedAs.nop cfg st ae dim env, ApproximateRegionComposition.skip dim D M r hD hr hM⟩

/-- A budget is scalar data; nonnegativity follows from the constructed packet. -/
theorem bounds_nonneg {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 s1 : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M lo hi : Nat}
    {src : Circ} {out : QParamPPMAST} {b : Bounds}
    (h : Produced gs sf cfg s0 s1 ae dim env off D M lo hi src out b) :
    0 ≤ b.error ∧ 0 ≤ b.targetAmp ∧ 0 ≤ b.idealAmp ∧ 0 ≤ b.junkAmp := by
  obtain ⟨_, _, _, h⟩ := h
  exact ⟨h.region.error_nonneg, h.region.target_amp_nonneg,
    h.region.ideal_amp_nonneg, h.region.junk_amp_nonneg⟩

#verify_clean source_eq
#verify_clean run
#verify_clean skip
#verify_clean bounds_nonneg

end FormalRV.QParamSpecPPM.ScopedProductionCore
