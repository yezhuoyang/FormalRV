import FormalRV.QParamSpecPPM.Regions.GuardedRegionComposition
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProgramComposition

/-!
# Packets for regions with retained controls

This module gives source execution and actual stateful allocation for regions with retained
controls: `SourceExecution.At.cif`, `ContextualAllocation.AllocatedAs.cond_c`, and the guarded
`Packet` with `of_plain`, `Packet.seq`, `Packet.cif` and `Packet.correct`. These adapters keep the
interpreters, the physical record address convention and the cursor maps. Whole pending-run and call
traversal is separate from these composition rules.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SourceExecution

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam

theorem At.cif {gs : GadgetEnv} {fuel : Nat} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {off : Nat} {body : Circ} {C : BaseCom dim} (record : GExpr)
    (h : At gs fuel ae dim env off body C) :
    At gs (fuel + 1) ae dim env off (.cif record body)
      (Com.meas (record.eval env ae) C Com.cskip) := by
  intro reader
  rw [elab_cif]
  simp only [Circ.toBaseCom, h reader, nexpr_eval]

end FormalRV.QParamSpecPPM.SourceExecution

namespace FormalRV.QParamSpecPPM.ContextualAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.AllocatorStructure

theorem AllocatedAs.cond_c {cfg : Placement} {before after : Cursor} {ae : ArrEnv}
    {dim : Nat} {env : VarEnv} {body : QParamPPMAST} {C : BaseCom dim} (record : GExpr)
    (h : AllocatedAs cfg before after ae dim env body C) :
    AllocatedAs cfg before after ae dim env (.cond ⟨record, .c⟩ body)
      (Com.meas (record.eval env ae) C Com.cskip) := by
  obtain ⟨c, actual, ha, hd, he⟩ := h
  refine ⟨.cif record c, Com.meas (record.eval env ae) actual Com.cskip,
    alloc_cond_c_of _ _ _ _ _ _ _ _ _ _ _ ha, ?_, ?_⟩
  · simp only [Circ.toBaseCom, hd]
  · intro ρ
    simp only [c_eval, he]

end FormalRV.QParamSpecPPM.ContextualAllocation

namespace FormalRV.QParamSpecPPM.ScopedGuardedPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.GuardedRegionComposition
open FormalRV.QParamSpecPPM.ClassicalRead FormalRV.QParamSpecPPM.ConditionalCapsule
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)

structure Packet (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (before after : Cursor)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (off D M lo hi : Nat) (guards : List Nat)
    (src : Circ) (target : QParamPPMAST) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε K L B : ℝ) : Prop where
  source : SourceExecution.At gs sf ae dim env off src Cs
  allocated : AllocatedAs cfg before after ae dim env target Cp
  region : Capsule dim D M lo hi guards Cp Cs J ε K L B

variable {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 s1 s2 : Cursor}
variable {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M a b c : Nat} {G G1 G2 : List Nat}
variable {src1 src2 : Circ} {target1 target2 : QParamPPMAST}
variable {P1 P2 S1 S2 : BaseCom dim} {J1 J2 : DensityMat dim → DensityMat dim}
variable {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}

theorem of_plain
    (h : ScopedProgramComposition.Packet gs sf cfg s0 s1 ae dim env off D M a b
      src1 target1 P1 S1 J1 e1 K1 L1 B1) :
    Packet gs sf cfg s0 s1 ae dim env off D M a b [] src1 target1 P1 S1 J1 e1 K1 L1 B1 :=
  ⟨h.source, h.allocated, GuardedRegionComposition.of_plain h.region⟩

theorem Packet.seq
    (h1 : Packet gs sf cfg s0 s1 ae dim env off D M a b G1 src1 target1 P1 S1 J1 e1 K1 L1 B1)
    (h2 : Packet gs sf cfg s1 s2 ae dim env off D M b c G2 src2 target2 P2 S2 J2 e2 K2 L2 B2)
    (hr : ReadsOnly G1 S2) :
    Packet gs (sf + 1) cfg s0 s2 ae dim env off D M a c (G1 ++ G2)
      (.seq src1 src2) (.app target1 target2) (Com.useq P1 P2) (Com.useq S1 S2)
      (J2 ∘ J1) (L2 * e1 + e2 * K1) (K2 * K1) (L2 * L1) (B2 * B1) :=
  ⟨h1.source.seq h2.source, h1.allocated.app h2.allocated, h1.region.seq h2.region hr⟩

theorem Packet.cif
    (h : Packet gs sf cfg s0 s1 ae dim env off D M a b G src1 target1 P1 S1 J1 e1 K1 L1 B1)
    (record : GExpr) (hr : record.eval env ae < D) (hread : ReadOnly (record.eval env ae) S1) :
    Packet gs (sf + 1) cfg s0 s1 ae dim env off D M a b (record.eval env ae :: G)
      (.cif record src1) (.cond ⟨record, .c⟩ target1)
      (Com.meas (record.eval env ae) P1 Com.cskip)
      (Com.meas (record.eval env ae) S1 Com.cskip) (conditionalJ (record.eval env ae) J1) e1
      (ExactChannelBounds.factor (Com.meas (record.eval env ae) P1 Com.cskip))
      ((B1 + 1) * ExactChannelBounds.factor (Com.meas (record.eval env ae) S1 Com.cskip))
      (B1 + 1) :=
  ⟨h.source.cif record, h.allocated.cond_c record, h.region.cif _ hr hread⟩

theorem Packet.correct {ab mb ma : GExpr} {after : Cursor} {raw : QParamPPMAST}
    (h : Packet gs sf ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ after ae dim env 0 D M a b G
      src1 target1 P1 S1 J1 e1 K1 L1 B1)
    (gadgets : PPMGadgetEnv) (tf : Nat) (width : GExpr)
    (compilation : Circ.toQParamPPMAST src1 = some raw)
    (scoping : ScopedCalls.inlineCallsScoped gadgets tf raw = some (target1, width)) :
    Circ.toQParamPPMAST src1 = some raw ∧ PendingCompiler.SourceAt gs sf ae dim env 0 src1 S1 ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact gadgets tf ae dim ab mb ma env raw = some actual ∧
        ApproxLowersUpToJunkOn (pool M a b) actual S1 J1 e1 := by
  obtain ⟨actual, ht, he⟩ :=
    (ScopedInterpretation.RealizesExact.of_allocated scoping h.allocated).denote
  exact ⟨compilation, h.source.source, actual, ht, fun ρ hρ ↦ by
    rw [he]
    exact h.region.lowering ρ hρ⟩

#verify_clean of_plain
#verify_clean Packet.seq
#verify_clean Packet.cif
#verify_clean Packet.correct
#verify_clean SourceExecution.At.cif
#verify_clean AllocatedAs.cond_c

end FormalRV.QParamSpecPPM.ScopedGuardedPacket
