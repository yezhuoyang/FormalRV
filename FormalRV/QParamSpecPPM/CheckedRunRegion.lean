import FormalRV.QParamSpecPPM.CheckedRunFreshness
import FormalRV.QParamSpecPPM.PrimitiveRunAmplification
import FormalRV.QParamSpecPPM.PrimitiveRunRegion
import FormalRV.QParamSpecPPM.ScopedProgramComposition

/-! A checked maximal source run supplies the structural packet interface.
Every source/target channel, applied-frame, preservation and continuity fact is
derived from the reusable leaf library. Clients provide only checked source
operands and finite physical-region arithmetic for the actual merged output.

The target here is the raw run's actual allocated flush. A post-scoping client
must additionally pin the scoped syntax or use a proved resource relocation
adapter; scoping may compact reserved but unused T-injection ancilla sites.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CheckedRunRegion

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParam FormalRV.Descent
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation
open FormalRV.QParamSpecPPM.ExactRunComposition
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.RegionComposition (pool)

def merged (c : Circ) : List RotSym :=
  RotMerge.mergeCliffords (distinct c) (rotations c)

noncomputable def runFactor (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (base : GExpr) (c : Circ) : ℝ :=
  PrimitiveRunAmplification.itemsFactor cfg env ae dim (items cfg base 0 st (merged c))

/-- The local source bound is checked against the retained-data prefix `D`.
No whole-source freshness or aggregate resource-map equation is a premise. -/
theorem packet (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D M lo hi : Nat) (base : GExpr) (c : Circ) (data : List Nat)
    (gs : GadgetEnv) (fuel : Nat) (hf : depth c ≤ fuel)
    (hc : check D env ae (cfg.dataOff.eval env ae) c = true)
    (hr : PrimitiveRunCertificate.Ready cfg st env ae dim base (merged c) data)
    (hlo : lo ≤ hi) (hD : D ≤ lo) (hhi : hi ≤ M) (hM : M < dim)
    (hpool : ∀ i ∈ items cfg base 0 st (merged c),
      ∀ w ∈ PrimitiveRotation.clean cfg i.before env ae i.rotation, w ∈ pool M lo hi)
    (ht : ∀ i ∈ items cfg base 0 st (merged c),
      ∀ w ∈ PrimitiveRotation.touched cfg i.before env ae i.site i.rotation, D ≤ w ∧ w < hi) :
    ∃ Cs : BaseCom dim,
      Circ.toPPMPending (PendingRun.emptyAt base) c =
        some (.nop, ⟨rotations c, distinct c, base⟩) ∧
      Packet gs fuel cfg st (after cfg st (merged c)) ae dim env
        (cfg.dataOff.eval env ae) D M lo hi c
        (PendingRun.flush ⟨rotations c, distinct c, base⟩)
        (commandFrom (PrimitiveRunCompiler.stageList cfg st env ae dim base
          (rotations c) (distinct c)) Com.cskip) Cs
        (junkFrom (PrimitiveRunCompiler.stageList cfg st env ae dim base
          (rotations c) (distinct c)) id) 0
        (ExactChannelBounds.factor
          (commandFrom (PrimitiveRunCompiler.stageList cfg st env ae dim base
            (rotations c) (distinct c)) Com.cskip))
        (runFactor cfg st env ae dim base c * ExactChannelBounds.factor Cs)
        (runFactor cfg st env ae dim base c) := by
  have hdim := CheckedRunFreshness.check_mono (show D ≤ dim by omega) hc
  obtain ⟨Cs, hs, hp, ha, he⟩ := CheckedRunCompilation.compiled_at cfg st env ae dim base c
    data gs fuel hf hdim hr
  have hadmit := checked dim env ae (cfg.dataOff.eval env ae) c hdim
  have hsource : c.toBaseCom ae dim env (cfg.dataOff.eval env ae) = some Cs :=
    (hadmit.source_uniform gs fuel hf env).symm.trans (hs env)
  have hl := approxLowersUpToJunkOn_zero_iff.mp he.sound
  have hregion := PrimitiveRunRegion.capsule cfg st env ae dim D M lo hi base (merged c)
    data Cs hr hlo hD hhi hM hpool ht
    (CheckedRunFreshness.source_fresh hc Cs hsource) hl
  exact ⟨Cs, hp, hs, ha, ApproximateRegionComposition.of_exact hregion
    (runFactor cfg st env ae dim base c)
    (PrimitiveRunAmplification.itemsFactor_nonneg cfg env ae dim _)
    (PrimitiveRunAmplification.junk_lipschitz cfg env ae dim _)⟩

#verify_clean packet

end FormalRV.QParamSpecPPM.CheckedRunRegion
