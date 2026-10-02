import FormalRV.QParamSpecPPM.ScopedCheckedRun
import FormalRV.QParamSpecPPM.ScopedRunAccounting
import FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderRunProducer

/-! The actual parsed four-gate gidneyInterior run uses the generic compact
scoped packet producer. No client dictionary, merger, channel, applied-frame or
continuity proof is supplied. The remaining premises are the explicit finite
physical layout conditions; this does not claim the whole measured-adder spec.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderScopedRun

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParam
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamPPM.ScopedCalls
open MeasAdderRunProducer

theorem packet (cfg : Placement) (st : Cursor) (dim i M lo hi : Nat)
    (base rawBase : GExpr) (am : AMap) (pgs : PPMGadgetEnv) (data : List Nat)
    (hiPos : 1 ≤ i) (hoff : cfg.dataOff.eval [("i", i)] [] = 0)
    (hr : ScopedCheckedRun.Ready cfg st [("i", i)] [] dim base source data)
    (hlo : lo ≤ hi) (hD : 3 * i + 5 ≤ lo) (hhi : hi ≤ M) (hM : M < dim)
    (hpool : ∀ j ∈ ScopedCheckedRun.items cfg st base source,
      ∀ w ∈ PrimitiveRotation.clean cfg j.before [("i", i)] [] j.rotation, w ∈ pool M lo hi)
    (ht : ∀ j ∈ ScopedCheckedRun.items cfg st base source,
      ∀ w ∈ PrimitiveRotation.touched cfg j.before [("i", i)] [] j.site j.rotation,
        3 * i + 5 ≤ w ∧ w < hi) :
    ∃ Cs : BaseCom dim,
      Circ.toPPMPending (PendingRun.emptyAt rawBase) source =
        some (.nop, ⟨rotations source, distinct source, rawBase⟩) ∧
      inlineAt pgs ((ScopedCheckedRun.merged source).length + 16) base am
        (PendingRun.flush ⟨rotations source, distinct source, rawBase⟩) =
        some (ScopedCheckedRun.target base source,
          ScopedRunAllocation.finalBase base (ScopedCheckedRun.merged source),
          ScopedRunAllocation.finalMap am (ScopedCheckedRun.merged source)) ∧
      Packet gadgets 8 cfg st
        (PrimitiveRunAllocation.after cfg st (ScopedCheckedRun.merged source))
        [] dim [("i", i)] 0 (3 * i + 5) M lo hi source (ScopedCheckedRun.target base source)
        (ScopedCheckedRun.command cfg st [("i", i)] [] dim base source) Cs
        (ScopedCheckedRun.junk cfg st [("i", i)] [] dim base source) 0
        (ExactChannelBounds.factor (ScopedCheckedRun.command cfg st [("i", i)] [] dim base source))
        (ScopedCheckedRun.runFactor cfg st [("i", i)] [] dim base source *
          ExactChannelBounds.factor Cs)
        (ScopedCheckedRun.runFactor cfg st [("i", i)] [] dim base source) := by
  have hc : check (3 * i + 5) [("i", i)] [] (cfg.dataOff.eval [("i", i)] []) source = true := by
    rw [hoff]
    exact admitted (3 * i + 5) i hiPos le_rfl
  simpa only [hoff] using ScopedCheckedRun.packet gadgets 8 pgs
    ((ScopedCheckedRun.merged source).length + 16) cfg st [("i", i)] []
    dim (3 * i + 5) M lo hi base rawBase am source data source_depth le_rfl hc hr
    hlo hD hhi hM hpool ht

#verify_clean packet

end FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderScopedRun
