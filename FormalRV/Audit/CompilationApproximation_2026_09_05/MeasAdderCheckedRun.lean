import FormalRV.QParamSpecPPM.CheckedRunCompilation
import FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderRunProducer

/-!
The actual parsed `gidneyInterior` run now obtains merger correctness without a
client matrix premise. Physical allocation still takes the explicit `Ready`
resource contract; this is not a whole measured-adder specification theorem.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderCheckedRun

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParam
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.SymbolicPauliExchange
open MeasAdderRunProducer

theorem merger_inputs (dim i : Nat) (hi : 1 ≤ i) (hwidth : 3*i+5 ≤ dim) :
    RotMergeSoundness.GoodRun (DataAxis dim [("i",i)] [] 0) (rotations source) ∧
      RotMergeSoundness.AxesCommute (distinct source)
        (DataAxis dim [("i",i)] [] 0) dim [("i",i)] [] 0 :=
  CheckedRunCompilation.merge_inputs dim [("i",i)] [] 0 source
    (admitted dim i hi hwidth)

noncomputable def steps (cfg : Placement) (st : Cursor) (dim i : Nat) (site : GExpr) :=
  PrimitiveRunCompiler.stageList cfg st [("i",i)] [] dim site
    (rotations source) (distinct source)

/-- The four source gates remain one merged run. Only evaluated input bounds
and the actual merged output's physical resource obligations are client inputs. -/
theorem compiled (cfg : Placement) (st : Cursor) (dim i : Nat) (site : GExpr)
    (data : List Nat) (hi : 1 ≤ i) (hwidth : 3*i+5 ≤ dim)
    (hoff : cfg.dataOff.eval [("i",i)] [] = 0)
    (hr : PrimitiveRunCertificate.Ready cfg st [("i",i)] [] dim site
      (RotMerge.mergeCliffords (distinct source) (rotations source)) data) :
    ∃ Cs : BaseCom dim,
      SourceExecution.At gadgets 8 [] dim [("i",i)] 0 source Cs ∧
      Circ.toPPMPending (PendingRun.emptyAt site) source =
        some (.nop, ⟨rotations source, distinct source, site⟩) ∧
      AllocatedAs cfg st
        (PrimitiveRunAllocation.after cfg st
          (RotMerge.mergeCliffords (distinct source) (rotations source)))
        [] dim [("i",i)] (PendingRun.flush ⟨rotations source, distinct source, site⟩)
        (ExactRunComposition.commandFrom (steps cfg st dim i site) Com.cskip) ∧
      PendingCertificate.Certificate dim []
        (.closed site ⟨rotations source, distinct source, site⟩) [("i",i)] 0 source
        (PendingRun.flush ⟨rotations source, distinct source, site⟩)
        (ExactRunComposition.cleanPool (steps cfg st dim i site))
        (ExactRunComposition.commandFrom (steps cfg st dim i site) Com.cskip) Cs
        (ExactRunComposition.junkFrom (steps cfg st dim i site) id) 0 := by
  have hc : check dim [("i",i)] [] (cfg.dataOff.eval [("i",i)] []) source = true := by
    rw [hoff]
    exact admitted dim i hi hwidth
  simpa only [hoff, steps] using CheckedRunCompilation.compiled_at cfg st [("i",i)] [] dim
    site source data gadgets 8 source_depth hc hr

#verify_clean merger_inputs
#verify_clean compiled

end FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderCheckedRun
