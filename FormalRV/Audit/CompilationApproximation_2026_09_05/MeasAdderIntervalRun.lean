import FormalRV.QParamSpecPPM.ScopedCheckedRunIntervals
import FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderRunProducer

/-! The actual parsed gidneyInterior run now needs only scalar resource
intervals. Its merged backend admission is checked once; every per-item resource,
frame, and preservation obligation follows from the generic interval producer.
This remains a coherent subgadget theorem, not the whole measured-adder spec.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderIntervalRun

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParam
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged junk)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (preparationCount)
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open MeasAdderRunProducer

theorem backend : ScopedCheckedRunIntervals.backendCheck source = true := by
  rw [source_shape]
  decide

def count : Nat := preparationCount (merged source)

theorem correct (dim i : Nat) (ab mb ma : GExpr) (hi : 1 ≤ i)
    (hda : 3 * i + 5 ≤ ab.eval [("i", i)] [])
    (har : ab.eval [("i", i)] [] + count ≤ mb.eval [("i", i)] [])
    (hrm : mb.eval [("i", i)] [] + 3 * count ≤ ma.eval [("i", i)] [])
    (hm : ma.eval [("i", i)] [] < dim) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST source =
        some (PendingRun.flush ⟨rotations source, distinct source, .lit 0⟩) ∧
      PendingCompiler.SourceAt gadgets 8 [] dim [("i", i)] 0 source Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact [] ((merged source).length + 16) [] dim
          ab mb ma [("i", i)] (PendingRun.flush ⟨rotations source, distinct source, .lit 0⟩) =
          some actual ∧
        ApproxLowersUpToJunkOn
          (pool (ma.eval [("i", i)] []) (mb.eval [("i", i)] [])
            (mb.eval [("i", i)] [] + 3 * count)) actual Cs
          (junk ⟨ab, mb, ma, .lit 0⟩ ⟨.lit 0, []⟩ [("i", i)] [] dim (.lit 0) source) 0 :=
  ScopedCheckedRunIntervals.correct gadgets 8 [] ((merged source).length + 16) [("i", i)] []
    dim (3 * i + 5) ab mb ma source source_depth le_rfl
    (admitted (3 * i + 5) i hi le_rfl) backend hda har hrm hm

/-- A parameterized family of concrete valid placements shows that the scalar
conditions are jointly satisfiable. No Ready or channel premise is retained. -/
theorem canonical (i : Nat) (hi : 1 ≤ i) :
    ∃ Cs : BaseCom (3 * i + 6 + 4 * count),
      Circ.toQParamPPMAST source =
        some (PendingRun.flush ⟨rotations source, distinct source, .lit 0⟩) ∧
      PendingCompiler.SourceAt gadgets 8 [] (3 * i + 6 + 4 * count) [("i", i)] 0 source Cs ∧
      ∃ actual : BaseCom (3 * i + 6 + 4 * count),
        ScopedInterpretation.denoteExact [] ((merged source).length + 16) []
          (3 * i + 6 + 4 * count) (.lit (3 * i + 5)) (.lit (3 * i + 5 + count))
          (.lit (3 * i + 5 + 4 * count)) [("i", i)]
          (PendingRun.flush ⟨rotations source, distinct source, .lit 0⟩) = some actual ∧
        ApproxLowersUpToJunkOn
          (pool (3 * i + 5 + 4 * count) (3 * i + 5 + count)
            (3 * i + 5 + count + 3 * count)) actual Cs
          (junk ⟨.lit (3 * i + 5), .lit (3 * i + 5 + count),
              .lit (3 * i + 5 + 4 * count), .lit 0⟩ ⟨.lit 0, []⟩ [("i", i)] []
            (3 * i + 6 + 4 * count) (.lit 0) source) 0 := by
  exact correct (3 * i + 6 + 4 * count) i (.lit (3 * i + 5))
    (.lit (3 * i + 5 + count)) (.lit (3 * i + 5 + 4 * count)) hi le_rfl le_rfl
    (by simp only [nexpr_eval]; omega) (by simp only [nexpr_eval]; omega)

#verify_clean backend
#verify_clean correct
#verify_clean canonical

end FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderIntervalRun
