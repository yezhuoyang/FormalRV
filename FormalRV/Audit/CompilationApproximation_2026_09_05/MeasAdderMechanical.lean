import FormalRV.QParamSpecPPM.ScopedCheckedRunSpec
import FormalRV.QParamSpecPPM.InputLocality
import FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderIntervalRun
import FormalRV.Examples.MeasAdder.Proof

/-! Reuse the existing parsed gidneyInterior source theorem through the scalar-only
run-to-spec endpoint. This proves its generated quantum row, not the entire measured
adder or a separately printed target artifact. No four-gate quantum calculation is repeated. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderMechanical

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.QParam
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Examples.MeasAdder
open MeasAdderRunProducer
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)
open FormalRV.QParamSpecPPM.RunCertificateProducer (rotations distinct)

noncomputable def sourceCommand (dim i : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CCX (3*i) (3*i+1) (3*i+2)))
    (Com.useq (Com.embedU (BaseUCom.CNOT (3*(i-1)+2) (3*i+2)))
      (Com.useq (Com.embedU (BaseUCom.CNOT (3*i+2) (3*(i+1))))
        (Com.embedU (BaseUCom.CNOT (3*i+2) (3*(i+1)+1)))))

theorem source_execution (dim i : Nat) :
    PendingCompiler.SourceAt gadgets 8 [] dim [("i", i)] 0 source (sourceCommand dim i) := by
  rw [source_shape]
  simp [PendingCompiler.SourceAt, body, base, index, elabAt, Circ.instantiate, Circ.toBaseCom,
    nexpr_eval, sourceCommand]

theorem source_spec (F : Nat) (ctx : Ctx) (dim i : Nat)
    (hctx : ctx.lookupVar "i" = (i : ℂ)) (hi : 1 ≤ i) (hdim : 3*i+5 ≤ dim)
    (Cs : BaseCom dim) (hs : PendingCompiler.SourceAt gadgets 8 [] dim [("i", i)] 0 source Cs) :
    specTriple maGidneyInteriorReq maDefs (F+8) ctx dim Cs := by
  have he := Option.some.inj ((source_execution dim i).symm.trans hs)
  rw [← he]
  exact gidneyInterior_correct F ctx dim i hctx hi hdim

theorem band_wires (F i : Nat) (ctx : Ctx) (hctx : ctx.lookupVar "i" = (i : ℂ)) :
    Band.wires maDefs F ctx
      (.range .q (.lit 0) (.add (.mul (.lit 3) (.var "i")) (.lit 5))) = List.range (3*i+5) := by
  have hv : SExpr.evalF maDefs F ctx (.add (.mul (.lit 3) (.var "i")) (.lit 5)) =
      ((3*i+5 : Nat) : ℂ) := by
    simp [evalF_add_any, evalF_mul_any, evalF_lit_any, evalF_var_any, hctx]
  simp only [Band.wires, hv, evalF_lit_any, toN_natCast]
  simp

theorem inputs (F dim i : Nat) (ctx : Ctx) (ab mb ma : GExpr)
    (hctx : ctx.lookupVar "i" = (i : ℂ))
    (hda : 3*i+5 ≤ ab.eval [("i", i)] [])
    (har : ab.eval [("i", i)] [] + MeasAdderIntervalRun.count ≤ mb.eval [("i", i)] [])
    (hrm : mb.eval [("i", i)] [] + 3*MeasAdderIntervalRun.count ≤ ma.eval [("i", i)] [])
    (hm : ma.eval [("i", i)] [] < dim) :
    ScopedExactSpecTransport.Inputs maDefs (F+8) ctx dim maGidneyInteriorReq none (3*i+5)
      (RegionComposition.pool (ma.eval [("i", i)] []) (mb.eval [("i", i)] [])
        (mb.eval [("i", i)] [] + 3*MeasAdderIntervalRun.count)) 0 := by
  unfold ScopedExactSpecTransport.Inputs
  rw [gidneyInterior_binders, gidneyInterior_assumes, gidneyInterior_ensures]
  intro x hx
  have hctx' : (ctx.withVar "x" (x : ℂ)).lookupVar "i" = (i : ℂ) := by
    simpa [Ctx.lookupVar, Ctx.withVar] using hctx
  have hw := band_wires (F+8) i (ctx.withVar "x" (x : ℂ)) hctx'
  refine ⟨rfl, by trivial, ?_, le_refl 0, ?_⟩
  · apply InputLocality.input_clean
    · intro w hmem
      rw [RegionComposition.mem_pool] at hmem
      omega
    · intro w hmem hbad
      simp only [Assertion.wires, Ket.wires, Writer.wires, hw, List.mem_range] at hbad
      rw [RegionComposition.mem_pool] at hmem
      omega
  · change ∀ w ∈ Writer.wires _ _ _ (.ketE _ _), w < 3*i+5
    simpa only [Writer.wires, hw, List.mem_range] using (fun (w : Nat) (h : w < 3*i+5) ↦ h)

/-- One application of the general checked-run theorem proves the generated quantum row. -/
theorem compiled_spec (F dim i : Nat) (ctx : Ctx) (ab mb ma : GExpr)
    (hctx : ctx.lookupVar "i" = (i : ℂ)) (hi : 1 ≤ i)
    (hda : 3*i+5 ≤ ab.eval [("i", i)] [])
    (har : ab.eval [("i", i)] [] + MeasAdderIntervalRun.count ≤ mb.eval [("i", i)] [])
    (hrm : mb.eval [("i", i)] [] + 3*MeasAdderIntervalRun.count ≤ ma.eval [("i", i)] [])
    (hm : ma.eval [("i", i)] [] < dim) :
    ∃ Cs : BaseCom dim,
      Circ.toQParamPPMAST source = some (PendingRun.flush ⟨rotations source, distinct source, .lit 0⟩) ∧
      PendingCompiler.SourceAt gadgets 8 [] dim [("i", i)] 0 source Cs ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact [] ((merged source).length+16) [] dim ab mb ma [("i", i)]
          (PendingRun.flush ⟨rotations source, distinct source, .lit 0⟩) = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block none (.lit 1) maGidneyInteriorReq) maDefs (F+8) ctx dim actual := by
  exact ScopedCheckedRunSpec.exact_source gadgets 8 [] ((merged source).length+16) [("i", i)] []
    dim (3*i+5) ab mb ma source maDefs (F+8) ctx maGidneyInteriorReq none (.lit 1)
    source_depth le_rfl (admitted (3*i+5) i hi le_rfl) MeasAdderIntervalRun.backend
    hda har hrm hm (source_spec F ctx dim i hctx hi (by omega))
    (inputs F dim i ctx ab mb ma hctx hda har hrm hm)

#verify_clean source_execution
#verify_clean source_spec
#verify_clean band_wires
#verify_clean inputs
#verify_clean compiled_spec

end FormalRV.Audit.CompilationApproximation_2026_09_05.MeasAdderMechanical
