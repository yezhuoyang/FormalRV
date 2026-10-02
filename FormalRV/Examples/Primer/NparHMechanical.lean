import FormalRV.QParamSpecPPM.HLayerPacket
import FormalRV.QParamSpecPPM.ScopedExactSpecTransport
import FormalRV.Examples.Primer.NparHSpecReads
import FormalRV.Examples.Primer.NparHClean
import FormalRV.Examples.Primer.Proof

/-! Reuse the proved `.prog` superposition specification through the shared compiler interface.
The client checks its input and postcondition wires and invokes one transport theorem. The
compiler proof itself is the reusable H leaf followed by the structural loop constructor.
The conclusion concerns the actual compiler result and scoped execution; it does not replace
the separate all-column proof of the pre-existing printed Primer artifact. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Examples.Primer.NparHMechanical

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.HLayerPacket FormalRV.QParamSpecPPM.Obligation
open FormalRV.QParamSpec.CorpusPrimer
open FormalRV.Examples.Primer.NparHSpecReads

theorem source_pin :
    (NparHPin.primerSourceGadgets.find? (·.name == "nparH")).map GadgetDef.body =
      some HLayerPacket.source := rfl

theorem source_model (dim base n : Nat) :
    sourceCommand dim base n = FormalRV.QParam.Ex1.hBandCom dim base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sourceCommand, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, FormalRV.QParam.Ex1.hBandCom, ideal] at ih ⊢
    rw [ih]

/-- This is the existing source theorem, with its existing expression-reading lemmas. -/
theorem source_spec (de : DefEnv) (F dim base n : Nat) (hfit : base+n ≤ dim) :
    specTriple nparHReq de F (ctxOfEnv dim (env base n)) dim (sourceCommand dim base n) := by
  rw [source_model]
  have h := nparH_correct de F (ctxOfEnv dim (env base n)) dim _ _
    (show (GExpr.var "base").eval (env base n) [] +
      (GExpr.var "n").eval (env base n) [] ≤ dim by simpa [env, nexpr_eval] using hfit)
    (nparH_hB de F dim (env base n) []) (nparH_hH de F dim (env base n) [])
    (nparH_hbnd de F dim (env base n) []) (nparH_hS de F dim (env base n) [])
  simpa [env, nexpr_eval] using h

/-- No channel equality, frame theorem, or ket calculation is supplied by the client. -/
theorem inputs (de : DefEnv) (F dim base n : Nat) (hfit : base+13*n < dim) :
    ScopedExactSpecTransport.Inputs de F (ctxOfEnv dim (env base n)) dim nparHReq none
      (base+n) (RegionComposition.pool (base+13*n) (base+4*n) (base+4*n+9*n)) 0 := by
  unfold ScopedExactSpecTransport.Inputs
  rw [nparH_binders, nparH_assumes, nparH_ensures]
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨rfl, ?_, ?_, le_refl 0, ?_⟩
  · trivial
  · unfold ApproximateSpec.inputDensity Assertion.toVec
    rw [toVec_ketConst_false]
    exact NparHClean.cleanOn_zero dim _
      (RegionComposition.pool_bounds dim _ _ _ (by omega) hfit)
  · change ∀ w ∈ Ket.wires de F (ctxOfEnv dim (env base n)) nparHPostKet, w < base+n
    intro w hw
    have h := (nparH_post_wires_in_band de F dim (env base n) [] w hw).2
    simpa [env, nexpr_eval] using h

/-- Every admitted parameter instance reuses the source proof and shared compiler theorem.
The generated target budget is zero here because the H implementation is exact. -/
theorem compiled_spec (de : DefEnv) (F dim base n : Nat) (hfit : base+13*n < dim) :
    Circ.toQParamPPMAST HLayerPacket.source = some raw ∧
      PendingCompiler.SourceAt NparHPin.primerSourceGadgets 2 [] dim (env base n) 0
        HLayerPacket.source (sourceCommand dim base n) ∧
      ∃ actual : BaseCom dim,
        ScopedInterpretation.denoteExact [] 32 [] dim (.lit (base+n)) (.lit (base+4*n))
          (.lit (base+13*n)) (env base n) raw = some actual ∧
        SpecErrorResolved.approxSpecTriple
          (SpecErrorEmission.block none (.lit 1) nparHReq) de F (ctxOfEnv dim (env base n))
          dim actual := by
  exact ScopedExactSpecTransport.compiled_spec de F (ctxOfEnv dim (env base n))
    nparHReq none (.lit 1) [] 32 (.mul (.sub (.var "n") (.lit 0)) (.lit 3))
    compilation scoping (HLayerPacket.packet NparHPin.primerSourceGadgets dim base n hfit)
    (source_spec de F dim base n (by omega)) (inputs de F dim base n hfit)

theorem nonvacuous (de : DefEnv) (F : Nat) :
    nparHReq.pre de F (ctxOfEnv 14 (env 0 1)) ∧ 0+13*1 < 14 := by
  constructor
  · have h := nparH_pre_of_bounds de F 14 1 0 (by omega) (by omega) (by omega)
    simpa [env, SpecBlock.pre, underBinders, ctxOfEnv, SpecTargets.nparH,
      nparHReq, SProp'.holds, SExpr.evalF] using h
  · omega

#verify_clean source_pin
#verify_clean source_model
#verify_clean source_spec
#verify_clean inputs
#verify_clean compiled_spec
#verify_clean nonvacuous

end FormalRV.Examples.Primer.NparHMechanical
