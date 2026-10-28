import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2OutputIdentity

/-!
# Density of the A2 parsed conditional ket

The parsed conditional ket has exactly the selected channel density and weight. The single theorem
`target_density` computes the prepared state of the row's `ensures` target at the step layout.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2TargetDensity

open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3StepValue (fuel)
open HoareLoop3A2Family (row indices context ampIdx)
open HoareLoop3A2PostFamily (target phase)
open HoareLoop3A2Admission (label)
open HoareLoop3A2Channel (output)
open ResourceProof (gDefs)

theorem target_density (Q : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v)
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)) :
    PreparedState gDefs (fuel Q v) c (v "dim") (row.ensures.getD { ket := target }) =
      (1 / 2 : ℂ) • superOf (v "dim") (indices v)
        (fun p ↦ SExpr.evalF gDefs (fuel Q v) (context c p) (.amp "α" ampIdx) *
          (-1 : ℂ) ^ (v "m" * HoareModAddBackChain.wrap (v "ell")
            (HoareAnfMiddleConsume.word (HoareLoop3A2Lowering.values v) 0 aenv
              (HoareLoop3Address.copied v p.2.2.1 p.2.2.2.1 p.2.1) p.2.2.2.2)))
        (fun p ↦ output v aenv (label (fuel Q v) c p)
          (HoareLoop3Address.copied v p.2.2.1 p.2.2.2.1 p.2.1) p.2.2.2.2 (v "m")) := by
  rw [HoareLoop3A2PostFamily.prepared_output gDefs (fuel Q v) c v hv]
  congr 1
  rw [FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr_amp (v "dim") (indices v) _
    (fun p ↦ SExpr.evalF gDefs (fuel Q v) (context c p) (.amp "α" ampIdx) *
      (-1 : ℂ) ^ (v "m" * HoareModAddBackChain.wrap (v "ell")
        (HoareAnfMiddleConsume.word (HoareLoop3A2Lowering.values v) 0 aenv
          (HoareLoop3Address.copied v p.2.2.1 p.2.2.2.1 p.2.1) p.2.2.2.2))) _
    (fun p _ ↦ by rw [HoareLoop3A2ValueBridge.family_phase Q c v hv aenv ht p])]
  exact HoareCascadeConsume.superOf_congr_on _ _ _ _ _
    (HoareLoop3A2OutputIdentity.physical Q c v hv h aenv ht)

#verify_clean target_density

end FormalRV.Audit.Gidney2025.HoareLoop3A2TargetDensity
