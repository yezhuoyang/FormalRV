import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4ReleaseConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4TailRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4ConditionalRows

/-!
# Parsed product and release row premises of the fourth-step tail

This module defines `ProductRows` and `ReleaseRows`, the parsed product and release row premises of the
fourth-step tail. It contains no proof that uses callee-body locality, and none of the claims that depended on
such proofs; it does not prove the whole-parent composition.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4ProductTailRows

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop4StepCoherent HoareLoop4StepLowering
open HoareLoop4StepCells (Layout relW relWH)
open HoareLoop4StepComposition (tailCommand branchPhase all_phases_cancel)
open HoareLoop4StepOutput (records forget_final_label)
open HoareLoop4TailRows (phaseA_step phaseB_step)
open HoareLoop4ProductConsume (context compute_low compute_high)
open HoareLoop4ReleaseConsume (release_low release_high)
open HoareLoop4ConditionalRows (marginal_transport)
open HoareLoop1Coherent (superOf_congr_amp)
open TransplantedLeafSpecs (g25PowerProductReq)
open TransplantedLeafSpecs.Row (gDefsHere)

def ProductRows (F : Nat) (c : Ctx) (v : String → Nat) : Prop :=
  ∀ high : Bool, Block g25PowerProductReq gDefsHere (F + 2)
    (context c v high) (v "dim") (if high then ppHCmd v else ppLCmd v)

def ReleaseRows (F : Nat) (c : Ctx) (v : String → Nat) : Prop :=
  ∀ high : Bool, Block HoarePowerProductRelease.releaseReq gDefsHere (F + 2)
    (context c v high) (v "dim") (if high then relHCmd v else relLCmd v)

section Tail
variable {ι : Type} (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
  (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (tanf tb : Nat → Nat)
  (ht : ∀ j, c.lookupArr "Tbar" j = (tb j : ℂ))
  (S : Finset ι) (α : ι → ℂ) (sp : ι → Nat → Bool) (a r : ι → Nat)
  (hsp : ∀ x ∈ S, ∀ q, v "cb" ≤ q → q < v "dim" → sp x q = false)

include h hv hsp


include ht


end Tail


end FormalRV.Audit.Gidney2025.HoareLoop4ProductTailRows
