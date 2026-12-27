import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Channel
import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareLeafContracts

/-!
# Callee contexts and closed rows of the A2 candidate

This module gives concrete scalar contexts and closed source rows for the A2 candidate's arithmetic
callees. It defines the subtraction, release and add-back contexts (`subContext`, `releaseContext`,
`backContext`) with their values, and proves the callees' rows at them: the two copies (`copies`, from
the cascade row), the power product (`product`), the subtraction (`subtract`), the release (`release`)
and the add-back (`back`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Callees

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open HoareLoop3A2Lowering (productC subtractC releaseC backC)
open HoareLoop3A2Channel (releaseValues backValues)
open ResourceProof (gDefs)
open TransplantedLeafSpecs.Row (gDefsHere)

noncomputable def subContext (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("dim", (v "dim" : ℂ)), ("bits", (v "ell" : ℂ)),
      ("base", (v "helpBase" : ℂ)), ("cb", (v "cb" : ℂ))] ++ c.vars }

theorem sub_values (c : Ctx) (v : String → Nat) :
    HoareModAddSubCoherent.Values (subContext c v)
      (v "dim") (v "helpBase") (v "ell") (v "cb") := by
  constructor <;> simp [subContext, Ctx.lookupVar]

noncomputable def releaseContext (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := (["k", "cb", "w1", "D", "dlogBase"].map
      (fun n ↦ (n, (releaseValues v n : ℂ)))) ++ c.vars }

theorem release_values (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (releaseContext c v).lookupVar n = (releaseValues v n : ℂ) := by
  intro n
  by_cases h0 : n = "k"
  · subst n; simp [releaseContext, Ctx.lookupVar]
  by_cases h1 : n = "cb"
  · subst n; simp [releaseContext, Ctx.lookupVar]
  by_cases h2 : n = "w1"
  · subst n; simp [releaseContext, Ctx.lookupVar]
  by_cases h3 : n = "D"
  · subst n; simp [releaseContext, Ctx.lookupVar]
  by_cases h4 : n = "dlogBase"
  · subst n; simp [releaseContext, Ctx.lookupVar]
  simpa [releaseContext, releaseValues, HoareAnfCleanupConsume.values,
    HoareLoop3A2Lowering.values, HoareLoop3A2VentLowering.values, Ctx.lookupVar,
    h0, h1, h2, h3, h4,
    Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4] using! hv n

noncomputable def backContext (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := (["base", "bits", "cb", "p", "rOff", "w1", "D", "dlogBase"].map
      (fun n ↦ (n, (backValues v n : ℂ)))) ++ c.vars, rbase := 3 * (v "ell" + 2) }

theorem back_values (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (backContext c v).lookupVar n = (backValues v n : ℂ) := by
  intro n
  by_cases h0 : n = "base"
  · subst n; simp [backContext, Ctx.lookupVar]
  by_cases h1 : n = "bits"
  · subst n; simp [backContext, Ctx.lookupVar]
  by_cases h2 : n = "cb"
  · subst n; simp [backContext, Ctx.lookupVar]
  by_cases h3 : n = "p"
  · subst n; simp [backContext, Ctx.lookupVar]
  by_cases h4 : n = "rOff"
  · subst n; simp [backContext, Ctx.lookupVar]
  by_cases h5 : n = "w1"
  · subst n; simp [backContext, Ctx.lookupVar]
  by_cases h6 : n = "D"
  · subst n; simp [backContext, Ctx.lookupVar]
  by_cases h7 : n = "dlogBase"
  · subst n; simp [backContext, Ctx.lookupVar]
  simpa [backContext, backValues, HoareAnfAddBackConsume.backValues,
    HoareLoop3A2Lowering.values, HoareLoop3A2VentLowering.values, Ctx.lookupVar,
    h0, h1, h2, h3, h4, h5, h6, h7,
    Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4,
    Ne.symm h5, Ne.symm h6, Ne.symm h7] using! hv n

theorem copies (K : Nat) (c : Ctx) (v : String → Nat) (high : Bool) :
    Block SemanticProof.gCxCascReq SemanticProof.gDefs (K + (v "w3" + 1))
      (HoareCascadeContract.context c (HoareLoop3CopyContract.values v high))
      (v "dim") (HoareLoop3CopyContract.copyC v high) :=
  HoareCascadeContract.block K c (HoareLoop3CopyContract.values v high)

theorem product (R : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    Block TransplantedLeafSpecs.g25PowerProductReq gDefsHere (R + 2)
      (releaseContext c v) (v "dim") (productC v) :=
  HoareLeafContracts.powerProduct_block R (releaseContext c v) (releaseValues v)
    (release_values c v hv)

theorem subtract (F : Nat) (c : Ctx) (v : String → Nat) :
    underBinders gDefs F HoareModAddSubCoherent.row.binders.tail (subContext c v) (fun cc ↦
      SProp'.holds gDefs F cc HoareModAddSubCoherent.row.requires →
        BlockAt HoareModAddSubCoherent.row gDefs F cc (v "dim") (subtractC v)) :=
  HoareModAddSubCoherent.placed F (subContext c v) _ _ _ _ (sub_values c v)

theorem release (R : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    Block HoarePowerProductRelease.releaseReq gDefsHere (R + 2)
      (releaseContext c v) (v "dim") (releaseC v) := by
  have hh := HoarePowerProductRelease.block R (releaseContext c v) (releaseValues v)
    (release_values c v hv)
  change Block HoarePowerProductRelease.releaseReq gDefsHere (R + 2)
    (releaseContext c v) (v "dim")
    (PPRelease.ppReleaseCom (v "dim") (2 * v "w3") (v "addrBase") (v "ppBase")
      (HoareLoop1Lowering.relBase (HoareLoop3A2Lowering.values v) 0) PPRelease.lamCZ) at hh
  rw [HoareLoop3A2Parameters.release_base] at hh
  exact hh

theorem back (B : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    underBinders gDefs (B + 1) HoareModAddBackSource.row.binders.tail (backContext c v)
      (fun cc ↦ SProp'.holds gDefs (B + 1) cc HoareModAddBackSource.row.requires →
        SourceRowAt HoareModAddBackSource.row gDefs (B + 1) cc (v "dim") (backC v)) := by
  have hh := HoareModAddBackSource.placed B (backContext c v) (backValues v)
    (back_values c v hv) (by
      change 3 * (v "ell" + 2) = 3 * (v "ell" + 1 - 1 + 2)
      omega)
  change underBinders gDefs (B + 1) HoareModAddBackSource.row.binders.tail
    (backContext c v) (fun cc ↦
      SProp'.holds gDefs (B + 1) cc HoareModAddBackSource.row.requires →
        SourceRowAt HoareModAddBackSource.row gDefs (B + 1) cc (v "dim")
          (HoareModAddBackPlacement.command (v "dim") (v "helpBase") (v "ell" + 1 - 1)
            (v "modulus") (HoareAnfAddBackConsume.backBase (HoareLoop3A2Lowering.values v) 0)
            (v "rslot" - HoareLoop3A2Lowering.backBase v))) at hh
  simpa only [Nat.add_sub_cancel, HoareLoop3A2Parameters.back_base] using! hh

#verify_clean sub_values
#verify_clean release_values
#verify_clean back_values
#verify_clean copies
#verify_clean product
#verify_clean subtract
#verify_clean release
#verify_clean back

end FormalRV.Audit.Gidney2025.HoareLoop3A2Callees
