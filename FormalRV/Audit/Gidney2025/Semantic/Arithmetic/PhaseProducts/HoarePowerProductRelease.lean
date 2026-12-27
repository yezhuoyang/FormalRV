import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductFamilyRows

/-!
# Coherent release clause and its parsed call

This module proves the coherent `powerProductRelease` row and its parsed call, including width zero: the
source fields and bounds (`release_fields`, `keep_bound_value`, `source_bounds`), the row `block` and the
parsed call `parsed_block`, with the witness context `releaseWitnessCtx` and `small_requires`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoarePowerProductRelease

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareProductFamily (family writer)
open HoareProductReleaseFamily (keepBase keepValues keep_lookup)

qparmspec_def releaseReq from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "powerProductRelease"

theorem release_fields :
    releaseReq.binders = [("keep", some (.add
      (.sub (.var "cb") (.add (.var "ppBase") (.pow (.lit 2) (.var "k")))) (.lit 1))),
      ("α", none)] ∧
    releaseReq.assumes = some { ket := family "dim" HoareProductReleaseFamily.spectatorInput } ∧
    releaseReq.ensures =
      some { ket := family "dim" (HoareProductReleaseFamily.spectatorOutput false) } := by
  exact ⟨rfl, rfl, rfl⟩

theorem keep_bound_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb") :
    SExpr.evalF gDefsHere F c (.add
      (.sub (.var "cb") (.add (.var "ppBase") (.pow (.lit 2) (.var "k")))) (.lit 1)) =
      ((v "cb" - (v "ppBase" + 2 ^ v "k") + 1 : Nat) : ℂ) := by
  have va (n : String) := valN_var gDefsHere F c n (v n) (hv n)
  exact evalF_add_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (va "cb")
    (evalF_add_nat _ _ _ _ _ _ _ (va "ppBase")
      (valN_pow _ _ _ _ _ 2 (v "k") (evalF_lit_any _ _ _ _) (va "k"))) hcb)
    (evalF_lit_any _ _ _ _)

theorem source_bounds (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hr : SProp'.holds gDefsHere (F + 2) c releaseReq.requires) :
    v "addrBase" + v "k" ≤ v "ppBase" ∧ v "ppBase" + 2 ^ v "k" ≤ v "cb" ∧
      v "cb" + (2 ^ v "k" - v "k" - 1) ≤ v "dim" := by
  change _ ∧ _ ∧ _ at hr
  have va (n : String) := valN_var gDefsHere (F + 2) c n (v n) (hv n)
  exact ⟨le_of_holds _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (va _) (va _)) (va _) hr.1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (va _)
      (valN_pow _ _ _ _ _ 2 (v "k") (evalF_lit_any _ _ _ _) (va _))) (va _) hr.2.1,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (va _)
      (width_value (F + 2) c _ (hv _))) (va _) hr.2.2⟩

/-- Actual source assumes/ensures on every state, with no prepared-input restriction. -/
theorem block (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    Block releaseReq gDefsHere (F + 2) c (v "dim")
      (PPRelease.ppReleaseCom (v "dim") (v "k") (v "addrBase")
        (v "ppBase") (v "cb") PPRelease.lamCZ) := by
  unfold Block
  rw [release_fields.1]
  intro keep hk α hr
  let vv := keepValues v keep
  let cc : Ctx := { c.withVar "keep" (keep : ℂ) with amps := ("α", α) :: c.amps }
  have hc : ∀ n, cc.lookupVar n = (vv n : ℂ) := keep_lookup c v hv keep
  obtain ⟨hsep, hcb, hfit⟩ := source_bounds F cc vv hc hr
  have hb := keep_bound_value (F + 2) c v hv hcb
  rw [valN_toN hb] at hk
  have hp : vv "ppBase" + 2 ^ vv "k" ≤ keepBase vv := Nat.le_add_right _ _
  have hm : keepBase vv ≤ vv "cb" := by
    change v "ppBase" + 2 ^ v "k" + keep ≤ v "cb"
    change v "ppBase" + 2 ^ v "k" ≤ v "cb" at hcb
    omega
  exact HoareProductFamilyRows.spectator_release_blockAt releaseReq F cc vv hc hsep hp hm
    hfit release_fields.2.1 release_fields.2.2

theorem parsed_block (F fuel : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (aenv : ArrEnv) (env : VarEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt ResourceProof.gGadgets aenv (fuel + 10) env (.call "powerProductRelease"
        [.lit (v "k"), .lit (v "addrBase"), .lit (v "ppBase"), .lit (v "cb")] .idM)).toBaseCom
          aenv (v "dim") env 0 = some C ∧
      Block releaseReq gDefsHere (F + 2) c (v "dim") C := by
  refine ⟨_, ?_, block F c v hv⟩
  exact HoarePowerProductRelease.parsed_call_lower ..

private def releaseWitnessCtx (k : Nat) : Ctx :=
  { vars := [("k", (k : ℂ)), ("addrBase", 0), ("ppBase", (k : ℂ)),
      ("cb", ((k + 2 ^ k : Nat) : ℂ)),
      ("dim", ((k + 2 ^ k + (2 ^ k - k - 1) : Nat) : ℂ))] }

/-- The actual guard admits both the empty-address case and a measured release tree. -/
theorem small_requires : releaseReq.pre gDefsHere 2 (releaseWitnessCtx 0) ∧
    releaseReq.pre gDefsHere 2 (releaseWitnessCtx 2) := by
  have admitted (k keep : Nat) (alpha : Nat → ℂ) :
      SProp'.holds gDefsHere 2
        ({ (releaseWitnessCtx k).withVar "keep" (keep : ℂ)
          with amps := [("α", alpha)] } : Ctx)
        releaseReq.requires := by
    let c : Ctx := { (releaseWitnessCtx k).withVar "keep" (keep : ℂ)
      with amps := [("α", alpha)] }
    have hk : SExpr.evalF gDefsHere 2 c (.var "k") = (k : ℂ) :=
      valN_var _ _ _ _ _ rfl
    have hab := valN_var gDefsHere 2 c "addrBase" 0
      (by simpa only [Nat.cast_zero] using! (show c.lookupVar "addrBase" = 0 from rfl))
    have hpp := valN_var gDefsHere 2 c "ppBase" k rfl
    have hcb := valN_var gDefsHere 2 c "cb" (k + 2 ^ k) rfl
    have hdim := valN_var gDefsHere 2 c "dim" (k + 2 ^ k + (2 ^ k - k - 1)) rfl
    have hp : SExpr.evalF gDefsHere 2 c (.pow (.lit 2) (.var "k")) =
        ((2 ^ k : Nat) : ℂ) := valN_pow _ _ _ _ _ 2 k (evalF_lit_any _ _ _ _) hk
    change _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_⟩
    · exact holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hab hk) hpp
        (by omega)
    · exact holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hpp hp) hcb (Nat.le_refl _)
    · exact holds_le _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ hcb (width_value 2 c k rfl)) hdim (Nat.le_refl _)
  exact ⟨fun keep _ alpha ↦ admitted 0 keep alpha, fun keep _ alpha ↦ admitted 2 keep alpha⟩

#verify_clean release_fields
#verify_clean keep_bound_value
#verify_clean source_bounds
#verify_clean block
#verify_clean parsed_block
#verify_clean small_requires

end FormalRV.Audit.Gidney2025.HoarePowerProductRelease
