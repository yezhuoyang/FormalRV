import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareRequirements
import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings
import FormalRV.Verifier.ProofGate

/-!
# Admission of both Fourier-measurement rows from the program guard

This module derives the admission of both Fourier-measurement rows from the parsed program guard. The
contexts (`callCtx`) use physical record coordinates, with record rebasing applied once: `bounds_of_top`
derives the two layouts and record bounds without circuit or outcome facts, and `both_preconditions_of_top`
derives both parsed row guards at their call coordinates. The module proves admission only; it assumes no
measurement correctness or success bound.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareQftAdmission
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq)
open HoareRequirements (qftSpec)

private def fields : SProp' :=
  ([.cmp .eq (.add (.var "mx") (.var "my")) (.var "m"),
    .cmp .le (.lit 1) (.var "mx"), .cmp .le (.lit 1) (.var "my"),
    .cmp .le (.lit 2) (.var "gradBits"), .cmp .eq (.var "gradBase") (.var "dlogBase"),
    .cmp .le (.var "gradBits") (.var "D"),
    .cmp .le (.add (.var "expBase") (.var "m")) (.var "dlogBase"),
    .cmp .le (.add (.var "dlogBase") (.mul (.lit 3) (.add (.var "D") (.lit 2)))) (.var "accBase"),
    .cmp .le (.add (.var "accBase") (.mul (.lit 3) (.add (.var "f") (.lit 2)))) (.var "resBase"),
    .cmp .le (.add (.var "resBase") (.mul (.lit 3) (.add (.var "ell") (.lit 2)))) (.var "helpBase"),
    .cmp .le (.add (.var "helpBase") (.mul (.lit 3) (.add (.var "ell") (.lit 2)))) (.var "addrBase"),
    .cmp .le (.add (.var "addrBase") (.var "w1")) (.var "ppBase"),
    .cmp .le (.add (.var "ppBase") (.pow (.lit 2) (.var "w1"))) (.var "top"),
    .cmp .le (.var "top") (.var "dim"),
    .cmp .le (.add (.add (.add (.add (.add (.var "top") (.var "cb")) (.var "mx"))
      (.mul (.sub (.var "mx") (.lit 1)) (.sub (.var "gradBits") (.lit 1)))) (.var "my"))
      (.mul (.sub (.var "my") (.lit 1)) (.sub (.var "gradBits") (.lit 1)))) (.var "recBase"),
    .cmp .le (.add (.var "recBase") (.mul (.var "P")
      (.add (.mul (.sub (.var "W3a") (.lit 2)) (.var "W3b")) (.lit 2)))) (.var "recTop"),
    .cmp .le (.lit 2) (.var "W3a"), .cmp .le (.var "recTop") (.var "dim")] : List SProp').foldr .and .tt

/-- No circuit or outcome facts are needed for the two layouts and record bounds. -/
theorem bounds_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs F c gTopReq.requires) :
    0 < v "mx" ∧ 0 < v "my" ∧ 2 ≤ v "gradBits" ∧
      v "expBase" + v "mx" + v "my" ≤ v "gradBase" ∧ v "gradBase" + 3 * v "gradBits" ≤ v "top" ∧
      v "expBase" + v "mx" + v "my" ≤ v "top" ∧ v "top" ≤ v "dim" ∧
      v "top" + v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) +
        v "my" + (v "my" - 1) * (v "gradBits" - 1) ≤ v "dim" := by
  have hf : SProp'.holds gDefs F c fields := by
    unfold gTopReq at htop
    simp only [fields, List.foldr, SProp'.holds] at htop ⊢
    tauto
  have hx : 1 ≤ v "mx" := by
    apply le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "mx"))
    exact hf.2.1
  have hy : 1 ≤ v "my" := by
    apply le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "my"))
    exact hf.2.2.1
  have hg : 2 ≤ v "gradBits" := by
    apply le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "gradBits"))
    exact hf.2.2.2.1
  have ha : 2 ≤ v "W3a" := by
    have hh : SProp'.holds gDefs F c (.cmp .le (.lit 2) (.var "W3a")) := by
      simp only [fields, List.foldr, SProp'.holds] at hf ⊢
      tauto
    exact le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "W3a")) hh
  have hpow := valN_pow gDefs F c (.lit 2) (.var "w1") 2 (v "w1")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "w1"))
  simp only [fields, List.foldr, SProp'.holds, CmpOp.rel, hpow,
    evalF_add_any, evalF_mul_any, evalF_sub_any, evalF_var_any, evalF_lit_any, hv,
    ← Nat.cast_sub hx, ← Nat.cast_sub hy, ← Nat.cast_sub (show 1 ≤ v "gradBits" by omega),
    ← Nat.cast_sub ha, ← Nat.cast_add, ← Nat.cast_mul, toI_natCast] at hf
  norm_cast at hf
  have hpt : v "ppBase" ≤ v "top" := by
    have hh : v "ppBase" + 2 ^ v "w1" ≤ v "top" := by tauto
    exact (Nat.le_add_right _ _).trans hh
  omega

/-- Local formals at a Fourier call. `cb` is already a physical wire here. -/
def callCtx (c : Ctx) (base w g cb : Nat) : Ctx :=
  (((c.withVar "base" (base : ℂ)).withVar "w" (w : ℂ)).withVar "g" (g : ℂ)).withVar "cb" (cb : ℂ)

theorem callCtx_record_base (c : Ctx) (base w g cb top : Nat)
    (ht : c.recBase = top) : (callCtx c base w g cb).recBase = top := ht

private theorem pre_of_bounds (de : DefEnv) (F : Nat) (c : Ctx)
    (dim base w gradBase g top cb : Nat)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hb : c.lookupVar "gradBase" = (gradBase : ℂ))
    (ht : c.lookupVar "top" = (top : ℂ))
    (hw : 0 < w) (hg : 2 ≤ g)
    (hgb : gradBase + 3 * g ≤ base ∨ (base + w ≤ gradBase ∧ gradBase + 3 * g ≤ top))
    (hwt : base + w ≤ top) (htd : top ≤ dim)
    (hcd : cb + w + (w - 1) * (g - 1) ≤ dim) (htc : top ≤ cb) :
    qftSpec.pre de F (callCtx c base w g cb) := by
  show ∀ r : Nat, _ → _
  intro r _
  show ∀ α : ℕ → ℂ, _
  intro α
  let cc : Ctx := { (callCtx c base w g cb).withVar "r" (r : ℂ) with
    amps := ("α", α) :: ((callCtx c base w g cb).withVar "r" (r : ℂ)).amps }
  have ld : cc.lookupVar "dim" = (dim : ℂ) := by simpa [cc, callCtx, Ctx.withVar, Ctx.lookupVar] using! hd
  have lb : cc.lookupVar "gradBase" = (gradBase : ℂ) := by simpa [cc, callCtx, Ctx.withVar, Ctx.lookupVar] using! hb
  have lt : cc.lookupVar "top" = (top : ℂ) := by simpa [cc, callCtx, Ctx.withVar, Ctx.lookupVar] using! ht
  have lw : cc.lookupVar "w" = (w : ℂ) := by simp [cc, callCtx, Ctx.withVar, Ctx.lookupVar]
  have lg : cc.lookupVar "g" = (g : ℂ) := by simp [cc, callCtx, Ctx.withVar, Ctx.lookupVar]
  have lbase : cc.lookupVar "base" = (base : ℂ) := by simp [cc, callCtx, Ctx.withVar, Ctx.lookupVar]
  have lcb : cc.lookupVar "cb" = (cb : ℂ) := by simp [cc, callCtx, Ctx.withVar, Ctx.lookupVar]
  change SProp'.holds de F cc qftSpec.requires
  unfold qftSpec
  simp only [SProp'.holds, CmpOp.rel, evalF_add_any, evalF_mul_any, evalF_sub_any,
    evalF_var_any, evalF_lit_any, ld, lb, lt, lw, lg, lbase, lcb,
    ← Nat.cast_sub (show 1 ≤ w by omega), ← Nat.cast_sub (show 1 ≤ g by omega),
    ← Nat.cast_add, ← Nat.cast_mul, toI_natCast]
  exact_mod_cast (show 0 < w ∧ 2 ≤ g ∧
    (gradBase + 3*g ≤ base ∨ (base + w ≤ gradBase ∧ gradBase + 3*g ≤ top)) ∧
    base + w ≤ top ∧ top ≤ dim ∧ cb + w + (w-1)*(g-1) ≤ dim ∧ top ≤ cb from
    ⟨hw, hg, hgb, hwt, htd, hcd, htc⟩)

/-- Both parsed row guards follow from the top guard at their respective call coordinates.
The top `cb` is a surface slot; adding `top` here is its single physical rebase. -/
theorem both_preconditions_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs F c gTopReq.requires) :
    qftSpec.pre gDefs F (callCtx c (v "expBase") (v "mx") (v "gradBits") (v "top" + v "cb")) ∧
      qftSpec.pre gDefs F (callCtx c (v "expBase" + v "mx") (v "my") (v "gradBits")
        (v "top" + v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1))) := by
  obtain ⟨hx, hy, hg, hab, hgt, hfit, htd, hrec⟩ := bounds_of_top F c v hv htop
  constructor
  · exact pre_of_bounds gDefs F c _ _ _ _ _ _ _ (hv "dim") (hv "gradBase") (hv "top")
      hx hg (Or.inr ⟨by omega, hgt⟩) (by omega) htd (by omega) (by omega)
  · exact pre_of_bounds gDefs F c _ _ _ _ _ _ _ (hv "dim") (hv "gradBase") (hv "top")
      hy hg (Or.inr ⟨by omega, hgt⟩) hfit htd hrec (by omega)

#verify_clean callCtx_record_base
#verify_clean bounds_of_top
#verify_clean both_preconditions_of_top
end FormalRV.Audit.Gidney2025.HoareQftAdmission
