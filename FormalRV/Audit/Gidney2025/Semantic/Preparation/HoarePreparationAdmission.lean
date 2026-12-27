import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftAdmission
import FormalRV.Audit.Gidney2025.Semantic.Preparation.GradientPrep

/-!
# Caller admission for the two state-preparation rows

This module discharges caller admission for the two state-preparation rows in the canonical program. All
bounds come from the parsed top guard: `scatter_pre_of_top` derives the mask preparation's guard and
`gradient_pre_of_top` derives the gradient preparation's guard, with `g` bound to `gradBits`. State handoffs
and outcomes are separate obligations.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoarePreparationAdmission
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gTopReq gScatterBandReq)

/-- The mask preparation's complete guard follows from the top guard. -/
theorem scatter_pre_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs F c gTopReq.requires) : gScatterBandReq.pre gDefs F c := by
  have hf : SProp'.holds gDefs F c
      (.and (.cmp .lt (.lit 0) (.var "maskBits"))
        (.and (.cmp .le (.var "maskBits") (.add (.var "f") (.lit 1)))
          (.cmp .le (.add (.add (.var "accBase") (.mul (.lit 3)
            (.add (.var "f") (.lit 1)))) (.lit 1)) (.var "dim")))) := by
    unfold gTopReq at htop
    simp only [SProp'.holds] at htop ⊢
    tauto
  have hh := hf
  simp only [SProp'.holds, CmpOp.rel, evalF_add_any, evalF_mul_any, evalF_var_any,
    evalF_lit_any, hv, ← Nat.cast_add, ← Nat.cast_mul, toI_natCast] at hh
  norm_cast at hh
  show ∀ α : ℕ → ℂ, _
  intro α
  let ca : Ctx := { c with amps := ("α", α) :: c.amps }
  have hva : ∀ name, ca.lookupVar name = (v name : ℂ) := hv
  change SProp'.holds gDefs F ca
    (.and (.cmp .lt (.lit 0) (.var "maskBits"))
      (.allLt "k" (.var "maskBits") (.cmp .lt
        (.add (.add (.var "accBase") (.mul (.lit 3) (.var "k"))) (.lit 1)) (.var "dim"))))
  refine ⟨holds_lt _ _ _ _ _ 0 (v "maskBits") (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ (hva "maskBits")) (by omega), ?_⟩
  intro k hk
  rw [valN_toN (valN_var _ _ _ _ _ (hva "maskBits"))] at hk
  have vk (name : String) (hne : name ≠ "k") :
      (ca.withVar "k" (k : ℂ)).lookupVar name = (v name : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar, Ne.symm hne] using! hva name
  exact holds_lt _ _ _ _ _ (v "accBase" + 3 * k + 1) (v "dim")
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (vk "accBase" (by decide)))
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])))) (evalF_lit_any _ _ _ _))
    (valN_var _ _ _ _ _ (vk "dim" (by decide))) (by omega)

/-- The actual gradient call binds g to gradBits. Its entire row guard is derived. -/
theorem gradient_pre_of_top (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (htop : SProp'.holds gDefs F c gTopReq.requires) :
    SemanticProof.gGradReq.pre gDefs F (c.withVar "g" (v "gradBits" : ℂ)) := by
  obtain ⟨_, _, hg, hab, hgt, he, ht, _⟩ := HoareQftAdmission.bounds_of_top F c v hv htop
  show ∀ α : ℕ → ℂ, _
  intro α
  let cg : Ctx := { c.withVar "g" (v "gradBits" : ℂ) with
    amps := ("α", α) :: (c.withVar "g" (v "gradBits" : ℂ)).amps }
  have vg : cg.lookupVar "g" = (v "gradBits" : ℂ) := by simp [cg, Ctx.withVar, Ctx.lookupVar]
  have vb : cg.lookupVar "gradBase" = (v "gradBase" : ℂ) := by
    simpa [cg, Ctx.withVar, Ctx.lookupVar] using! hv "gradBase"
  change SProp'.holds gDefs F cg
    (.and (.cmp .lt (.lit 0) (.var "g"))
      (.allLt "k" (.var "g") (.cmp .lt
        (.add (.add (.var "gradBase") (.mul (.lit 3) (.var "k"))) (.lit 1)) (.var "dim"))))
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ vg) (by omega), ?_⟩
  intro k hk
  rw [valN_toN (valN_var _ _ _ _ _ vg)] at hk
  have vk (name : String) (hne : name ≠ "k") (hng : name ≠ "g") :
      (cg.withVar "k" (k : ℂ)).lookupVar name = (v name : ℂ) := by
    simpa [cg, Ctx.withVar, Ctx.lookupVar, Ne.symm hne, Ne.symm hng] using! hv name
  exact holds_lt _ _ _ _ _ (v "gradBase" + 3 * k + 1) (v "dim")
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (vk "gradBase" (by decide) (by decide)))
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])))) (evalF_lit_any _ _ _ _))
    (valN_var _ _ _ _ _ (vk "dim" (by decide) (by decide))) (by omega)

#verify_clean scatter_pre_of_top
#verify_clean gradient_pre_of_top
end FormalRV.Audit.Gidney2025.HoarePreparationAdmission
