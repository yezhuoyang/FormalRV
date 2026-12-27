import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Family
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3Geometry

/-!
# Source family contexts of the A2 step

This module shows that instantiating each source family index preserves the physical step layout: the
index's values `values` extend the step's values (`context_values`), changing precisely the five source
binder values, and keep the layout (`layout`); `mem_indices` characterises the family's index set.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Contexts

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open HoareLoop3A2Family (Index context indices)
open HoareLoop3LookupContract (StepLayout)

def values (v : String → Nat) (p : Index) : String → Nat
  | "z" => p.1
  | "addr" => p.2.1
  | "x" => p.2.2.1
  | "y" => p.2.2.2.1
  | "b" => p.2.2.2.2
  | s => v s

theorem context_values (c : Ctx) (v : String → Nat) (p : Index)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    ∀ s, (context c p).lookupVar s = (values v p s : ℂ) := by
  intro s
  by_cases hz : s = "z"
  · subst s; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  by_cases ha : s = "addr"
  · subst s; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  by_cases hx : s = "x"
  · subst s; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  by_cases hy : s = "y"
  · subst s; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  by_cases hb : s = "b"
  · subst s; simp [context, values, Ctx.lookupVar, Ctx.withVar]
  simpa [context, values, Ctx.lookupVar, Ctx.withVar, hz, ha, hx, hy, hb,
    Ne.symm hz, Ne.symm ha, Ne.symm hx, Ne.symm hy, Ne.symm hb] using! hv s

theorem layout (v : String → Nat) (p : Index) (h : StepLayout v) :
    StepLayout (values v p) := by
  rcases h with ⟨⟨⟨hw, hsep, hfit⟩, hwork, hrec, hslot⟩, hk, hd, ha, hp, hx, hy⟩
  exact ⟨⟨⟨hw, hsep, hfit⟩, hwork, hrec, hslot⟩, hk, hd, ha, hp, hx, hy⟩

theorem mem_indices (v : String → Nat) (p : Index) : p ∈ indices v ↔
    p.1 < 2 ^ v "dim" ∧ p.2.1 < 2 ^ (2 * v "w3") ∧
      p.2.2.1 < 2 ^ v "w3" ∧ p.2.2.2.1 < 2 ^ v "w3" ∧
        p.2.2.2.2 < 2 ^ (v "ell" + 1) := by
  simp [indices]

#verify_clean context_values
#verify_clean layout
#verify_clean mem_indices

end FormalRV.Audit.Gidney2025.HoareLoop3A2Contexts
