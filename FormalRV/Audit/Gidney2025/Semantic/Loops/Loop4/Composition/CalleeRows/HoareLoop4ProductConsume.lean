import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductActionConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Locality.HoareLoop4StepLabels

/-!
# Two fourth-step product calls consuming their coherent source row

The two fourth-step product calls consume their actual parsed coherent source row. `values` and `context` bind
each call, `compute_geometry` and `release_geometry` give the geometry, and `compute_low` and `compute_high`
evaluate the low and high product calls on a coherent family.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4ProductConsume

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open TransplantedLeafSpecs (g25PowerProductReq)
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareLoop4StepLowering
open HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout relW relWH)

def values (v : String → Nat) (high : Bool) : String → Nat
  | "k" => if high then rest v else half v
  | "addrBase" => if high then v "addrBase" + half v else v "addrBase"
  | "ppBase" => if high then v "ppBase" + 2 ^ half v else v "ppBase"
  | "cb" => if high then relBase v + relW v else relBase v
  | n => v n

noncomputable def context (c : Ctx) (v : String → Nat) (high : Bool) : Ctx :=
  { c with vars := (["k", "addrBase", "ppBase", "cb"].map
      (fun n ↦ (n, (values v high n : ℂ)))) ++ c.vars }

theorem context_values (c : Ctx) (v : String → Nat) (high : Bool)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    ∀ n, (context c v high).lookupVar n = (values v high n : ℂ) := by
  intro n
  by_cases hk : n = "k"
  · subst n; simp [context, Ctx.lookupVar]
  by_cases ha : n = "addrBase"
  · subst n; simp [context, Ctx.lookupVar]
  by_cases hp : n = "ppBase"
  · subst n; simp [context, Ctx.lookupVar]
  by_cases hc : n = "cb"
  · subst n; simp [context, Ctx.lookupVar]
  simpa [context, values, Ctx.lookupVar, hk, ha, hp, hc,
    Ne.symm hk, Ne.symm ha, Ne.symm hp, Ne.symm hc] using! hv n

theorem compute_geometry (v : String → Nat) (h : Layout v) (high : Bool) :
    0 < values v high "k" ∧
      values v high "addrBase" + values v high "k" ≤ values v high "ppBase" ∧
      values v high "ppBase" + 2 ^ values v high "k" ≤ values v high "dim" := by
  have hg := split_geo v h
  have hd := h.band_dim
  have hpl := Nat.two_pow_pos (half v)
  have hph := Nat.two_pow_pos (rest v)
  cases high <;> simp [values] <;> omega

theorem release_geometry (v : String → Nat) (h : Layout v) (high : Bool) :
    values v high "addrBase" + values v high "k" ≤ values v high "ppBase" ∧
      values v high "ppBase" + 2 ^ values v high "k" ≤ values v high "cb" ∧
      values v high "cb" + (2 ^ values v high "k" - values v high "k" - 1) ≤
        values v high "dim" := by
  have hg := split_geo v h
  have hb := bands v h
  have hd := h.band_dim
  have hp := h.half_pow
  have hrel := HoareLoop4StepCells.pos_rel v h
  have hpl := Nat.two_pow_pos (half v)
  have hph := Nat.two_pow_pos (rest v)
  cases high <;> simp [values]
  · unfold relW at hb
    omega
  · unfold relW relWH at *
    omega

section Compute
variable {ι : Type} (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
  (hv : ∀ n, c.lookupVar n = (v n : ℂ))
  (S : Finset ι) (α : ι → ℂ) (tanf : Nat → Nat)
  (sp : ι → Nat → Bool) (a r : ι → Nat) (m1 m m2 : Nat) (hm : m < 2)

include h hv hm

theorem compute_low
    (row : Block g25PowerProductReq gDefsHere (F + 2)
      (context c v false) (v "dim") (ppLCmd v)) :
    c_eval (ppLCmd v)
      (superOf (v "dim") S α (fun x ↦ g11 v tanf (sp x) (a x) (r x) m1 m m2)) =
        superOf (v "dim") S α (fun x ↦ g12 v tanf (sp x) (a x) (r x) m1 m m2) := by
  obtain ⟨hk, hsep, hfit⟩ := compute_geometry v h false
  apply HoareProductActionConsume.compute_on_action F (context c v false) (values v false)
    (context_values c v false hv) hk hsep hfit S α _ _ (ppLCmd v) row
  intro x hx j hj
  have hp := h.sum
  exact g11_pp v tanf (sp x) (a x) (r x) h m1 m m2 j hm (by
    change j < 2 ^ half v at hj
    exact hj.trans_le ((Nat.le_add_right _ _).trans hp))

theorem compute_high
    (row : Block g25PowerProductReq gDefsHere (F + 2)
      (context c v true) (v "dim") (ppHCmd v)) :
    c_eval (ppHCmd v)
      (superOf (v "dim") S α (fun x ↦ g12 v tanf (sp x) (a x) (r x) m1 m m2)) =
        superOf (v "dim") S α (fun x ↦ g13 v tanf (sp x) (a x) (r x) m1 m m2) := by
  obtain ⟨hk, hsep, hfit⟩ := compute_geometry v h true
  apply HoareProductActionConsume.compute_on_action F (context c v true) (values v true)
    (context_values c v true hv) hk hsep hfit S α _ _ (ppHCmd v) row
  intro x hx j hj
  change j < 2 ^ rest v at hj
  change g12 v tanf (sp x) (a x) (r x) m1 m m2 (v "ppBase" + 2 ^ half v + j) = false
  rw [g12_off v tanf (sp x) (a x) (r x) h m1 m m2 _
    (by rintro ⟨t, ht, he⟩; omega)]
  have hp := h.sum
  simpa only [Nat.add_assoc] using!
    g11_pp v tanf (sp x) (a x) (r x) h m1 m m2 (2 ^ half v + j) hm (by omega)

end Compute

#verify_clean context_values
#verify_clean compute_geometry
#verify_clean release_geometry
#verify_clean compute_low
#verify_clean compute_high

end FormalRV.Audit.Gidney2025.HoareLoop4ProductConsume
