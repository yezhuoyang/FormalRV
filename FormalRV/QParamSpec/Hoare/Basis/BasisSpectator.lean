import FormalRV.QParamSpec.Hoare.Coherent.CoherentFrame
import FormalRV.Core.PadAction.PadActionGateEntry.EntryFormulaAndBasisAction

/-!
# Basis spectators as products of padded X matrices

This module represents arbitrary basis spectators by products of the padded X matrices:
`spectatorFactors` lists the factors, `adjointFactors` their adjoints, and `spectatorFactors_vec` shows
that the product obtains any assignment on the spectator wires from the state with zero spectators. This
supplies the representation premise of the coherent contract frame rule.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.Basis (σx_conjTranspose)
open Matrix

def spectatorFactors (ws : List Nat) (f : BasisFn) :
    List (Nat × Matrix (Fin 2) (Fin 2) ℂ) :=
  ws.map (fun q ↦ (q, if f q then σx else 1))

noncomputable def adjointFactors (xs : List (Nat × Matrix (Fin 2) (Fin 2) ℂ)) :
    List (Nat × Matrix (Fin 2) (Fin 2) ℂ) :=
  (xs.map (fun p ↦ (p.1, p.2ᴴ))).reverse

/-- The reverse product of adjoint pads is the adjoint of the original product. -/
theorem adjointFactors_prod (dim : Nat) (xs : List (Nat × Matrix (Fin 2) (Fin 2) ℂ)) :
    ((adjointFactors xs).map (fun p ↦ pad_u dim p.1 p.2)).prod =
      ((xs.map (fun p ↦ pad_u dim p.1 p.2)).prod)ᴴ := by
  rw [Matrix.conjTranspose_list_prod]
  simp only [adjointFactors, List.map_reverse, List.map_map, Function.comp_def,
    pad_u_conjTranspose]

/-- Only listed wires occur in the spectator product. -/
theorem spectatorFactors_mem (ws : List Nat) (f : BasisFn)
    (p : Nat × Matrix (Fin 2) (Fin 2) ℂ) (hp : p ∈ spectatorFactors ws f) : p.1 ∈ ws := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hq

theorem adjointFactors_mem (xs : List (Nat × Matrix (Fin 2) (Fin 2) ℂ))
    (p : Nat × Matrix (Fin 2) (Fin 2) ℂ) (hp : p ∈ adjointFactors xs) :
    ∃ a ∈ xs, a.1 = p.1 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
  exact ⟨a, ha, rfl⟩

/-- Any assignment on the spectator wires is obtained from zero spectators by this product.
Agreement is required only on-device and outside the listed spectator wires. -/
theorem spectatorFactors_vec (dim : Nat) (ws : List Nat) (hn : ws.Nodup)
    (hf : ∀ q ∈ ws, q < dim) (f g : BasisFn)
    (hzero : ∀ q ∈ ws, g q = false)
    (hagrees : ∀ q, q < dim → q ∉ ws → f q = g q) :
    ((spectatorFactors ws f).map (fun p ↦ pad_u dim p.1 p.2)).prod * f_to_vec dim g =
      f_to_vec dim f := by
  induction ws generalizing f with
  | nil =>
    simp only [spectatorFactors, List.map_nil, List.prod_nil, Matrix.one_mul]
    apply FormalRV.SQIRPort.f_to_vec_congr
    intro q hq
    exact (hagrees q hq (List.not_mem_nil)).symm
  | cons q ws ih =>
    have hnd := List.nodup_cons.mp hn
    have hqdim := hf q List.mem_cons_self
    let f' := update f q false
    have heq : spectatorFactors ws f = spectatorFactors ws f' := by
      apply List.map_congr_left
      intro w hw
      have hwq : w ≠ q := fun h ↦ hnd.1 (h ▸ hw)
      simp only [f', update_neq _ _ _ _ hwq]
    have hih := ih hnd.2 (fun w hw ↦ hf w (List.mem_cons_of_mem _ hw)) f'
      (fun w hw ↦ hzero w (List.mem_cons_of_mem _ hw)) (by
        intro w hw hws
        by_cases hwq : w = q
        · subst w
          simp only [f', update_eq, hzero q List.mem_cons_self]
        · rw [show f' w = f w from update_neq _ _ _ _ hwq]
          exact hagrees w hw (by simpa only [List.mem_cons, not_or] using ⟨hwq, hws⟩))
    change pad_u dim q (if f q then σx else 1) *
      ((spectatorFactors ws f).map (fun p ↦ pad_u dim p.1 p.2)).prod * f_to_vec dim g = _
    rw [Matrix.mul_assoc, heq, hih]
    cases hbit : f q with
    | false =>
      have hself : f' = f := by simpa only [f', hbit] using update_self f q
      simp only [Bool.false_eq_true, if_false, pad_u_one hqdim, Matrix.one_mul, hself]
    | true =>
      rw [if_pos rfl, pad_u_σx_on_f_to_vec dim q hqdim]
      have hself : update f' q (!(f' q)) = f := by
        simp only [f', update_eq, Bool.not_false, update_idem]
        simpa only [hbit] using update_self f q
      rw [hself]

#verify_clean adjointFactors_prod
#verify_clean spectatorFactors_mem
#verify_clean adjointFactors_mem
#verify_clean spectatorFactors_vec

end FormalRV.QParamSpec.Hoare
