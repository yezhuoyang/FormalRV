import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureValues
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance

/-!
# Forgetting and the final family of the `gQftMeasure` readout

This module keeps label-level lemmas for the `gQftMeasure` row: forgetting agrees on labels that agree off
the forgotten wires (`forgetRest_outerOf_congr`, `forgetRest_superOf_congr`), the final family as a sum over
the gradient value alone (`state_w`), and the exact output holding the outcome word on its record slots
(`final_cells`). Its sections for the semantic row and for the parsed contract bound to the actual call are
empty: this module does not prove that row, which is to be rebuilt through the parsed pre/postconditions
rather than through callee bodies or callee-body locality.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareQftMeasureRow

open scoped Classical
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisForget
open FormalRV.QParamSpec.CallFrame (satCells satCells_of_sub)
open FormalRV.QParamSpec.SeqBasisWriter (cellsProj cellsProj_cons cellsProj_nil)
open FormalRV.QParamSpec.BasisMixedEventDistance (forgetRest_normalized_mix)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.QParamSpec.Basis (mix)
open ResourceProof (gDefs gGadgets gQftReq)
open HoareQftMeasureLowering (command Geometry Outside command_comOK call_lower adderRec)
open HoareQftMeasureState
open HoareQftMeasureSteps
open HoareQftMeasureValues
open HoareQftStageContract (cellsProj_mul_of_satCells)

/-! ## §1 FORGETTING AGREES ON LABELS THAT AGREE OFF THE FORGOTTEN WIRES -/

theorem resetAt_outerOf (dim w : Nat) (hw : w < dim) (f g : Nat → Bool) (hfg : f w = g w) :
    c_eval (resetAt dim w) (outerOf dim f g) =
      outerOf dim (update f w false) (update g w false) := by
  have key : ∀ (a : Nat → Bool) (b : Bool), a w = b →
      (if b then update a w (!b) else a) = update a w false := by
    intro a b hab
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [← hab]
      exact (update_self a w).symm
    · rfl
  show c_eval (writeCell dim w w) (outerOf dim f g) = _
  rw [writeCell_pair_channel dim w w hw hw, hfg, if_pos rfl, one_smul, key f (g w) hfg,
    key g (g w) rfl]

theorem forgetRest_outerOf_congr (dim : Nat) : ∀ (rs : List Nat) (f g f' g' : Nat → Bool),
    (∀ w ∈ rs, w < dim) → (∀ w ∈ rs, f w = g w) → (∀ w ∈ rs, f' w = g' w) →
    (∀ w, w ∉ rs → f w = f' w ∧ g w = g' w) →
    forgetRest dim rs (outerOf dim f g) = forgetRest dim rs (outerOf dim f' g')
  | [], f, g, f', g', _, _, _, hout => by
    rw [forgetRest_nil, forgetRest_nil]
    have hf : f = f' := funext (fun w ↦ (hout w List.not_mem_nil).1)
    have hg : g = g' := funext (fun w ↦ (hout w List.not_mem_nil).2)
    rw [hf, hg]
  | w :: t, f, g, f', g', hlt, hfg, hfg', hout => by
    rw [forgetRest_cons, forgetRest_cons,
      resetAt_outerOf dim w (hlt w List.mem_cons_self) f g (hfg w List.mem_cons_self),
      resetAt_outerOf dim w (hlt w List.mem_cons_self) f' g' (hfg' w List.mem_cons_self)]
    apply forgetRest_outerOf_congr dim t
    · intro w' hw'; exact hlt w' (List.mem_cons_of_mem _ hw')
    · intro w' hw'
      by_cases h : w' = w
      · subst h; simp
      · rw [update_neq _ _ _ _ h, update_neq _ _ _ _ h]
        exact hfg w' (List.mem_cons_of_mem _ hw')
    · intro w' hw'
      by_cases h : w' = w
      · subst h; simp
      · rw [update_neq _ _ _ _ h, update_neq _ _ _ _ h]
        exact hfg' w' (List.mem_cons_of_mem _ hw')
    · intro w' hw'
      by_cases h : w' = w
      · subst h; simp
      · rw [update_neq _ _ _ _ h, update_neq _ _ _ _ h, update_neq _ _ _ _ h,
          update_neq _ _ _ _ h]
        exact hout w' (by simp [h, hw'])

theorem forgetRest_superOf_congr {ι : Type} (dim : Nat) (rs : List Nat) (S : Finset ι)
    (α : ι → ℂ) (F F' : ι → Nat → Bool) (hlt : ∀ w ∈ rs, w < dim)
    (hF : ∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ rs, F x w = F y w)
    (hF' : ∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ rs, F' x w = F' y w)
    (hoff : ∀ x ∈ S, ∀ w, w ∉ rs → F x w = F' x w) :
    forgetRest dim rs (superOf dim S α F) = forgetRest dim rs (superOf dim S α F') := by
  unfold forgetRest superOf
  rw [c_eval_finset_sum, c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [c_eval_finset_sum, c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun y hy ↦ ?_)
  rw [c_eval_smul, c_eval_smul]
  congr 1
  exact forgetRest_outerOf_congr dim rs _ _ _ _ hlt (hF x hx y hy) (hF' x hx y hy)
    (fun w hw ↦ ⟨hoff x hx w hw, hoff y hy w hw⟩)

theorem mem_restWires_of (dim : Nat) (ws : List Nat) (q : Nat) (hq : q < dim) (hn : q ∉ ws) :
    q ∈ restWires dim ws := by
  simp [restWires, List.mem_filter, List.mem_range, hq, hn]

/-! ## §2 THE FINAL FAMILY -/

/-- the final family, as a sum over the gradient value alone -/
theorem state_w (Q : Inst) :
    state Q Q.w = superOf Q.dim (Finset.range (2 ^ Q.g)) (fun k ↦ amp Q Q.w 0 k)
      (fun k ↦ lab Q Q.w Q.w 0 k) := by
  unfold state S
  rw [Nat.sub_self, pow_zero, superOf_eq_ket, superOf_eq_ket, Finset.sum_product,
    Finset.sum_range_one]

def slotCells (Q : Inst) : List (Nat × Bool) :=
  (List.range Q.w).map (fun i ↦ (Q.cb + i, Q.r.testBit i))

theorem slotCells_lt (Q : Inst) (G : Geo Q) : ∀ p ∈ slotCells Q, p.1 < Q.dim := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  rw [List.mem_range] at hi
  have := G.cb_dim
  show Q.cb + i < Q.dim
  omega

theorem allRecs_lt (Q : Inst) (G : Geo Q) : ∀ q ∈ allRecs Q, q < Q.dim := by
  intro q hq
  obtain ⟨t, i, ht, hi, rfl⟩ := (mem_allRecs Q q).mp hq
  have := G.cb_dim
  have hle : t * (Q.g - 1) + (Q.g - 1) ≤ (Q.w - 1) * (Q.g - 1) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  show Q.cb + Q.w + (1 + t - 1) * (Q.g - 1) + i < Q.dim
  rw [show 1 + t - 1 = t by omega]
  omega

theorem allRecs_slot (Q : Inst) (q : Nat) (hq : q ∈ allRecs Q) :
    ∃ i, Q.w ≤ i ∧ q = Q.cb + i := by
  obtain ⟨t, i, ht, hi, rfl⟩ := (mem_allRecs Q q).mp hq
  exact ⟨Q.w + (1 + t - 1) * (Q.g - 1) + i, by omega, by unfold adderRec; omega⟩

theorem rail1_mem_outW (Q : Inst) (j : Nat) (hj : j < Q.g) : rail1 Q j ∈ outW Q := by
  simp only [outW, List.mem_append, mem_strideWires]
  exact Or.inl (Or.inl (Or.inr ⟨j, hj, by unfold rail1; ring⟩))

/-- the exact output holds the outcome word on its record slots -/
theorem final_cells (Q : Inst) (G : Geo Q) :
    satCells Q.dim (slotCells Q)
      ((1 / 2 : ℂ) ^ ((Q.w - 1) * (Q.g - 1)) • mix Q.dim (allRecs Q) (state Q Q.w)) := by
  apply satCells_smul
  apply mix_preserves_cells Q.dim (slotCells Q) (allRecs Q) ?_
  · unfold state superOf
    apply satCells_sum; intro x _
    apply satCells_sum; intro y _
    apply satCells_smul
    apply satCells_outerOf _ (slotCells_lt Q G)
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      rw [List.mem_range] at hi
      exact lab_rec Q G _ _ _ _ _ hi
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      rw [List.mem_range] at hi
      exact lab_rec Q G _ _ _ _ _ hi
  · intro w hw p hp
    obtain ⟨i, hwi, rfl⟩ := allRecs_slot Q w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hj
    show Q.cb + i ≠ Q.cb + j
    omega

/-! ## §3 THE SEMANTIC ROW -/


/-! ## §4 THE PARSED CONTRACT, BOUND TO THE ACTUAL CALL -/


#verify_clean forgetRest_superOf_congr
#verify_clean final_cells

end FormalRV.Audit.Gidney2025.HoareQftMeasureRow
