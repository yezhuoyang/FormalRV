import FormalRV.QParamSpec.Hoare.Record.RecordCovariance

/-!
# Measuring commands that relabel basis pairs and mix their records

`MixAct C P R A`: on every pair of basis labels satisfying `P`, the command `C` maps `|F⟩⟨G|` to
the uniform mixture over its records `R` of `|A F⟩⟨A G|` (`(1/2)^|R|` times SegCoh's `mix`).  A
measured adder, a lookup with measured AND releases and a measured unlookup all have this form.
It composes in sequence when the second command does not see the first one's records
(`MixAct.seq`), and along an ascending loop (`MixAct.asc`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Examples.Lookup.SegCohGeneric (mix mix_nil mix_append mix_smul XCov XCov_useq cEval_mix)
open FormalRV.QParam.ExE (comAsc)

/-- ★ `C` relabels each admitted basis pair by `A` and leaves its records `R` a uniform mixture -/
def MixAct {dim : Nat} (C : BaseCom dim) (P : (Nat → Bool) → Prop) (R : List Nat)
    (A : (Nat → Bool) → Nat → Bool) : Prop :=
  ∀ F G, P F → P G →
    c_eval C (outerOf dim F G) = (1 / 2 : ℂ) ^ R.length • mix dim R (outerOf dim (A F) (A G))

variable {dim : Nat}

/-- ★ two in sequence -/
theorem MixAct.seq {C₁ C₂ : BaseCom dim} {P₁ P₂ : (Nat → Bool) → Prop} {R₁ R₂ : List Nat}
    {A₁ A₂ : (Nat → Bool) → Nat → Bool} (h₁ : MixAct C₁ P₁ R₁ A₁) (h₂ : MixAct C₂ P₂ R₂ A₂)
    (hX : ∀ w ∈ R₁, XCov dim w C₂) (hP : ∀ F, P₁ F → P₂ (A₁ F)) :
    MixAct (Com.useq C₁ C₂) P₁ (R₁ ++ R₂) (fun F ↦ A₂ (A₁ F)) := by
  intro F G hF hG
  rw [c_eval_useq, h₁ F G hF hG, c_eval_smul,
    cEval_mix dim C₂ R₁ _ _ hX (h₂ _ _ (hP F hF) (hP G hG)), mix_smul, smul_smul, ← pow_add,
    ← mix_append, List.length_append]

/-- a command with the same channel has the same action -/
theorem MixAct.congr {C C' : BaseCom dim} {P : (Nat → Bool) → Prop} {R : List Nat}
    {A : (Nat → Bool) → Nat → Bool} (h : MixAct C P R A)
    (hC : ∀ ρ, c_eval C' ρ = c_eval C ρ) : MixAct C' P R A :=
  fun F G hF hG ↦ by rw [hC]; exact h F G hF hG

/-- a stronger precondition -/
theorem MixAct.mono {C : BaseCom dim} {P P' : (Nat → Bool) → Prop} {R : List Nat}
    {A : (Nat → Bool) → Nat → Bool} (h : MixAct C P R A) (hP : ∀ F, P' F → P F) :
    MixAct C P' R A :=
  fun F G hF hG ↦ h F G (hP F hF) (hP G hG)

/-- an action that agrees on the admitted labels -/
theorem MixAct.congr_act {C : BaseCom dim} {P : (Nat → Bool) → Prop} {R : List Nat}
    {A A' : (Nat → Bool) → Nat → Bool} (h : MixAct C P R A) (hA : ∀ F, P F → A F = A' F) :
    MixAct C P R A' :=
  fun F G hF hG ↦ by rw [← hA F hF, ← hA G hG]; exact h F G hF hG

/-- a pair action with no records is a `MixAct` -/
theorem MixAct.of_pair {C : BaseCom dim} {P : (Nat → Bool) → Prop}
    {A : (Nat → Bool) → Nat → Bool}
    (h : ∀ F G, P F → P G → c_eval C (outerOf dim F G) = outerOf dim (A F) (A G)) :
    MixAct C P [] A :=
  fun F G hF hG ↦ by rw [h F G hF hG, List.length_nil, pow_zero, one_smul, mix_nil]

/-- the records of the first `m` cells of a loop -/
def loopRecs (R : Nat → List Nat) (m : Nat) : List Nat := (List.range m).flatMap R

/-- the action of the first `m` cells -/
def loopAct (A : Nat → (Nat → Bool) → Nat → Bool) : Nat → (Nat → Bool) → Nat → Bool
  | 0, F => F
  | m + 1, F => A m (loopAct A m F)

/-- a label property every cell keeps is kept by the first `m` cells -/
theorem loopAct_inv (A : Nat → (Nat → Bool) → Nat → Bool) (Q : (Nat → Bool) → Prop)
    (h : ∀ j F, Q F → Q (A j F)) : ∀ m F, Q F → Q (loopAct A m F)
  | 0, _, hF => hF
  | m + 1, F, hF => h m _ (loopAct_inv A Q h m F hF)

theorem mem_loopRecs {R : Nat → List Nat} {m w : Nat} (h : w ∈ loopRecs R m) :
    ∃ j, j < m ∧ w ∈ R j := by
  simp only [loopRecs, List.mem_flatMap, List.mem_range] at h
  exact h

/-- ★ an ascending loop of measuring cells, each blind to the earlier cells' records -/
theorem MixAct.asc (cell : Nat → BaseCom dim) (P : Nat → (Nat → Bool) → Prop)
    (R : Nat → List Nat) (A : Nat → (Nat → Bool) → Nat → Bool) (n : Nat)
    (h : ∀ k, k < n → MixAct (cell k) (P k) (R k) (A k))
    (hX : ∀ k, k < n → ∀ w ∈ loopRecs R k, XCov dim w (cell k))
    (hP : ∀ k, k < n → ∀ F, P 0 F → P k (loopAct A k F)) :
    ∀ m, m ≤ n → MixAct (comAsc cell m) (P 0) (loopRecs R m) (loopAct A m)
  | 0, _ => fun F G _ _ ↦ by
      rw [show loopRecs R 0 = [] from rfl, List.length_nil, pow_zero, one_smul, mix_nil]
      exact c_eval_skip _
  | m + 1, hm => by
      have ih := MixAct.asc cell P R A n h hX hP m (by omega)
      intro F G hF hG
      show c_eval (cell m) (c_eval (comAsc cell m) _) = _
      rw [ih F G hF hG, c_eval_smul,
        cEval_mix dim _ _ _ _ (hX m (by omega))
          (h m (by omega) _ _ (hP m (by omega) F hF) (hP m (by omega) G hG)),
        mix_smul, smul_smul, ← pow_add, ← mix_append, ← List.length_append]
      simp only [loopRecs, List.range_succ, List.flatMap_append, List.flatMap_singleton, loopAct]

/-- ★ a loop whose cell `k` moves the closed-form labels `S k` to `S (k + 1)`, each cell blind to
the earlier cells' records -/
theorem MixAct.chain (cell : Nat → BaseCom dim) (P : (Nat → Bool) → Prop) (R : Nat → List Nat)
    (S : Nat → (Nat → Bool) → Nat → Bool) (n : Nat)
    (h : ∀ k, k < n → ∀ F G, P F → P G →
      c_eval (cell k) (outerOf dim (S k F) (S k G)) =
        (1 / 2 : ℂ) ^ (R k).length • mix dim (R k) (outerOf dim (S (k + 1) F) (S (k + 1) G)))
    (hX : ∀ k, k < n → ∀ w ∈ loopRecs R k, XCov dim w (cell k)) :
    ∀ m, m ≤ n → ∀ F G, P F → P G →
      c_eval (comAsc cell m) (outerOf dim (S 0 F) (S 0 G)) =
        (1 / 2 : ℂ) ^ (loopRecs R m).length • mix dim (loopRecs R m) (outerOf dim (S m F) (S m G))
  | 0, _, F, G, _, _ => by
      rw [show loopRecs R 0 = [] from rfl, List.length_nil, pow_zero, one_smul, mix_nil]
      exact c_eval_skip _
  | m + 1, hm, F, G, hF, hG => by
      have ih := MixAct.chain cell P R S n h hX m (by omega) F G hF hG
      show c_eval (cell m) (c_eval (comAsc cell m) _) = _
      rw [ih, c_eval_smul, cEval_mix dim _ _ _ _ (hX m (by omega)) (h m (by omega) F G hF hG),
        mix_smul, smul_smul, ← pow_add, ← mix_append, ← List.length_append]
      simp only [loopRecs, List.range_succ, List.flatMap_append, List.flatMap_singleton]

#verify_clean MixAct.chain
#verify_clean MixAct.seq
#verify_clean MixAct.asc

end FormalRV.QParamSpec.Hoare
