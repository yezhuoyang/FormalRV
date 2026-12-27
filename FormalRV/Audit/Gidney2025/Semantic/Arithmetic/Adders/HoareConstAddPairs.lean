import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddConsume
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs

/-!
# Placed constant-adder rows on pairs of labels

This module applies the placed constant adders' parsed rows to pairs of labels. Polarizing the row at four
amplitude tables gives every off-diagonal pair of family members (`row_on_tables`, `row_on_members`); any
label whose ancilla rails and record band are clean is a family member below `dim` (`canonical`,
`canonical_mem`, `labIn_canonical`), so the row acts on such pairs from the row alone (`row_on_clean`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareConstAddPairs

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (gDefs)
open HoareConstAddCoherent
open HoareConstAddConsume (row_on_superposition)

/-! ### Pairs of family members -/

/-- The placed row on any two amplitude tables over a finite family. -/
theorem row_on_tables (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag)
    {ι : Type} (S : Finset ι) (canon : ι → Index)
    (hcan : ∀ i ∈ S, canon i ∈ indices masked dim W)
    (rs : List Nat) (hrs : ∀ w, cb ≤ w → w < cb + (W - 1) → w ∈ rs) (C : BaseCom dim)
    (hB : underBinders gDefs F (row masked).binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc (row masked).requires → BlockAt (row masked) gDefs F cc dim C))
    (a a' : ι → ℂ) :
    let input := fun b : ι → ℂ ↦ ∑ i ∈ S, b i • f_to_vec dim
      (labIn masked off W cb flag (canon i).1 (canon i).2.1 (canon i).2.2)
    let output := fun b : ι → ℂ ↦ ∑ i ∈ S, b i • f_to_vec dim
      (labOut masked off W cb flag d (canon i).1 (canon i).2.1 (canon i).2.2)
    forgetRest dim rs (c_eval C (input a * (input a')ᴴ)) =
      forgetRest dim rs (output a * (output a')ᴴ) := by
  intro input output
  let ik : (ι → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
    ∑ i ∈ S, (LinearMap.proj i).smulRight
      (f_to_vec dim (labIn masked off W cb flag (canon i).1 (canon i).2.1 (canon i).2.2))
  let ok : (ι → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
    ∑ i ∈ S, (LinearMap.proj i).smulRight
      (f_to_vec dim (labOut masked off W cb flag d (canon i).1 (canon i).2.1 (canon i).2.2))
  have pure (b : ι → ℂ) := row_on_superposition masked F c dim off W cb d flag hv h S b canon
    hcan (fun i ↦ labIn masked off W cb flag (canon i).1 (canon i).2.1 (canon i).2.2)
    (fun _ _ ↦ rfl) rs hrs C hB
  have hc := marginal_pair_of_pure_family C rs ik ok (fun b ↦ by
    simpa only [ik, ok, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      superOf_eq_ket] using! pure b) a a'
  simpa only [ik, ok, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    using! hc

/-- The placed row on the pair of any two family members. -/
theorem row_on_members (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag)
    (p q : Index) (hp : p ∈ indices masked dim W) (hq : q ∈ indices masked dim W)
    (rs : List Nat) (hrs : ∀ w, cb ≤ w → w < cb + (W - 1) → w ∈ rs) (C : BaseCom dim)
    (hB : underBinders gDefs F (row masked).binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc (row masked).requires → BlockAt (row masked) gDefs F cc dim C)) :
    forgetRest dim rs (c_eval C (outerOf dim (labIn masked off W cb flag p.1 p.2.1 p.2.2)
      (labIn masked off W cb flag q.1 q.2.1 q.2.2))) =
      forgetRest dim rs (outerOf dim (labOut masked off W cb flag d p.1 p.2.1 p.2.2)
        (labOut masked off W cb flag d q.1 q.2.1 q.2.2)) := by
  classical
  have h := row_on_tables masked F c dim off W cb d flag hv h (Finset.univ : Finset Bool)
    (fun b ↦ if b then p else q) (fun b _ ↦ by cases b <;> simp [hp, hq]) rs hrs C hB
    (Pi.single true 1) (Pi.single false 1)
  simpa [outerOf, Fintype.sum_bool, Pi.single_apply] using! h

/-! ### Clean labels are family members -/

/-- The clean cells a member must meet: both ancilla rails and the record band. -/
def cells (off W cb : Nat) : List (Nat × Bool) :=
  (List.range W).flatMap (fun i ↦ [(off + 3 * i, false), (off + 3 * i + 2, false)]) ++
    (List.range (W - 1)).map (fun j ↦ (cb + j, false))

/-- A label's family index: its register word, its flag bit and its data word. -/
noncomputable def canonical (masked : Bool) (dim off W flag : Nat) (f : Nat → Bool) : Index :=
  (bitWord f dim, if masked then (if f (off + flag) then 1 else 0) else 0,
    bitWord (fun i ↦ f (off + 3 * i + 1)) W)

theorem canonical_mem (masked : Bool) (dim off W flag : Nat) (f : Nat → Bool) :
    canonical masked dim off W flag f ∈ indices masked dim W := by
  rw [mem_indices]
  refine ⟨bitWord_lt _ _, ?_, bitWord_lt _ _⟩
  cases masked
  · simp [canonical]
  · simp only [canonical, ite_true]
    split <;> omega

theorem labIn_canonical (masked : Bool) (dim off W cb flag : Nat)
    (h : LayoutAt masked dim off W cb flag)
    (f : Nat → Bool) (hf : ∀ p ∈ cells off W cb, f p.1 = p.2) (w : Nat) (hw : w < dim) :
    labIn masked off W cb flag (canonical masked dim off W flag f).1
      (canonical masked dim off W flag f).2.1 (canonical masked dim off W flag f).2.2 w = f w := by
  have hcell (p : Nat × Bool) (hp : p ∈ cells off W cb) := hf p hp
  have hra := h.records_after
  unfold labIn canonical
  dsimp only
  by_cases hin : off ≤ w ∧ w < off + 3 * W
  · rw [ite_eq_left hin]
    have hi : (w - off) / 3 < W := by omega
    by_cases h1 : (w - off) % 3 = 1
    · rw [ite_eq_left h1, testBit_bitWord _ _ _ hi]
      congr 1
      omega
    · rw [ite_eq_right h1]
      have hm : (w - off) % 3 = 0 ∨ (w - off) % 3 = 2 := by omega
      rcases hm with hm | hm
      · have := hcell (off + 3 * ((w - off) / 3), false) (by
          simp only [cells, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.mem_singleton]
          exact Or.inl ⟨(w - off) / 3, hi, Or.inl rfl⟩)
        rw [show off + 3 * ((w - off) / 3) = w by omega] at this
        exact this.symm
      · have := hcell (off + 3 * ((w - off) / 3) + 2, false) (by
          simp only [cells, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
            List.mem_singleton]
          exact Or.inl ⟨(w - off) / 3, hi, Or.inr (Or.inl rfl)⟩)
        rw [show off + 3 * ((w - off) / 3) + 2 = w by omega] at this
        exact this.symm
  rw [ite_eq_right hin]
  by_cases hfl : masked = true ∧ w = off + flag
  · rw [ite_eq_left hfl]
    obtain ⟨hm, rfl⟩ := hfl
    subst hm
    simp only [ite_true]
    split <;> simp_all
  rw [ite_eq_right hfl]
  by_cases hr : cb ≤ w ∧ w < cb + (W - 1)
  · rw [ite_eq_left hr]
    have := hcell (cb + (w - cb), false) (by
      simp only [cells, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨w - cb, by omega, rfl⟩)
    rw [show cb + (w - cb) = w by omega] at this
    exact this.symm
  rw [ite_eq_right hr]
  exact testBit_bitWord _ _ _ hw

/-- A family member meets the clean cells. -/
theorem labIn_cells (masked : Bool) (dim off W cb flag : Nat)
    (h : LayoutAt masked dim off W cb flag) (z s x : Nat) :
    ∀ p ∈ cells off W cb, labIn masked off W cb flag z s x p.1 = p.2 := by
  have hra := h.records_after
  intro p hp
  simp only [cells, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false, List.mem_map] at hp
  rcases hp with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩
  · unfold labIn; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · unfold labIn; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · unfold labIn
    rw [ite_eq_right (by omega), ite_eq_right (fun hf ↦ by
      obtain ⟨hm, he⟩ := hf
      have := h.flag_geometry hm
      omega), ite_eq_left (by omega)]

/-- A family member's family index reads back its own flag and data word. -/
theorem canonical_labIn (masked : Bool) (dim off W cb flag : Nat)
    (h : LayoutAt masked dim off W cb flag) (z s x : Nat)
    (hs : if masked then s < 2 else s = 0) (hx : x < 2 ^ W) :
    canonical masked dim off W flag (labIn masked off W cb flag z s x) =
      (bitWord (labIn masked off W cb flag z s x) dim, s, x) := by
  have hra := h.records_after
  unfold canonical
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · cases masked
    · simp only [Bool.false_eq_true, ite_false] at hs ⊢; exact hs.symm
    · simp only [ite_true] at hs ⊢
      have hfl := h.flag_geometry rfl
      have hv : labIn true off W cb flag z s x (off + flag) = s.testBit 0 := by
        unfold labIn
        rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]
      rw [hv]
      interval_cases s <;> simp
  · apply (bitWord_eq_iff _ _ _ hx).mpr
    intro j hj
    unfold labIn
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show (off + 3 * j + 1 - off) / 3 = j by omega]

/-- The placed row on the pair of any two clean labels; the output labels are the member
outputs at the labels' family indices. -/
theorem row_on_clean (masked : Bool) (F : Nat) (c : Ctx) (dim off W cb d flag : Nat)
    (hv : Values c dim off W cb d flag) (h : LayoutAt masked dim off W cb flag)
    (rs : List Nat) (hrs : ∀ w, cb ≤ w → w < cb + (W - 1) → w ∈ rs) (C : BaseCom dim)
    (hB : underBinders gDefs F (row masked).binders.tail c (fun cc ↦
      SProp'.holds gDefs F cc (row masked).requires → BlockAt (row masked) gDefs F cc dim C))
    (f g : Nat → Bool) (hf : ∀ p ∈ cells off W cb, f p.1 = p.2)
    (hg : ∀ p ∈ cells off W cb, g p.1 = p.2) :
    let pf := canonical masked dim off W flag f
    let pg := canonical masked dim off W flag g
    forgetRest dim rs (c_eval C (outerOf dim f g)) =
      forgetRest dim rs (outerOf dim (labOut masked off W cb flag d pf.1 pf.2.1 pf.2.2)
        (labOut masked off W cb flag d pg.1 pg.2.1 pg.2.2)) := by
  intro pf pg
  have ef : f_to_vec dim f = f_to_vec dim (labIn masked off W cb flag pf.1 pf.2.1 pf.2.2) :=
    f_to_vec_congr _ _ _ (fun w hw ↦
      (labIn_canonical masked dim off W cb flag h f hf w hw).symm)
  have eg : f_to_vec dim g = f_to_vec dim (labIn masked off W cb flag pg.1 pg.2.1 pg.2.2) :=
    f_to_vec_congr _ _ _ (fun w hw ↦
      (labIn_canonical masked dim off W cb flag h g hg w hw).symm)
  have hm := row_on_members masked F c dim off W cb d flag hv h pf pg
    (canonical_mem masked dim off W flag f) (canonical_mem masked dim off W flag g) rs hrs C hB
  simpa only [outerOf, ef, eg] using! hm

#verify_clean row_on_tables
#verify_clean row_on_members
#verify_clean canonical_mem
#verify_clean labIn_canonical
#verify_clean labIn_cells
#verify_clean canonical_labIn
#verify_clean row_on_clean

end FormalRV.Audit.Gidney2025.HoareConstAddPairs
