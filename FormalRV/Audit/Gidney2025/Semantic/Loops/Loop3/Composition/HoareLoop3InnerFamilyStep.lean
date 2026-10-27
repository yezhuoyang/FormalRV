import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3InnerFamily
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3InnerMarginal

/-!
# Branch-weight and packed-reading handoff between inner iterations

This module proves the exact branch-weight and packed-reading handoff for successive inner iterations.
`weight` is the branch weight, and `selected_target_succ` shows that the next selected family has exactly one
more factor of one half in density weight; `records` lists the saved records, placed by `records_fit` and
`records_outside`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3InnerFamilyStep

open FormalRV.Framework FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareLoop3InnerFamily (evolve)
open HoareLoop3A2InnerInvariant (accumulator)
open HoareLoop3InnerMarginal (selectedTarget)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

noncomputable def weight (k : Nat) : ℂ := (1 / 2) ^ k

theorem reading_low (k m n : Nat) (hm : m < 2 ^ k) :
    (m + 2 ^ k * n) % 2 ^ k = m := by
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

theorem reading_high (k m n : Nat) (hm : m < 2 ^ k) :
    (m + 2 ^ k * n) / 2 ^ k = n := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hm, Nat.zero_add]

/-- The next selected family has exactly one more factor of one half in density weight. -/
theorem selected_target_succ (T : Tables) (Q : Nat) (c : Ctx) (v : String → Nat) (j k m : Nat)
    {I : Type} (S : Finset I) (x r : I → Nat) (a : I → ℂ) (f : I → Nat → Bool)
    (hm : m < 2 ^ k) (n : Fin (2 ^ 1)) :
    weight k • selectedTarget T Q c v j k S (evolve T Q c v j S x r a f k m).1
        (evolve T Q c v j S x r a f k m).2 x r
        (fun i ↦ accumulator T v j k (x i) (r i)) n =
      weight (k + 1) • superOf (v "dim") S
        (evolve T Q c v j S x r a f (k + 1) (m + 2 ^ k * n.val)).1
        (evolve T Q c v j S x r a f (k + 1) (m + 2 ^ k * n.val)).2 := by
  rw [evolve, reading_low k m n.val hm, reading_high k m n.val hm]
  simp only [selectedTarget, smul_smul, weight, pow_succ]

def records (v : String → Nat) (j k : Nat) : List Nat :=
  (List.range k).map (HoareLoop3Layout.slot v j)

theorem records_length (v : String → Nat) (j k : Nat) : (records v j k).length = k := by
  simp [records]

theorem records_succ (v : String → Nat) (j k : Nat) :
    records v j (k + 1) = records v j k ++ [HoareLoop3Layout.slot v j k] := by
  simp only [records, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem records_fit (v : String → Nat) (h : HoareLoop3Layout.Layout v)
    (j k : Nat) (hj0 : 2 ≤ j) (hj : j < v "W3a") (hk : k ≤ v "W3b") :
    ∀ q ∈ records v j k, q < v "dim" := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi' := List.mem_range.mp hi
  exact (HoareLoop3Layout.step_records v h j i hj0 hj (by omega)).2.2.2.trans_le
    h.records_fit

theorem records_outside (v : String → Nat) (h : HoareLoop3Layout.Layout v)
    (j k : Nat) (hj0 : 2 ≤ j) (hj : j < v "W3a") (hk : k < v "W3b")
    (hs : HoareLoop3LookupContract.StepLayout (HoareLoop3Layout.values v j k)) :
    ∀ q ∈ records v j k, HoareLoop3A2Frame.Outside (HoareLoop3Layout.values v j k) q := by
  obtain ⟨hbase, hend, _, _⟩ := HoareLoop3Layout.step_records v h j k hj0 hj hk
  have hrec := h.local_before_persistent
  have hh := h.helper_address
  have ha := h.address_product
  have hp := h.product_records
  have hpcb : v "ppBase" ≤ v "cb" := (Nat.le_add_right _ _).trans hp
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi' := List.mem_range.mp hi
  have hlo : HoareLoop3Layout.localEnd v ≤ HoareLoop3Layout.slot v j i := by
    unfold HoareLoop3Layout.slot
    omega
  refine ⟨Or.inr (by
      change v "helpBase" + 3 * (v "ell" + 2) ≤ HoareLoop3Layout.slot v j i
      omega), ?_, ?_, ?_, ?_, Or.inr (by
      change HoareLoop3Layout.stepBase v j k + HoareLoop3Layout.stepSize v ≤
        HoareLoop3Layout.slot v j i
      omega), ?_⟩
  · intro t ht
    have hc := HoareLoop3CoherentCopies.control_before
      (HoareLoop3Layout.values v j k) hs true t ht
    change v "dlogBase" + 3 * (j * v "w3") + 1 + 3 * t < v "addrBase" at hc
    change HoareLoop3Layout.slot v j i ≠ v "dlogBase" + 3 * (j * v "w3") + 1 + 3 * t
    omega
  · intro t ht
    have hc := HoareLoop3CoherentCopies.control_before
      (HoareLoop3Layout.values v j k) hs false t ht
    change v "resBase" + 3 * (k * v "w3") + 1 + 3 * t < v "addrBase" at hc
    change HoareLoop3Layout.slot v j i ≠ v "resBase" + 3 * (k * v "w3") + 1 + 3 * t
    omega
  · intro t ht
    change t < 2 * v "w3" at ht
    change HoareLoop3Layout.slot v j i ≠ v "addrBase" + t
    omega
  · intro t ht
    change t < 2 ^ (2 * v "w3") at ht
    change HoareLoop3Layout.slot v j i ≠ v "ppBase" + t
    omega
  · change HoareLoop3Layout.slot v j i ≠ HoareLoop3Layout.slot v j k
    unfold HoareLoop3Layout.slot
    omega

#verify_clean reading_low
#verify_clean reading_high
#verify_clean selected_target_succ
#verify_clean records_length
#verify_clean records_succ
#verify_clean records_fit
#verify_clean records_outside

end FormalRV.Audit.Gidney2025.HoareLoop3InnerFamilyStep
