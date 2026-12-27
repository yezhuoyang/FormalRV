import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3CoherentCopies
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2LoadedHandoff

/-!
# Copied address preserved through the corrected middle

The corrected middle preserves the copied address and its controls. The two final cascades therefore restore
the original address (`restores`), while all other retained spectator wires are framed through the actual
basis actions; `retained` names the retained wires, and `retained_off`, `final_off` and `uncopied_at` are the
frame facts.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3RetainedAddress

open FormalRV.QParamSpec.BasisRail
open HoareLoop3CoherentCopies
open HoareLoop3CopyContract (values)
open HoareLoop3LookupContract (StepLayout)
open HoareAnfLookupPrefix (loaded)
open HoareLoop3A2LoadedHandoff (loaded_carry loaded_frame)
open HoareAddNoCarryLabels (addAct final_rest)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_off)

noncomputable def retained (k bits off ab pp tOff : Nat) (tanf : Nat → Nat) (f : Nat → Bool) :=
  LookupPP.relAct k ab pp (bandOverW
    (addAct off (bits - 1) (loaded k (bits + 1) off ab pp tOff tanf f))
    (fun i ↦ off + 3 * i) (bits + 1) 0)

theorem retained_off (k bits off ab pp tOff : Nat) (tanf : Nat → Nat) (f : Nat → Bool)
    (hk : 0 < k) (hw : 1 ≤ bits) (hd : off + 3 * (bits + 2) ≤ ab) (ha : ab + k ≤ pp)
    (hc : ∀ i < bits + 1, f (off + (3 * i + 2)) = false)
    (q : Nat) (hq : q < off ∨ off + 3 * (bits + 2) ≤ q)
    (hp : q < pp ∨ pp + 2 ^ k ≤ q) :
    retained k bits off ab pp tOff tanf f q = f q := by
  unfold retained
  rw [GidneyEkera2021.SemanticProof.relAct_off k ab pp ha _ q (by
    rintro ⟨i, hi, he⟩; omega)]
  rw [bandOverW_off _ _ _ _ q (fun i hi ↦ by omega)]
  rw [final_rest off (bits - 1) _ (by
    intro i hi
    simpa only [Nat.add_assoc] using!
      loaded_carry k bits off ab pp tOff tanf f hk hd ha hc i (by omega))
    q (fun i hi ↦ by omega)]
  exact loaded_frame k bits off ab pp tOff tanf f hk hd ha q (fun i hi ↦ by omega) hp

theorem final_off (dim k bits off ab pp tOff cb rOff b m : Nat)
    (tanf : Nat → Nat) (f : Nat → Bool)
    (hk : 0 < k) (hw : 1 ≤ bits) (hd : off + 3 * (bits + 2) ≤ ab) (ha : ab + k ≤ pp)
    (hc : ∀ i < bits + 1, f (off + (3 * i + 2)) = false)
    (q : Nat) (hfit : q < dim) (hq : q < off ∨ off + 3 * (bits + 2) ≤ q)
    (hp : q < pp ∨ pp + 2 ^ k ≤ q) (hr : q < cb ∨ cb + bits ≤ q)
    (hs : q ≠ cb + rOff) :
    HoareModAddBackFamily.label off bits cb rOff
      (bitWord (retained k bits off ab pp tOff tanf f) dim) b m q = f q := by
  have hrail : ¬(off ≤ q ∧ q < off + 3 * (bits + 1)) := by omega
  have hflag : q ≠ off + ModAddBackRow.flagW bits := by unfold ModAddBackRow.flagW; omega
  have hrec : ¬(cb ≤ q ∧ q < cb + bits) := by omega
  simp only [HoareModAddBackFamily.label, ite_eq_right hs, HoareConstAddCoherent.labIn,
    ite_eq_right hrail, true_and, ite_eq_right hflag, Nat.add_sub_cancel, ite_eq_right hrec]
  rw [testBit_bitWord _ _ _ hfit]
  exact retained_off k bits off ab pp tOff tanf f hk hw hd ha hc q hq hp

theorem uncopied_at (v : String → Nat) (h : StepLayout v) (high : Bool)
    (f : Nat → Bool) (i : Nat) (hi : i < v "w3") :
    uncopied v f (values v high "tBase" + i) =
      (f (values v high "tBase" + i) ^^ f (values v high "cBase" + 3 * i)) := by
  cases high with
  | false =>
      have ho := opposite_at v true (act v false f) i hi
      change act v true (act v false f) (values v false "tBase" + i) =
        act v false f (values v false "tBase" + i) at ho
      rw [uncopied, ho, act_at v h false f i hi]
  | true =>
      have ho := opposite_at v false f i hi
      change act v false f (values v true "tBase" + i) =
        f (values v true "tBase" + i) at ho
      rw [uncopied, act_at v h true _ i hi, ho,
        act_off v false f _ (Or.inl (control_before v h true i hi))]

theorem restores (v : String → Nat) (h : StepLayout v) (f g : Nat → Bool)
    (ha : ∀ high i, i < v "w3" → g (values v high "tBase" + i) =
      copied v f (values v high "tBase" + i))
    (hc : ∀ high i, i < v "w3" →
      g (values v high "cBase" + 3 * i) = f (values v high "cBase" + 3 * i)) :
    ∀ i < 2 * v "w3", uncopied v g (v "addrBase" + i) = f (v "addrBase" + i) := by
  have restore_half (high : Bool) (i : Nat) (hi : i < v "w3") :
      uncopied v g (values v high "tBase" + i) = f (values v high "tBase" + i) := by
    rw [uncopied_at v h high g i hi, ha high i hi, hc high i hi,
      copied_at v h high f i hi]
    cases f (values v high "tBase" + i) <;>
      cases f (values v high "cBase" + 3 * i) <;> rfl
  intro i hi
  by_cases hlo : i < v "w3"
  · exact restore_half false i hlo
  · have hr := restore_half true (i - v "w3") (by omega)
    have he : values v true "tBase" + (i - v "w3") = v "addrBase" + i := by
      simp [values]; omega
    rwa [he] at hr

#verify_clean retained_off
#verify_clean final_off
#verify_clean uncopied_at
#verify_clean restores

end FormalRV.Audit.Gidney2025.HoareLoop3RetainedAddress
