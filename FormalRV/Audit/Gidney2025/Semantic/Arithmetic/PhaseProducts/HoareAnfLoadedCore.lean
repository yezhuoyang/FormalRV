import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Composition.HoareLoop3BodyLoadedHandoff
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareAnfSubCleanup

/-!
# Live ANF lookup, subtraction and cleanup: pointwise facts

This module gives pointwise facts for the live lookup, the subtraction and the corrected cleanup
(`add_off`, `add_frame`, `add_word`, `add_address`, `add_tree`, `clear_eq_after_read`) and derives
from the original clean work bands the input of the conditional add-back (`core_input`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareAnfLoadedCore

open HoareAnfLookupPrefix (loaded)
open HoareAddNoCarryLabels (addAct final_read final_rest)
open HoareLoop3BodyLoadedHandoff (loaded_frame loaded_carry after_release_input)
open HoareLoop3BodyArithmeticLabels (afterRead)
open FormalRV.QParam.Ex1W (bandOverW bandOverW_off)
open HoareModAddBackLabels (InputFacts)
open FormalRV.Audit.SharedGadgets.SemanticProof (ppUpto)
open AnfFold (anfFoldN)

section Labels
variable (k bits off ab pp tOff : Nat) (tanf : Nat → Nat) (f : Nat → Bool)
  (hk : 0 < k) (hw : 1 ≤ bits)
  (hd : off + 3 * (bits + 2) ≤ ab) (ha : ab + k ≤ pp)
  (hc : ∀ i < bits + 1, f (off + (3 * i + 2)) = false)

include hk hw hd ha hc

theorem add_off (q : Nat) (hq : off + 3 * (bits + 1) ≤ q) :
    addAct off (bits - 1) (loaded k (bits + 1) off ab pp tOff tanf f) q =
      loaded k (bits + 1) off ab pp tOff tanf f q := by
  apply final_rest
  · intro i hi
    simpa only [Nat.add_assoc] using
      loaded_carry k bits off ab pp tOff tanf f hk hd ha hc i (by omega)
  · intro i hi
    exact ⟨by omega, by omega, by omega⟩

theorem add_frame (q : Nat) (hq : off + 3 * (bits + 1) ≤ q)
    (hqp : q < pp ∨ pp + 2 ^ k ≤ q) :
    addAct off (bits - 1) (loaded k (bits + 1) off ab pp tOff tanf f) q = f q := by
  rw [add_off k bits off ab pp tOff tanf f hk hw hd ha hc q hq]
  exact loaded_frame k bits off ab pp tOff tanf f hk hd ha q (fun i hi ↦ by omega) hqp

theorem add_word (ad : Nat)
    (hpp : ∀ i < 2 ^ k, f (pp + i) = false)
    (had : ∀ i < k, f (ab + i) = ad.testBit i)
    (hz : ∀ i < bits + 1, f (off + 3 * i) = false) :
    ∀ i < bits + 1,
      addAct off (bits - 1) (loaded k (bits + 1) off ab pp tOff tanf f) (off + 3 * i) =
        (anfFoldN tanf k (bits + 1) tOff ad (2 ^ k)).testBit i := by
  exact HoareLoop3BodyArithmeticLabels.read_word off bits _ hw
    (loaded_carry k bits off ab pp tOff tanf f hk hd ha hc) _
    (HoareAnfLookupPrefix.word k (bits + 1) off ab pp tOff tanf hk ha (by omega)
      f ad hpp had hz)

theorem add_address (ad : Nat) (had : ∀ i < k, f (ab + i) = ad.testBit i) :
    ∀ i < k,
      addAct off (bits - 1) (loaded k (bits + 1) off ab pp tOff tanf f) (ab + i) =
        ad.testBit i := by
  intro i hi
  rw [add_frame k bits off ab pp tOff tanf f hk hw hd ha hc _ (by omega) (by left; omega)]
  exact had i hi

theorem add_tree (ad : Nat)
    (hpp : ∀ i < 2 ^ k, f (pp + i) = false)
    (had : ∀ i < k, f (ab + i) = ad.testBit i) :
    ∀ i < 2 ^ k,
      addAct off (bits - 1) (loaded k (bits + 1) off ab pp tOff tanf f) (pp + i) =
        ppUpto ad i k := by
  intro i hi
  rw [add_off k bits off ab pp tOff tanf f hk hw hd ha hc _ (by omega)]
  exact HoareAnfLookupPrefix.tree k (bits + 1) off ab pp tOff tanf hk ha (by omega)
    f ad hpp had i hi

theorem clear_eq_after_read (readBase : Nat) (hr : pp + 2 ^ k ≤ readBase)
    (hfresh : ∀ i < bits + 1, f (readBase + i) = false) :
    bandOverW (addAct off (bits - 1) (loaded k (bits + 1) off ab pp tOff tanf f))
        (fun i ↦ off + 3 * i) (bits + 1) 0 =
      afterRead off bits readBase 0 (loaded k (bits + 1) off ab pp tOff tanf f) := by
  have hpr : pp ≤ readBase := Nat.le_trans (Nat.le_add_right _ _) hr
  symm
  apply HoareAnfSubCleanup.bandOverW_id
  intro i hi
  rw [bandOverW_off _ _ _ _ _ (fun j hj ↦ by omega),
    add_frame k bits off ab pp tOff tanf f hk hw hd ha hc _
      (by omega) (by right; omega), hfresh i hi, Nat.zero_testBit]

theorem core_input (readBase backBase rOff ad b : Nat)
    (hr : pp + 2 ^ k ≤ readBase) (hb : readBase + bits + 1 ≤ backBase)
    (hpp : ∀ i < 2 ^ k, f (pp + i) = false)
    (had : ∀ i < k, f (ab + i) = ad.testBit i)
    (hz : ∀ i < bits + 1, f (off + 3 * i) = false)
    (hf : f (off + ModAddBackRow.flagW bits) = false)
    (ht : ∀ i < bits + 1, f (off + (3 * i + 1)) = b.testBit i)
    (hread : ∀ i < bits + 1, f (readBase + i) = false)
    (hs : ∀ i < bits, f (backBase + i) = false)
    (hp : f (backBase + rOff) = false) :
    InputFacts off bits backBase rOff
      ((anfFoldN tanf k (bits + 1) tOff ad (2 ^ k) + b) % 2 ^ (bits + 1))
      (SharedGadgets.LookupPP.relAct k ab pp
        (bandOverW (addAct off (bits - 1) (loaded k (bits + 1) off ab pp tOff tanf f))
          (fun i ↦ off + 3 * i) (bits + 1) 0)) := by
  rw [clear_eq_after_read k bits off ab pp tOff tanf f hk hw hd ha hc readBase hr hread]
  exact after_release_input k bits off ab pp tOff readBase backBase rOff 0 ad b tanf f
    hk hw hd ha hr hb hpp had hz hc hf ht hs hp

end Labels

#verify_clean add_off
#verify_clean add_frame
#verify_clean add_word
#verify_clean add_address
#verify_clean add_tree
#verify_clean clear_eq_after_read
#verify_clean core_input

end FormalRV.Audit.Gidney2025.HoareAnfLoadedCore
