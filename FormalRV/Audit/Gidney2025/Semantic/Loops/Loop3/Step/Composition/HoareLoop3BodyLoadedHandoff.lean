import FormalRV.Audit.Gidney2025.Semantic.Lookup.HoareAnfLookupPrefix
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Step.Locality.HoareLoop3BodyArithmeticLabels

/-!
# Live lookup handoff to the measured arithmetic

This module shows, pointwise for the maintained actions with arbitrary spectators, that the live
lookup supplies the measured arithmetic and the conditional add-back: the loaded label keeps its
frame and carry (`loaded_frame`, `loaded_carry`), and after the readout and the release the
arithmetic's input, the product tree and the address are as required (`after_read_input`,
`after_release_input`, `after_read_tree`, `after_read_address`). The parent still has to consume the
source rows in the command composition.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3BodyLoadedHandoff

open FormalRV.Audit.SharedGadgets.SemanticProof (ppUpto)
open HoareModAddBackLabels (InputFacts)
open HoareLoop3BodyArithmeticLabels (afterRead)
open HoareAnfLookupPrefix (loaded)
open AnfFold (anfFoldN)

section Labels
variable (k bits off ab pp tOff readBase backBase rOff m ad b : Nat)
  (tanf : Nat → Nat) (f : Nat → Bool)
  (hk : 0 < k) (hw : 1 ≤ bits)
  (hd : off + 3 * (bits + 2) ≤ ab) (ha : ab + k ≤ pp)
  (hr : pp + 2 ^ k ≤ readBase) (hb : readBase + bits + 1 ≤ backBase)
  (hpp : ∀ j < 2 ^ k, f (pp + j) = false)
  (had : ∀ j < k, f (ab + j) = ad.testBit j)
  (hz : ∀ j < bits + 1, f (off + 3 * j) = false)
  (hc : ∀ j < bits + 1, f (off + (3 * j + 2)) = false)

include hk hd ha

theorem loaded_frame (q : Nat) (hq : ∀ j < bits + 1, q ≠ off + 3 * j)
    (hp : q < pp ∨ pp + 2 ^ k ≤ q) :
    loaded k (bits + 1) off ab pp tOff tanf f q = f q :=
  HoareAnfLookupPrefix.outside k (bits + 1) off ab pp tOff tanf hk ha (by omega) f q hq hp

include hc in
theorem loaded_carry : ∀ j < bits + 1,
    loaded k (bits + 1) off ab pp tOff tanf f (off + (3 * j + 2)) = false := by
  intro j hj
  rw [loaded_frame k bits off ab pp tOff tanf f hk hd ha _
    (fun i hi ↦ by omega) (by left; omega)]
  exact hc j hj

include hw hr hb hpp had hz hc

theorem after_read_input
    (hf : f (off + ModAddBackRow.flagW bits) = false)
    (ht : ∀ j < bits + 1, f (off + (3 * j + 1)) = b.testBit j)
    (hs : ∀ j < bits, f (backBase + j) = false) (hp : f (backBase + rOff) = false) :
    InputFacts off bits backBase rOff
      ((anfFoldN tanf k (bits + 1) tOff ad (2 ^ k) + b) % 2 ^ (bits + 1))
      (afterRead off bits readBase m (loaded k (bits + 1) off ab pp tOff tanf f)) := by
  have hppos : pp ≤ readBase := Nat.le_trans (Nat.le_add_right _ _) hr
  apply HoareLoop3BodyArithmeticLabels.input_facts off bits readBase backBase rOff m
    (anfFoldN tanf k (bits + 1) tOff ad (2 ^ k)) b _ hw (by omega) hb
  · rw [loaded_frame k bits off ab pp tOff tanf f hk hd ha _
      (by intro j hj; unfold ModAddBackRow.flagW; omega)
      (by left; unfold ModAddBackRow.flagW; omega)]
    exact hf
  · exact HoareAnfLookupPrefix.word k (bits + 1) off ab pp tOff tanf hk ha
      (by omega) f ad hpp had hz
  · intro j hj
    rw [loaded_frame k bits off ab pp tOff tanf f hk hd ha _
      (fun i hi ↦ by omega) (by left; omega)]
    exact ht j hj
  · exact loaded_carry k bits off ab pp tOff tanf f hk hd ha hc
  · intro j hj
    rw [loaded_frame k bits off ab pp tOff tanf f hk hd ha _
      (fun i hi ↦ by omega) (by right; omega)]
    exact hs j hj
  · rw [loaded_frame k bits off ab pp tOff tanf f hk hd ha _
      (fun i hi ↦ by omega) (by right; omega)]
    exact hp

theorem after_release_input
    (hf : f (off + ModAddBackRow.flagW bits) = false)
    (ht : ∀ j < bits + 1, f (off + (3 * j + 1)) = b.testBit j)
    (hs : ∀ j < bits, f (backBase + j) = false) (hp : f (backBase + rOff) = false) :
    InputFacts off bits backBase rOff
      ((anfFoldN tanf k (bits + 1) tOff ad (2 ^ k) + b) % 2 ^ (bits + 1))
      (SharedGadgets.LookupPP.relAct k ab pp
        (afterRead off bits readBase m (loaded k (bits + 1) off ab pp tOff tanf f))) := by
  exact HoareLoop3BodyArithmeticLabels.release_facts off bits backBase rOff _ k ab pp _ ha
    (by omega) (by omega) (after_read_input k bits off ab pp tOff readBase backBase rOff
      m ad b tanf f hk hw hd ha hr hb hpp had hz hc hf ht hs hp)

omit hb hz in
theorem after_read_tree : ∀ j < 2 ^ k,
    afterRead off bits readBase m (loaded k (bits + 1) off ab pp tOff tanf f) (pp + j) =
      ppUpto ad j k := by
  intro j hj
  rw [HoareLoop3BodyArithmeticLabels.outside off bits readBase m _ hw
    (loaded_carry k bits off ab pp tOff tanf f hk hd ha hc) _
    (by right; omega) (by left; omega)]
  exact HoareAnfLookupPrefix.tree k (bits + 1) off ab pp tOff tanf hk ha
    (by omega) f ad hpp had j hj

omit hb hz in
theorem after_read_address : ∀ j < k,
    afterRead off bits readBase m (loaded k (bits + 1) off ab pp tOff tanf f) (ab + j) =
      ad.testBit j := by
  intro j hj
  have hppos : pp ≤ readBase := Nat.le_trans (Nat.le_add_right _ _) hr
  rw [HoareLoop3BodyArithmeticLabels.outside off bits readBase m _ hw
    (loaded_carry k bits off ab pp tOff tanf f hk hd ha hc) _
    (by right; omega) (by left; omega),
    loaded_frame k bits off ab pp tOff tanf f hk hd ha _
      (fun i hi ↦ by omega) (by left; omega)]
  exact had j hj

end Labels

#verify_clean loaded_frame
#verify_clean loaded_carry
#verify_clean after_read_input
#verify_clean after_release_input
#verify_clean after_read_tree
#verify_clean after_read_address

end FormalRV.Audit.Gidney2025.HoareLoop3BodyLoadedHandoff
