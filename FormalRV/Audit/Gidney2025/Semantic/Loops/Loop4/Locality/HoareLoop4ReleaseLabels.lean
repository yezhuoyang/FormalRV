import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4ProductConsume
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.State.HoareLoop4StepOutput

/-!
# Release inputs of the fourth step's prepared source family

This module gives the release inputs for the fourth step's prepared source family. The future-zero premise is
discharged by that family's bounded spectator word, rather than added to its source guard:
`input_future_zero`, `g11_future_zero`, `g13_future_zero` and `g14_future_zero` discharge it at each stage,
and `low_product_input` and `high_product_input` give the two releases' product inputs.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop4ReleaseLabels

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop4StepLowering HoareLoop4StepCoherent
open HoareLoop4StepCells (Layout relW relWH)
open HoareLoop4StepOutput (g16_outLabel outLabel)
open HoareLoop4ProductConsume (values)
open HoareProductSuperpositionConsume (canonical)
open GidneyEkera2021.SemanticProof (ppUpto)

theorem product_congr_bits (a b j : Nat) : ∀ k,
    (∀ i < k, a.testBit i = b.testBit i) → ppUpto a j k = ppUpto b j k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hh
    rw [ppUpto, ppUpto, ih (fun i hi ↦ hh i (by omega)), hh k (by omega)]

section Labels
variable (v : String → Nat) (h : Layout v) (tanf : Nat → Nat)
  (sp : Nat → Bool) (a r m1 m m2 : Nat) (hm : m < 2)
  (hsp : ∀ q, v "cb" ≤ q → q < v "dim" → sp q = false)

include h hsp

theorem input_future_zero (q : Nat) (hq : v "cb" ≤ q) (hd : q < v "dim") :
    lab0 v sp a r q = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have h0 : ¬ onRail (v "accBase") 0 (v "f" + 1) q := by unfold onRail; omega
  have h1 : ¬ onRail (v "accBase") 1 (v "f" + 1) q := by unfold onRail; omega
  have h2 : ¬ onRail (v "accBase") 2 (v "f" + 2) q := by unfold onRail; omega
  have h3 : ¬ onRail (v "resBase") 1 (v "W4" * v "w4") q := by unfold onRail; omega
  simp only [lab0, if_neg h0, if_neg h1, if_neg h2, if_neg h3,
    if_neg (show ¬ (v "addrBase" ≤ q ∧ q < v "addrBase" + v "w4") by omega),
    if_neg (show ¬ (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "w4") by omega)]
  split
  · rfl
  · exact hsp q hq hd

include hm

theorem g11_future_zero (q : Nat) (hq : relBase v ≤ q) (hd : q < v "dim") :
    g11 v tanf sp a r m1 m m2 q = false := by
  obtain ⟨har, hra, hrp, hap, hpt, htc, hbd, hpw⟩ := seps v h
  have hb := bands v h
  rw [← g16_off v tanf sp a r h m1 m m2 q hm (fun i hi ↦ by omega),
    g16_outLabel v h tanf sp a r m1 m m2 hm q hd]
  simp only [outLabel,
    if_neg (show ¬ (mx1Base v ≤ q ∧ q < HoareLoop4AdderReadout.nextBase v) by omega),
    if_neg (show q ≠ fixSlot v by omega),
    if_neg (show ¬ (mx2Base v ≤ q ∧ q < relBase v) by omega)]
  exact input_future_zero v h sp _ r hsp q (by omega) hd

theorem g13_future_zero (q : Nat) (hq : relBase v ≤ q) (hd : q < v "dim") :
    g13 v tanf sp a r m1 m m2 q = false := by
  have hb := bands v h
  rw [g13_record v tanf sp a r h m1 m m2 q (by omega)]
  exact g11_future_zero v h tanf sp a r m1 m m2 hm hsp q hq hd

theorem g14_future_zero (q : Nat) (hq : relBase v + relW v ≤ q) (hd : q < v "dim") :
    g14 v tanf sp a r m1 m m2 q = false := by
  have hg := split_geo v h
  have hb := bands v h
  have hrel := HoareLoop4StepCells.pos_rel v h
  have hph := Nat.two_pow_pos (rest v)
  rw [g14_off v tanf sp a r h m1 m m2 q (by rintro ⟨i, hi, he⟩; omega)]
  exact g13_future_zero v h tanf sp a r m1 m m2 hm hsp q (by omega) hd

omit hsp in
theorem low_product_input (j : Nat) (hj : j < 2 ^ half v) :
    g13 v tanf sp a r m1 m m2 (v "ppBase" + j) =
      ppUpto (canonical (values v false) "cb" (g13 v tanf sp a r m1 m m2)).2 j (half v) := by
  rw [g13_low v tanf sp a r h m1 m m2 j hm hj]
  apply product_congr_bits
  intro i hi
  change (addr v r).testBit i =
    (bitWord (fun t ↦ g13 v tanf sp a r m1 m m2 (v "addrBase" + t)) (half v)).testBit i
  rw [testBit_bitWord _ _ _ hi]
  have he := h.halves
  exact (g13_addr v tanf sp a r h m1 m m2 i hm (by omega)).symm

omit hsp in
theorem high_product_input (j : Nat) (hj : j < 2 ^ rest v) :
    g14 v tanf sp a r m1 m m2 (v "ppBase" + 2 ^ half v + j) =
      ppUpto (canonical (values v true) "cb" (g14 v tanf sp a r m1 m m2)).2 j (rest v) := by
  rw [g14_high v tanf sp a r h m1 m m2 j hm hj]
  apply product_congr_bits
  intro i hi
  change (addr v r / 2 ^ half v).testBit i =
    (bitWord (fun t ↦ g14 v tanf sp a r m1 m m2 (v "addrBase" + half v + t))
      (rest v)).testBit i
  rw [testBit_bitWord _ _ _ hi, addr_high_bit]
  have he := h.halves
  simpa only [Nat.add_assoc] using
    (g14_addr v tanf sp a r h m1 m m2 (half v + i) hm (by omega)).symm

end Labels

#verify_clean product_congr_bits
#verify_clean input_future_zero
#verify_clean g11_future_zero
#verify_clean g13_future_zero
#verify_clean g14_future_zero
#verify_clean low_product_input
#verify_clean high_product_input

end FormalRV.Audit.Gidney2025.HoareLoop4ReleaseLabels
