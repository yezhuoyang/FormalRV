import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareModularTableValue
import FormalRV.Shor.EkeraHastad.ModularLabels
import FormalRV.Arithmetic.Windowed.WindowedCopySemantics
import FormalRV.QParamSpec.Basis.Readout.IQFTLadder

/-!
# Reversed exponent windows give the public modular labels

The source's exponent windows have low-to-high physical addresses and reversed logical weights. This
module proves that this exact reversal gives the intended public modular powers, so the windowed
exponentiation theorem applies: the window and weight reversals (`reverse_window`,
`reverse_weight`), the factors of each register (`first_register_product`,
`second_register_product`) and of the packed register (`packed_register_product`), and, with the
supplied inverse the modular unit's inverse (`natural_inverse_eq_unit_inverse`), the signed label
the Fourier theorem uses (`packed_register_product_signed`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareExponentTableValue

open Finset
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.QftInv
open FormalRV.Shor.WindowedArith
open FormalRV.Audit.GidneyEkera2021.HoareWindowValue
open FormalRV.Audit.GidneyEkera2021.HoareModularTableValue

theorem reverse_window (w count x j : Nat) (hj : j < count) :
    revN w (window w (revN (count * w) x) j) = window w x (count - 1 - j) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · rw [testBit_revN w _ i hi, Shor.WindowedCircuit.window_testBit w _ j (w - 1 - i) (by omega)]
    have hbound : (j + 1) * w ≤ count * w := Nat.mul_le_mul_right w (by omega)
    rw [Nat.add_mul, one_mul] at hbound
    rw [testBit_revN (count * w) x (j * w + (w - 1 - i)) (by omega),
      Shor.WindowedCircuit.window_testBit w x (count - 1 - j) i hi]
    have hweight : (count - 1 - j) * w + (j + 1) * w = count * w := by
      rw [← Nat.add_mul]
      congr 1
      omega
    rw [Nat.add_mul, one_mul] at hweight
    congr 1
    omega
  · rw [Nat.testBit_eq_false_of_lt ((revN_lt w _).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i))),
      Nat.testBit_eq_false_of_lt ((window_lt w _ _).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i)))]

theorem reverse_weight (w count j : Nat) :
    count * w - (j + 1) * w = (count - 1 - j) * w := by
  rw [← Nat.sub_mul]
  congr 1
  omega

/-- The first register's exact parsed factors multiply to its logical public power. -/
theorem first_register_product (N g gInv w left right a : Nat) (hw : 0 < w)
    (ha : a < 2 ^ (left * w)) :
    (∏ j ∈ range left,
      factorN N g gInv w (left * w) (left + right) j
        (window w (revN (left * w) a) j)) % N = g ^ a % N := by
  calc
    (∏ j ∈ range left, factorN N g gInv w (left * w) (left + right) j
      (window w (revN (left * w) a) j)) % N =
        (∏ j ∈ range left,
          g ^ (window w a (left - 1 - j) * (2 ^ w) ^ (left - 1 - j)) % N) % N := by
      congr 1
      apply prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hsplit : j * w < left * w := Nat.mul_lt_mul_of_pos_right hj' hw
      rw [factorN, ite_eq_left hsplit, expWordN, ite_eq_left hsplit, reverse_window w left a j hj',
        reverse_weight, Nat.mul_comm (left - 1 - j) w, pow_mul 2 w (left - 1 - j)]
    _ = (∏ j ∈ range left, g ^ (window w a j * (2 ^ w) ^ j) % N) % N := by
      rw [prod_range_reflect (fun j ↦ g ^ (window w a j * (2 ^ w) ^ j) % N) left]
    _ = g ^ a % N := windowed_exp_modProduct w left g N a
      (by simpa [← pow_mul, Nat.mul_comm] using ha)

/-- The second register supplies the inverse power with the source's public `N+1` factor. -/
theorem second_register_product (N g gInv w left right b : Nat)
    (hb : b < 2 ^ (right * w)) :
    (∏ j ∈ range right,
      factorN N g gInv w (left * w) (left + right) (left + j)
        (window w (revN (right * w) b) j)) % N = gInv ^ ((N + 1) * b) % N := by
  calc
    (∏ j ∈ range right, factorN N g gInv w (left * w) (left + right) (left + j)
      (window w (revN (right * w) b) j)) % N =
        (∏ j ∈ range right,
          (gInv ^ (N + 1)) ^ (window w b (right - 1 - j) * (2 ^ w) ^ (right - 1 - j)) % N) % N := by
      congr 1
      apply prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hsplit : ¬ (left + j) * w < left * w := by
        have := Nat.mul_le_mul_right w (Nat.le_add_right left j)
        omega
      have hweight : (left + right) * w - (left + j + 1) * w = (right - 1 - j) * w := by
        rw [← Nat.sub_mul]
        congr 1
        omega
      rw [factorN, ite_eq_right hsplit, expWordN, ite_eq_right hsplit,
        reverse_window w right b j hj',
        hweight, Nat.mul_comm (right - 1 - j) w, pow_mul 2 w (right - 1 - j),
        pow_mul gInv (N + 1) _]
    _ = (∏ j ∈ range right, (gInv ^ (N + 1)) ^ (window w b j * (2 ^ w) ^ j) % N) % N := by
      rw [prod_range_reflect (fun j ↦ (gInv ^ (N + 1)) ^ (window w b j * (2 ^ w) ^ j) % N) right]
    _ = (gInv ^ (N + 1)) ^ b % N :=
      windowed_exp_modProduct w right (gInv ^ (N + 1)) N b
        (by simpa [← pow_mul, Nat.mul_comm] using hb)
    _ = gInv ^ ((N + 1) * b) % N := by rw [pow_mul]

theorem packed_window_left (w left lo hi j : Nat) (hlo : lo < 2 ^ (left * w)) (hj : j < left) :
    window w (lo + 2 ^ (left * w) * hi) j = window w lo j := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hiw : i < w
  · rw [Shor.WindowedCircuit.window_testBit w _ j i hiw, Shor.WindowedCircuit.window_testBit w lo j i hiw]
    have hp : j * w + i < left * w := by
      have hb := Nat.mul_le_mul_right w (show j + 1 ≤ left by omega)
      rw [Nat.add_mul, one_mul] at hb
      omega
    have hb := Nat.testBit_two_pow_mul_add hi hlo (j * w + i)
    rw [ite_eq_left hp] at hb
    simpa only [Nat.add_comm] using hb
  · rw [Nat.testBit_eq_false_of_lt ((window_lt w _ _).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i))),
      Nat.testBit_eq_false_of_lt ((window_lt w _ _).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i)))]

theorem packed_window_right (w left lo hi j : Nat) (hlo : lo < 2 ^ (left * w)) :
    window w (lo + 2 ^ (left * w) * hi) (left + j) = window w hi j := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hiw : i < w
  · rw [Shor.WindowedCircuit.window_testBit w _ (left + j) i hiw,
      Shor.WindowedCircuit.window_testBit w hi j i hiw]
    have hb := Nat.testBit_two_pow_mul_add hi hlo ((left + j) * w + i)
    have hp : ¬ (left + j) * w + i < left * w := by
      rw [Nat.add_mul]
      omega
    have hindex : (left + j) * w + i - left * w = j * w + i := by
      rw [Nat.add_mul]
      omega
    rw [ite_eq_right hp, hindex] at hb
    simpa only [Nat.add_comm] using hb
  · rw [Nat.testBit_eq_false_of_lt ((window_lt w _ _).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i))),
      Nat.testBit_eq_false_of_lt ((window_lt w _ _).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : w ≤ i)))]

/-- The actual packed exponent register drives precisely the public modular label. -/
theorem packed_register_product (N g gInv w left right a b : Nat) (hw : 0 < w)
    (ha : a < 2 ^ (left * w)) (hb : b < 2 ^ (right * w)) :
    (∏ j ∈ range (left + right),
      factorN N g gInv w (left * w) (left + right) j
        (window w (revN (left * w) a + 2 ^ (left * w) * revN (right * w) b) j)) % N =
      (g ^ a * gInv ^ ((N + 1) * b)) % N := by
  rw [prod_range_add, Nat.mul_mod]
  have hl : (∏ j ∈ range left,
      factorN N g gInv w (left * w) (left + right) j
        (window w (revN (left * w) a + 2 ^ (left * w) * revN (right * w) b) j)) % N =
        g ^ a % N := by
    convert first_register_product N g gInv w left right a hw ha using 2
    apply prod_congr rfl
    intro j hj
    rw [packed_window_left w left _ _ j (revN_lt _ _) (mem_range.mp hj)]
  have hr : (∏ j ∈ range right,
      factorN N g gInv w (left * w) (left + right) (left + j)
        (window w (revN (left * w) a + 2 ^ (left * w) * revN (right * w) b) (left + j))) % N =
        gInv ^ ((N + 1) * b) % N := by
    simp_rw [packed_window_right w left _ _ _ (revN_lt _ _)]
    exact second_register_product N g gInv w left right b hb
  rw [hl, hr, ← Nat.mul_mod]

/-- The supplied natural inverse is the inverse of the maintained modular unit. -/
theorem natural_inverse_eq_unit_inverse (N g gInv : Nat) (hg : g.Coprime N)
    (hInv : (g * gInv) % N = 1 % N) :
    (gInv : ZMod N) = ((ZMod.unitOfCoprime g hg)⁻¹ : (ZMod N)ˣ) := by
  let u := ZMod.unitOfCoprime g hg
  have hu : (u : ZMod N) = (g : ZMod N) := by simp [u]
  have hmul : (g : ZMod N) * (gInv : ZMod N) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' _ _ N).mpr hInv
  change (gInv : ZMod N) = ((u⁻¹ : (ZMod N)ˣ) : ZMod N)
  calc
    (gInv : ZMod N) = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N) * gInv := by simp
    _ = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by rw [mul_assoc, hu, hmul, mul_one]

/-- Public modular arithmetic supplies exactly the signed label used by the Fourier theorem. -/
theorem public_label_cast (g gInv p q a b : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hg : g.Coprime (p * q))
    (hInv : (g * gInv) % (p * q) = 1 % (p * q)) :
    (((g ^ a * gInv ^ ((p * q + 1) * b)) % (p * q) : Nat) : ZMod (p * q)) =
      ((ZMod.unitOfCoprime g hg ^ ((a : ℤ) - ((p + q : Nat) : ℤ) * b) : (ZMod (p * q))ˣ) : ZMod
      (p * q)) := by
  let u := ZMod.unitOfCoprime g hg
  have hu : (u : ZMod (p * q)) = (g : ZMod (p * q)) := by simp [u]
  have hi : (gInv : ZMod (p * q)) = ((u⁻¹ : (ZMod (p * q))ˣ) : ZMod (p * q)) :=
    natural_inverse_eq_unit_inverse (p * q) g gInv hg hInv
  have he := congrArg (fun v : (ZMod (p * q))ˣ ↦ (v : ZMod (p * q)))
    (FormalRV.Shor.EkeraHastad.ModularLabels.public_product_eq_integer_power g p q a b hp hq hpq hg)
  calc
    (((g ^ a * gInv ^ ((p * q + 1) * b)) % (p * q) : Nat) : ZMod (p * q)) =
        (g : ZMod (p * q)) ^ a * (gInv : ZMod (p * q)) ^ ((p * q + 1) * b) := by simp
    _ = ((u ^ a * (u ^ (p * q + 1))⁻¹ ^ b : (ZMod (p * q))ˣ) : ZMod (p * q)) := by
      simp only [← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val, hu, ← hi, pow_mul]
    _ = _ := he

/-- Capstone: all factors selected by the packed physical exponent word have the correct EH
label. -/
theorem packed_register_product_signed (g gInv p q w left right a b : Nat)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hg : g.Coprime (p * q))
    (hInv : (g * gInv) % (p * q) = 1 % (p * q)) (hw : 0 < w)
    (ha : a < 2 ^ (left * w)) (hb : b < 2 ^ (right * w)) :
    (((∏ j ∈ range (left + right),
      factorN (p * q) g gInv w (left * w) (left + right) j
        (window w (revN (left * w) a + 2 ^ (left * w) * revN (right * w) b) j)) % (p * q) : Nat) :
        ZMod (p * q)) =
      ((ZMod.unitOfCoprime g hg ^ ((a : ℤ) - ((p + q : Nat) : ℤ) * b) : (ZMod (p * q))ˣ) : ZMod
      (p * q)) := by
  rw [packed_register_product (p * q) g gInv w left right a b hw ha hb]
  exact public_label_cast g gInv p q a b hp hq hpq hg hInv

#verify_clean reverse_window
#verify_clean reverse_weight
#verify_clean first_register_product
#verify_clean second_register_product
#verify_clean packed_window_left
#verify_clean packed_window_right
#verify_clean packed_register_product
#verify_clean natural_inverse_eq_unit_inverse
#verify_clean public_label_cast
#verify_clean packed_register_product_signed

end FormalRV.Audit.GidneyEkera2021.HoareExponentTableValue
