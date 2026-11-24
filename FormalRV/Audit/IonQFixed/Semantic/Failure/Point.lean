import FormalRV.Audit.IonQ.Semantic.Failure.Secp
import FormalRV.Audit.IonQ.Semantic.Failure.GcdWorst

/-!
# The point of IonQFixed: a binary GCD exact on every input

The paper's program on secp256k1's field (`IonQ/Semantic/Compilation/Exact/AddValue.IqField`),
with the binary GCD's parameters at which its record is exact on every input
(`IonQ/Semantic/Failure/GcdWorst.WorstPar`): comparisons on the whole register (`gTr = 258`),
registers no narrower than the record's worst case (`gPad = 181`), `513` steps (`gG = 171`), the
zero/p swap on the replays' first `256` steps (`gFix = 256`) and the room for the stored flags the
`requires` asks for (`gM = 504`).

* `IqFixed`: the point's values;
* `gcdD_fixed_fl`, `gcdD_fixed_wd`, `gcdD_fixed_worst`: its widths, decided;
* `iqPoint_fixed`: the facts of the point the arithmetic reads;
* `worstPar_fixed`, **`rb_fixed`**: no record of the binary GCD is inexact or not generic,
  `RB = 0`;
* **`pf_fixed`**: with twenty-eight point additions, windows of `18` and `16` bits and secp256k1's
  order, the failure bound of `Sample.hp_masks` is at most `1.08·10⁻⁴` (evaluated, `1.0757·10⁻⁴`:
  the replays' `512` steps at `2⁻³⁰` each, two GCDs a point addition, and `7.6·10⁻⁷` from every
  other operation and the exceptional points).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQFixed.Failure

open FormalRV.Audit.IonQ.Failure
open FormalRV.Audit.IonQ.Compilation.Exact
open FormalRV.Audit.IonQ.Compilation.Run

/-- **The point of IonQFixed**: secp256k1's field with a binary GCD exact on every input. -/
structure IqFixed (v : String → Nat) : Prop extends IqField v where
  gPad : v "gPad" = 181
  gTr : v "gTr" = 258
  gG : v "gG" = 171
  gM : v "gM" = 504
  gFix : v "gFix" = 256

theorem gcdD_fixed_fl : ∀ j < 171, gcdD 256 181 (3 * j + 3) + (5 * j + 4) / 2 + 1 ≤ 504 := by
  unfold gcdD; decide

theorem gcdD_fixed_wd : ∀ k ≤ 3 * 171, 2 ≤ gcdD 256 181 k := by
  unfold gcdD; decide

theorem gcdD_fixed_worst : ∀ k ≤ 3 * 171, min (256 + 2) (2 * 256 + 2 - k) ≤ gcdD 256 181 k := by
  unfold gcdD; decide

variable {v : String → Nat}

/-- **The facts of the point**, decided. -/
theorem iqPoint_fixed (h : IqFixed v) : IqPoint v :=
  iqPoint_field h.toIqField (by rw [h.nb, h.gPad, h.gG, h.gM]; exact gcdD_fixed_fl)
    (by rw [h.nb, h.gPad, h.gG]; exact gcdD_fixed_wd)

/-- **The record's parameters are those of `GcdWorst`.** -/
theorem worstPar_fixed (h : IqFixed v) : WorstPar (winPar v) where
  two := by show 2 < 2 ^ v "nb" - v "cc"; rw [h.nb, h.cc]; norm_num
  wide := by
    intro k hk
    show 2 ≤ gcdD (v "nb") (v "gPad") k ∧
      min (v "nb" + 2) (2 * v "nb" + 2 - k) ≤ gcdD (v "nb") (v "gPad") k
    have hk' : k ≤ 3 * 171 := by rw [← h.gG]; exact hk
    rw [h.nb, h.gPad]
    exact ⟨gcdD_fixed_wd k hk', gcdD_fixed_worst k hk'⟩
  cmp := by show v "nb" + 2 ≤ v "gTr"; rw [h.nb, h.gTr]
  steps := by show 2 * v "nb" ≤ 3 * v "gG"; rw [h.nb, h.gG]; norm_num
  fix := by show v "nb" ≤ v "gFix"; rw [h.nb, h.gFix]

/-- **No record fails at the point**: every input `u ≠ 0` has an exact and generic record. -/
theorem rb_fixed (h : IqFixed v) [Fact (iqP v).Prime] : RB (winPar v) = 0 :=
  haveI : Fact (2 ^ (winPar v).nb - (winPar v).K).Prime := ‹Fact (iqP v).Prime›
  rb_worst (worstPar_fixed h)

/-- **The failure bound at the point**: with twenty-eight point additions, windows of `18` and
`16` bits and secp256k1's order, the bound of `Sample.hp_masks` is at most `1.08·10⁻⁴`, nothing
assumed of the binary GCD. -/
theorem pf_fixed (h : IqFixed v) (hnW : v "nWin" = 28) {r : Nat}
    (hr : r = FormalRV.Audit.IonQ.Resource.Logical.secpOrder) [Fact (iqP v).Prime] :
    (v "nWin" : ℝ) * ((winA (winPar v) : ℝ) / (r - 2 ^ 18 : ℕ) +
        (winR (winPar v) : ℝ) / iqP v +
        4 * ((QD (winPar v) + QM (winPar v) : ℕ) : ℝ) /
          (((r - 2 ^ 18 : ℕ) : ℝ) * ((r - 2 ^ 16 : ℕ) : ℝ))) ≤ 108 / 10 ^ 6 := by
  refine (pf_of_rb h.toIqField 0 (by rw [rb_fixed h]; simp)).trans ?_
  have hS' : ((r - 2 ^ 18 : ℕ) : ℝ) =
      115792089237316195423570985008687907852837564279074904382605163141518161232193 := by
    rw [hr]; unfold FormalRV.Audit.IonQ.Resource.Logical.secpOrder; norm_num
  have hM' : ((r - 2 ^ 16 : ℕ) : ℝ) =
      115792089237316195423570985008687907852837564279074904382605163141518161428801 := by
    rw [hr]; unfold FormalRV.Audit.IonQ.Resource.Logical.secpOrder; norm_num
  have hpr : (iqP v : ℝ) =
      115792089237316195423570985008687907853269984665640564039457584007908834671663 := by
    rw [p_secp h.toIqField]; norm_num
  have hG : (winPar v).gG = 171 := h.gG
  rw [hnW, winA_secp h.toIqField, winR_secp h.toIqField, hS', hM', hpr, hG,
    betaD_secp h.toIqField, betaM_secp h.toIqField]
  norm_num

#verify_clean rb_fixed
#verify_clean pf_fixed

end FormalRV.Audit.IonQFixed.Failure
