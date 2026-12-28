import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareModExpError

/-!
# One-piece loaded modular exponentiation with straddled windows

This module proves the one-piece loaded modular exponentiation for any factor table. Multiplication
`m` adds `fac m e · y` in its first pass and `(N − facInv m e) · (fac m e · y mod N)` in its second,
with `fac m e · facInv m e ≡ 1 (mod N)` (`tableF`, `tableF_window_sum`, `second_pass_clearsF`). The
exponent register may be narrower than the windows read (`expBits ≤ mults·we`): the windows past its
end read declared zero wires (`exponent_background_bitsP`). The main result `modexp_vector_errorF`
states that the loop's vector and the two-coset reference (`idealFamilyF`) are normalized and their
squared distance is at most `2·K/2^cm`, with `K = 2·m·windows` additions. This is `HoareModExpError`
with the factor and the register width as parameters; Cain–Xu's straddled windows
(`HoareStraddledExponent.factorSN`) are its instance.
-/

set_option autoImplicit false

namespace FormalRV.Audit.CainXu2026.HoareStraddledModExp

open scoped BigOperators symmDiff Classical
open FormalRV.Core FormalRV.Arithmetic
open FormalRV.QParamSpec FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisEncodingValidity
open FormalRV.QParamSpec.BasisPermutationOverlap
open FormalRV.QParamSpec.BasisUniformSupport
open FormalRV.QParamSpec.BasisCosetReadout
open FormalRV.Shor.WindowedArith
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.SharedGadgets.HoareLoadedArithmetic (loadedAddAction)
open FormalRV.Audit.SharedGadgets.HoareLoadedSupport
  FormalRV.Audit.SharedGadgets.HoareLoadedNormalization
  FormalRV.Audit.SharedGadgets.HoareLoadedPassError FormalRV.Audit.SharedGadgets.HoarePassResidue
open FormalRV.Audit.SharedGadgets.HoareModExpSupport FormalRV.Audit.SharedGadgets.HoareLoadedModExp
  FormalRV.Audit.SharedGadgets.HoareWindowValue FormalRV.Audit.SharedGadgets.HoareModExpError

/-! ### One multiplication's table -/

/-- one multiplication's loaded table, one piece: factor `f`, inverse factor `fi` -/
def tableF (bits N we wm : Nat) (f fi : Nat → Nat) (pass k a : Nat) : Nat :=
  ((if pass = 0 then f (a % 2 ^ we) else N - fi (a % 2 ^ we)) *
    sourceWindowN bits bits bits wm k (a / 2 ^ we)) % N

theorem tableF_packed_address (bits N we wm : Nat) (f fi : Nat → Nat) (pass k e y : Nat)
    (he : e < 2 ^ we) :
    tableF bits N we wm f fi pass k (e + 2 ^ we * y) =
      ((if pass = 0 then f e else N - fi e) * sourceWindowN bits bits bits wm k y) % N := by
  have hmod : (e + 2 ^ we * y) % 2 ^ we = e := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt he]
  have hdiv : (e + 2 ^ we * y) / 2 ^ we = y := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt he, zero_add]
  simp only [tableF, hmod, hdiv]

/-- summing the table blocks implements either pass -/
theorem tableF_window_sum (n N we wm windows : Nat) (f fi : Nat → Nat) (pass e y : Nat)
    (hn : 0 < n) (he : e < 2 ^ we) (hy : y < 2 ^ n) (hfit : n ≤ wm * windows) :
    (∑ k ∈ Finset.range windows,
      tableF n N we wm f fi pass k (e + 2 ^ we * window wm y k)) % N =
      (if pass = 0 then f e else N - fi e) * y % N := by
  simp_rw [tableF_packed_address _ _ _ _ _ _ _ _ _ _ he]
  exact window_table_sum_correct n wm windows _ N y hn hy hfit

/-- the second pass clears the old value: it adds the negated inverse -/
theorem second_pass_clearsF (N fe fie x : Nat) (hlt : fie < N)
    (hinv : (fe * fie) % N = 1 % N) :
    (x + (N - fie) * (fe * x % N)) % N = 0 := by
  have hinv' : (fe : ZMod N) * (fie : ZMod N) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' _ _ N).mpr hinv
  have hz : ((x + (N - fie) * (fe * x % N) : Nat) : ZMod N) = 0 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_mod,
      Nat.cast_mul, zero_sub]
    calc
      (x : ZMod N) + -(fie : ZMod N) * ((fe : ZMod N) * x) =
          x - ((fe : ZMod N) * (fie : ZMod N)) * x := by ring
      _ = 0 := by rw [hinv', one_mul, sub_self]
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ N).mp hz)

/-! ### One pass, then both -/

theorem source_loaded_addend_ltF (bits N we wm m pass windows tSize es src k : Nat)
    (f fi : Nat → Nat) (T : Nat → Nat) (bg : Nat → Bool) (hN : 0 < N)
    (hk : k < windows) (hts : 2 ^ (we + wm) ≤ tSize)
    (htable : ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) = tableF bits N we wm f fi pass k a) :
    T (((2 * m + pass) * windows + k) * tSize +
      (decodeReg (fun i ↦ es + i) we bg +
        2 ^ we * decodeReg (fun i ↦ src + k * wm + i) wm bg)) < N := by
  have he := FormalRV.Arithmetic.decodeReg_lt_two_pow (fun i ↦ es + i) we bg
  have hw := FormalRV.Arithmetic.decodeReg_lt_two_pow (fun i ↦ src + k * wm + i) wm bg
  have ha : decodeReg (fun i ↦ es + i) we bg +
      2 ^ we * decodeReg (fun i ↦ src + k * wm + i) wm bg < tSize := by
    rw [pow_add] at hts
    nlinarith [Nat.two_pow_pos we]
  rw [htable k hk _ ha]
  exact Nat.mod_lt _ hN

theorem source_pass_sumF (bits N we wm m pass windows tSize e y offset : Nat)
    (f fi : Nat → Nat) (T : Nat → Nat) (hbits : 0 < bits) (he : e < 2 ^ we)
    (hy : y < 2 ^ bits) (hcover : bits ≤ wm * windows) (hts : 2 ^ (we + wm) ≤ tSize)
    (htable : ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) = tableF bits N we wm f fi pass k a) :
    (offset + ∑ k ∈ Finset.range windows,
      T (((2 * m + pass) * windows + k) * tSize + e + 2 ^ we * window wm y k)) % N =
      (offset + (if pass = 0 then f e else N - fi e) * y) % N := by
  have hsum : (∑ k ∈ Finset.range windows,
      T (((2 * m + pass) * windows + k) * tSize + e + 2 ^ we * window wm y k)) =
      ∑ k ∈ Finset.range windows, tableF bits N we wm f fi pass k (e + 2 ^ we * window wm y k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.add_assoc]
    exact htable k (Finset.mem_range.mp hk) _ (packed_window_address_lt we wm e y k tSize he hts)
  rw [hsum, Nat.add_mod, tableF_window_sum bits N we wm windows f fi pass e y hbits he hy hcover,
    ← Nat.add_mod]

theorem source_pass_sum_cosetF (bits cm N we wm m pass windows tSize e r seed offset : Nat)
    (f fi : Nat → Nat) (T : Nat → Nat) (hbits : 0 < bits) (he : e < 2 ^ we)
    (hr : r < N) (hseed : seed < 2 ^ cm) (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (hcover : bits ≤ wm * windows) (hts : 2 ^ (we + wm) ≤ tSize)
    (htable : ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) = tableF bits N we wm f fi pass k a) :
    (offset + ∑ k ∈ Finset.range windows,
      T (((2 * m + pass) * windows + k) * tSize + e +
        2 ^ we * window wm (r + seed * N) k)) % N =
      (offset + (if pass = 0 then f e else N - fi e) * r) % N := by
  rw [source_pass_sumF bits N we wm m pass windows tSize e (r + seed * N) offset f fi T hbits he
    (coset_term_lt bits cm N r seed hcap hr hseed) hcover hts htable]
  simp only [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]

theorem passResidue_endF {α : Type*}
    (bits cm N we wm m pass windows tSize es src : Nat) (f fi : Nat → Nat)
    (T : Nat → Nat) (bg : α → Nat → Bool) (offset exponent residue seed : α → Nat)
    (hbits : 0 < bits) (he : ∀ a, exponent a < 2 ^ we)
    (hr : ∀ a, residue a < N) (hj : ∀ a, seed a < 2 ^ cm)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ wm * windows)
    (hts : 2 ^ (we + wm) ≤ tSize)
    (heb : ∀ a i, i < we → bg a (es + i) = (exponent a).testBit i)
    (hsb : ∀ a i, i < windows * wm → bg a (src + i) = (residue a + seed a * N).testBit i)
    (htable : ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) = tableF bits N we wm f fi pass k a) :
    passResidue we wm N es src (fun k ↦ ((2 * m + pass) * windows + k) * tSize)
      T bg offset windows = fun a ↦
        (offset a + (if pass = 0 then f (exponent a) else N - fi (exponent a)) * residue a) %
          N := by
  rw [passResidue_eq_windows we wm N es src windows _ T bg offset exponent
    (fun a ↦ residue a + seed a * N) he heb hsb windows le_rfl]
  funext a
  have hwindow (y k : Nat) : (y >>> (k * wm)) % 2 ^ wm = window wm y k := by
    simp only [window, Nat.shiftRight_eq_div_pow, ← pow_mul, Nat.mul_comm k wm]
  simp_rw [hwindow]
  exact source_pass_sum_cosetF bits cm N we wm m pass windows tSize
    (exponent a) (residue a) (seed a) (offset a) f fi T hbits (he a) (hr a) (hj a)
    hcap hcover hts htable

theorem two_pass_residue_endF {α : Type*}
    (bits cm N we wm m windows tSize es sourceBase targetBase : Nat) (f fi : Nat → Nat)
    (T : Nat → Nat) (bgFirst bgSecond : α → Nat → Bool)
    (exponent residue firstSeed secondSeed : α → Nat)
    (hbits : 0 < bits) (hN : 0 < N) (hlt : ∀ e, fi e < N)
    (hinv : ∀ e, (f e * fi e) % N = 1 % N)
    (he : ∀ a, exponent a < 2 ^ we) (hr : ∀ a, residue a < N)
    (hjFirst : ∀ a, firstSeed a < 2 ^ cm) (hjSecond : ∀ a, secondSeed a < 2 ^ cm)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ wm * windows)
    (hts : 2 ^ (we + wm) ≤ tSize)
    (hEFirst : ∀ a i, i < we → bgFirst a (es + i) = (exponent a).testBit i)
    (hESecond : ∀ a i, i < we → bgSecond a (es + i) = (exponent a).testBit i)
    (hSFirst : ∀ a i, i < windows * wm →
      bgFirst a (sourceBase + i) = (residue a + firstSeed a * N).testBit i)
    (hSSecond : ∀ a i, i < windows * wm → bgSecond a (targetBase + i) =
      ((f (exponent a) * residue a) % N + secondSeed a * N).testBit i)
    (htable : ∀ pass < 2, ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) = tableF bits N we wm f fi pass k a) :
    (passResidue we wm N es sourceBase (fun k ↦ ((2 * m + 0) * windows + k) * tSize)
      T bgFirst (fun _ ↦ 0) windows = fun a ↦ (f (exponent a) * residue a) % N) ∧
    (passResidue we wm N es targetBase (fun k ↦ ((2 * m + 1) * windows + k) * tSize)
      T bgSecond residue windows = fun _ ↦ 0) := by
  constructor
  · simpa only [ite_true, zero_add] using
      passResidue_endF bits cm N we wm m 0 windows tSize es sourceBase f fi T
        bgFirst (fun _ ↦ 0) exponent residue firstSeed hbits he hr hjFirst hcap hcover hts
        hEFirst hSFirst (htable 0 (by omega))
  · rw [passResidue_endF bits cm N we wm m 1 windows tSize es targetBase f fi T
      bgSecond residue exponent (fun a ↦ f (exponent a) * residue a % N) secondSeed
      hbits he (fun _ ↦ Nat.mod_lt _ hN) hjSecond hcap hcover hts hESecond hSSecond
      (htable 1 (by omega))]
    funext a
    simp only [Nat.one_ne_zero, ite_false]
    exact second_pass_clearsF N (f (exponent a)) (fi (exponent a)) (residue a) (hlt _) (hinv _)

/-- the two passes have at most four endpoint discrepancies per window and label -/
theorem two_pass_support_discrepancyF
    (dim bits cm N we wm m windows tSize es sourceBase targetBase EW expBits : Nat)
    (f fi : Nat → Nat)
    (T : Nat → Nat) (bg : Nat → Bool) (exponent residue : Fin (2 ^ expBits) → Nat)
    (hsep : sourceBase + bits ≤ targetBase ∨ targetBase + bits ≤ sourceBase)
    (hbits : 0 < bits) (hN : 0 < N) (hlt : ∀ e, fi e < N)
    (hinv : ∀ e, (f e * fi e) % N = 1 % N)
    (he : ∀ e, exponent e < 2 ^ we) (hr : ∀ e, residue e < N)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ wm * windows)
    (hts : 2 ^ (we + wm) ≤ tSize)
    (hE : es + we ≤ dim) (hS : sourceBase + windows * wm ≤ dim)
    (hT : targetBase + windows * wm ≤ dim)
    (hsource : sourceBase + bits ≤ dim) (htarget : targetBase + bits ≤ dim)
    (heS : ∀ i < we, ¬ (sourceBase ≤ es + i ∧ es + i < sourceBase + bits))
    (heT : ∀ i < we, ¬ (targetBase ≤ es + i ∧ es + i < targetBase + bits))
    (hsT : ∀ j < windows, ∀ i < wm,
      ¬ (targetBase ≤ sourceBase + j * wm + i ∧
        sourceBase + j * wm + i < targetBase + bits))
    (htS : ∀ j < windows, ∀ i < wm,
      ¬ (sourceBase ≤ targetBase + j * wm + i ∧
        targetBase + j * wm + i < sourceBase + bits))
    (htable : ∀ pass < 2, ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) = tableF bits N we wm f fi pass k a) :
    let product := fun e ↦ f (exponent e) * residue e % N
    let bgFirst := fun a : Fin (2 ^ expBits) × Fin (2 ^ cm) ↦
      writeBits (strideWires sourceBase 1 bits) (residue a.1 + a.2.val * N)
        (writeBits (strideWires EW 1 expBits) a.1.val bg)
    let bgSecond := fun a : Fin (2 ^ expBits) × Fin (2 ^ cm) ↦
      writeBits (strideWires targetBase 1 bits) (product a.1 + a.2.val * N)
        (writeBits (strideWires EW 1 expBits) a.1.val bg)
    (∀ a i, i < we → bgFirst a (es + i) = (exponent a.1).testBit i) →
    (∀ a i, i < we → bgSecond a (es + i) = (exponent a.1).testBit i) →
    (∀ a i, i < windows * wm → bgFirst a (sourceBase + i) =
      (residue a.1 + a.2.val * N).testBit i) →
    (∀ a i, i < windows * wm → bgSecond a (targetBase + i) =
      (product a.1 + a.2.val * N).testBit i) →
    let initial := twoCosetBasis bits cm N sourceBase targetBase EW expBits bg residue (fun _ ↦ 0)
    let actual := fun a ↦ (List.range windows).foldl
      (fun f k ↦ loadedAddAction we wm bits es (targetBase + k * wm) sourceBase
        (((2 * m + 1) * windows + k) * tSize) T f)
      ((List.range windows).foldl
        (fun f k ↦ loadedAddAction we wm bits es (sourceBase + k * wm) targetBase
          (((2 * m + 0) * windows + k) * tSize) T f) (initial a))
    let ideal := twoCosetBasis bits cm N targetBase sourceBase EW expBits bg product (fun _ ↦ 0)
    ((Finset.univ.image fun a ↦
        (⟨funbool_to_nat dim (actual a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) ∆
      (Finset.univ.image fun a ↦
        (⟨funbool_to_nat dim (ideal a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim)))).card ≤
      4 * windows * (2 ^ expBits * 2 ^ cm) := by
  intro product bgFirst bgSecond hEFirst hESecond hSFirst hSSecond initial actual ideal
  let off := fun pass k ↦ ((2 * m + pass) * windows + k) * tSize
  let p0 := passPermutation dim we wm bits es sourceBase targetBase windows (off 0) T
    hE hS htarget heT hsT
  let p1 := passPermutation dim we wm bits es targetBase sourceBase windows (off 1) T
    hE hT hsource heS htS
  let S0 := bandCosetSupport dim bits cm N targetBase Finset.univ bgFirst (fun _ ↦ 0)
  let S1 := bandCosetSupport dim bits cm N targetBase Finset.univ bgFirst
    (fun a ↦ product a.1)
  let I1 := bandCosetSupport dim bits cm N sourceBase Finset.univ bgSecond
    (fun a ↦ residue a.1)
  let S2 := bandCosetSupport dim bits cm N sourceBase Finset.univ bgSecond (fun _ ↦ 0)
  obtain ⟨hf, hs⟩ := two_pass_residue_endF bits cm N we wm m windows tSize
    es sourceBase targetBase f fi T bgFirst bgSecond (fun a ↦ exponent a.1) (fun a ↦ residue a.1)
    (fun a ↦ a.2.val) (fun a ↦ a.2.val) hbits hN hlt hinv (fun a ↦ he a.1) (fun a ↦ hr a.1)
    (fun a ↦ a.2.isLt) (fun a ↦ a.2.isLt) hcap hcover hts
    hEFirst hESecond hSFirst hSSecond htable
  have h0 : (S0.image p0 ∆ S1).card ≤ 2 * windows * (2 ^ expBits * 2 ^ cm) := by
    have h := pass_image_discrepancy dim we wm bits cm N es sourceBase targetBase windows
      (off 0) T bgFirst (fun _ ↦ 0) hE hS htarget heT hsT hN hcap (fun _ ↦ hN)
      (fun k hk a ↦ source_loaded_addend_ltF bits N we wm m 0 windows
        tSize es sourceBase k f fi T (bgFirst a) hN hk hts (htable 0 (by decide)))
    rw [hf] at h
    simpa only [S0, S1, p0, Fintype.card_prod, Fintype.card_fin] using h
  have h1 : (I1.image p1 ∆ S2).card ≤ 2 * windows * (2 ^ expBits * 2 ^ cm) := by
    have h := pass_image_discrepancy dim we wm bits cm N es targetBase sourceBase windows
      (off 1) T bgSecond (fun a ↦ residue a.1) hE hT hsource heS htS hN hcap
      (fun a ↦ hr a.1)
      (fun k hk a ↦ source_loaded_addend_ltF bits N we wm m 1 windows
        tSize es targetBase k f fi T (bgSecond a) hN hk hts (htable 1 (by decide)))
    rw [hs] at h
    simpa only [I1, S2, p1, Fintype.card_prod, Fintype.card_fin] using h
  have hrole : S1 = I1 := by
    simpa only [S1, I1, bandCosetSupport_eq_image, twoCosetBasis, bgFirst, bgSecond] using
      two_coset_roles_support dim bits cm N sourceBase targetBase EW expBits bg
        residue product hsep
  have hactual : (Finset.univ.image fun a ↦
      (⟨funbool_to_nat dim (actual a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) =
      (S0.image p0).image p1 := by
    simp only [S0, bandCosetSupport_eq_image, Finset.image_image, Function.comp_def,
      p0, p1, passPermutation_basis, actual, initial, twoCosetBasis, bgFirst, off]
  have hideal : (Finset.univ.image fun a ↦
      (⟨funbool_to_nat dim (ideal a), funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) = S2 := by
    simp only [S2, bandCosetSupport_eq_image, ideal, twoCosetBasis, bgSecond]
  rw [hactual, hideal]
  calc
    ((S0.image p0).image p1 ∆ S2).card ≤
        ((S0.image p0).image p1 ∆ S1.image p1).card + (S1.image p1 ∆ S2).card :=
      card_symmDiff_triangle _ _ _
    _ = (S0.image p0 ∆ S1).card + (I1.image p1 ∆ S2).card := by
      rw [card_symmDiff_image_perm, hrole]
    _ ≤ 2 * windows * (2 ^ expBits * 2 ^ cm) +
        2 * windows * (2 ^ expBits * 2 ^ cm) := Nat.add_le_add h0 h1
    _ = 4 * windows * (2 ^ expBits * 2 ^ cm) := by ring

/-! ### The whole loop -/

/-- the reference residue: the product of the factors the packed word's windows select -/
def logicalResidueF (N we : Nat) (fac : Nat → Nat → Nat) (m e : Nat) : Nat :=
  (∏ j ∈ Finset.range m, fac j (window we e j)) % N

theorem logicalResidueF_succ (N we : Nat) (fac : Nat → Nat → Nat) (m e : Nat) :
    logicalResidueF N we fac (m + 1) e =
      fac m (window we e m) * logicalResidueF N we fac m e % N := by
  simp only [logicalResidueF, Finset.prod_range_succ, Nat.mul_mod_mod]
  rw [Nat.mul_comm]

/-- a window reads the packed word; past the register's `expBits` wires it reads declared zero
wires, where the word has no bits either -/
theorem exponent_background_bitsP (bits base EW expBits word exp we m : Nat)
    (bg : Nat → Bool) (hgap : base + bits ≤ EW) (hexp : exp < 2 ^ expBits)
    (hpad : ∀ i, expBits ≤ i → i < (m + 1) * we → bg (EW + i) = false) :
    ∀ i < we,
      writeBits (strideWires base 1 bits) word
        (writeBits (strideWires EW 1 expBits) exp bg) (EW + m * we + i) =
      (window we exp m).testBit i := by
  intro i hi
  rw [writeBits_stride_off base 1 word bits _ (EW + m * we + i) (by intros; omega),
    Arithmetic.Windowed.window_testBit we exp m i hi]
  by_cases hm : m * we + i < expBits
  · simpa only [Nat.one_mul, Nat.add_assoc] using
      writeBits_stride_at EW 1 exp (by omega) expBits bg (m * we + i) hm
  · rw [writeBits_stride_off EW 1 exp expBits bg (EW + m * we + i) (by intros; omega),
      Nat.add_assoc, hpad (m * we + i) (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega),
      Nat.testBit_eq_false_of_lt (hexp.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- the two-coset reference after a prefix of multiplications -/
def idealFamilyF (bits cm N we pb wb EW expBits : Nat) (fac : Nat → Nat → Nat) (m : Nat)
    (bg : Nat → Bool) : ((Fin (2 ^ expBits) × Fin (2 ^ cm)) × Fin (2 ^ cm)) → Nat → Bool :=
  twoCosetBasis bits cm N (activeBase pb wb m) (activeBase pb wb (m + 1)) EW expBits bg
    (fun e ↦ logicalResidueF N we fac m e.val) (fun _ ↦ 0)

def idealSupportF (dim bits cm N we pb wb EW expBits : Nat) (fac : Nat → Nat → Nat) (m : Nat)
    (bg : Nat → Bool) : Finset (Fin (2 ^ dim)) :=
  Finset.univ.image fun a ↦
    ⟨funbool_to_nat dim (idealFamilyF bits cm N we pb wb EW expBits fac m bg a),
      funbool_to_nat_lt dim _⟩

/-- the source loop on the prepared two-coset family -/
def actualFamilyF (bits cm N we wm windows tSize pb wb EW expBits m : Nat)
    (T : Nat → Nat) (bg : Nat → Bool)
    (a : (Fin (2 ^ expBits) × Fin (2 ^ cm)) × Fin (2 ^ cm)) : Nat → Bool :=
  (List.range m).foldl
    (fun f j ↦ multiplicationAction we wm bits pb wb EW j windows tSize T f)
    (twoCosetBasis bits cm N pb wb EW expBits bg (fun _ ↦ 1) (fun _ ↦ 0) a)

theorem initial_familyF (bits cm N we pb wb EW expBits : Nat) (fac : Nat → Nat → Nat)
    (bg : Nat → Bool) (hN : 1 < N) (horder : pb ≤ wb) :
    idealFamilyF bits cm N we pb wb EW expBits fac 0 bg =
      twoCosetBasis bits cm N pb wb EW expBits bg (fun _ ↦ 1) (fun _ ↦ 0) := by
  simp only [idealFamilyF, logicalResidueF, Finset.prod_range_zero, Nat.mod_eq_of_lt hN,
    activeBase, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
    show 1 % 2 = 1 from by decide, Nat.one_mul, Nat.add_sub_of_le horder]

/-- the aligned source family is this family at every multiplication count -/
theorem actualFamily_eq_F (bits cm N g gInv we wm nA mults windows tSize pb wb EW expBits m : Nat)
    (T : Nat → Nat) (bg : Nat → Bool) (hN : 1 < N) (horder : pb ≤ wb) :
    actualFamily bits cm N g gInv we wm nA mults windows tSize pb wb EW expBits m T bg =
      actualFamilyF bits cm N we wm windows tSize pb wb EW expBits m T bg := by
  funext a
  simp only [actualFamily, actualFamilyF,
    initial_family bits cm N g gInv we nA mults pb wb EW expBits bg hN horder]

/-- each multiplication reaches the next reference up to four discrepancies per window -/
theorem multiplication_ideal_discrepancyF
    (dim bits cm N we wm windows tSize pb wb EW expBits m : Nat)
    (fac facInv : Nat → Nat → Nat) (T : Nat → Nat) (bg : Nat → Bool)
    (hbits : 0 < bits) (hN : 0 < N) (hlt : ∀ e, facInv m e < N)
    (hinv : ∀ e, (fac m e * facInv m e) % N = 1 % N)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ wm * windows)
    (hts : 2 ^ (we + wm) ≤ tSize)
    (hp : pb + max bits (windows * wm) ≤ wb)
    (hw : wb + max bits (windows * wm) ≤ EW)
    (hfitM : EW + (m + 1) * we ≤ dim)
    (hpadE : ∀ i, expBits ≤ i → i < (m + 1) * we → bg (EW + i) = false)
    (hpadP : ∀ i, bits ≤ i → i < windows * wm → bg (pb + i) = false)
    (hpadW : ∀ i, bits ≤ i → i < windows * wm → bg (wb + i) = false)
    (htable : ∀ pass < 2, ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) =
        tableF bits N we wm (fac m) (facInv m) pass k a) :
    ((Finset.univ.image fun a ↦ (⟨funbool_to_nat dim
      (multiplicationAction we wm bits pb wb EW m windows tSize T
        (idealFamilyF bits cm N we pb wb EW expBits fac m bg a)),
          funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) ∆
      idealSupportF dim bits cm N we pb wb EW expBits fac (m + 1) bg).card ≤
      4 * windows * (2 ^ expBits * 2 ^ cm) := by
  let src := activeBase pb wb m
  let tgt := activeBase pb wb (m + 1)
  have hmaxBits : bits ≤ max bits (windows * wm) := le_max_left _ _
  have hmaxSpan : windows * wm ≤ max bits (windows * wm) := le_max_right _ _
  have hbases := activeBase_cases pb wb m (by omega)
  have hsep : src + max bits (windows * wm) ≤ tgt ∨
      tgt + max bits (windows * wm) ≤ src := by
    rcases hbases with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp only [src, tgt, hs, ht] <;> omega
  have hsrc : src + max bits (windows * wm) ≤ EW := by
    rcases hbases with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp only [src, hs] <;> omega
  have htgt : tgt + max bits (windows * wm) ≤ EW := by
    rcases hbases with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> simp only [tgt, ht] <;> omega
  have hpadSrc : ∀ i, bits ≤ i → i < windows * wm → bg (src + i) = false := by
    rcases hbases with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · simpa only [src, hs] using hpadP
    · simpa only [src, hs] using hpadW
  have hpadTgt : ∀ i, bits ≤ i → i < windows * wm → bg (tgt + i) = false := by
    rcases hbases with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · simpa only [tgt, ht] using hpadW
    · simpa only [tgt, ht] using hpadP
  have hE : EW + m * we + we ≤ dim := by
    have h := hfitM
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  let r := fun e : Fin (2 ^ expBits) ↦ logicalResidueF N we fac m e.val
  let eword := fun e : Fin (2 ^ expBits) ↦ window we e.val m
  let product := fun e ↦ fac m (eword e) * r e % N
  have hr : ∀ e, r e < N := fun _ ↦ Nat.mod_lt _ hN
  have hpr : ∀ e, product e < N := fun _ ↦ Nat.mod_lt _ hN
  have h := two_pass_support_discrepancyF dim bits cm N we wm m windows
    tSize (EW + m * we) src tgt EW expBits (fac m) (facInv m) T bg eword r
    (by rcases hsep with hsep | hsep <;> omega) hbits hN hlt hinv
    (fun e ↦ window_lt we e.val m) hr hcap hcover hts
    hE (by omega) (by omega) (by omega) (by omega)
    (by intros; omega) (by intros; omega)
    (source_windows_disjoint src tgt bits windows wm hsep)
    (source_windows_disjoint tgt src bits windows wm hsep.symm)
    htable
    (fun a ↦ exponent_background_bitsP bits src EW expBits _ a.1.val we m bg (by omega)
      a.1.isLt hpadE)
    (fun a ↦ exponent_background_bitsP bits tgt EW expBits _ a.1.val we m bg (by omega)
      a.1.isLt hpadE)
    (fun a ↦ source_background_bits bits (windows * wm) src EW expBits _ a.1.val bg
      (coset_term_lt bits cm N (r a.1) a.2.val hcap (hr a.1) a.2.isLt) (by omega) hpadSrc)
    (fun a ↦ source_background_bits bits (windows * wm) tgt EW expBits _ a.1.val bg
      (coset_term_lt bits cm N (product a.1) a.2.val hcap (hpr a.1) a.2.isLt)
      (by omega) hpadTgt)
  simpa only [idealSupportF, idealFamilyF, multiplicationAction, src, tgt, r, eword,
    activeBase_period, logicalResidueF_succ] using h

/-- the loop accumulates at most four discrepancies per window, label and multiplication -/
theorem modexp_support_discrepancyF
    (dim bits cm N we wm mults windows tSize pb wb EW expBits : Nat)
    (fac facInv : Nat → Nat → Nat) (T : Nat → Nat) (bg : Nat → Bool)
    (hbits : 0 < bits) (hN : 1 < N) (hlt : ∀ m e, facInv m e < N)
    (hinv : ∀ m e, (fac m e * facInv m e) % N = 1 % N)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ wm * windows)
    (hts : 2 ^ (we + wm) ≤ tSize)
    (hp : pb + max bits (windows * wm) ≤ wb)
    (hw : wb + max bits (windows * wm) ≤ EW)
    (hfitM : EW + mults * we ≤ dim)
    (hpadE : ∀ i, expBits ≤ i → i < mults * we → bg (EW + i) = false)
    (hpadP : ∀ i, bits ≤ i → i < windows * wm → bg (pb + i) = false)
    (hpadW : ∀ i, bits ≤ i → i < windows * wm → bg (wb + i) = false)
    (htable : ∀ m < mults, ∀ pass < 2, ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) =
        tableF bits N we wm (fac m) (facInv m) pass k a) :
    ∀ m ≤ mults,
      ((Finset.univ.image fun a ↦ (⟨funbool_to_nat dim
        (actualFamilyF bits cm N we wm windows tSize pb wb EW expBits m T bg a),
          funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) ∆
        idealSupportF dim bits cm N we pb wb EW expBits fac m bg).card ≤
        4 * m * windows * (2 ^ expBits * 2 ^ cm) := by
  let physical := fun m ↦ Finset.univ.image fun a ↦ (⟨funbool_to_nat dim
    (actualFamilyF bits cm N we wm windows tSize pb wb EW expBits m T bg a),
      funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))
  let ideal := fun m ↦ idealSupportF dim bits cm N we pb wb EW expBits fac m bg
  have horder : pb ≤ wb := by have := le_max_left bits (windows * wm); omega
  change ∀ m ≤ mults, (physical m ∆ ideal m).card ≤ _
  intro m
  induction m with
  | zero =>
    intro _
    simp [physical, ideal, actualFamilyF, idealSupportF,
      initial_familyF bits cm N we pb wb EW expBits fac bg hN horder]
  | succ m ih =>
    intro hm
    have hm' : m < mults := by omega
    have hex : (m + 1) * we ≤ mults * we := Nat.mul_le_mul_right we (by omega)
    obtain ⟨p, hpact⟩ := multiplication_permutation_exists dim bits we wm windows tSize
      pb wb EW (mults * we) m T hp hw hfitM hex
    have hphysical : physical (m + 1) = (physical m).image p := by
      simp only [physical, Finset.image_image, Function.comp_def, hpact,
        actualFamilyF, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep : ((ideal m).image p ∆ ideal (m + 1)).card ≤
        4 * windows * (2 ^ expBits * 2 ^ cm) := by
      have h := multiplication_ideal_discrepancyF dim bits cm N we wm windows tSize pb wb EW
        expBits m fac facInv T bg hbits (by omega) (hlt m) (hinv m) hcap hcover hts hp hw
        (by omega) (fun i h1 h2 ↦ hpadE i h1 (by omega)) hpadP hpadW (htable m hm')
      simpa only [ideal, idealSupportF, Finset.image_image, Function.comp_def, hpact] using h
    calc
      (physical (m + 1) ∆ ideal (m + 1)).card ≤
          (physical (m + 1) ∆ (ideal m).image p).card +
            ((ideal m).image p ∆ ideal (m + 1)).card := card_symmDiff_triangle _ _ _
      _ = (physical m ∆ ideal m).card + ((ideal m).image p ∆ ideal (m + 1)).card := by
        rw [hphysical, card_symmDiff_image_perm]
      _ ≤ 4 * m * windows * (2 ^ expBits * 2 ^ cm) +
          4 * windows * (2 ^ expBits * 2 ^ cm) := Nat.add_le_add (ih (by omega)) hstep
      _ = 4 * (m + 1) * windows * (2 ^ expBits * 2 ^ cm) := by ring

/-- each reference has distinct physical indices -/
theorem ideal_index_injectiveF
    (dim bits cm N we pb wb EW expBits : Nat) (fac : Nat → Nat → Nat) (m : Nat)
    (bg : Nat → Bool) (hN : 0 < N) (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (hp : pb + bits ≤ wb) (hw : wb + bits ≤ EW) (hfit : EW + expBits ≤ dim) :
    Function.Injective (fun a ↦ funbool_to_nat dim
      (idealFamilyF bits cm N we pb wb EW expBits fac m bg a)) := by
  have hb := activeBase_cases pb wb m (by omega)
  apply two_coset_index_injective dim bits cm N (activeBase pb wb m)
    (activeBase pb wb (m + 1)) EW expBits bg
    (fun e ↦ logicalResidueF N we fac m e.val) (fun _ ↦ 0)
  · rcases hb with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht] <;> omega
  · rcases hb with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs] <;> omega
  · rcases hb with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [ht] <;> omega
  · exact hfit
  · exact hcap
  · intro e; exact Nat.mod_lt _ hN
  · intro _; exact hN

/-- the loop's vector and the reference are normalised, and their squared distance is at most
`2·K/2^cm`, `K = 2·m·windows` additions -/
theorem modexp_vector_errorF
    (dim bits cm N we wm mults windows tSize pb wb EW expBits : Nat)
    (fac facInv : Nat → Nat → Nat) (T : Nat → Nat) (bg : Nat → Bool)
    (hbits : 0 < bits) (hN : 1 < N) (hlt : ∀ m e, facInv m e < N)
    (hinv : ∀ m e, (fac m e * facInv m e) % N = 1 % N)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ wm * windows)
    (hts : 2 ^ (we + wm) ≤ tSize)
    (hp : pb + max bits (windows * wm) ≤ wb)
    (hw : wb + max bits (windows * wm) ≤ EW)
    (hfit : EW + expBits ≤ dim) (hfitM : EW + mults * we ≤ dim)
    (hpadE : ∀ i, expBits ≤ i → i < mults * we → bg (EW + i) = false)
    (hpadP : ∀ i, bits ≤ i → i < windows * wm → bg (pb + i) = false)
    (hpadW : ∀ i, bits ≤ i → i < windows * wm → bg (wb + i) = false)
    (htable : ∀ m < mults, ∀ pass < 2, ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) =
        tableF bits N we wm (fac m) (facInv m) pass k a)
    (m : Nat) (hm : m ≤ mults) :
    let c := (1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ expBits
    let actual := ∑ a, c • f_to_vec dim
      (actualFamilyF bits cm N we wm windows tSize pb wb EW expBits m T bg a)
    let ideal := ∑ a, c • f_to_vec dim
      (idealFamilyF bits cm N we pb wb EW expBits fac m bg a)
    (∑ i, Complex.normSq (actual i 0)) = 1 ∧
      (∑ i, Complex.normSq (ideal i 0)) = 1 ∧
      (∑ i, Complex.normSq (actual i 0 - ideal i 0)) ≤
        2 * (((2 * m * windows : Nat) : ℝ) / (2 : ℝ) ^ cm) := by
  intro c actual ideal
  have hmax : bits ≤ max bits (windows * wm) := le_max_left _ _
  have horder : pb ≤ wb := by omega
  have hinit := ideal_index_injectiveF dim bits cm N we pb wb EW expBits fac
    0 bg (by omega) hcap (by omega) (by omega) hfit
  have hideal := ideal_index_injectiveF dim bits cm N we pb wb EW expBits fac
    m bg (by omega) hcap (by omega) (by omega) hfit
  have hactual : Function.Injective (fun a ↦ funbool_to_nat dim
      (actualFamilyF bits cm N we wm windows tSize pb wb EW expBits m T bg a)) := by
    intro a b hab
    apply hinit
    simp only [initial_familyF bits cm N we pb wb EW expBits fac bg hN horder]
    exact modexp_fold_index_injective dim bits we wm mults windows tSize pb wb EW (mults * we)
      T hp hw hfitM le_rfl m hm _ _ hab
  have hcard : 0 < (Finset.univ : Finset
      ((Fin (2 ^ expBits) × Fin (2 ^ cm)) × Fin (2 ^ cm))).card := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    positivity
  have hc : Complex.normSq c = 1 / ((Finset.univ : Finset
      ((Fin (2 ^ expBits) × Fin (2 ^ cm)) × Fin (2 ^ cm))).card : ℝ) := by
    simpa only [c, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
      two_coset_amplitude_weight cm expBits
  refine ⟨family_normalized dim Finset.univ _ c hcard hactual.injOn hc,
    family_normalized dim Finset.univ _ c hcard hideal.injOn hc, ?_⟩
  let S := Finset.univ.image fun a ↦ (⟨funbool_to_nat dim
    (actualFamilyF bits cm N we wm windows tSize pb wb EW expBits m T bg a),
      funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))
  let I := idealSupportF dim bits cm N we pb wb EW expBits fac m bg
  have ha : ∀ i, actual i 0 = if i ∈ S then c else 0 :=
    family_coeff dim Finset.univ _ c hactual.injOn
  have hi : ∀ i, ideal i 0 = if i ∈ I then c else 0 :=
    family_coeff dim Finset.univ _ c hideal.injOn
  rw [sum_normSq_sub_eq_card_symmDiff S I actual ideal c ha hi]
  have hd := modexp_support_discrepancyF dim bits cm N we wm mults windows
    tSize pb wb EW expBits fac facInv T bg hbits hN hlt hinv hcap hcover hts hp hw hfitM hpadE
    hpadP hpadW htable m hm
  have hdr : ((S ∆ I).card : ℝ) ≤
      4 * (m : ℝ) * windows * ((2 ^ expBits * 2 ^ cm : Nat) : ℝ) := by exact_mod_cast hd
  calc
    ((S ∆ I).card : ℝ) * Complex.normSq c ≤
        (4 * (m : ℝ) * windows * ((2 ^ expBits * 2 ^ cm : Nat) : ℝ)) * Complex.normSq c :=
      mul_le_mul_of_nonneg_right hdr (Complex.normSq_nonneg c)
    _ = 2 * (((2 * m * windows : Nat) : ℝ) / (2 : ℝ) ^ cm) := by
      rw [show Complex.normSq c = _ from two_coset_amplitude_weight cm expBits]
      push_cast
      field_simp
      ring

#verify_clean tableF_packed_address
#verify_clean tableF_window_sum
#verify_clean second_pass_clearsF
#verify_clean two_pass_residue_endF
#verify_clean two_pass_support_discrepancyF
#verify_clean exponent_background_bitsP
#verify_clean initial_familyF
#verify_clean actualFamily_eq_F
#verify_clean multiplication_ideal_discrepancyF
#verify_clean modexp_support_discrepancyF
#verify_clean ideal_index_injectiveF
#verify_clean modexp_vector_errorF

end FormalRV.Audit.CainXu2026.HoareStraddledModExp
