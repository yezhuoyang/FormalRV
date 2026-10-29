import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedPassError
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoareTableRequires
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePPReleaseCoh
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePowerProductCoh
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Runway.HoareRunwayValue
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.HoareBindings
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.ChainUnlookup
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareUnlookPhaseupCoh
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.SegCohTransport
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedArithmetic
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedLoop
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedNormalization
import FormalRV.Audit.SharedGadgets.Semantic.ModExp.HoareLoadedSupport
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCopyWindow
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareModularTableValue

/-!
# The ideal residue of a complete loaded source pass

This module proves that the ideal reference of a complete loaded source pass has the intended modular
value. The table offsets are the parsed source schedule (`packed_window_address_lt`,
`source_loaded_addend_lt`), and the physical source coset representative is reduced away only after all
windows have been summed (`source_pass_sum`, `passResidue_end`, `two_pass_residue_end`). Exchanging the
roles of the two coset seeds reindexes them without moving any qubit (`swapCosetSeeds`,
`two_coset_roles_support`, `two_coset_roles_ket`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoarePassResidue

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Arithmetic
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisEncodingValidity
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.WindowedArith
open FormalRV.Audit.GidneyEkera2021.HoareModularTableValue
open FormalRV.Audit.GidneyEkera2021.HoareLoadedPassError
open FormalRV.Audit.GidneyEkera2021.HoareLoadedNormalization
open FormalRV.Audit.GidneyEkera2021.HoareLoadedSupport
open FormalRV.QParamSpec.BasisCosetReadout
open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs geTopReq)

/-- The actual packed lookup address lies in the source's table block. -/
theorem packed_window_address_lt (we wm e y k tSize : Nat)
    (he : e < 2 ^ we) (hts : 2 ^ (we + wm) ≤ tSize) :
    e + 2 ^ we * window wm y k < tSize := by
  have hw := window_lt wm y k
  have hb : 0 < 2 ^ we := Nat.two_pow_pos we
  rw [pow_add] at hts
  nlinarith

/-- Every addend selected by the actual physical decoder is below N once the
source table row is identified. This needs no source-state or distribution premise. -/
theorem source_loaded_addend_lt
    (bits N g gInv we wm nA count m pass windows tSize es src k : Nat)
    (T : Nat → Nat) (bg : Nat → Bool) (hN : 0 < N)
    (hk : k < windows) (hts : 2 ^ (we + wm) ≤ tSize)
    (htable : ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) =
        tableValueN bits N g gInv we wm bits bits nA count m pass k a) :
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

/-- Summing the actual contiguous table blocks gives the existing modular
multiply-add theorem, for either of the source's two passes. -/
theorem source_pass_sum (bits N g gInv we wm nA count m pass windows tSize e y offset : Nat)
    (T : Nat → Nat) (hbits : 0 < bits) (he : e < 2 ^ we) (hy : y < 2 ^ bits)
    (hcover : bits ≤ wm * windows) (hts : 2 ^ (we + wm) ≤ tSize)
    (htable : ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) =
        tableValueN bits N g gInv we wm bits bits nA count m pass k a) :
    (offset + ∑ k ∈ Finset.range windows,
      T (((2 * m + pass) * windows + k) * tSize + e + 2 ^ we * window wm y k)) % N =
      (offset + (if pass = 0 then factorN N g gInv we nA count m e
        else N - factorN N gInv g we nA count m e) * y) % N := by
  have hsum : (∑ k ∈ Finset.range windows,
      T (((2 * m + pass) * windows + k) * tSize + e + 2 ^ we * window wm y k)) =
      ∑ k ∈ Finset.range windows,
        tableValueN bits N g gInv we wm bits bits nA count m pass k
          (e + 2 ^ we * window wm y k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.add_assoc]
    exact htable k (Finset.mem_range.mp hk) _ (packed_window_address_lt we wm e y k tSize he hts)
  rw [hsum, Nat.add_mod,
    table_window_sum_correct bits N g gInv we wm nA count m pass windows e y hbits he hy hcover,
    ← Nat.add_mod]

/-- The complete pass depends on the logical residue, not its finite coset seed.
The capacity condition is what permits the existing word-window theorem to apply. -/
theorem source_pass_sum_coset
    (bits cm N g gInv we wm nA count m pass windows tSize e r seed offset : Nat)
    (T : Nat → Nat) (hbits : 0 < bits) (he : e < 2 ^ we)
    (hr : r < N) (hseed : seed < 2 ^ cm) (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (hcover : bits ≤ wm * windows) (hts : 2 ^ (we + wm) ≤ tSize)
    (htable : ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) =
        tableValueN bits N g gInv we wm bits bits nA count m pass k a) :
    (offset + ∑ k ∈ Finset.range windows,
      T (((2 * m + pass) * windows + k) * tSize + e +
        2 ^ we * window wm (r + seed * N) k)) % N =
      (offset + (if pass = 0 then factorN N g gInv we nA count m e
        else N - factorN N gInv g we nA count m e) * r) % N := by
  rw [source_pass_sum bits N g gInv we wm nA count m pass windows tSize e
    (r + seed * N) offset T hbits he (coset_term_lt bits cm N r seed hcap hr hseed)
    hcover hts htable]
  simp only [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]

/-- The maintained ideal prefix reference reaches the modular multiply-add value
at the end of the actual source window schedule. -/
theorem passResidue_end {α : Type*}
    (bits cm N g gInv we wm nA count m pass windows tSize es src : Nat)
    (T : Nat → Nat) (bg : α → Nat → Bool) (offset exponent residue seed : α → Nat)
    (hbits : 0 < bits) (he : ∀ a, exponent a < 2 ^ we)
    (hr : ∀ a, residue a < N) (hj : ∀ a, seed a < 2 ^ cm)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ wm * windows)
    (hts : 2 ^ (we + wm) ≤ tSize)
    (heb : ∀ a i, i < we → bg a (es + i) = (exponent a).testBit i)
    (hsb : ∀ a i, i < windows * wm → bg a (src + i) = (residue a + seed a * N).testBit i)
    (htable : ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) =
        tableValueN bits N g gInv we wm bits bits nA count m pass k a) :
    passResidue we wm N es src (fun k ↦ ((2 * m + pass) * windows + k) * tSize)
      T bg offset windows = fun a ↦
        (offset a + (if pass = 0 then factorN N g gInv we nA count m (exponent a)
          else N - factorN N gInv g we nA count m (exponent a)) * residue a) % N := by
  rw [passResidue_eq_windows we wm N es src windows _ T bg offset exponent
    (fun a ↦ residue a + seed a * N) he heb hsb windows le_rfl]
  funext a
  have hwindow (y k : Nat) : (y >>> (k * wm)) % 2 ^ wm = window wm y k := by
    simp only [window, Nat.shiftRight_eq_div_pow, ← pow_mul, Nat.mul_comm k wm]
  simp_rw [hwindow]
  exact source_pass_sum_coset bits cm N g gInv we wm nA count m pass windows tSize
    (exponent a) (residue a) (seed a) (offset a) T hbits (he a) (hr a) (hj a)
    hcap hcover hts htable

/-- Both complete source passes have their intended logical residues. Each pass
retains its own finite source seed; the second adds the proved negative inverse. -/
theorem two_pass_residue_end {α : Type*}
    (bits cm N g gInv we wm nA count m windows tSize es sourceBase targetBase : Nat)
    (T : Nat → Nat) (bgFirst bgSecond : α → Nat → Bool)
    (exponent residue firstSeed secondSeed : α → Nat)
    (hbits : 0 < bits) (hN : 0 < N) (hInv : (g * gInv) % N = 1 % N)
    (he : ∀ a, exponent a < 2 ^ we) (hr : ∀ a, residue a < N)
    (hjFirst : ∀ a, firstSeed a < 2 ^ cm) (hjSecond : ∀ a, secondSeed a < 2 ^ cm)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ wm * windows)
    (hts : 2 ^ (we + wm) ≤ tSize)
    (hEFirst : ∀ a i, i < we → bgFirst a (es + i) = (exponent a).testBit i)
    (hESecond : ∀ a i, i < we → bgSecond a (es + i) = (exponent a).testBit i)
    (hSFirst : ∀ a i, i < windows * wm →
      bgFirst a (sourceBase + i) = (residue a + firstSeed a * N).testBit i)
    (hSSecond : ∀ a i, i < windows * wm → bgSecond a (targetBase + i) =
      ((factorN N g gInv we nA count m (exponent a) * residue a) % N +
        secondSeed a * N).testBit i)
    (htable : ∀ pass < 2, ∀ k < windows, ∀ a < tSize,
      T (((2 * m + pass) * windows + k) * tSize + a) =
        tableValueN bits N g gInv we wm bits bits nA count m pass k a) :
    (passResidue we wm N es sourceBase (fun k ↦ ((2 * m + 0) * windows + k) * tSize)
      T bgFirst (fun _ ↦ 0) windows = fun a ↦
        (factorN N g gInv we nA count m (exponent a) * residue a) % N) ∧
    (passResidue we wm N es targetBase (fun k ↦ ((2 * m + 1) * windows + k) * tSize)
      T bgSecond residue windows = fun _ ↦ 0) := by
  constructor
  · simpa only [if_true, zero_add] using
      passResidue_end bits cm N g gInv we wm nA count m 0 windows tSize es sourceBase T
        bgFirst (fun _ ↦ 0) exponent residue firstSeed hbits he hr hjFirst hcap hcover hts
        hEFirst hSFirst (htable 0 (by omega))
  · rw [passResidue_end bits cm N g gInv we wm nA count m 1 windows tSize es targetBase T
      bgSecond residue exponent
      (fun a ↦ factorN N g gInv we nA count m (exponent a) * residue a % N) secondSeed
      hbits he (fun _ ↦ Nat.mod_lt _ hN) hjSecond hcap hcover hts hESecond hSSecond
      (htable 1 (by omega))]
    funext a
    simp only [Nat.one_ne_zero, if_false]
    exact second_pass_clears N g gInv we nA count m (exponent a) (residue a) hN hInv

/-- Reindexing the two independent coset seeds changes their roles, not any qubit. -/
def swapCosetSeeds (expBits cm : Nat) :
    ((Fin (2 ^ expBits) × Fin (2 ^ cm)) × Fin (2 ^ cm)) ≃
      ((Fin (2 ^ expBits) × Fin (2 ^ cm)) × Fin (2 ^ cm)) where
  toFun a := ((a.1.1, a.2), a.1.2)
  invFun a := ((a.1.1, a.2), a.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exchanging source and target roles reindexes both finite seeds and commutes
the existing disjoint writes. It introduces no physical SWAP operation. -/
theorem two_coset_roles_basis (bits cm N sourceBase targetBase EW expBits : Nat)
    (bg : Nat → Bool) (r s : Fin (2 ^ expBits) → Nat)
    (hsep : sourceBase + bits ≤ targetBase ∨ targetBase + bits ≤ sourceBase)
    (a : (Fin (2 ^ expBits) × Fin (2 ^ cm)) × Fin (2 ^ cm)) :
    twoCosetBasis bits cm N sourceBase targetBase EW expBits bg r (fun a ↦ s a.1) a =
      twoCosetBasis bits cm N targetBase sourceBase EW expBits bg s (fun a ↦ r a.1)
        (swapCosetSeeds expBits cm a) := by
  exact write_bands_commute sourceBase bits targetBase bits
    (r a.1.1 + a.1.2.val * N) (s a.1.1 + a.2.val * N) hsep
    (writeBits (strideWires EW 1 expBits) a.1.1.val bg)

/-- The complete physical ideal support is unchanged when the next pass exchanges
the source and target roles; both seed coordinates are retained. -/
theorem two_coset_roles_support (dim bits cm N sourceBase targetBase EW expBits : Nat)
    (bg : Nat → Bool) (r s : Fin (2 ^ expBits) → Nat)
    (hsep : sourceBase + bits ≤ targetBase ∨ targetBase + bits ≤ sourceBase) :
    (Finset.univ.image fun a ↦ (⟨funbool_to_nat dim
      (twoCosetBasis bits cm N sourceBase targetBase EW expBits bg r (fun a ↦ s a.1) a),
        funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) =
    (Finset.univ.image fun a ↦ (⟨funbool_to_nat dim
      (twoCosetBasis bits cm N targetBase sourceBase EW expBits bg s (fun a ↦ r a.1) a),
        funbool_to_nat_lt dim _⟩ : Fin (2 ^ dim))) := by
  conv_rhs => rw [← Finset.image_univ_equiv (swapCosetSeeds expBits cm)]
  rw [Finset.image_image]
  apply Finset.image_congr
  intro a _
  apply Fin.ext
  exact congrArg (funbool_to_nat dim) (two_coset_roles_basis bits cm N sourceBase targetBase
    EW expBits bg r s hsep a)

/-- The same seed reindexing preserves the explicit ideal reference vector. -/
theorem two_coset_roles_ket (dim bits cm N sourceBase targetBase EW expBits : Nat)
    (bg : Nat → Bool) (r s : Fin (2 ^ expBits) → Nat)
    (hsep : sourceBase + bits ≤ targetBase ∨ targetBase + bits ≤ sourceBase) (c : ℂ) :
    (∑ a, c • f_to_vec dim
      (twoCosetBasis bits cm N sourceBase targetBase EW expBits bg r (fun a ↦ s a.1) a)) =
    (∑ a, c • f_to_vec dim
      (twoCosetBasis bits cm N targetBase sourceBase EW expBits bg s (fun a ↦ r a.1) a)) := by
  apply Fintype.sum_equiv (swapCosetSeeds expBits cm)
  intro a
  rw [two_coset_roles_basis bits cm N sourceBase targetBase EW expBits bg r s hsep a]

#verify_clean packed_window_address_lt
#verify_clean source_loaded_addend_lt
#verify_clean source_pass_sum
#verify_clean source_pass_sum_coset
#verify_clean passResidue_end
#verify_clean two_pass_residue_end
#verify_clean swapCosetSeeds
#verify_clean two_coset_roles_basis
#verify_clean two_coset_roles_support
#verify_clean two_coset_roles_ket

end FormalRV.Audit.GidneyEkera2021.HoarePassResidue
