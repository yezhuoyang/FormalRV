import FormalRV.QParamSpec.Basis.EncodingValidity
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent

/-!
# Physical basis collisions of two finite coset registers

This module characterizes physical basis collisions of two finite coset registers. The words are written
with the existing band writer over an arbitrary fixed background (`write_bands_commute`,
`write_band_index_iff`, `write_band_pattern_iff`). Capacity is explicit, and both coset representative
indices are retained; neither coset is replaced by a residue ket: `coset_word_eq_iff`,
`two_words_index_iff`, `two_cosets_index_iff`, `active_coset_index_iff` and
`exponent_active_coset_index_iff` state when two basis indices collide.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.BasisCosetReadout

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisEncodingValidity

/-- Existing writes on two disjoint contiguous bands commute, in either physical
register order. This is also the shared word-algebra step used by the IQFT ladder. -/
theorem write_bands_commute (b n c m x y : Nat)
    (hsep : b + n ≤ c ∨ c + m ≤ b) (g : Nat → Bool) :
    writeBits (strideWires c 1 m) y (writeBits (strideWires b 1 n) x g) =
      writeBits (strideWires b 1 n) x (writeBits (strideWires c 1 m) y g) := by
  funext w
  by_cases h1 : ∃ i, i < n ∧ w = b + 1 * i
  · obtain ⟨i, hi, rfl⟩ := h1
    rw [writeBits_stride_off c 1 y m _ (b + 1 * i) (by
      intro j hj hh
      rcases hsep with hsep | hsep <;> omega),
      writeBits_stride_at b 1 x (by omega) n _ i hi,
      writeBits_stride_at b 1 x (by omega) n _ i hi]
  · by_cases h2 : ∃ j, j < m ∧ w = c + 1 * j
    · obtain ⟨j, hj, rfl⟩ := h2
      rw [writeBits_stride_at c 1 y (by omega) m _ j hj,
        writeBits_stride_off b 1 x n _ (c + 1 * j) (by
          intro i hi hh
          rcases hsep with hsep | hsep <;> omega),
        writeBits_stride_at c 1 y (by omega) m _ j hj]
    · push Not at h1 h2
      rw [writeBits_stride_off c 1 y m _ w (fun j hj ↦ by have := h2 j hj; omega),
        writeBits_stride_off b 1 x n _ w (fun i hi ↦ by have := h1 i hi; omega),
        writeBits_stride_off b 1 x n _ w (fun i hi ↦ by have := h1 i hi; omega),
        writeBits_stride_off c 1 y m _ w (fun j hj ↦ by have := h2 j hj; omega)]

/-- Two separated word bands retain both words in their actual physical basis index. -/
theorem two_words_index_iff (dim bits pBase wBase x y x' y' : Nat) (bg : Nat → Bool)
    (hsep : pBase + bits ≤ wBase) (hfit : wBase + bits ≤ dim)
    (hx : x < 2 ^ bits) (hy : y < 2 ^ bits)
    (hx' : x' < 2 ^ bits) (hy' : y' < 2 ^ bits) :
    funbool_to_nat dim (writeBits (strideWires wBase 1 bits) y
        (writeBits (strideWires pBase 1 bits) x bg)) =
      funbool_to_nat dim (writeBits (strideWires wBase 1 bits) y'
        (writeBits (strideWires pBase 1 bits) x' bg)) ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have he := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim _ _ h
    have hlow (a b i : Nat) (hi : i < bits) :
        writeBits (strideWires wBase 1 bits) b
          (writeBits (strideWires pBase 1 bits) a bg) (pBase + i) = Nat.testBit a i := by
      rw [writeBits_stride_off wBase 1 b bits _ (pBase + i)
        (fun j hj h ↦ by omega),
        show pBase + i = pBase + 1 * i by omega,
        writeBits_stride_at pBase 1 a (by omega) bits bg i hi]
    have hhigh (a b i : Nat) (hi : i < bits) :
        writeBits (strideWires wBase 1 bits) b
          (writeBits (strideWires pBase 1 bits) a bg) (wBase + i) = Nat.testBit b i := by
      rw [show wBase + i = wBase + 1 * i by omega,
        writeBits_stride_at wBase 1 b (by omega) bits _ i hi]
    constructor
    · have hd := FormalRV.Arithmetic.decodeReg_congr (fun i ↦ pBase + i)
        (fun i ↦ pBase + i) bits _ _ (fun i hi ↦ he (pBase + i) (by omega))
      rw [FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit _ bits x _ (hlow x y),
        FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit _ bits x' _ (hlow x' y')] at hd
      simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] using hd
    · have hd := FormalRV.Arithmetic.decodeReg_congr (fun i ↦ wBase + i)
        (fun i ↦ wBase + i) bits _ _ (fun i hi ↦ he (wBase + i) (by omega))
      rw [FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit _ bits y _ (hhigh x y),
        FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit _ bits y' _ (hhigh x' y')] at hd
      simpa only [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy'] using hd
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Equality of ordinary coset words means equality of both the logical residue
and the representative index. -/
theorem coset_word_eq_iff (N r r' i i' : Nat) (hr : r < N) (hr' : r' < N) :
    r + i * N = r' + i' * N ↔ r = r' ∧ i = i' := by
  constructor
  · intro h
    have he : r = r' := by
      have := congrArg (fun x ↦ x % N) h
      simpa [Nat.add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using this
    refine ⟨he, ?_⟩
    rw [he] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) (Nat.add_left_cancel h)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The two physical cosets collide exactly when both logical residues and both
representative indices coincide. Any fixed surrounding assignment is permitted. -/
theorem two_cosets_index_iff (dim bits cm N pBase wBase r s r' s' i j i' j' : Nat)
    (bg : Nat → Bool) (hsep : pBase + bits ≤ wBase) (hfit : wBase + bits ≤ dim)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits)
    (hr : r < N) (hs : s < N) (hr' : r' < N) (hs' : s' < N)
    (hi : i < 2 ^ cm) (hj : j < 2 ^ cm) (hi' : i' < 2 ^ cm) (hj' : j' < 2 ^ cm) :
    funbool_to_nat dim (writeBits (strideWires wBase 1 bits) (s + j * N)
        (writeBits (strideWires pBase 1 bits) (r + i * N) bg)) =
      funbool_to_nat dim (writeBits (strideWires wBase 1 bits) (s' + j' * N)
        (writeBits (strideWires pBase 1 bits) (r' + i' * N) bg)) ↔
      r = r' ∧ s = s' ∧ i = i' ∧ j = j' := by
  rw [two_words_index_iff dim bits pBase wBase _ _ _ _ bg hsep hfit
    (coset_term_lt bits cm N r i hcap hr hi) (coset_term_lt bits cm N s j hcap hs hj)
    (coset_term_lt bits cm N r' i' hcap hr' hi')
    (coset_term_lt bits cm N s' j' hcap hs' hj'),
    coset_word_eq_iff N r r' i i' hr hr', coset_word_eq_iff N s s' j j' hs hs']
  tauto

/-- Either parity choice of the active data register retains the modular label and
both finite coset indices. The inactive logical residue is zero, not its whole register. -/
theorem active_coset_index_iff (activeHigh : Bool)
    (dim bits cm N pBase wBase r r' i j i' j' : Nat) (bg : Nat → Bool)
    (hsep : pBase + bits ≤ wBase) (hfit : wBase + bits ≤ dim)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hr : r < N) (hr' : r' < N)
    (hi : i < 2 ^ cm) (hj : j < 2 ^ cm) (hi' : i' < 2 ^ cm) (hj' : j' < 2 ^ cm) :
    funbool_to_nat dim
        (writeBits (strideWires wBase 1 bits) ((if activeHigh then r else 0) + j * N)
          (writeBits (strideWires pBase 1 bits) ((if activeHigh then 0 else r) + i * N) bg)) =
      funbool_to_nat dim
        (writeBits (strideWires wBase 1 bits) ((if activeHigh then r' else 0) + j' * N)
          (writeBits (strideWires pBase 1 bits) ((if activeHigh then 0 else r') + i' * N) bg)) ↔
      r = r' ∧ i = i' ∧ j = j' := by
  cases activeHigh
  · simpa only [Bool.false_eq_true, if_false, true_and] using
      two_cosets_index_iff dim bits cm N pBase wBase r 0 r' 0 i j i' j' bg hsep hfit hcap
        hr (by omega) hr' (by omega) hi hj hi' hj'
  · simpa only [if_true, true_and] using
      two_cosets_index_iff dim bits cm N pBase wBase 0 r 0 r' i j i' j' bg hsep hfit hcap
        (by omega) hr (by omega) hr' hi hj hi' hj'

/-- Writing a bounded word on a common background band retains the word and every
other physical bit. This is a statement about existing basis indices, not an interpreter. -/
theorem write_band_index_iff (dim base n v v' : Nat) (f g : Nat → Bool)
    (hfit : base + n ≤ dim) (hv : v < 2 ^ n) (hv' : v' < 2 ^ n)
    (hbg : ∀ i < n, f (base + i) = g (base + i)) :
    funbool_to_nat dim (writeBits (strideWires base 1 n) v f) =
      funbool_to_nat dim (writeBits (strideWires base 1 n) v' g) ↔
      v = v' ∧ funbool_to_nat dim f = funbool_to_nat dim g := by
  have hbit (a : Nat) (b : Nat → Bool) (i : Nat) (hi : i < n) :
      writeBits (strideWires base 1 n) a b (base + i) = Nat.testBit a i := by
    simpa only [Nat.one_mul] using writeBits_stride_at base 1 a (by omega) n b i hi
  constructor
  · intro h
    have he := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim _ _ h
    constructor
    · have hd := FormalRV.Arithmetic.decodeReg_congr (fun i ↦ base + i)
        (fun i ↦ base + i) n _ _ (fun i hi ↦ he (base + i) (by omega))
      rw [FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit _ n v _ (hbit v f),
        FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit _ n v' _ (hbit v' g)] at hd
      simpa only [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv'] using hd
    · apply funbool_to_nat_congr
      intro w hw
      by_cases hin : ∃ i < n, w = base + i
      · obtain ⟨i, hi, rfl⟩ := hin
        exact hbg i hi
      · have hoff : ∀ i < n, w ≠ base + 1 * i := by
          intro i hi h
          exact hin ⟨i, hi, by simpa only [Nat.one_mul] using h⟩
        simpa only [writeBits_stride_off base 1 v n f w hoff,
          writeBits_stride_off base 1 v' n g w hoff] using he w hw
  · rintro ⟨rfl, h⟩
    have he := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim _ _ h
    apply funbool_to_nat_congr
    intro w hw
    by_cases hin : ∃ i < n, w = base + i
    · obtain ⟨i, hi, rfl⟩ := hin
      rw [hbit v f i hi, hbit v g i hi]
    · have hoff : ∀ i < n, w ≠ base + 1 * i := by
        intro i hi h
        exact hin ⟨i, hi, by simpa only [Nat.one_mul] using h⟩
      rw [writeBits_stride_off base 1 v n f w hoff,
        writeBits_stride_off base 1 v n g w hoff]
      exact he w hw

/-- The actual contiguous-band projector selects precisely the bounded word written
on that band, regardless of the surrounding state. -/
theorem write_band_pattern_iff (base n v u : Nat) (bg : Nat → Bool)
    (hv : v < 2 ^ n) (hu : u < 2 ^ n) :
    (∀ p ∈ ((List.range n).map (fun i ↦ base + i)).zipIdx,
      writeBits (strideWires base 1 n) v bg p.1 = Nat.testBit u p.2) ↔ v = u := by
  rw [FormalRV.QParamSpec.BasisReadoutEvent.window_pattern_iff]
  have hbit (i : Nat) (hi : i < n) :
      writeBits (strideWires base 1 n) v bg (base + i) = Nat.testBit v i := by
    simpa only [Nat.one_mul] using writeBits_stride_at base 1 v (by omega) n bg i hi
  constructor
  · intro h
    have hvd := FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit
      (fun i ↦ base + i) n v _ hbit
    have hud := FormalRV.Arithmetic.decodeReg_eq_mod_of_testBit
      (fun i ↦ base + i) n u _ h
    rw [hvd, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hu] at hud
    exact hud
  · rintro rfl
    exact hbit

/-- After the two Fourier ladders, a physical basis collision requires the same
exponent reading, modular label, and both coset indices. -/
theorem exponent_active_coset_index_iff (activeHigh : Bool)
    (dim bits cm N pBase wBase EW n r r' i j i' j' v v' : Nat) (bg : Nat → Bool)
    (hsep : pBase + bits ≤ wBase) (hbefore : wBase + bits ≤ EW) (hfit : EW + n ≤ dim)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hr : r < N) (hr' : r' < N)
    (hi : i < 2 ^ cm) (hj : j < 2 ^ cm) (hi' : i' < 2 ^ cm) (hj' : j' < 2 ^ cm)
    (hv : v < 2 ^ n) (hv' : v' < 2 ^ n) :
    funbool_to_nat dim (writeBits (strideWires EW 1 n) v
        (writeBits (strideWires wBase 1 bits) ((if activeHigh then r else 0) + j * N)
          (writeBits (strideWires pBase 1 bits) ((if activeHigh then 0 else r) + i * N) bg))) =
      funbool_to_nat dim (writeBits (strideWires EW 1 n) v'
        (writeBits (strideWires wBase 1 bits) ((if activeHigh then r' else 0) + j' * N)
          (writeBits (strideWires pBase 1 bits) ((if activeHigh then 0 else r') + i' * N) bg))) ↔
      v = v' ∧ r = r' ∧ i = i' ∧ j = j' := by
  have hoff (x y k : Nat) : writeBits (strideWires wBase 1 bits) y
      (writeBits (strideWires pBase 1 bits) x bg) (EW + k) = bg (EW + k) := by
    rw [writeBits_stride_off wBase 1 y bits _ (EW + k) (fun t ht h ↦ by omega),
      writeBits_stride_off pBase 1 x bits bg (EW + k) (fun t ht h ↦ by omega)]
  rw [write_band_index_iff dim EW n v v' _ _ hfit hv hv'
    (fun k _ ↦ by rw [hoff, hoff]),
    active_coset_index_iff activeHigh dim bits cm N pBase wBase r r' i j i' j' bg
      hsep (by omega) hcap hr hr' hi hj hi' hj']

#verify_clean write_bands_commute
#verify_clean two_words_index_iff
#verify_clean coset_word_eq_iff
#verify_clean two_cosets_index_iff
#verify_clean active_coset_index_iff
#verify_clean write_band_index_iff
#verify_clean write_band_pattern_iff
#verify_clean exponent_active_coset_index_iff

end FormalRV.QParamSpec.BasisCosetReadout
