import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwPass
import FormalRV.QParamSpec.Basis.Probability.PermutationOverlap
import FormalRV.QParamSpec.Basis.Probability.UniformSupport

/-!
# Runway register words

The words a runway computation moves between, as functions of its parameters: the folded and
virtual words of a runway register (`vwWidthN`, `vwPosN`, `vwWordN`, `fSumN`, `rwFoldN`), the coset
encoding's bound (`cosetEnc_lt`), the runway table word (`rtwN`, `rtw_get`, `rtw_lt`, `rtw_bit`),
the multiply-add and modular-exponentiation register states (`mrAccN`, `mrEnt`, `rmPN`, `rmWN`,
`rsStateN`, `rsStepN`, `rm_bounds`) and the ideal and physical runway tables over the index set
`ixSet` (`physT`). GidneyEkera2021's runway rows prove these words are what its parsed rows write;
the recycled-window readout reads them.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace GERunway

open scoped BigOperators
open FormalRV.QParamSpec.BasisRail (bitN bitN_lt_two)
open GEWordContract

/-- the virtual word's width: non-top mains, the top piece, the carries -/
def vwWidthN (P G L : Nat) : Nat := (P - 1) * (G + 1) + L

/-- the wire holding virtual bit `v` of the folded register at `R` -/
def vwPosN (P G L R v : Nat) : Nat :=
  if v < (P - 1) * G then R + v / G * L + v % G
  else if v < (P - 1) * G + L then R + (P - 1) * L + v - (P - 1) * G
  else R + P * L + (v - (P - 1) * G - L)

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.QParamSpec.QParamSpec.DefCongr
open GEWordContract

/-! ### Words -/

/-- fold `p`'s sum: piece `p + 1`'s low band plus piece `p`'s runway -/
def fSumN (G L R z p : Nat) : Nat :=
  getRegN z (R + (p + 1) * L) (L - G) + getRegN z (R + p * L + G) (L - G)

/-- the first `n` folds, each reading the input word `z` (the source define `rwFold`) -/
def rwFoldN (G L R P : Nat) : Nat → Nat → Nat
  | 0, z => z
  | p + 1, z => setRegN (setRegN (rwFoldN G L R P p z) (R + (p + 1) * L) (L - G)
      (fSumN G L R z p % 2 ^ (L - G))) (R + P * L + p) 1 (fSumN G L R z p >>> (L - G))

/-- the virtual word of the pattern `y` -/
def vwWordN (P G L y : Nat) : Nat :=
  ∑ v ∈ Finset.range (vwWidthN P G L),
    bitN (rwFoldN G L 0 P (P - 1) y) (vwPosN P G L 0 v) * 2 ^ v

open scoped BigOperators Classical
open Matrix
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCosetReadout (two_words_index_iff coset_word_eq_iff
  write_band_index_iff write_band_pattern_iff)
open FormalRV.Shor.ProgramAdapters.CircPairRail

/-! ### The coset encoding is injective -/

theorem cosetEnc_lt (G cm P N r a : Nat) : cosetEnc G cm P N r a < 2 ^ (P * (G + cm)) :=
  rwEnc_lt _ _ _ _ _

open scoped ComplexOrder

/-! ### The accumulated target -/

/-- window `k`'s entry of the pass's table, at the virtual word's window `k` -/
def mrEnt (T : Nat → Nat) (P g L m pass nW tSize wE wM y e k : Nat) : Nat :=
  T (((2 * m + pass) * nW + k) * tSize + e + 2 ^ wE * ((vwWordN P g L y >>> (k * wM)) % 2 ^ wM))

/-- the target after the first `k` windows, each piece plus its share of the entries; at
`k = numWinMul` the source define `rwPassSum` -/
def mrAccN (T : Nat → Nat) (P g L m pass nW tSize wE wM x y e k : Nat) : Nat :=
  ∑ p ∈ Finset.range P, ((x >>> (p * L)) % 2 ^ L + ∑ j ∈ Finset.range k,
    (mrEnt T P g L m pass nW tSize wE wM y e j >>> (p * g)) % 2 ^ g) % 2 ^ L * 2 ^ (p * L)

section Acc

variable (T : Nat → Nat) (P g L m pass nW tSize wE wM x y e : Nat)

theorem mrAcc_lt (k : Nat) : mrAccN T P g L m pass nW tSize wE wM x y e k < 2 ^ (P * L) :=
  digits_lt (fun _ _ ↦ Nat.mod_lt _ (Nat.two_pow_pos L))

end Acc

section RMWords

/-- the multiplication's `pBase` result (the source define `rwMulP`) -/
def rmPN (T : Nat → Nat) (P g L wE wM x y e m nW tSize : Nat) : Nat :=
  if m % 2 = 0 then
    mrAccN T P g L m 1 nW tSize wE wM x (mrAccN T P g L m 0 nW tSize wE wM y x e nW) e nW
  else mrAccN T P g L m 0 nW tSize wE wM x y e nW

/-- the multiplication's `wBase` result (the source define `rwMulW`) -/
def rmWN (T : Nat → Nat) (P g L wE wM x y e m nW tSize : Nat) : Nat :=
  if m % 2 = 0 then mrAccN T P g L m 0 nW tSize wE wM y x e nW
  else mrAccN T P g L m 1 nW tSize wE wM y (mrAccN T P g L m 0 nW tSize wE wM x y e nW) e nW

variable {dim W P g L pb wb ob tg sr az eb ew m nW wE wM ctrl cb tSize : Nat} {T : Nat → Nat}

end RMWords

/-! ### The state (the source defines `rwModStep`, `rwModState`) -/

section RState

variable (T : Nat → Nat) (P g L wE wM : Nat)

def rsStepN (s e m nW tSize : Nat) : Nat :=
  rmPN T P g L wE wM (s % 2 ^ (P * L)) (s / 2 ^ (P * L)) ((e >>> (m * wE)) % 2 ^ wE) m nW tSize +
    2 ^ (P * L) *
      rmWN T P g L wE wM (s % 2 ^ (P * L)) (s / 2 ^ (P * L)) ((e >>> (m * wE)) % 2 ^ wE) m nW tSize

def rsStateN (x y e nW tSize : Nat) : Nat → Nat
  | 0 => x + 2 ^ (P * L) * y
  | r + 1 => rsStepN T P g L wE wM (rsStateN x y e nW tSize r) e r nW tSize

theorem rm_bounds (x y e m nW tSize : Nat) :
    rmPN T P g L wE wM x y e m nW tSize < 2 ^ (P * L) ∧
      rmWN T P g L wE wM x y e m nW tSize < 2 ^ (P * L) := by
  unfold rmPN rmWN
  split_ifs <;> exact ⟨mrAcc_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _, mrAcc_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

end RState

open scoped BigOperators symmDiff

/-! ### The stages on register triples `(e, X, Y)` -/

/-- the index set: both registers' indices and the exponent -/
def ixSet (Pcm n : Nat) : Finset ((Nat × Nat) × Nat) :=
  (Finset.range (2 ^ Pcm) ×ˢ Finset.range (2 ^ Pcm)) ×ˢ Finset.range (2 ^ n)

/-! ### The actual stages and the support bound -/

/-- the register contents after `k` actual multiplications, from the prepared cosets -/
def physT (T : Nat → Nat) (P G L cm N wE W nW tSize k : Nat) (x : (Nat × Nat) × Nat) :
    Nat × Nat × Nat :=
  (x.2, rsStateN T P G L wE W (cosetEnc G cm P N 1 x.1.1) (cosetEnc G cm P N 0 x.1.2) x.2 nW tSize k
      % 2 ^ (P * L),
    rsStateN T P G L wE W (cosetEnc G cm P N 1 x.1.1) (cosetEnc G cm P N 0 x.1.2) x.2 nW tSize k
      / 2 ^ (P * L))

open FormalRV.Framework
open FormalRV.QParamSpec.BasisPermutationOverlap (sum_normSq_sub_eq_card_symmDiff)
open FormalRV.QParamSpec.BasisUniformSupport (family_coeff family_normalized)

/-! ### Machine words of register triples -/

/-- the machine word with the two registers, the exponent and the control -/
def rtwN (pb wb xw n ctrl PL : Nat) (t : Nat × Nat × Nat) : Nat :=
  setRegN (setRegN (setRegN (setRegN 0 pb PL t.2.1) wb PL t.2.2) xw n t.1) ctrl 1 1

section Words

variable {pb wb xw n ctrl PL : Nat}

theorem rtw_get (hpw : pb + PL ≤ wb) (hwx : wb + PL ≤ xw) (hxc : xw + n ≤ ctrl)
    (t : Nat × Nat × Nat) :
    getRegN (rtwN pb wb xw n ctrl PL t) pb PL = t.2.1 % 2 ^ PL ∧
      getRegN (rtwN pb wb xw n ctrl PL t) wb PL = t.2.2 % 2 ^ PL ∧
      getRegN (rtwN pb wb xw n ctrl PL t) xw n = t.1 % 2 ^ n := by
  unfold rtwN
  refine ⟨?_, ?_, ?_⟩
  · rw [getRegN_setRegN_off (by omega), getRegN_setRegN_off (by omega),
      getRegN_setRegN_off (by omega), getRegN_setRegN_same]
  · rw [getRegN_setRegN_off (by omega), getRegN_setRegN_off (by omega), getRegN_setRegN_same]
  · rw [getRegN_setRegN_off (by omega), getRegN_setRegN_same]

theorem rtw_lt {dim : Nat} (hpw : pb + PL ≤ wb) (hwx : wb + PL ≤ xw) (hxc : xw + n ≤ ctrl)
    (hcd : ctrl < dim) (t : Nat × Nat × Nat) : rtwN pb wb xw n ctrl PL t < 2 ^ dim := by
  unfold rtwN
  exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt (Nat.two_pow_pos dim) (by omega))
    (by omega)) (by omega)) (by omega)

end Words

/-! ### Bits of the register-triple words -/

theorem rtw_bit (pb wb xw n ctrl PL : Nat) (t : Nat × Nat × Nat) (q : Nat) :
    (rtwN pb wb xw n ctrl PL t).testBit q =
      if ctrl ≤ q ∧ q < ctrl + 1 then true
      else if xw ≤ q ∧ q < xw + n then t.1.testBit (q - xw)
      else if wb ≤ q ∧ q < wb + PL then t.2.2.testBit (q - wb)
      else if pb ≤ q ∧ q < pb + PL then t.2.1.testBit (q - pb) else false := by
  unfold rtwN
  simp only [testBit_setRegN, Nat.zero_testBit]
  split_ifs <;> first | rfl | (simp; omega) | simp_all

end GERunway
