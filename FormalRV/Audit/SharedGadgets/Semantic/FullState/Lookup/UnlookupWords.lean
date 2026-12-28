import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.MaskedPhase
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.PowerProduct
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.PowerProductRelease
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoarePhaseTablePacking
import FormalRV.Audit.SharedGadgets.Semantic.Lookup.UnlookPhaseup

/-!
# The words along the five rows of `ge2021Unlookup`

This module defines the input and output words of `ge2021Unlookup` (`unlPreN`, `unlQN`), its
geometry `UNLGeom` and the packed table law `UNLTable`. The input holds the looked-up entry on the
position wires with both bands and all records clear; after the two products the phase-up's admitted
words hold, on each position wire, the parity of that trip's masked phase, and `unl_parity` shows
that the packed table makes this parity the looked-up bit.
-/

set_option autoImplicit false

/-! ### `ge2021Unlookup`: the words along the five rows

The input holds the looked-up entry on the position wires with both bands and all records clear.
The two products fill the bands; the phase-up's admitted words then hold, on each position wire,
the parity of that trip's masked phase, which the packed table makes the looked-up bit. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.SharedGadgets.SemanticProof (posOf tripOff ppUpto)
open FormalRV.Audit.SharedGadgets.HoarePhaseTablePacking (phaseWordN packed_grid_parity)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

section UnlWords

open FormalRV.Audit.SharedGadgets.SemanticProof (ppUpto_congr)

theorem pprPre_frame {ab pp k cb w : Nat} (hA : ∀ j, j < k → ab + j ≠ w)
    (hP : w < pp ∨ pp + 2 ^ k ≤ w) (hR : w < cb ∨ cb + pprM k ≤ w) :
    SetFrame (fun x ↦ pprPreN ab pp k cb x = x) w := by
  apply setFrame_fix
  · intro x
    unfold pprPreN
    rw [testBit_setRegN_out hR, testBit_setRegN_out hP]
  · intro x y hxy q hq
    have hg : getRegN x ab k = getRegN y ab k := getRegN_congr (fun j hj ↦ hxy _ (hA j hj))
    unfold pprPreN
    rw [testBit_setRegN, testBit_setRegN, testBit_setRegN, testBit_setRegN, hg, hxy q hq]

/-- the packed table law -/
def UNLTable (W kL kH tOff : Nat) (T tb : Nat → Nat) : Prop :=
  ∀ i, i < W → ∀ lo, lo < 2 ^ kL →
    tb (tripOff W kL tOff i + lo) = phaseWordN kL kH (fun a ↦ bitN (T (tOff + a)) i) lo

structure UNLGeom (dim W pb ps sl ss w kL kH ab pl ph cb : Nat) : Prop where
  hW : 0 < W
  hk : kL + kH = w
  hkL : 0 < kL
  hkH : 0 < kH
  hsl : 0 < sl
  hps : 0 < ps
  hinj : PosInj pb ps sl ss W
  hlo : ∀ m, m < W → ∀ S, S < 2 ^ kL → posWireN pb ps sl ss m ≠ pl + S
  hhi : ∀ m, m < W → ∀ S, S < 2 ^ kH → posWireN pb ps sl ss m ≠ ph + S
  hadr : ∀ m, m < W → ∀ j, j < w → posWireN pb ps sl ss m ≠ ab + j
  hdim : ∀ m, m < W → posWireN pb ps sl ss m < dim
  hal : ab + w ≤ pl
  hlh : pl + 2 ^ kL ≤ ph
  hhd : ph + 2 ^ kH ≤ dim
  hhc : ph + 2 ^ kH ≤ cb
  hcb : ∀ m, m < W → posWireN pb ps sl ss m < cb
  hcbd : cb + W + pprM kL + pprM kH ≤ dim

/-- the input: both bands and every record clear, the entry on the position wires -/
def unlPreN (W pb ps sl ss w kL kH ab pl ph tOff cb : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  posSetN pb ps sl ss (setRegN (setRegN (setRegN z pl (2 ^ kL) 0) ph (2 ^ kH) 0) cb
    (W + pprM kL + pprM kH) 0) W (T (tOff + getRegN z ab w))

/-- the output: both bands and the position wires clear -/
def unlQN (W pb ps sl ss kL kH pl ph z : Nat) : Nat :=
  posSetN pb ps sl ss (setRegN (setRegN z pl (2 ^ kL) 0) ph (2 ^ kH) 0) W 0

theorem mpfCount_ite3 (A B C : Bool) :
    ((if A then 1 else 0) * (if B then 1 else 0) * (if C then 1 else 0) : Nat) =
      if (A && B && C) then 1 else 0 := by
  cases A <;> cases B <;> cases C <;> rfl

/-- **The packed table makes each trip's masked-phase parity the looked-up bit.** -/
theorem unl_parity {W w kL kH ab pl ph tOff : Nat} {T tb : Nat → Nat} (hk : kL + kH = w)
    (hT : UNLTable W kL kH tOff T tb) {x z j : Nat} (hj : j < W)
    (hlo : ∀ S, S < 2 ^ kL → x.testBit (pl + S) = ppUpto (getRegN z ab kL) S kL)
    (hhi : ∀ S, S < 2 ^ kH → x.testBit (ph + S) = ppUpto (getRegN z (ab + kL) kH) S kH) :
    mpfCount kL kH pl ph (tripOff W kL tOff j) tb x % 2 =
      bitN (T (tOff + getRegN z ab w)) j := by
  have ha : getRegN z ab w < 2 ^ (kL + kH) := by
    rw [hk]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
  have hL : ∀ S, ppUpto (getRegN z ab kL) S kL = ppUpto (getRegN z ab w) S kL := fun S ↦
    ppUpto_congr _ _ _ kL (fun i hi ↦ by
      rw [testBit_getRegN, testBit_getRegN]; simp [hi, show i < w by omega])
  have hH : ∀ S, ppUpto (getRegN z (ab + kL) kH) S kH =
      ppUpto (getRegN z ab w / 2 ^ kL) S kH := fun S ↦
    ppUpto_congr _ _ _ kH (fun i hi ↦ by
      rw [testBit_getRegN, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, testBit_getRegN]
      simp [hi, show kL + i < w by omega, Nat.add_assoc])
  have hsum : mpfCount kL kH pl ph (tripOff W kL tOff j) tb x =
      ∑ lo ∈ Finset.range (2 ^ kL), ∑ hi ∈ Finset.range (2 ^ kH),
        if (phaseWordN kL kH (fun a ↦ bitN (T (tOff + a)) j) lo).testBit hi &&
          ppUpto (getRegN z ab w) lo kL && ppUpto (getRegN z ab w / 2 ^ kL) hi kH
        then 1 else 0 := by
    unfold mpfCount
    refine Finset.sum_congr rfl (fun lo hl ↦ Finset.sum_congr rfl (fun hi hh ↦ ?_))
    have hl' := Finset.mem_range.mp hl
    have hh' := Finset.mem_range.mp hh
    rw [hT j hj lo hl']
    unfold bitN
    rw [hlo lo hl', hhi hi hh', hL, hH]
    exact mpfCount_ite3 _ _ _
  rw [hsum]
  exact packed_grid_parity kL kH (fun a ↦ bitN (T (tOff + a)) j) _ ha
    (by dsimp only [bitN]; split <;> omega)

end UnlWords

end FormalRV.Audit.SharedGadgets.FullState
