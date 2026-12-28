import FormalRV.Audit.Semantic.Shared.FullState.Core.ParityRelease
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.MaskedPhase

/-!
# The `ge2021UnlookPhaseup` loop under its measuring full-state row: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookPhaseup` that
read no program: `uppQN`, `mpfCount_congr`, `neg_one_pow_parity`, `uppOmega`, `uppQ_pair`.
CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookPhaseup` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

/-! ## `ge2021UnlookPhaseup` under its measuring full-state row

Trip `i` measures position wire `i` in the `X` basis into record `cb + i` and flips it back on
`1`; no trip applies a phase. One `maskedPhaseParity` call follows, read from its row alone: on a
word whose record band is `r` it multiplies by `(-1)^parityPhase(…, r, z)`. When each position bit
is the parity of its trip's masked phase, the signs cancel and the loop clears the position wires
coherently (`relLoopPar_pair`). -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some toBaseCom_H toBaseCom_X
  toBaseCom_measure toBaseCom_cif)
open FormalRV.Audit.SharedGadgets.SemanticProof (posOf tripOff)
open FormalRV.Audit.Shared.SemanticProof (phAct phAct_off)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.QParamSpec.Basis (mix)
open FormalRV.Audit.Shared.WordContract (relLoop0 relCell0 relLoopPar_pair recs)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-! ### The words -/

def uppQN (W pb ps sl ss z : Nat) : Nat := posSetN pb ps sl ss z W 0

structure UPPGeom (dim W pb ps sl ss kL kH pl ph cb : Nat) : Prop where
  hW : 0 < W
  hsl : 0 < sl
  hps : 0 < ps
  hinj : PosInj pb ps sl ss W
  hlo : ∀ m, m < W → ∀ S, S < 2 ^ kL → posWireN pb ps sl ss m ≠ pl + S
  hhi : ∀ m, m < W → ∀ S, S < 2 ^ kH → posWireN pb ps sl ss m ≠ ph + S
  hdim : ∀ m, m < W → posWireN pb ps sl ss m < dim
  hlh : pl + 2 ^ kL ≤ ph
  hhd : ph + 2 ^ kH ≤ dim
  hhc : ph + 2 ^ kH ≤ cb
  hcb : ∀ m, m < W → posWireN pb ps sl ss m < cb
  hcbd : cb + W ≤ dim

theorem mpfCount_congr {kL kH pl ph tOff : Nat} {tb : Nat → Nat} {x y : Nat}
    (hl : ∀ i, i < 2 ^ kL → x.testBit (pl + i) = y.testBit (pl + i))
    (hh : ∀ j, j < 2 ^ kH → x.testBit (ph + j) = y.testBit (ph + j)) :
    mpfCount kL kH pl ph tOff tb x = mpfCount kL kH pl ph tOff tb y := by
  unfold mpfCount
  refine Finset.sum_congr rfl (fun i hi ↦ Finset.sum_congr rfl (fun j hj ↦ ?_))
  unfold bitN
  rw [hl i (Finset.mem_range.mp hi), hh j (Finset.mem_range.mp hj)]

theorem neg_one_pow_parity (n : Nat) : (-1 : ℂ) ^ n = if n % 2 = 1 then -1 else 1 := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- the phase of the parity command on a label: its own record band selects the trips -/
noncomputable def uppOmega (dim W kL kH pl ph tv cb : Nat) (tb : Nat → Nat) (a : Nat → Bool) : ℂ :=
  (-1 : ℂ) ^ parN W kL kH pl ph tv tb (getRegN (bitWord a dim) cb W) (bitWord a dim)

/-- the parity call on a label pair with equal records, from its row at that band -/
theorem uppQ_pair {dim W kL kH pl ph tv cb : Nat} {tb : Nat → Nat} (hcd : cb + W ≤ dim)
    (Cq : BaseCom dim)
    (hCq : ∀ r, r < 2 ^ W → PairAction Cq (fun z ↦ setRegN z cb W r)
      (fun z ↦ ((-1 : ℂ) ^ parN W kL kH pl ph tv tb r z) • word dim (setRegN z cb W r)))
    (a b : Nat → Bool) (hab : ∀ j, j < W → a (cb + j) = b (cb + j)) :
    c_eval Cq (outerOf dim a b) =
      (uppOmega dim W kL kH pl ph tv cb tb a * star (uppOmega dim W kL kH pl ph tv cb tb b)) •
        outerOf dim a b := by
  have hreg : getRegN (bitWord b dim) cb W = getRegN (bitWord a dim) cb W := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_getRegN, testBit_getRegN]
    by_cases hi : i < W
    · rw [testBit_bitWord _ dim _ (by omega), testBit_bitWord _ dim _ (by omega), hab i hi]
    · simp [hi]
  have hr : getRegN (bitWord a dim) cb W < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos W)
  have hx : setRegN (bitWord a dim) cb W (getRegN (bitWord a dim) cb W) = bitWord a dim :=
    setRegN_eq_self (by rw [Nat.mod_eq_of_lt hr])
  have hy : setRegN (bitWord b dim) cb W (getRegN (bitWord a dim) cb W) = bitWord b dim :=
    setRegN_eq_self (by rw [Nat.mod_eq_of_lt hr, hreg])
  have h := hCq _ hr (bitWord a dim) (bitWord b dim) (bitWord_lt a dim) (bitWord_lt b dim)
  simp only [hx, hy] at h
  rw [outer_label_word, h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  unfold uppOmega
  rw [hreg]

end FormalRV.Audit.SharedGadgets.FullState
