import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.RunwayAdd
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddSupport
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.PowerProductRelease
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromChain
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.UnlookupWords

/-!
# The words of `gLaRunwayAt`

This module defines the words of the lookup-add. The runway holds `P` pieces of `L` bits; the shared
lookup-output area holds `P` addend segments of `L + 1` bits, and the lookup writes entry bit `i` to
segment `i / gSep` (`la_pos_seg`, `la_pos_at`, `la_posInj`). The words after the lookup, the runway
add and the unlookup are `laX1`, `laX2` and `laX3`, with the source's `runwayLookupAdd` as `rlaN`
and the geometry `LAGeom`.
-/

set_option autoImplicit false

/-! ### `gLaRunwayAt`: the words

The runway holds `P` pieces of `L` bits at `rb`; the shared lookup-output area holds `P` addend
segments of `L + 1` bits at `ob`. The lookup writes entry bit `i` to segment `i / gSep`, offset
`i % gSep`; the runway add adds each segment's low `L` bits into its piece; the unlookup clears the
entry again. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

section LAWords

/-! #### Segments -/

theorem seg_unique {n a b r s : Nat} (hr : r < n) (hs : s < n) (h : n * a + r = n * b + s) :
    a = b ∧ r = s := by
  have hn : 0 < n := by omega
  have ha : (n * a + r) / n = a := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hb : (n * b + s) / n = b := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hs, Nat.zero_add]
  have e1 : a = b := by rw [← ha, ← hb, h]
  subst e1
  exact ⟨rfl, by omega⟩

/-- entry bit `k*gSep + j` sits at segment `k`, offset `j` -/
theorem la_pos_seg (A g L k j : Nat) (hj : j < g) :
    posWireN A 1 g (L + 1) (k * g + j) = A + (L + 1) * k + j := by
  have hg : 0 < g := by omega
  unfold posWireN
  rw [show (k * g + j) / g = k by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hj, Nat.zero_add],
    show (k * g + j) % g = j by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]]
  ring

/-- a position wire at segment `k`, offset `j ≤ L`, is entry bit `k*gSep + j`, with `j < gSep` -/
theorem la_pos_at {A g L i k j : Nat} (hg : 0 < g) (hgL : g ≤ L) (hj : j ≤ L)
    (h : posWireN A 1 g (L + 1) i = A + (L + 1) * k + j) : i = k * g + j ∧ j < g := by
  unfold posWireN at h
  have hm : i % g < g := Nat.mod_lt _ hg
  obtain ⟨e1, e2⟩ := seg_unique (n := L + 1) (a := i / g) (b := k) (r := i % g) (s := j)
    (by omega) (by omega) (by omega)
  refine ⟨?_, by omega⟩
  have := Nat.div_add_mod i g
  rw [← e1, ← e2]
  linarith [Nat.mul_comm g (i / g)]

theorem la_posInj {A g L W : Nat} (hg : 0 < g) (hgL : g ≤ L) : PosInj A 1 g (L + 1) W := by
  intro i j _ _ hij he
  have hm : j % g < g := Nat.mod_lt _ hg
  have h : posWireN A 1 g (L + 1) i = A + (L + 1) * (j / g) + j % g := by
    rw [he]; unfold posWireN; ring
  obtain ⟨e, _⟩ := la_pos_at hg hgL (by omega) h
  exact hij (by rw [e]; have := Nat.div_add_mod j g; linarith [Nat.mul_comm g (j / g)])

/-- every entry bit below `gSep*P` lies in the addend region -/
theorem la_pos_lt {A g L P i : Nat} (hg : 0 < g) (hgL : g ≤ L) (hi : i < g * P) :
    A ≤ posWireN A 1 g (L + 1) i ∧ posWireN A 1 g (L + 1) i + 1 ≤ A + P * (L + 1) := by
  have hq : i / g < P := (Nat.div_lt_iff_lt_mul hg).mpr (by linarith [Nat.mul_comm g P])
  have hm : i % g < g := Nat.mod_lt _ hg
  have h1 : (L + 1) * (i / g) + (L + 1) ≤ (L + 1) * P := by
    have := Nat.mul_le_mul_left (L + 1) (show i / g + 1 ≤ P by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  unfold posWireN
  constructor
  · omega
  · have e : P * (L + 1) = (L + 1) * P := Nat.mul_comm _ _
    omega

/-! #### The words -/

/-- the lookup-add's records: the lookup's, then the unlookup's -/
abbrev laM (w W : Nat) : Nat := 2 ^ w - 1 + (W + pprM (w / 2) + pprM (w - w / 2))

/-- the five clears the lookup-add's input and output share -/
def laClrN (P L ob w anc pl ph ctrl z : Nat) : Nat :=
  setRegN (setRegN (setRegN (setRegN (setRegN z ob (P * (L + 1)) 0) anc w 0) pl
    (2 ^ (w / 2)) 0) ph (2 ^ (w - w / 2)) 0) ctrl 1 1

def laPreN (P L ob w anc pl ph ctrl cb W z : Nat) : Nat :=
  setRegN (laClrN P L ob w anc pl ph ctrl z) cb (laM w W) 0

/-- the source's `runwayLookupAdd`: each piece plus its `gSep`-bit chunk of `y`, no carries -/
def rlaN (P L g x y : Nat) : Nat :=
  ((List.range P).map (fun p ↦ ((x / 2 ^ (p * L)) % 2 ^ L + (y / 2 ^ (p * g)) % 2 ^ g) % 2 ^ L *
    2 ^ (p * L))).sum

def laQN (P L g rb ob w ab anc pl ph ctrl tOff : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  setRegN (laClrN P L ob w anc pl ph ctrl z) rb (P * L)
    (rlaN P L g (getRegN z rb (P * L)) (T (tOff + getRegN z ab w)))

/-- after the lookup -/
def laX1 (P L g ob w W ab anc pl ph ctrl tOff cb : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  setRegN (uqQN W ob 1 g (L + 1) ab anc ctrl 0 tOff w T
    (laPreN P L ob w anc pl ph ctrl cb W z)) cb (cb + 2 ^ w - 1 - cb) 0

/-- after the runway add -/
def laX2 (P L g rb ob w W ab anc pl ph ctrl tOff cb : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  rwSumNO P L rb ob (rwClearN P L ob (laX1 P L g ob w W ab anc pl ph ctrl tOff cb T z))

/-- after the unlookup, its records forgotten -/
def laX3 (P L g rb ob w W ab anc pl ph ctrl tOff cb : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  setRegN (unlQN W ob 1 g (L + 1) (w / 2) (w - w / 2) pl ph
    (laX2 P L g rb ob w W ab anc pl ph ctrl tOff cb T z)) (cb + 2 ^ w - 1)
    (cb + laM w W - (cb + 2 ^ w - 1)) 0

structure LAGeom (dim W g L P rb ob w ab anc pl ph ctrl cb : Nat) : Prop where
  hg : 0 < g
  hL : 0 < L
  hw : 1 < w
  hW : 0 < W
  hgL : g ≤ L
  hWP : W ≤ g * P
  hro : rb + P * L ≤ ob
  hoa : ob + P * (L + 1) ≤ ab
  hab : ab + w ≤ anc
  hap : anc + w ≤ pl
  hlh : pl + 2 ^ (w / 2) ≤ ph
  hhc : ph + 2 ^ (w - w / 2) ≤ ctrl
  hcc : ctrl < cb
  hcbd : cb + laM w W ≤ dim

theorem rwClear_keep {P L ob x q : Nat} (h : q < ob ∨ ob + P * (L + 1) ≤ q) :
    (rwClearN P L ob x).testBit q = x.testBit q := by
  unfold rwClearN
  refine setRegSN_off (Nat.succ_pos L) (fun i hi he ↦ ?_)
  have h1 : (L + 1) * i + (L + 1) ≤ (L + 1) * P := by
    have := Nat.mul_le_mul_left (L + 1) (show i + 1 ≤ P by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  have e : P * (L + 1) = (L + 1) * P := Nat.mul_comm _ _
  omega

theorem rwClear_false {P L ob x q : Nat} (h : x.testBit q = false) :
    (rwClearN P L ob x).testBit q = false := by
  unfold rwClearN
  by_cases hq : ∃ i, i < P ∧ q = ob + L + (L + 1) * i
  · obtain ⟨i, hi, rfl⟩ := hq
    rw [setRegSN_at (Nat.succ_pos L) hi, Nat.zero_testBit]
  · push Not at hq
    rw [setRegSN_off (Nat.succ_pos L) hq, h]

theorem rwSum_keep {P L rb ob x q : Nat} (h : q < rb ∨ rb + P * L ≤ q) :
    (rwSumNO P L rb ob x).testBit q = x.testBit q := by
  unfold rwSumNO; exact testBit_setRegN_out (by omega)

theorem rwSum_at {P L rb ob x q : Nat} (h1 : rb ≤ q) (h2 : q < rb + P * L) :
    (rwSumNO P L rb ob x).testBit q = (rwSumSO L rb ob x P).testBit (q - rb) := by
  unfold rwSumNO; exact testBit_setRegN_in h1 h2

/-- a position wire is not a carry wire -/
theorem la_pos_ne_carry {ob L g i k : Nat} (hg : 0 < g) (hgL : g ≤ L) :
    posWireN ob 1 g (L + 1) i ≠ ob + L + (L + 1) * k := by
  intro h
  have := la_pos_at (i := i) (k := k) (j := L) hg hgL le_rfl (by rw [h]; ring)
  omega

#verify_clean la_pos_at
#verify_clean la_posInj

end LAWords

end FormalRV.Audit.SharedGadgets.FullState
