import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromFrame
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.PrepConst
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.QromWords

/-!
# The words along one level of `unaryQROMSegCoh`

This module defines the words along one level of the unary QROM `unaryQROMSegCoh`. Level `d + 1` runs
`CCX(ctrl, a, t)`, the upper half, `CX(ctrl, t)`, the lower half, `CX(ctrl, t)` and the cell, and both
halves enter only through the lookup's own row at depth `d`. Its input `uqPreN` has the ancillas
and records clear and its output `uqQN` has the entry XORed into the position wires under control. The
geometry is `UQGeom` (with `UQGeom.child` for each half), the intermediate words are `uqU1` to `uqU6`,
and `uq_final` shows that after the level the entry is XORed in with every ancilla and record clear.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### `unaryQROMSegCoh`: one level from its two recursive rows

Level `d + 1` runs `CCX(ctrl, a, t)`, the upper half (table base `base + 2^d`, records at `cb`),
`CX(ctrl, t)`, the lower half (base `base`, records after the upper half's), `CX(ctrl, t)` and
the cell (record `cb + 2^(d+1) - 2`), where `a = addrBase + d` and `t = ancBase + d`. Both halves
enter only through the lookup's own row at depth `d`. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohGeneric (blockComg)
open GEWordContract
open Matrix

section UQChain

/-- the lookup's input: the ancillas and the records clear -/
def uqPreN (anc cb d z : Nat) : Nat := setRegN (setRegN z anc d 0) cb (2 ^ d - 1) 0

/-- the lookup's output, records aside: the entry XORed into the position wires under control -/
def uqQN (W pb ps sl ss ab anc ctl base tOff d : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  posXorN pb ps sl ss (setRegN z anc d 0) (bitN z ctl * T (tOff + base + getRegN z ab d)) W

structure UQGeom (dim W pb ps sl ss d ab anc ctl cb : Nat) : Prop where
  hW : 0 < W
  hsl : 0 < sl
  hps : 0 < ps
  hab : ab + d ≤ anc
  hac : anc + d ≤ ctl
  hcc : ctl < cb
  hinj : PosInj pb ps sl ss W
  hadr : ∀ m, m < W → ∀ j, j < d → posWireN pb ps sl ss m ≠ ab + j
  hanc : ∀ m, m < W → ∀ j, j < d → posWireN pb ps sl ss m ≠ anc + j
  hctl : ∀ m, m < W → posWireN pb ps sl ss m ≠ ctl
  hcb : ∀ m, m < W → posWireN pb ps sl ss m < cb
  hcbd : cb + 2 ^ d - 1 ≤ dim

variable {dim W pb ps sl ss d ab anc ctl base tOff cb : Nat} {T : Nat → Nat}

/-- a half's geometry, from its level's -/
theorem UQGeom.child (G : UQGeom dim W pb ps sl ss (d + 1) ab anc ctl cb) {cb' : Nat}
    (h1 : cb ≤ cb') (h2 : cb' + 2 ^ d - 1 ≤ cb + 2 ^ (d + 1) - 1) :
    UQGeom dim W pb ps sl ss d ab anc (anc + d) cb' :=
  ⟨G.hW, G.hsl, G.hps, by have := G.hab; omega, le_rfl, by have := G.hac; have := G.hcc; omega,
    G.hinj, fun m hm j hj ↦ G.hadr m hm j (by omega), fun m hm j hj ↦ G.hanc m hm j (by omega),
    fun m hm ↦ G.hanc m hm d (by omega), fun m hm ↦ by have := G.hcb m hm; omega,
    by have := G.hcbd; omega⟩

/-! #### The words along one level -/

def uqU1 (ab anc ctl cb d z : Nat) : Nat := ccxN ctl (ab + d) (anc + d) (uqPreN anc cb (d + 1) z)

def uqU2 (W pb ps sl ss ab anc ctl base tOff cb d : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  setRegN (uqQN W pb ps sl ss ab anc (anc + d) (base + 2 ^ d) tOff d T (uqU1 ab anc ctl cb d z)) cb
    (cb + 2 ^ d - 1 - cb) 0

def uqU3 (W pb ps sl ss ab anc ctl base tOff cb d : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  cxN ctl (anc + d) (uqU2 W pb ps sl ss ab anc ctl base tOff cb d T z)

def uqU4 (W pb ps sl ss ab anc ctl base tOff cb d : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  setRegN (uqQN W pb ps sl ss ab anc (anc + d) base tOff d T
    (uqU3 W pb ps sl ss ab anc ctl base tOff cb d T z)) (cb + 2 ^ d - 1)
    (cb + 2 ^ (d + 1) - 2 - (cb + 2 ^ d - 1)) 0

def uqU5 (W pb ps sl ss ab anc ctl base tOff cb d : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  cxN ctl (anc + d) (uqU4 W pb ps sl ss ab anc ctl base tOff cb d T z)

def uqU6 (W pb ps sl ss ab anc ctl base tOff cb d : Nat) (T : Nat → Nat) (z : Nat) : Nat :=
  setRegN (setRegN (uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z) (anc + d) 1 0)
    (cb + 2 ^ (d + 1) - 2) 1 0

theorem getRegN_posXorN_off {pb ps sl ss z v n b k : Nat}
    (h : ∀ i, i < n → ∀ j, j < k → posWireN pb ps sl ss i ≠ b + j) :
    getRegN (posXorN pb ps sl ss z v n) b k = getRegN z b k :=
  getRegN_congr (fun j hj ↦ testBit_posXorN_off _ _ _ _ _ _ n _
    (fun i hi he ↦ h i hi j hj he.symm))

theorem uq_A2 (G : UQGeom dim W pb ps sl ss (d + 1) ab anc ctl cb) (z : Nat) :
    uqPreN anc cb d (uqU1 ab anc ctl cb d z) = uqU1 ab anc ctl cb d z := by
  have ⟨hW, hsl, hps, hab, hac, hcc, hinj, hadr, hanc, hctl, hcb, hcbd⟩ := G
  have := Nat.two_pow_pos d
  have := Nat.pow_succ 2 d
  have e1 : setRegN (uqU1 ab anc ctl cb d z) anc d 0 = uqU1 ab anc ctl cb d z :=
    setRegN_zero_self (fun S hS ↦ by
      simp (disch := omega) only [uqU1, uqPreN, ccxN_ne, testBit_setRegN_out, testBit_setRegN_in,
        Nat.zero_testBit])
  have e2 : setRegN (uqU1 ab anc ctl cb d z) cb (2 ^ d - 1) 0 = uqU1 ab anc ctl cb d z :=
    setRegN_zero_self (fun S hS ↦ by
      simp (disch := omega) only [uqU1, uqPreN, ccxN_ne, testBit_setRegN_out, testBit_setRegN_in,
        Nat.zero_testBit])
  unfold uqPreN
  rw [e1, e2]

theorem uq_A4 (G : UQGeom dim W pb ps sl ss (d + 1) ab anc ctl cb) (z : Nat) :
    uqPreN anc (cb + 2 ^ d - 1) d (uqU3 W pb ps sl ss ab anc ctl base tOff cb d T z) =
      uqU3 W pb ps sl ss ab anc ctl base tOff cb d T z := by
  have ⟨hW, hsl, hps, hab, hac, hcc, hinj, hadr, hanc, hctl, hcb, hcbd⟩ := G
  have := Nat.two_pow_pos d
  have := Nat.pow_succ 2 d
  have e1 : setRegN (uqU3 W pb ps sl ss ab anc ctl base tOff cb d T z) anc d 0 =
      uqU3 W pb ps sl ss ab anc ctl base tOff cb d T z :=
    setRegN_zero_self (fun S hS ↦ by
      simp (disch := omega) only [uqU3, uqU2, uqQN, cxN_ne, testBit_setRegN_out,
        testBit_setRegN_in, Nat.zero_testBit,
        testBit_posXorN_off pb ps sl ss _ _ W (anc + S)
          (fun i hi he ↦ hanc i hi S (by omega) he.symm)])
  have e2 : setRegN (uqU3 W pb ps sl ss ab anc ctl base tOff cb d T z) (cb + 2 ^ d - 1)
      (2 ^ d - 1) 0 = uqU3 W pb ps sl ss ab anc ctl base tOff cb d T z :=
    setRegN_zero_self (fun S hS ↦ by
      simp (disch := omega) only [uqU3, uqU2, uqQN, uqU1, uqPreN, cxN_ne, ccxN_ne,
        testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit,
        testBit_posXorN_off pb ps sl ss _ _ W (cb + 2 ^ d - 1 + S)
          (fun i hi he ↦ by have := hcb i hi; omega)])
  unfold uqPreN
  rw [e1, e2]

theorem uq_A6 (G : UQGeom dim W pb ps sl ss (d + 1) ab anc ctl cb) (z : Nat) :
    cellPreN (anc + d) ctl (ab + d) (cb + 2 ^ (d + 1) - 2)
      (uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z) =
      uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z := by
  have ⟨hW, hsl, hps, hab, hac, hcc, hinj, hadr, hanc, hctl, hcb, hcbd⟩ := G
  have := Nat.two_pow_pos d
  have := Nat.pow_succ 2 d
  have pt : ∀ i, i < W → anc + d ≠ posWireN pb ps sl ss i :=
    fun i hi he ↦ hanc i hi d (by omega) he.symm
  have pc : ∀ i, i < W → ctl ≠ posWireN pb ps sl ss i := fun i hi he ↦ hctl i hi he.symm
  have pa : ∀ i, i < W → ab + d ≠ posWireN pb ps sl ss i :=
    fun i hi he ↦ hadr i hi d (by omega) he.symm
  have pr : ∀ i, i < W → cb + 2 ^ (d + 1) - 2 ≠ posWireN pb ps sl ss i :=
    fun i hi he ↦ by have := hcb i hi; omega
  have hc : (uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z).testBit ctl = z.testBit ctl := by
    simp (disch := omega) only [uqU5, uqU4, uqU3, uqU2, uqU1, uqQN, uqPreN, cxN_ne, ccxN_ne,
      testBit_setRegN_out, testBit_posXorN_off pb ps sl ss _ _ W ctl pc]
  have ha : (uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z).testBit (ab + d) =
      z.testBit (ab + d) := by
    simp (disch := omega) only [uqU5, uqU4, uqU3, uqU2, uqU1, uqQN, uqPreN, cxN_ne, ccxN_ne,
      testBit_setRegN_out, testBit_posXorN_off pb ps sl ss _ _ W (ab + d) pa]
  have ht : (uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z).testBit (anc + d) =
      (z.testBit ctl && z.testBit (ab + d)) := by
    simp (disch := omega) only [uqU5, uqU4, uqU3, uqU2, uqU1, uqQN, uqPreN, cxN_at, ccxN_at,
      cxN_ne, ccxN_ne, testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit,
      testBit_posXorN_off pb ps sl ss _ _ W (anc + d) pt,
      testBit_posXorN_off pb ps sl ss _ _ W ctl pc,
      testBit_posXorN_off pb ps sl ss _ _ W (ab + d) pa]
    cases z.testBit ctl <;> cases z.testBit (ab + d) <;> rfl
  have hr : (uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z).testBit (cb + 2 ^ (d + 1) - 2) =
      false := by
    simp (disch := omega) only [uqU5, uqU4, uqU3, uqU2, uqU1, uqQN, uqPreN, cxN_ne, ccxN_ne,
      testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit,
      testBit_posXorN_off pb ps sl ss _ _ W (cb + 2 ^ (d + 1) - 2) pr]
  have e1 : setRegN (uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z) (anc + d) 1
      (bitN (uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z) ctl *
        bitN (uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z) (ab + d)) =
      uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z :=
    setRegN_self (fun S hS ↦ by rw [show S = 0 by omega, Nat.add_zero, testBit_bitN_mul, ht, hc, ha])
  have e2 : setRegN (uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z) (cb + 2 ^ (d + 1) - 2) 1 0 =
      uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z :=
    setRegN_zero_self (fun S hS ↦ by rw [show S = 0 by omega, Nat.add_zero, hr])
  unfold cellPreN
  rw [e1, e2]

theorem uq_regions (G : UQGeom dim W pb ps sl ss (d + 1) ab anc ctl cb) (q : Nat) :
    (ab ≤ q ∧ q < ab + d + 1) ∨ (anc ≤ q ∧ q < anc + d) ∨ q = anc + d ∨ q = ctl ∨
      (cb ≤ q ∧ q < cb + 2 ^ d - 1) ∨ (cb + 2 ^ d - 1 ≤ q ∧ q < cb + 2 ^ (d + 1) - 2) ∨
      q = cb + 2 ^ (d + 1) - 2 ∨
      (q < ab ∨ (ab + d + 1 ≤ q ∧ q < anc) ∨ (anc + d < q ∧ q < ctl) ∨ (ctl < q ∧ q < cb) ∨
        cb + 2 ^ (d + 1) - 1 ≤ q) := by
  have := G.hab; have := G.hac; have := G.hcc
  have := Nat.two_pow_pos d
  have := Nat.pow_succ 2 d
  omega

/-- after the level: the entry XORed in, every ancilla and record clear -/
theorem uq_final (G : UQGeom dim W pb ps sl ss (d + 1) ab anc ctl cb) (z : Nat) :
    uqU6 W pb ps sl ss ab anc ctl base tOff cb d T z =
      setRegN (uqQN W pb ps sl ss ab anc ctl base tOff (d + 1) T z) cb
        (cb + 2 ^ (d + 1) - 1 - cb) 0 := by
  have ⟨hW, hsl, hps, hab, hac, hcc, hinj, hadr, hanc, hctl, hcb, hcbd⟩ := G
  have := Nat.two_pow_pos d
  have := Nat.pow_succ 2 d
  have pt : ∀ i, i < W → anc + d ≠ posWireN pb ps sl ss i :=
    fun i hi he ↦ hanc i hi d (by omega) he.symm
  have pc : ∀ i, i < W → ctl ≠ posWireN pb ps sl ss i := fun i hi he ↦ hctl i hi he.symm
  have pa : ∀ i, i < W → ab + d ≠ posWireN pb ps sl ss i :=
    fun i hi he ↦ hadr i hi d (by omega) he.symm
  have gA : ∀ i, i < W → ∀ j, j < d → posWireN pb ps sl ss i ≠ ab + j :=
    fun i hi j hj ↦ hadr i hi j (by omega)
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : ∃ j, j < W ∧ q = posWireN pb ps sl ss j
  · obtain ⟨j, hj, rfl⟩ := hq
    have o1 := out_of_ne (fun S hS ↦ hanc j hj S hS)
    have o2 := hcb j hj
    simp (disch := omega) only [uqU6, uqU5, uqU4, uqU3, uqU2, uqU1, uqQN, uqPreN, cxN_ne,
      ccxN_ne, cxN_at, ccxN_at, testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit,
      testBit_posXorN_at _ _ _ _ _ _ W j hinj hj, bitN_mul_bit,
      testBit_posXorN_off pb ps sl ss _ _ W (anc + d) pt,
      testBit_posXorN_off pb ps sl ss _ _ W ctl pc,
      testBit_posXorN_off pb ps sl ss _ _ W (ab + d) pa,
      getRegN_setRegN_off, getRegN_ccxN, getRegN_cxN, getRegN_posXorN_off gA]
    rw [getRegN_succ]
    unfold bitN
    cases hc : z.testBit ctl <;> cases ha : z.testBit (ab + d) <;>
      simp [show tOff + (base + 2 ^ d) + getRegN z ab d =
        tOff + base + (getRegN z ab d + 1 * 2 ^ d) by omega]
  · push_neg at hq
    rcases uq_regions G q with h | h | h | h | h | h | h | h
    all_goals first
      | (subst h; simp (disch := omega) only [uqU6, uqU5, uqU4, uqU3, uqU2, uqU1, uqQN, uqPreN,
          cxN_ne, ccxN_ne, cxN_at, ccxN_at, testBit_setRegN_out, testBit_setRegN_in,
          Nat.zero_testBit, testBit_posXorN_off pb ps sl ss _ _ W _ hq,
          testBit_posXorN_off pb ps sl ss _ _ W ctl pc,
          testBit_posXorN_off pb ps sl ss _ _ W (ab + d) pa]
         cases z.testBit ctl <;> cases z.testBit (ab + d) <;> rfl)
      | simp (disch := omega) only [uqU6, uqU5, uqU4, uqU3, uqU2, uqU1, uqQN, uqPreN,
          cxN_ne, ccxN_ne, testBit_setRegN_out, testBit_setRegN_in, Nat.zero_testBit,
          testBit_posXorN_off pb ps sl ss _ _ W q hq]

theorem uq_lt (G : UQGeom dim W pb ps sl ss (d + 1) ab anc ctl cb) {z : Nat} (hz : z < 2 ^ dim) :
    uqPreN anc cb (d + 1) z < 2 ^ dim ∧ uqU1 ab anc ctl cb d z < 2 ^ dim ∧
    uqU2 W pb ps sl ss ab anc ctl base tOff cb d T z < 2 ^ dim ∧
    uqU3 W pb ps sl ss ab anc ctl base tOff cb d T z < 2 ^ dim ∧
    uqU4 W pb ps sl ss ab anc ctl base tOff cb d T z < 2 ^ dim ∧
    uqU5 W pb ps sl ss ab anc ctl base tOff cb d T z < 2 ^ dim := by
  have ⟨hW, hsl, hps, hab, hac, hcc, hinj, hadr, hanc, hctl, hcb, hcbd⟩ := G
  have := Nat.two_pow_pos d
  have := Nat.pow_succ 2 d
  have hpd : ∀ i, i < W → posWireN pb ps sl ss i < dim := fun i hi ↦ by
    have := hcb i hi; omega
  have h0 : uqPreN anc cb (d + 1) z < 2 ^ dim := setRegN_lt (setRegN_lt hz (by omega)) (by omega)
  have h1 : uqU1 ab anc ctl cb d z < 2 ^ dim := ccxN_lt h0 (by omega)
  have h2 : uqU2 W pb ps sl ss ab anc ctl base tOff cb d T z < 2 ^ dim :=
    setRegN_lt (posXorN_lt (setRegN_lt h1 (by omega)) hpd) (by omega)
  have h3 : uqU3 W pb ps sl ss ab anc ctl base tOff cb d T z < 2 ^ dim := cxN_lt h2 (by omega)
  have h4 : uqU4 W pb ps sl ss ab anc ctl base tOff cb d T z < 2 ^ dim :=
    setRegN_lt (posXorN_lt (setRegN_lt h3 (by omega)) hpd) (by omega)
  exact ⟨h0, h1, h2, h3, h4, cxN_lt h4 (by omega)⟩

#verify_clean uq_A6
#verify_clean uq_final

end UQChain

end GEFullStatePilot
