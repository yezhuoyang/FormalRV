import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaTreeWords
import FormalRV.QParamSpec.Basis.Arithmetic.RelocAdderBasis
import FormalRV.Arithmetic.Cuccaro.CuccaroDecoded

/-!
# Words of the relocated Cuccaro adder's half chains

This module evaluates the source `define`s that `spec relocMajChain` and `relocUmaChainRev` use to name the
middle state: `x ⊕ y` on the accumulator band, `geAdderMiddle(n, x, y)` on the addend band (carry into `j+1`
xor `y`'s bit `j+1`) and `bit(y, 0)` on the carry wire. It pins the parsed bodies `geAdderCarryBody` and
`geAdderMiddleBody`, defines their Lean mirrors `carryB` and `middleN`, and bridges the arithmetic carry
`((x%2^k)+(y%2^k))//2^k` to the majority recursion of the Cuccaro lemmas (`adder_carry_eq_carryB`,
`cuccaro_carry_reloc`). It then reads the MAJ half on the relocated encoding at the three bands
(`maj_reloc_acc`, `maj_reloc_add`, `maj_reloc_carry`, `maj_reloc_off`). Nothing here is about a channel.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CainXu2026.RelocWords

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisRelocAdder
open FormalRV.Arithmetic
open FormalRV.Audit.CainXu2026.SemanticProof (cxDefs boolN bitN_eq_boolN bitWord_eq_foldl)
open FormalRV.Audit.CainXu2026.QclaTreeWords (bitBody)

/-! ## §1 Lean mirrors -/

/-- the carry INTO position `k` of `x + y` (carry-in `0`) -/
def carryB (k x y : Nat) : Bool := decide (2 ^ k ≤ x % 2 ^ k + y % 2 ^ k)

/-- the addend band after the MAJ half: bit `j` is `carry(j+1) ⊕ y(j+1)` -/
def middleN (n x y : Nat) : Nat :=
  bitWord (fun j => xor (carryB (j + 1) x y) (Nat.testBit y (j + 1))) n

theorem boolN_xor (a b : Bool) : Nat.xor (boolN a) (boolN b) = boolN (xor a b) := by
  cases a <;> cases b <;> rfl

theorem carry_div (k x y : Nat) : (x % 2 ^ k + y % 2 ^ k) / 2 ^ k = boolN (carryB k x y) := by
  have hx := Nat.mod_lt x (Nat.two_pow_pos k)
  have hy := Nat.mod_lt y (Nat.two_pow_pos k)
  unfold carryB boolN
  by_cases h : 2 ^ k ≤ x % 2 ^ k + y % 2 ^ k
  · rw [decide_eq_true h, if_pos rfl]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · rw [decide_eq_false h, if_neg Bool.false_ne_true]
    exact Nat.div_eq_of_lt (by omega)

/-! ## §2 The parsed bodies, pinned (the defines are the canonical CainXu ones) -/

abbrev geAdderCarryBody : SExpr :=
  SExpr.fdiv
    (SExpr.add (SExpr.mod (.var "x") ((SExpr.lit 2).pow (.var "k")))
      (SExpr.mod (.var "y") ((SExpr.lit 2).pow (.var "k"))))
    ((SExpr.lit 2).pow (.var "k"))

abbrev geAdderMiddleBody : SExpr :=
  SExpr.sum "j" (.var "n")
    (SExpr.mul
      (SExpr.xor (SExpr.app "geAdderCarry" [SExpr.add (.var "j") (.lit 1), .var "x", .var "y"])
        (SExpr.app "bit" [.var "y", SExpr.add (.var "j") (.lit 1)]))
      ((SExpr.lit 2).pow (.var "j")))

/-! ## §3 Values -/

/-! ## §4 The arithmetic carry IS the majority recursion -/

theorem adder_carry_eq_carryB (x y : Nat) :
    ∀ k, Adder.carry false k (fun i => Nat.testBit x i) (fun i => Nat.testBit y i)
      = carryB k x y
  | 0 => by
    unfold carryB
    simp [Adder.carry, Nat.mod_one]
  | k + 1 => by
    have ih := adder_carry_eq_carryB x y k
    have hx := Nat.mod_lt x (Nat.two_pow_pos k)
    have hy := Nat.mod_lt y (Nat.two_pow_pos k)
    have hxs : x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2) := Nat.mod_pow_succ
    have hys : y % 2 ^ (k + 1) = y % 2 ^ k + 2 ^ k * (y / 2 ^ k % 2) := Nat.mod_pow_succ
    have hxb : Nat.testBit x k = decide (x / 2 ^ k % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    have hyb : Nat.testBit y k = decide (y / 2 ^ k % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    show xor (xor (Nat.testBit x k && Nat.testBit y k)
        (Nat.testBit y k && Adder.carry false k _ _))
        (Nat.testBit x k && Adder.carry false k _ _) = carryB (k + 1) x y
    rw [ih, hxb, hyb]
    unfold carryB
    rw [hxs, hys, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ k) with hb | hb <;>
    by_cases hc : 2 ^ k ≤ x % 2 ^ k + y % 2 ^ k <;>
    simp only [ha, hb, hc, decide_true, decide_false, Bool.and_true, Bool.and_false,
      Bool.true_and, Bool.false_and, Bool.xor_false, Bool.false_xor, Bool.xor_true,
      Bool.true_xor, Bool.not_true, Bool.not_false, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
      one_ne_zero, zero_ne_one] <;>
    first
    | (rw [decide_eq_true (by omega)])
    | (rw [decide_eq_false (by omega)])

/-- the relocated encoding, pulled back along `relocate`, feeds the interleaved recursion -/
theorem cuccaro_carry_reloc (n accBase addBase x y : Nat) (hv : accBase + n ≤ addBase)
    (k : Nat) (hk : k ≤ n) :
    cuccaro_carry (fun q => encReloc n accBase addBase x y (relocate accBase addBase n q))
      accBase k = carryB k x y := by
  rw [cuccaro_carry_eq_Adder_carry, ← adder_carry_eq_carryB x y k]
  have h0 : relocate accBase addBase n accBase = addBase + n := by
    unfold relocate
    rw [if_neg (lt_irrefl _), if_pos rfl]
  simp only [h0, encReloc_carry n accBase addBase x y hv]
  refine Adder.carry_ext_below false k _ _ _ _ (fun j hj => ?_) (fun j hj => ?_)
  · rw [relocate_augend accBase addBase n j (by omega), encReloc_acc n accBase addBase x y j
      (by omega) hv]
  · rw [relocate_addend accBase addBase n j (by omega), encReloc_add n accBase addBase x y j
      (by omega)]

/-! ## §5 The parsed MAJ half on the relocated encoding, read at the three bands -/

theorem relocate_gap (accBase addBase n p : Nat) (hv : accBase + n ≤ addBase)
    (h1 : accBase + n ≤ p) (h2 : p < addBase) :
    relocate accBase addBase n (p + n + 1) = p := by
  unfold relocate
  split_ifs <;> omega

/-- the parsed fold and the relabelled legacy chain are the same map -/
theorem majReloc_eq (n accBase addBase : Nat) (hv : accBase + n ≤ addBase) (f : BasisFn) :
    Gate.applyNat (ascGate (relocMajGt n accBase addBase) n) f
      = Gate.applyNat (relabelGate (relocate accBase addBase n) (cuccaro_maj_chain n accBase)) f :=
    by
  rw [applyNat_ascGate_eq_headGate]
  congr 1
  refine (relabel_majChain_eq_headGate _ n accBase _ (fun k hk => ?_)).symm
  rw [relocMajGt_eq]
  exact (relocMajCell_eq accBase addBase n k hk hv).symm

theorem maj_reloc_acc (n accBase addBase x y : Nat) (hv : accBase + n ≤ addBase) (j : Nat)
    (hj : j < n) :
    Gate.applyNat (ascGate (relocMajGt n accBase addBase) n) (encReloc n accBase addBase x y)
      (accBase + j) = xor (Nat.testBit x j) (Nat.testBit y j) := by
  rw [majReloc_eq n accBase addBase hv, ← relocate_augend accBase addBase n j hj,
    applyNat_relabelGate _ (relocate_injective accBase addBase n hv),
    cuccaro_maj_chain_at_b_xor n accBase _ j hj, relocate_augend accBase addBase n j hj,
    relocate_addend accBase addBase n j hj, encReloc_acc n accBase addBase x y j hj hv,
    encReloc_add n accBase addBase x y j hj]

theorem maj_reloc_add (n accBase addBase x y : Nat) (hv : accBase + n ≤ addBase) (hy : y < 2 ^ n)
    (j : Nat) (hj : j < n) :
    Gate.applyNat (ascGate (relocMajGt n accBase addBase) n) (encReloc n accBase addBase x y)
      (addBase + j) = xor (carryB (j + 1) x y) (Nat.testBit y (j + 1)) := by
  rw [majReloc_eq n accBase addBase hv, ← relocate_addend accBase addBase n j hj,
    applyNat_relabelGate _ (relocate_injective accBase addBase n hv),
    show accBase + 2 * j + 2 = accBase + 2 * (j + 1) from by ring]
  by_cases hjn : j + 1 < n
  · rw [cuccaro_maj_chain_at_carry_a n accBase _ (j + 1) hjn,
      cuccaro_carry_reloc n accBase addBase x y hv (j + 1) (by omega),
      relocate_addend accBase addBase n (j + 1) hjn,
      encReloc_add n accBase addBase x y (j + 1) hjn]
  · have hn : j + 1 = n := by omega
    rw [hn, cuccaro_maj_chain_at_top_carry n accBase, cuccaro_carry_reloc n accBase addBase x y hv n
      le_rfl, Nat.testBit_lt_two_pow hy, Bool.xor_false]

theorem maj_reloc_carry (n accBase addBase x y : Nat) (hv : accBase + n ≤ addBase) (hn : 0 < n) :
    Gate.applyNat (ascGate (relocMajGt n accBase addBase) n) (encReloc n accBase addBase x y)
      (addBase + n) = Nat.testBit y 0 := by
  have h0 : relocate accBase addBase n accBase = addBase + n := by
    unfold relocate
    rw [if_neg (lt_irrefl _), if_pos rfl]
  rw [majReloc_eq n accBase addBase hv, ← h0,
    applyNat_relabelGate _ (relocate_injective accBase addBase n hv)]
  show Gate.applyNat (cuccaro_maj_chain n accBase) _ (accBase + 2 * 0) = _
  rw [cuccaro_maj_chain_at_carry_a n accBase _ 0 hn,
    cuccaro_carry_reloc n accBase addBase x y hv 0 (by omega),
    relocate_addend accBase addBase n 0 hn, encReloc_add n accBase addBase x y 0 hn]
  unfold carryB
  simp [Nat.mod_one]

/-- off the three bands the MAJ half is the identity -/
theorem maj_reloc_off (n accBase addBase : Nat) (hv : accBase + n ≤ addBase) (f : BasisFn)
    (q : Nat) (hq : q < accBase ∨ (accBase + n ≤ q ∧ q < addBase) ∨ addBase + n < q) :
    Gate.applyNat (ascGate (relocMajGt n accBase addBase) n) f q = f q := by
  rw [majReloc_eq n accBase addBase hv]
  have hσ := relocate_injective accBase addBase n hv
  rcases hq with h | ⟨h1, h2⟩ | h
  · rw [← relocate_outside accBase addBase n q hv (Or.inl h), applyNat_relabelGate _ hσ,
      cuccaro_maj_chain_frame_below n accBase _ q h,
      relocate_outside accBase addBase n q hv (Or.inl h)]
  · rw [← relocate_gap accBase addBase n q hv h1 h2, applyNat_relabelGate _ hσ,
      cuccaro_maj_chain_frame_above n accBase _ (q + n + 1) (by omega),
      relocate_gap accBase addBase n q hv h1 h2]
  · rw [← relocate_outside accBase addBase n q hv (Or.inr h), applyNat_relabelGate _ hσ,
      cuccaro_maj_chain_frame_above n accBase _ q (by omega),
      relocate_outside accBase addBase n q hv (Or.inr h)]
