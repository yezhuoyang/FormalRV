import FormalRV.Audit.Semantic.Shared.FullState.Top.Generic
import FormalRV.Audit.Semantic.Shared.FullState.Runway.RwWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Preparation.Coset

/-!
# Statements 1-4 of `ge2021Ideal`: the coherent prefix

This module proves `top_prefix`: from `|0⟩` the two coset preparations, the exponent Hadamards and
the program's own `X(ctrl)` give `Σ j, j', e  hadS(cm)²·hadS(n) |topU4 e j j'⟩`, where `pBase` holds
`1 + j·N`, `wBase` holds `j'·N`, the exponent band holds `e` and the control is set. Each call
enters only through its row's pair action and the gate through its own bit action; `topU4`,
`Runway.ixSet` and `topV4` are the prepared word, index set and state.
-/

set_option autoImplicit false

/-! ## `ge2021Ideal`, statements 1-4: the coherent prefix

From `|0⟩` the two coset preparations, the exponent Hadamards and the program's own `X(ctrl)` give
`Σ j, j', e  hadS(cm)²·hadS(n) |topU4 e j j'⟩`: `pBase` holds `1 + j·N`, `wBase` holds `j'·N`,
the exponent band holds `e`, the control is set. Each call enters only through its row's pair
action; the gate through its own bit action. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Audit.Shared FormalRV.Audit.Shared.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-- the prepared word -/
def topU4 (bits N pb wb xw n ctrl e j j' : Nat) : Nat :=
  setRegN (setRegN (setRegN (setRegN 0 pb bits (1 + j * N)) wb bits (j' * N)) xw n e) ctrl 1 1

/- the index set of the prepared superposition, `((j, j'), e)`, is `Runway.ixSet` -/

/-- the prepared state -/
noncomputable def topV4 (dim bits cm N pb wb xw n ctrl : Nat) : Vec dim :=
  ∑ x ∈ FormalRV.Audit.Shared.Runway.ixSet cm n,
    topB4 cm n • word dim (topU4 bits N pb wb xw n ctrl x.2 x.1.1 x.1.2)

theorem sum_smul_smul_sum {dim : Nat} {ι κ : Type} (S : Finset ι) (T : Finset κ) (c d : ℂ)
    (f : ι → κ → Vec dim) :
    ∑ i ∈ S, c • (d • ∑ k ∈ T, f i k) = ∑ x ∈ S ×ˢ T, (c * d) • f x.1 x.2 := by
  rw [Finset.sum_product]
  simp only [Finset.smul_sum, smul_smul]

theorem setRegN_zero_zero (b n : Nat) : setRegN 0 b n 0 = 0 := by
  simp [setRegN]

theorem prepZeroN_zero (bits reg acc add : Nat) : prepZeroN bits reg acc add 0 = 0 := by
  simp only [prepZeroN, setRegN_zero_zero]

/-- statements 1-4 from the coset, Hadamard and gate actions -/
theorem top_prefix {dim bits cm N pb wb acc add xw n ctrl : Nat}
    (hpw : pb + bits ≤ wb) (hwa : wb + bits ≤ acc) (hacc : acc + bits ≤ add)
    (hax : add + bits + 1 ≤ xw) (hxc : xw + n ≤ ctrl) (hcd : ctrl < dim)
    (hj : ∀ j, j < 2 ^ cm → 1 + j * N < 2 ^ bits) (hj' : ∀ j, j < 2 ^ cm → j * N < 2 ^ bits)
    (C1 C2 C3 C4 : BaseCom dim)
    (p1 : PairAction C1 (fun z ↦ prepZeroN bits pb acc add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN bits pb acc add z) pb bits (1 + j * N))))
    (p2 : PairAction C2 (fun z ↦ prepZeroN bits wb acc add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN bits wb acc add z) wb bits (0 + j * N))))
    (p3 : PairAction C3 (fun z ↦ setRegN z xw n 0)
      (fun z ↦ hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (setRegN z xw n x)))
    (e4 : Nat → Nat) (p4 : PairAction C4 id (fun z ↦ word dim (e4 z)))
    (he4 : ∀ z, z.testBit ctrl = false → e4 z = setRegN z ctrl 1 1) :
    c_eval C4 (c_eval C3 (c_eval C2 (c_eval C1 (word dim 0 * (word dim 0)ᴴ)))) =
      topV4 dim bits cm N pb wb xw n ctrl * (topV4 dim bits cm N pb wb xw n ctrl)ᴴ := by
  have hdim : 0 < 2 ^ dim := Nat.two_pow_pos dim
  -- the words, bit by bit
  set u1 : Nat → Nat := fun j ↦ setRegN 0 pb bits (1 + j * N) with hu1
  set u2 : Nat × Nat → Nat := fun p ↦ setRegN (u1 p.1) wb bits (p.2 * N) with hu2
  set u3 : (Nat × Nat) × Nat → Nat := fun x ↦ setRegN (u2 x.1) xw n x.2 with hu3
  have b1 : ∀ j q, (u1 j).testBit q =
      if pb ≤ q ∧ q < pb + bits then (1 + j * N).testBit (q - pb) else false :=
    fun j q ↦ by simp only [hu1, testBit_setRegN, Nat.zero_testBit]
  have b2 : ∀ p q, (u2 p).testBit q = if wb ≤ q ∧ q < wb + bits then (p.2 * N).testBit (q - wb)
      else (u1 p.1).testBit q := fun p q ↦ by simp only [hu2, testBit_setRegN]
  have b3 : ∀ x q, (u3 x).testBit q = if xw ≤ q ∧ q < xw + n then x.2.testBit (q - xw)
      else (u2 x.1).testBit q := fun x q ↦ by simp only [hu3, testBit_setRegN]
  have lt1 : ∀ j, u1 j < 2 ^ dim := fun j ↦ setRegN_lt hdim (by omega)
  have lt2 : ∀ p, u2 p < 2 ^ dim := fun p ↦ setRegN_lt (lt1 _) (by omega)
  have lt3 : ∀ x, u3 x < 2 ^ dim := fun x ↦ setRegN_lt (lt2 _) (by omega)
  have fix2 : ∀ j, prepZeroN bits wb acc add (u1 j) = u1 j := fun j ↦ by
    unfold prepZeroN
    rw [setRegN_zero_self (fun S
      hS ↦ by rw [testBit_setRegN, ite_eq_right (by omega), testBit_setRegN,
      ite_eq_right (by omega), b1, ite_eq_right (by omega)]), setRegN_zero_self (fun S hS ↦ by
        rw [testBit_setRegN, ite_eq_right (by omega), b1, ite_eq_right (by omega)]),
      setRegN_zero_self (fun S hS ↦ by rw [b1, ite_eq_right (by omega)])]
  have fix3 : ∀ p, setRegN (u2 p) xw n 0 = u2 p := fun p ↦
    setRegN_zero_self (fun S hS ↦ by rw [b2, ite_eq_right (by omega), b1, ite_eq_right (by omega)])
  have fix4 : ∀ x, (u3 x).testBit ctrl = false := fun x ↦ by
    rw [b3, ite_eq_right (by omega), b2, ite_eq_right (by omega), b1, ite_eq_right (by omega)]
  -- statement 1
  have s1 := p1 0 0 hdim hdim
  simp only [prepZeroN_zero] at s1
  -- statement 2
  have s2 := p2.on_sum (Finset.range (2 ^ cm)) (fun _ ↦ hadS cm) u1
    (fun j _ ↦ ⟨lt1 j, fix2 j⟩)
  simp only [fix2, Nat.zero_add] at s2
  -- statement 3
  have s3 := p3.on_sum (Finset.range (2 ^ cm) ×ˢ Finset.range (2 ^ cm))
    (fun _ ↦ hadS cm * hadS cm) u2 (fun p _ ↦ ⟨lt2 p, fix3 p⟩)
  beta_reduce at s3
  -- statement 4
  have s4 := p4.on_sum (Runway.ixSet cm n) (fun _ ↦ hadS cm * hadS cm * hadS n) u3
    (fun x _ ↦ ⟨lt3 x, rfl⟩)
  beta_reduce at s4
  have v1 : hadS cm • ∑ j ∈ Finset.range (2 ^ cm), word dim (setRegN 0 pb bits (1 + j * N)) =
      ∑ j ∈ Finset.range (2 ^ cm), hadS cm • word dim (u1 j) := by
    rw [Finset.smul_sum]
  have v2 : ∑ j ∈ Finset.range (2 ^ cm), hadS cm • (hadS cm • ∑ k ∈ Finset.range (2 ^ cm),
      word dim (setRegN (u1 j) wb bits (k * N))) =
      ∑ p ∈ Finset.range (2 ^ cm) ×ˢ Finset.range (2 ^ cm), (hadS cm * hadS cm) •
        word dim (u2 p) :=
    sum_smul_smul_sum _ _ _ _ (fun j k ↦ word dim (setRegN (u1 j) wb bits (k * N)))
  have v3 : ∑ p ∈ Finset.range (2 ^ cm) ×ˢ Finset.range (2 ^ cm), (hadS cm * hadS cm) •
      (hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (setRegN (u2 p) xw n x)) =
      ∑ x ∈ Runway.ixSet cm n, (hadS cm * hadS cm * hadS n) • word dim (u3 x) :=
    sum_smul_smul_sum _ _ _ _ (fun p x ↦ word dim (setRegN (u2 p) xw n x))
  have v4 : ∑ x ∈ Runway.ixSet cm n, (hadS cm * hadS cm * hadS n) • word dim (e4 (u3 x)) =
      topV4 dim bits cm N pb wb xw n ctrl := by
    unfold topV4 topB4
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [he4 _ (fix4 x)]
    rfl
  rw [s1, v1, s2, v2, s3, v3, s4, v4]

#verify_clean top_prefix

end FormalRV.Audit.SharedGadgets.FullState
