import FormalRV.Audit.Gidney2025.Semantic.Composition.Tail.TailFramedStages

/-!
# Label actions of a tail window

This module computes the label actions of a tail window, pointwise below the register. The power product
writes the products of its address half into a clean workspace (`ppAct_below`, `ppL_below`,
`ppH_below`), the release clears a workspace holding the products of its address half (`relAct_below`,
`relL_below`, `relH_below`), and the address copy is its own inverse on a clean address (`copy_at`).
Along the window's intermediate labels `wA` through `wU`, `wU_eq` shows that a tail window returns a
label with a clean address and workspace to itself.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.TailFramed

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.Audit.GidneyEkera2021.SemanticProof (ppUpto ppWordN testBit_ppWordN)

/-- the address word a label holds on `k` wires from `a` -/
def addrWord (f : Nat → Bool) (a k : Nat) : Nat := bitWord (fun j ↦ f (a + j)) k

/-- the power product on a clean workspace, pointwise below the register -/
theorem ppAct_below (v : String → Nat) (f : Nat → Bool) (hk : 0 < v "k")
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hpp : ∀ j < 2 ^ v "k", f (v "ppBase" + j) = false) (q : Nat) (hq : q < v "dim") :
    LookupPP.ppAct (v "k") (v "addrBase") (v "ppBase") f q =
      if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "k" then
        ppUpto (addrWord f (v "addrBase") (v "k")) (q - v "ppBase") (v "k")
      else f q := by
  rw [← HoareProductActionConsume.compute_label_action v f hk hsep hpp q hq]
  unfold HoareProductFamily.label HoareProductSuperpositionConsume.canonical
  simp only [ite_true]
  split_ifs with hp
  · have e := writeBits_stride_at (v "ppBase") 1
      (ppWordN (bitWord (fun j ↦ f (v "addrBase" + j)) (v "k")) (v "k")) (by decide)
      (2 ^ v "k") (writeBits (strideWires (v "addrBase") 1 (v "k"))
        (bitWord (fun j ↦ f (v "addrBase" + j)) (v "k"))
        (fun q ↦ (bitWord f (v "dim")).testBit q)) (q - v "ppBase") (by omega)
    rw [show v "ppBase" + 1 * (q - v "ppBase") = q by omega] at e
    rw [e, testBit_ppWordN _ _ _ (by omega)]
    rfl
  · rw [writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by omega)]
    by_cases ha : v "addrBase" ≤ q ∧ q < v "addrBase" + v "k"
    · have e := writeBits_stride_at (v "addrBase") 1
        (bitWord (fun j ↦ f (v "addrBase" + j)) (v "k")) (by decide) (v "k")
        (fun q ↦ (bitWord f (v "dim")).testBit q) (q - v "addrBase") (by omega)
      rw [show v "addrBase" + 1 * (q - v "addrBase") = q by omega] at e
      rw [e, testBit_bitWord _ _ _ (by omega), show v "addrBase" + (q - v "addrBase") = q by
        omega]
    · rw [writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by omega), testBit_bitWord _ _ _ hq]

/-- the release on a workspace holding the products, pointwise below the register -/
theorem relAct_below (v : String → Nat) (f : Nat → Bool)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hpp : ∀ j < 2 ^ v "k", f (v "ppBase" + j) =
      ppUpto (addrWord f (v "addrBase") (v "k")) j (v "k")) (q : Nat) (hq : q < v "dim") :
    LookupPP.relAct (v "k") (v "addrBase") (v "ppBase") f q =
      if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "k" then false else f q := by
  rw [← HoareProductActionConsume.release_label_action v f hsep hpp q hq]
  unfold HoareProductFamily.label HoareProductSuperpositionConsume.canonical
  simp only [Bool.false_eq_true, ite_false]
  split_ifs with hp
  · have e := writeBits_stride_at (v "ppBase") 1 0 (by decide) (2 ^ v "k")
      (writeBits (strideWires (v "addrBase") 1 (v "k"))
        (bitWord (fun j ↦ f (v "addrBase" + j)) (v "k"))
        (fun q ↦ (bitWord f (v "dim")).testBit q)) (q - v "ppBase") (by omega)
    rw [show v "ppBase" + 1 * (q - v "ppBase") = q by omega] at e
    rw [e, Nat.zero_testBit]
  · rw [writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by omega)]
    by_cases ha : v "addrBase" ≤ q ∧ q < v "addrBase" + v "k"
    · have e := writeBits_stride_at (v "addrBase") 1
        (bitWord (fun j ↦ f (v "addrBase" + j)) (v "k")) (by decide) (v "k")
        (fun q ↦ (bitWord f (v "dim")).testBit q) (q - v "addrBase") (by omega)
      rw [show v "addrBase" + 1 * (q - v "addrBase") = q by omega] at e
      rw [e, testBit_bitWord _ _ _ (by omega), show v "addrBase" + (q - v "addrBase") = q by
        omega]
    · rw [writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by omega), testBit_bitWord _ _ _ hq]


/-! ### The half products and releases, pointwise -/

open HoareTailRow (Layout kL kH halves_le)
open HoareLoop1Coherent (trunc trunc_lt copyAct width_le slice_bound)
open HoareLoop1CopyContract (width)
open FormalRV.QParamSpec.Hoare (bitWord_congr)

section halves
variable (v : String → Nat) (h : Layout v)
include h

theorem ppL_below (f : Nat → Bool) (hpp : ∀ s < 2 ^ kL v, f (v "ppBase" + s) = false)
    (q : Nat) (hq : q < v "dim") :
    LookupPP.ppAct (kL v) (v "addrBase") (v "ppBase") f q =
      if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ kL v then
        ppUpto (addrWord f (v "addrBase") (kL v)) (q - v "ppBase") (kL v)
      else f q := by
  have := h.addr_pp; have := h.half_pos
  have hkw : kL v ≤ v "w1" := Nat.div_le_self _ _
  exact ppAct_below (valPL v) f h.half_pos (by change v "addrBase" + kL v ≤ v "ppBase"; omega)
    hpp q hq

theorem ppH_below (f : Nat → Bool)
    (hpp : ∀ s < 2 ^ kH v, f (v "ppBase" + 2 ^ kL v + s) = false)
    (q : Nat) (hq : q < v "dim") :
    LookupPP.ppAct (kH v) (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v) f q =
      if v "ppBase" + 2 ^ kL v ≤ q ∧ q < v "ppBase" + 2 ^ kL v + 2 ^ kH v then
        ppUpto (addrWord f (v "addrBase" + kL v) (kH v)) (q - (v "ppBase" + 2 ^ kL v)) (kH v)
      else f q := by
  have := h.addr_pp; have := h.half_pos'
  have hs : kL v + kH v = v "w1" := by unfold kL kH; omega
  have := Nat.two_pow_pos (kL v)
  exact ppAct_below (valPH v) f h.half_pos'
    (by change v "addrBase" + kL v + kH v ≤ v "ppBase" + 2 ^ kL v; omega) hpp q hq

theorem relL_below (f : Nat → Bool)
    (hpp : ∀ s < 2 ^ kL v, f (v "ppBase" + s) =
      ppUpto (addrWord f (v "addrBase") (kL v)) s (kL v)) (q : Nat) (hq : q < v "dim") :
    LookupPP.relAct (kL v) (v "addrBase") (v "ppBase") f q =
      if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ kL v then false else f q := by
  have := h.addr_pp
  have hkw : kL v ≤ v "w1" := Nat.div_le_self _ _
  exact relAct_below (valPL v) f (by change v "addrBase" + kL v ≤ v "ppBase"; omega) hpp q hq

theorem relH_below (f : Nat → Bool)
    (hpp : ∀ s < 2 ^ kH v, f (v "ppBase" + 2 ^ kL v + s) =
      ppUpto (addrWord f (v "addrBase" + kL v) (kH v)) s (kH v)) (q : Nat) (hq : q < v "dim") :
    LookupPP.relAct (kH v) (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v) f q =
      if v "ppBase" + 2 ^ kL v ≤ q ∧ q < v "ppBase" + 2 ^ kL v + 2 ^ kH v then false
      else f q := by
  have := h.addr_pp
  have hs : kL v + kH v = v "w1" := by unfold kL kH; omega
  have := Nat.two_pow_pos (kL v)
  exact relAct_below (valPH v) f
    (by change v "addrBase" + kL v + kH v ≤ v "ppBase" + 2 ^ kL v; omega) hpp q hq

end halves

/-! ### The address copy, pointwise -/

theorem copy_at (v : String → Nat) (h : Layout v) (j : Nat) (hj : j < v "W1")
    (g : Nat → Bool) (i : Nat) (hi : i < width v j) :
    copyAct v j g (v "addrBase" + i) =
      xor (g (v "addrBase" + i)) (g (v "expBase" + j * v "w1" + i)) := by
  have G := geo_of_layout v h
  have hw := width_le v j; have hsl := slice_bound v j G hj
  have := G.exp_dlog; have := G.dlog_addr
  have e := cascActS_at (v "expBase" + j * v "w1") 1 (v "addrBase") 1 g (width v j) i hi
    (fun a b _ _ ↦ by omega) (fun a b _ _ hab ↦ by omega)
  simp only [Nat.one_mul] at e
  exact e

theorem copy_off (v : String → Nat) (j : Nat) (g : Nat → Bool) (q : Nat)
    (hq : ¬ (v "addrBase" ≤ q ∧ q < v "addrBase" + width v j)) :
    copyAct v j g q = g q :=
  cascActS_off _ _ _ _ _ _ q (fun i hi ↦ by omega)

/-! ### A tail window returns its label -/

section window
variable (v : String → Nat) (j : Nat)

/-- after the copy -/
noncomputable def wA (f : Nat → Bool) : Nat → Bool := copyAct v j (trunc (v "dim") f)

/-- after the low half's power product -/
noncomputable def wP1 (f : Nat → Bool) : Nat → Bool :=
  LookupPP.ppAct (kL v) (v "addrBase") (v "ppBase") (trunc (v "dim") (wA v j f))

/-- after the high half's power product (the record-controlled phases act as nothing) -/
noncomputable def wP2 (f : Nat → Bool) : Nat → Bool :=
  LookupPP.ppAct (kH v) (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v)
    (trunc (v "dim") (wP1 v j f))

/-- after the low half's release -/
noncomputable def wR1 (f : Nat → Bool) : Nat → Bool :=
  LookupPP.relAct (kL v) (v "addrBase") (v "ppBase") (trunc (v "dim") (wP2 v j f))

/-- after the high half's release -/
noncomputable def wR2 (f : Nat → Bool) : Nat → Bool :=
  LookupPP.relAct (kH v) (v "addrBase" + kL v) (v "ppBase" + 2 ^ kL v)
    (trunc (v "dim") (wR1 v j f))

/-- after the uncopy -/
noncomputable def wU (f : Nat → Bool) : Nat → Bool := copyAct v j (trunc (v "dim") (wR2 v j f))

variable (h : Layout v) (hj : j < v "W1") (f : Nat → Bool)
  (ha : ∀ i < v "w1", f (v "addrBase" + i) = false)
  (hp : ∀ s < 2 ^ v "w1", f (v "ppBase" + s) = false)
include h hj ha hp

theorem wA_off (q : Nat) (hq : q < v "dim")
    (hn : ¬ (v "addrBase" ≤ q ∧ q < v "addrBase" + width v j)) : wA v j f q = f q := by
  rw [wA, copy_off v j _ q hn, trunc_lt f hq]

theorem wA_on (i : Nat) (hi : i < width v j) :
    wA v j f (v "addrBase" + i) = f (v "expBase" + j * v "w1" + i) := by
  have G := geo_of_layout v h
  have hw := width_le v j; have hsl := slice_bound v j G hj
  have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := h.pp_dim
  have := Nat.two_pow_pos (v "w1")
  rw [wA, copy_at v h j hj _ i hi, trunc_lt f (by omega), trunc_lt f (by omega),
    ha i (by omega), Bool.false_xor]

theorem wA_pp (s : Nat) (hs : s < 2 ^ v "w1") : wA v j f (v "ppBase" + s) = f (v "ppBase" + s) := by
  have p0 := Nat.two_pow_pos (kL v); have p1 := Nat.two_pow_pos (kH v)
  have p2 := Nat.two_pow_pos (v "w1")
  have := width_le v j; have := h.addr_pp; have := h.pp_dim
  exact wA_off v j h hj f ha hp _ (by omega) (by omega)

theorem wP1_eq (q : Nat) (hq : q < v "dim") :
    wP1 v j f q = if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ kL v then
      ppUpto (addrWord (trunc (v "dim") (wA v j f)) (v "addrBase") (kL v)) (q - v "ppBase") (kL v)
    else wA v j f q := by
  have p0 := Nat.two_pow_pos (kL v); have p1 := Nat.two_pow_pos (kH v)
  have p2 := Nat.two_pow_pos (v "w1")
  have := halves_le v h; have := h.pp_dim; have := Nat.two_pow_pos (kH v)
  rw [wP1, ppL_below v h _ (fun s hs ↦ by
    rw [trunc_lt _ (by omega), wA_pp v j h hj f ha hp s (by omega), hp s (by omega)]) q hq,
    trunc_lt _ hq]

theorem wP2_eq (q : Nat) (hq : q < v "dim") :
    wP2 v j f q = if v "ppBase" + 2 ^ kL v ≤ q ∧ q < v "ppBase" + 2 ^ kL v + 2 ^ kH v then
      ppUpto (addrWord (trunc (v "dim") (wP1 v j f)) (v "addrBase" + kL v) (kH v))
        (q - (v "ppBase" + 2 ^ kL v)) (kH v)
    else wP1 v j f q := by
  have p0 := Nat.two_pow_pos (kL v); have p1 := Nat.two_pow_pos (kH v)
  have p2 := Nat.two_pow_pos (v "w1")
  have := halves_le v h; have := h.pp_dim
  rw [wP2, ppH_below v h _ (fun s hs ↦ by
    rw [trunc_lt _ (by omega), wP1_eq v j h hj f ha hp _ (by omega), ite_eq_right (by omega),
      show v "ppBase" + 2 ^ kL v + s = v "ppBase" + (2 ^ kL v + s) by omega,
      wA_pp v j h hj f ha hp _ (by omega), hp _ (by omega)]) q hq, trunc_lt _ hq]

theorem wR1_eq (q : Nat) (hq : q < v "dim") :
    wR1 v j f q = if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ kL v then false
      else wP2 v j f q := by
  have p0 := Nat.two_pow_pos (kL v); have p1 := Nat.two_pow_pos (kH v)
  have p2 := Nat.two_pow_pos (v "w1")
  have := halves_le v h; have := h.pp_dim; have := h.addr_pp
  have hkw : kL v ≤ v "w1" := Nat.div_le_self _ _
  have := Nat.two_pow_pos (kH v)
  have hword : addrWord (trunc (v "dim") (wP2 v j f)) (v "addrBase") (kL v) =
      addrWord (trunc (v "dim") (wA v j f)) (v "addrBase") (kL v) := by
    unfold addrWord
    refine bitWord_congr _ _ _ (fun i hi ↦ ?_)
    rw [trunc_lt _ (by omega), trunc_lt _ (by omega), wP2_eq v j h hj f ha hp _ (by omega),
      ite_eq_right (by omega), wP1_eq v j h hj f ha hp _ (by omega), ite_eq_right (by omega)]
  rw [wR1, relL_below v h _ (fun s hs ↦ by
    rw [trunc_lt _ (by omega), wP2_eq v j h hj f ha hp _ (by omega), ite_eq_right (by omega),
      wP1_eq v j h hj f ha hp _ (by omega), ite_eq_left ⟨by omega, by omega⟩, hword,
      Nat.add_sub_cancel_left]) q hq, trunc_lt _ hq]

theorem wR2_eq (q : Nat) (hq : q < v "dim") :
    wR2 v j f q = if v "ppBase" + 2 ^ kL v ≤ q ∧ q < v "ppBase" + 2 ^ kL v + 2 ^ kH v then false
      else wR1 v j f q := by
  have p0 := Nat.two_pow_pos (kL v); have p1 := Nat.two_pow_pos (kH v)
  have p2 := Nat.two_pow_pos (v "w1")
  have := halves_le v h; have := h.pp_dim; have := h.addr_pp
  have hs : kL v + kH v = v "w1" := by unfold kL kH; omega
  have := Nat.two_pow_pos (kL v)
  have hword : addrWord (trunc (v "dim") (wR1 v j f)) (v "addrBase" + kL v) (kH v) =
      addrWord (trunc (v "dim") (wP1 v j f)) (v "addrBase" + kL v) (kH v) := by
    unfold addrWord
    refine bitWord_congr _ _ _ (fun i hi ↦ ?_)
    rw [trunc_lt _ (by omega), trunc_lt _ (by omega), wR1_eq v j h hj f ha hp _ (by omega),
      ite_eq_right (by omega), wP2_eq v j h hj f ha hp _ (by omega), ite_eq_right (by omega)]
  rw [wR2, relH_below v h _ (fun s hs ↦ by
    rw [trunc_lt _ (by omega), wR1_eq v j h hj f ha hp _ (by omega), ite_eq_right (by omega),
      wP2_eq v j h hj f ha hp _ (by omega), ite_eq_left ⟨by omega, by omega⟩, hword,
      Nat.add_sub_cancel_left]) q hq, trunc_lt _ hq]

/-- off the product workspace, the window's releases leave the copied label -/
theorem wR2_off (q : Nat) (hq : q < v "dim")
    (hn : ¬ (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ kL v + 2 ^ kH v)) :
    wR2 v j f q = wA v j f q := by
  have p0 := Nat.two_pow_pos (kL v); have p1 := Nat.two_pow_pos (kH v)
  have p2 := Nat.two_pow_pos (v "w1")
  have hA : ¬ (v "ppBase" + 2 ^ kL v ≤ q ∧ q < v "ppBase" + 2 ^ kL v + 2 ^ kH v) := by omega
  have hB : ¬ (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ kL v) := by omega
  rw [wR2_eq v j h hj f ha hp q hq, ite_eq_right hA, wR1_eq v j h hj f ha hp q hq, ite_eq_right hB,
    wP2_eq v j h hj f ha hp q hq, ite_eq_right hA, wP1_eq v j h hj f ha hp q hq, ite_eq_right hB]

/-- a tail window returns a label with a clean address and workspace to itself -/
theorem wU_eq (q : Nat) (hq : q < v "dim") : wU v j f q = f q := by
  have p0 := Nat.two_pow_pos (kL v); have p1 := Nat.two_pow_pos (kH v)
  have p2 := Nat.two_pow_pos (v "w1")
  have G := geo_of_layout v h
  have hw := width_le v j; have hsl := slice_bound v j G hj
  have := G.exp_dlog; have := G.dlog_addr; have := h.addr_pp; have := h.pp_dim
  have hhl := halves_le v h
  by_cases hqa : v "addrBase" ≤ q ∧ q < v "addrBase" + width v j
  · obtain ⟨i, hi, rfl⟩ : ∃ i, i < width v j ∧ q = v "addrBase" + i :=
      ⟨q - v "addrBase", by omega, by omega⟩
    rw [wU, copy_at v h j hj _ i hi, trunc_lt _ hq, trunc_lt _ (by omega),
      wR2_off v j h hj f ha hp _ hq (by omega), wR2_off v j h hj f ha hp _ (by omega) (by omega),
      wA_on v j h hj f ha hp i hi, wA_off v j h hj f ha hp _ (by omega) (by omega),
      Bool.xor_self, ha i (by omega)]
  · rw [wU, copy_off v j _ q hqa, trunc_lt _ hq]
    by_cases hqp : v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ kL v + 2 ^ kH v
    · have e := hp (q - v "ppBase") (by omega)
      rw [show v "ppBase" + (q - v "ppBase") = q by omega] at e
      rw [e, wR2_eq v j h hj f ha hp q hq]
      split_ifs with h1
      · rfl
      · rw [wR1_eq v j h hj f ha hp q hq, ite_eq_left (by omega)]
    · rw [wR2_off v j h hj f ha hp q hq hqp, wA_off v j h hj f ha hp q hq hqa]

end window

#verify_clean ppAct_below
#verify_clean relAct_below
#verify_clean wU_eq

end FormalRV.Audit.Gidney2025.TailFramed
