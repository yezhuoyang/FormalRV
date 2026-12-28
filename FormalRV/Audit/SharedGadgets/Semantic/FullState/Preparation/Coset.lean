import FormalRV.Audit.Semantic.Shared.FullState.Top.Amplitudes
import FormalRV.Audit.SharedGadgets.Semantic.Arithmetic.Adders.RelocMajRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.MulFromLow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Preparation.Hadamards

/-!
# Full-state row of `cosetPrepFromZero` from its callees' rows: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.Coset` that read
no program: `prepZeroN`, `prepZeroBody`, `prepZeroParams`, `cosetP`, `cosetBinds`, `CosetGeom`,
`coset_action`. Beverland2022, CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.Coset` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

/-! ## `cosetPrepFromZero` from its three callees' rows only

The `hadamards` row turns the clear register into `Σ x<2^cm |x⟩/√2^cm`; the `mulFromLowConst`
and `addConstInto` rows act on each branch (`PairAction.seqSum`), giving `k + x*N`. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Audit.Shared.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.SharedGadgets.RelocMajRow (Layout)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract

/-! ### Words -/

/-- the admitted input: register, accumulator and work band clear -/
def prepZeroN (bits reg acc add z : Nat) : Nat :=
  setRegN (setRegN (setRegN z reg bits 0) acc bits 0) add (bits + 1) 0

theorem prepZero_facts {bits reg acc add : Nat} (hra : reg + bits ≤ acc) (had : acc + bits ≤ add)
    (z m : Nat) (hm : m ≤ bits) :
    getRegN (prepZeroN bits reg acc add z) reg m = 0 ∧
      getRegN (prepZeroN bits reg acc add z) acc bits = 0 ∧
      getRegN (prepZeroN bits reg acc add z) add (bits + 1) = 0 := by
  unfold prepZeroN
  refine ⟨?_, ?_, getRegN_setRegN_zero_sub ⟨le_rfl, le_rfl⟩⟩
  · rw [getRegN_setRegN_off (show reg + m ≤ add ∨ add + (bits + 1) ≤ reg by omega),
      getRegN_setRegN_off (show reg + m ≤ acc ∨ acc + bits ≤ reg by omega),
      getRegN_setRegN_zero_sub ⟨le_rfl, by omega⟩]
  · rw [getRegN_setRegN_off (Or.inl had), getRegN_setRegN_zero_sub ⟨le_rfl, le_rfl⟩]

theorem coset_branch {bits cm reg acc add : Nat} (hra : reg + bits ≤ acc)
    (had : acc + bits ≤ add) (hcm : cm ≤ bits) (z x : Nat) (hx : x < 2 ^ cm) :
    mulPrepN bits cm reg acc add (setRegN (prepZeroN bits reg acc add z) reg cm x) =
      setRegN (prepZeroN bits reg acc add z) reg cm x := by
  obtain ⟨hr, ha, hd⟩ := prepZero_facts hra had z bits le_rfl
  generalize prepZeroN bits reg acc add z = P at hr ha hd ⊢
  unfold mulPrepN
  rw [getRegN_setRegN_prefix le_rfl, Nat.mod_eq_of_lt hx]
  have h1 : setRegN (setRegN P reg cm x) reg bits x = setRegN P reg cm x := by
    apply setRegN_eq_self
    apply Nat.eq_of_testBit_eq; intro j
    simp only [testBit_getRegN, testBit_setRegN, Nat.testBit_mod_two_pow]
    by_cases hj : j < bits
    · by_cases hjc : j < cm
      · rw [ite_eq_left (show reg ≤ reg + j ∧ reg + j < reg + cm by omega), Nat.add_sub_cancel_left]
      · rw [ite_eq_right (show ¬(reg ≤ reg + j ∧ reg + j < reg + cm) by omega)]
        have hP0 : P.testBit (reg + j) = false := by
          have := congrArg (fun w ↦ Nat.testBit w j) hr
          simp only [testBit_getRegN, decide_eq_true hj, Bool.true_and, Nat.zero_testBit] at this
          exact this
        rw [hP0, Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide)
          (by omega)))]
    · simp [hj]
  rw [h1]
  have h2 : setRegN (setRegN P reg cm x) acc bits 0 = setRegN P reg cm x :=
    setRegN_eq_self (by
      rw [getRegN_setRegN_off (show acc + bits ≤ reg ∨ reg + cm ≤ acc by omega), ha,
        Nat.zero_mod])
  rw [h2]
  exact setRegN_eq_self (by
    rw [getRegN_setRegN_off (show add + (bits + 1) ≤ reg ∨ reg + cm ≤ add by omega), hd,
      Nat.zero_mod])

theorem coset_out {bits cm reg acc add N k : Nat} (hra : reg + bits ≤ acc)
    (had : acc + bits ≤ add) (hcm : cm ≤ bits) (z x : Nat) (hx : x < 2 ^ cm) :
    addConstN bits k reg (setRegN (mulPrepN bits cm reg acc add
        (setRegN (prepZeroN bits reg acc add z) reg cm x)) reg bits
        (N * getRegN (setRegN (prepZeroN bits reg acc add z) reg cm x) reg cm)) =
      setRegN (prepZeroN bits reg acc add z) reg bits (k + x * N) := by
  rw [coset_branch hra had hcm z x hx, getRegN_setRegN_prefix le_rfl, Nat.mod_eq_of_lt hx,
    setRegN_setRegN_sub hcm]
  unfold addConstN
  rw [getRegN_setRegN_same, setRegN_setRegN_same]
  exact setRegN_bits_eq (by rw [Nat.mod_add_mod]; congr 1; ring)

/-! ### The row -/

def prepZeroBody : SExpr :=
  .app "setReg" [.app "setReg" [.app "setReg" [.var "z", .var "regBase", .var "bits", .lit 0],
    .var "accBase", .var "bits", .lit 0], .var "addBase", (SExpr.var "bits").add (.lit 1), .lit 0]

def prepZeroParams : List String := ["bits", "regBase", "accBase", "addBase", "z"]

def cosetP : SExpr :=
  .app "prepZeroWord" [.var "bits", .var "regBase", .var "accBase", .var "addBase", .var "z"]

abbrev cosetBinds (dim bits cm N Ninv k reg acc add : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("cm", cm), ("N", N), ("Ninv", Ninv), ("k", k),
    ("regBase", reg), ("accBase", acc), ("addBase", add)]

structure CosetGeom (dim bits cm N Ninv k reg acc add : Nat) : Prop where
  L : Layout dim bits acc add
  hcm0 : 0 < cm
  hcm : cm ≤ bits
  hk : k < N
  hodd : N % 2 = 1
  hinv : N * Ninv % 2 ^ bits = 1
  hNi : Ninv < 2 ^ bits
  hN : N < 2 ^ bits
  hra : reg + bits ≤ acc

/-- the three rows' composite: prepare, multiply, offset, branch by branch -/
theorem coset_action {dim bits cm N Ninv k reg acc add : Nat}
    (G : CosetGeom dim bits cm N Ninv k reg acc add) {C₁ C₂ C₃ : BaseCom dim}
    (p1 : PairAction C₁ (fun w ↦ setRegN w reg cm 0)
      (fun w ↦ hadS cm • ∑ x ∈ Finset.range (2 ^ cm), word dim (setRegN w reg cm x)))
    (p2 : PairAction C₂ (fun w ↦ mulPrepN bits cm reg acc add w)
      (fun w ↦ word dim (setRegN (mulPrepN bits cm reg acc add w) reg bits
        (N * getRegN w reg cm))))
    (p3 : PairAction C₃ (fun w ↦ setRegN w add (bits + 1) 0)
      (fun w ↦ word dim (addConstN bits k reg (setRegN w add (bits + 1) 0)))) :
    PairAction (Com.useq C₁ (Com.useq C₂ C₃)) (fun z ↦ prepZeroN bits reg acc add z)
      (fun z ↦ hadS cm • ∑ j ∈ Finset.range (2 ^ cm),
        word dim (setRegN (prepZeroN bits reg acc add z) reg bits (k + j * N))) := by
  have hsep := G.L.sep; have hfit := G.L.fits; have hra := G.hra; have hcm := G.hcm
  have hP : ∀ z, z < 2 ^ dim → prepZeroN bits reg acc add z < 2 ^ dim := fun z hz ↦ by
    unfold prepZeroN
    exact setRegN_lt (setRegN_lt (setRegN_lt hz (by omega)) (by omega)) (by omega)
  have q1 := ((p1.precomp (fun z ↦ prepZeroN bits reg acc add z) hP).congr_inp
    (inp' := fun z ↦ prepZeroN bits reg acc add z) (fun z _ ↦ by
      exact setRegN_eq_self (by
        rw [(prepZero_facts hra hsep z cm hcm).1, Nat.zero_mod]))).congr
    (out' := fun z ↦ hadS cm • ∑ x ∈ Finset.range (2 ^ cm),
      word dim (mulPrepN bits cm reg acc add (setRegN (prepZeroN bits reg acc add z) reg cm x)))
    (fun z _ ↦ by
      congr 1
      exact Finset.sum_congr rfl (fun x hx ↦ by
        rw [coset_branch hra hsep hcm z x (Finset.mem_range.mp hx)]))
  have hclear : ∀ w V, setRegN (setRegN (mulPrepN bits cm reg acc add w) reg bits V) add
      (bits + 1) 0 = setRegN (mulPrepN bits cm reg acc add w) reg bits V := fun w V ↦ by
    apply setRegN_eq_self
    rw [getRegN_setRegN_off (show add + (bits + 1) ≤ reg ∨ reg + bits ≤ add by omega)]
    unfold mulPrepN
    rw [getRegN_setRegN_same, Nat.zero_mod]
  have p2' := p2.congr (out' := fun w ↦ word dim (setRegN (setRegN (mulPrepN bits cm reg acc add w)
      reg bits (N * getRegN w reg cm)) add (bits + 1) 0))
      (fun w _ ↦ by rw [hclear])
  have p23 := PairAction.seq (inp₂ := fun w ↦ setRegN w add (bits + 1) 0)
    (fun w ↦ setRegN (mulPrepN bits cm reg acc add w) reg bits (N * getRegN w reg cm)) p2' p3
    (fun w hw ↦ by
      unfold mulPrepN
      exact setRegN_lt (setRegN_lt (setRegN_lt (setRegN_lt hw (by omega)) (by omega))
        (by omega)) (by omega))
  have q := PairAction.seqSum (hadS cm) (2 ^ cm)
    (fun z x ↦ setRegN (prepZeroN bits reg acc add z) reg cm x) q1 p23
    (fun z x hz _ ↦ setRegN_lt (hP z hz) (by omega))
  refine q.congr (fun z _ ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [hclear, coset_out hra hsep hcm z x (Finset.mem_range.mp hx)]

end FormalRV.Audit.SharedGadgets.FullState
