import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.MajChain
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.BasisRow

/-!
# Full-state basis row of `gExpAllMeasure`: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.ExpMeasureRow` that
read no program: `emBinds`, `EMGeom`, `emPN`, `emQN`, `emCom`, `em_comOK`, `emQN_bit`, `emPN_lt` and
4 more. CainXu2026 and GidneyEkera2021 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Readout.ExpMeasureRow` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

/-! ## `gExpAllMeasure` under its full-state basis row

Per machine word `z` the gadget measures the exponent band into the records and resets it:
`|setReg(z, cb, n, 0)⟩ ↦ |setReg(setReg(z, expWire, n, 0), cb, n, e)⟩`,
`e = getReg(z, expWire, n)`, `n = numMults·wExp`. The leaf's action is its own loop of
measure-and-reset cells (`erLoop_basis`). Its call exports the row and the command's
well-formedness (`ComOK`), which a basis row needs to fix the output's weight. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open scoped ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisMeasBasis (c_eval_meas_pure emNEg)
open FormalRV.Audit.Shared.WordContract
open Matrix

/-! ### The measure-and-copy words

The measure-and-copy loop of `BasisMeasBasis` moves an exponent band into a copy band and the
records. The top chain of `Top/Chain` and CainXu2026's `cxExpMeasure` read these words. -/

abbrev emBinds (dim wE xw rb nM cb : Nat) : List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("expWire", xw), ("recBase", rb), ("numMults", nM), ("cb", cb)]

/-- three disjoint bands of `n = numMults·wExp` wires, in order -/
structure EMGeom (dim wE xw rb nM cb : Nat) : Prop where
  pos : 0 < nM * wE
  er : xw + nM * wE ≤ rb
  rc : rb + nM * wE ≤ cb
  fit : cb + nM * wE ≤ dim

def emPN (rb cb n z : Nat) : Nat := setRegN (setRegN z rb n 0) cb n 0
def emQN (xw rb cb n z : Nat) : Nat :=
  setRegN (setRegN (setRegN z xw n 0) rb n (getRegN z xw n)) cb n (getRegN z xw n)

/-- the measure-and-copy loop: one cell per exponent wire -/
noncomputable def emCom (dim xw rb cb n : Nat) : BaseCom dim :=
  (List.range n).foldl
    (fun acc k ↦ Com.useq acc (FormalRV.QParamSpec.BasisMeasBasis.emCellCom dim (xw + k) (cb + k)
      (rb + k))) Com.cskip

theorem em_comOK {dim wE xw rb nM cb : Nat} (G : EMGeom dim wE xw rb nM cb) :
    ComOK (emCom dim xw rb cb (nM * wE)) := by
  have ⟨_, her, hrc, hfit⟩ := G
  unfold emCom
  apply comOK_foldl _ _ _ ComOK.cskip
  intro k hk
  have hk' := List.mem_range.mp hk
  exact .useq (.meas (by omega) (.embedU (.app1 (by omega))) .cskip)
    (.meas (by omega) (.useq (.embedU (.app2 (by omega) (by omega) (by omega)))
      (.embedU (.app1 (by omega)))) .cskip)

/-- the post word's bits, band by band -/
theorem emQN_bit {xw rb cb n z q : Nat} (her : xw + n ≤ rb) (hrc : rb + n ≤ cb) :
    (emQN xw rb cb n z).testBit q =
      if cb ≤ q ∧ q < cb + n then z.testBit (xw + (q - cb))
      else if rb ≤ q ∧ q < rb + n then z.testBit (xw + (q - rb))
      else if xw ≤ q ∧ q < xw + n then false else z.testBit q := by
  unfold emQN
  rw [testBit_setRegN, testBit_setRegN, testBit_setRegN, testBit_getRegN, testBit_getRegN]
  by_cases h1 : cb ≤ q ∧ q < cb + n
  · rw [ite_eq_left h1, ite_eq_left h1]; simp [show q - cb < n by omega]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : rb ≤ q ∧ q < rb + n
    · rw [ite_eq_left h2, ite_eq_left h2]; simp [show q - rb < n by omega]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : xw ≤ q ∧ q < xw + n
      · rw [ite_eq_left h3, ite_eq_left h3]; simp
      · rw [ite_eq_right h3, ite_eq_right h3]

theorem emPN_lt {dim rb cb n z : Nat} (hz : z < 2 ^ dim) (hr : rb + n ≤ dim)
    (hc : cb + n ≤ dim) : emPN rb cb n z < 2 ^ dim :=
  setRegN_lt (setRegN_lt hz hr) hc

theorem emQN_lt {dim xw rb cb n z : Nat} (hz : z < 2 ^ dim) (hx : xw + n ≤ dim)
    (hr : rb + n ≤ dim) (hc : cb + n ≤ dim) : emQN xw rb cb n z < 2 ^ dim :=
  setRegN_lt (setRegN_lt (setRegN_lt hz hx) hr) hc

/-- the measure-and-copy loop's word action -/
theorem em_action {dim wE xw rb nM cb : Nat} (G : EMGeom dim wE xw rb nM cb) (z : Nat) :
    c_eval (emCom dim xw rb cb (nM * wE))
        (word dim (emPN rb cb (nM * wE) z) * (word dim (emPN rb cb (nM * wE) z))ᴴ) =
      word dim (emQN xw rb cb (nM * wE) z) * (word dim (emQN xw rb cb (nM * wE) z))ᴴ := by
  have ⟨_, her, hrc, hfit⟩ := G
  set n := nM * wE
  set p := emPN rb cb n z
  have hpb : ∀ q, p.testBit q = if cb ≤ q ∧ q < cb + n then false
      else if rb ≤ q ∧ q < rb + n then false else z.testBit q := by
    intro q
    simp only [p, emPN, testBit_setRegN, Nat.zero_testBit]
    try (split_ifs <;> first | rfl | omega)
  have hbands := FormalRV.QParamSpec.BasisMeasBasis.emFold_bands xw cb rb n (getRegN z xw n)
    (Nat.testBit p) (fun a b ha hb ↦ by omega) (fun a b ha hb ↦ by omega)
    (fun a b ha hb ↦ by omega)
    (fun i hi ↦ by rw [hpb, ite_eq_right (by omega), ite_eq_right (by omega),
      testBit_getRegN]; simp [hi])
    (fun i hi ↦ by rw [hpb, ite_eq_right (by omega), ite_eq_left (by omega)])
    (fun i hi ↦ by rw [hpb, ite_eq_left (by omega)]) n le_rfl
  have h := FormalRV.QParamSpec.BasisMeasBasis.emLoop_basis dim xw cb rb n (fun k hk ↦ by omega)
    (fun k hk ↦ by omega) (fun k hk ↦ by omega) (fun k hk ↦ by omega) (Nat.testBit p)
  change c_eval _ (f_to_vec dim (Nat.testBit p) * (f_to_vec dim (Nat.testBit p))ᴴ) = _
  rw [show f_to_vec dim (Nat.testBit p) * (f_to_vec dim (Nat.testBit p))ᴴ =
    FormalRV.QParamSpec.BasisRail.pureOf dim (Nat.testBit p) from rfl]
  unfold emCom
  rw [h]
  show f_to_vec dim _ * (f_to_vec dim _)ᴴ = f_to_vec dim _ * (f_to_vec dim _)ᴴ
  rw [f_to_vec_congr dim _
    (Nat.testBit (emQN xw rb cb n z))]
  intro q hq
  rw [emQN_bit her hrc]
  by_cases h1 : cb ≤ q ∧ q < cb + n
  · obtain ⟨i, rfl⟩ : ∃ i, q = cb + i := ⟨q - cb, by omega⟩
    rw [(hbands i (by omega)).2.2, ite_eq_left (by omega), ite_eq_left h1, testBit_getRegN]
    simp [show i < n by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : rb ≤ q ∧ q < rb + n
    · obtain ⟨i, rfl⟩ : ∃ i, q = rb + i := ⟨q - rb, by omega⟩
      rw [(hbands i (by omega)).2.1, ite_eq_left (by omega), ite_eq_left h2, testBit_getRegN]
      simp [show i < n by omega]
    · rw [ite_eq_right h2]
      by_cases h3 : xw ≤ q ∧ q < xw + n
      · obtain ⟨i, rfl⟩ : ∃ i, q = xw + i := ⟨q - xw, by omega⟩
        rw [(hbands i (by omega)).1, ite_eq_left (by omega), ite_eq_left h3]
      · rw [ite_eq_right h3, FormalRV.QParamSpec.BasisMeasBasis.emFold_off xw cb rb n _ q
          (fun k hk ↦ ⟨by omega, by omega, by omega⟩) n le_rfl, hpb, ite_eq_right h1,
          ite_eq_right h2]

/-! ### GE2021's `gExpAllMeasure` row -/

def emN : SExpr := (SExpr.var "numMults").mul (.var "wExp")
def emE : SExpr := .app "getReg" [.var "z", .var "expWire", emN]

end FormalRV.Audit.SharedGadgets.FullState
