import FormalRV.Audit.Semantic.Shared.Arithmetic.ConstCarry.Chain

/-!
# The controlled constant adder with measured carry release

Jacinto2026's `jcScCtrlAddConst(nL, odd, r, ctl, zB, cB, cb)` adds the constant `K = KC[r]` into
the register `[zB, zB + nL)` when the control `ctl` is set: the addend `addC ctl K` is `K` or `0`
by the control, its bit `i` toggled into the carry below by `CX(ctl, c)` where `K`'s bit is set.
The forward sweep (`Chain`) leaves the ripple carries; the top bit takes its sum
(`top_step`); the reverse sweep releases carry `j` by measurement (its value is the AND of the
carry below, toggled, and the XORed register bit: `rev_release`), toggles back and completes sum
bit `j` (`rev_step`); the last release clears carry `0` (`final_step`).  Here the steps on one
label, as functions; the closed form after the release of carries `j, …, nL - 2` is `revLab`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.ConstCarry

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.Hoare (embedU_CNOT_pair embedU_CCX_pair MixAct XCov_czCom XCov_writeCell)
open FormalRV.QParamSpec.BasisCZ (czCom)
open FormalRV.QParamSpec.Basis
  (mix mix_smul cEval_mix XCov XCov_useq XCov_skip XCov_CNOT XCov_H XCov_X XCov_meas)
open FormalRV.Audit.Shared.WordContract (relCell)
open FormalRV.QParamSpec.BasisCarryTree (carryAtB carryAtB_succ maj3B testBit_add_eq_carry_xor)
open FormalRV.QParamSpec.BasisRail (bitWord testBit_bitWord)

/-- the controlled constant: `K` when the control is set, else `0` -/
def addC (ctl K : Nat) (F : Nat → Bool) : Nat := if F ctl then K else 0

theorem testBit_addC (ctl K : Nat) (F : Nat → Bool) (i : Nat) :
    (addC ctl K F).testBit i = (F ctl && K.testBit i) := by
  unfold addC; cases F ctl <;> simp

theorem local_addC {zB cB nL nC ctl K : Nat} (hctl : ¬ ChainW zB cB nL nC ctl) :
    Local zB cB nL nC (addC ctl K) :=
  fun F G h ↦ by unfold addC; rw [h ctl hctl]

section Labels

variable (zB cB nL ctl K : Nat)

/-- the adder after the release of carries `j, …, nL - 2`: carries below `j` kept, register bits
from `j` the sum's, bits `1 … j - 1` still XORed with their carry-ins -/
def revLab (F : Nat → Bool) (j : Nat) : Nat → Bool := fun w ↦
  if cB ≤ w ∧ w < cB + j then cin zB nL (addC ctl K) F (w - cB + 1)
  else if zB + j ≤ w ∧ w < zB + nL then (addC ctl K F + zWord zB nL F).testBit (w - zB)
  else if zB + 1 ≤ w ∧ w < zB + j then xor (F w) (cin zB nL (addC ctl K) F (w - zB))
  else F w

/-- the top bit's action: `CX(c_{nL-2}, z_{nL-1})`, then the addend's top bit -/
def topA (G : Nat → Bool) : Nat → Bool :=
  let G1 := update G (zB + nL - 1) (xor (G (zB + nL - 1)) (G (cB + nL - 2)))
  update G1 (zB + nL - 1) (xor (G1 (zB + nL - 1)) (G1 ctl && K.testBit (nL - 1)))

/-- reverse cell `j`'s action: the carry's spread back, the toggle, the release, the toggle back,
the addend's bit into the register -/
def revCellA (j : Nat) (G : Nat → Bool) : Nat → Bool :=
  let G1 := update G (cB + j) (xor (G (cB + j)) (G (cB + j - 1)))
  let G2 := togA cB (addC ctl K) j G1
  let G3 := update G2 (cB + j) false
  let G4 := togA cB (addC ctl K) j G3
  update G4 (zB + j) (xor (G4 (zB + j)) (G4 ctl && K.testBit j))

/-- the first carry's action -/
def initA (G : Nat → Bool) : Nat → Bool :=
  if K.testBit 0 then update G cB (xor (G cB) (G ctl && G zB)) else G

/-- the last release's action: carry `0` cleared, the control into register bit `0` -/
def finalA (G : Nat → Bool) : Nat → Bool :=
  let G1 := update G cB false
  update G1 zB (xor (G1 zB) (G1 ctl))

variable {zB cB nL ctl K}

/-- the sum's bit `l`, as the sweep forms it -/
theorem sum_bit (F : Nat → Bool) {l : Nat} (hl : l < nL) :
    (addC ctl K F + zWord zB nL F).testBit l =
      xor (xor (cin zB nL (addC ctl K) F l) (F ctl && K.testBit l)) (F (zB + l)) := by
  rw [testBit_add_eq_carry_xor, testBit_addC, testBit_bitWord _ _ _ hl]

variable (hctl : ¬ ChainW zB cB nL (nL - 1) ctl) (hsep : zB + nL ≤ cB ∨ cB + (nL - 1) ≤ zB)
include hctl hsep

/-- the top bit takes its sum -/
theorem top_step {F : Nat → Bool} (h2 : 2 ≤ nL) :
    topA zB cB nL ctl K (fwdLab zB cB nL (addC ctl K) F (nL - 1)) =
    revLab zB cB nL ctl K F (nL - 1) := by
  unfold ChainW at hctl
  funext w
  unfold topA
  by_cases hw : w = zB + nL - 1
  · subst hw
    simp (disch := omega) only [update_at, update_neq, fwdLab, revLab, ite_eq_left, ite_eq_right]
    rw [show cB + nL - 2 - cB + 1 = nL - 1 by omega, show zB + nL - 1 - zB = nL - 1 by omega,
      sum_bit F (by omega), show zB + (nL - 1) = zB + nL - 1 by omega]
    cases F ctl <;> cases K.testBit (nL - 1) <;> cases F (zB + nL - 1) <;>
      cases cin zB nL (addC ctl K) F (nL - 1) <;> rfl
  · simp (disch := omega) only [update_neq]
    unfold fwdLab revLab
    split_ifs <;> first | rfl | omega

/-- the release condition of reverse cell `j`: after the spread and the toggle, carry `j` is the
AND of the toggled carry below and the register bit -/
theorem rev_release {F : Nat → Bool} {j : Nat} (h1 : 1 ≤ j) (hj : j + 1 < nL) :
    let G1 := update (revLab zB cB nL ctl K F (j + 1)) (cB + j)
      (xor (revLab zB cB nL ctl K F (j + 1) (cB + j))
      (revLab zB cB nL ctl K F (j + 1) (cB + j - 1)))
    let G2 := togA cB (addC ctl K) j G1
    G2 (cB + j) = (G2 (cB + j - 1) && G2 (zB + j)) := by
  unfold ChainW at hctl
  have hZ : (zWord zB nL F).testBit j = F (zB + j) := testBit_bitWord _ _ _ (by omega)
  have hA : (addC ctl K (update (revLab zB cB nL ctl K F (j + 1)) (cB + j)
      (xor (revLab zB cB nL ctl K F (j + 1) (cB + j))
      (revLab zB cB nL ctl K F (j + 1) (cB + j - 1))))) = addC ctl K F := by
    unfold addC
    simp (disch := omega) only [update_neq, revLab, ite_eq_right]
  simp only [togA, hA]
  simp (disch := omega) only [update_at, update_neq, revLab, ite_eq_left, ite_eq_right]
  rw [show cB + j - cB + 1 = j + 1 by omega, show cB + j - 1 - cB + 1 = j by omega,
    show zB + j - zB = j by omega]
  simp only [cin, carryAtB_succ, hZ, testBit_addC]
  cases F ctl <;> cases K.testBit j <;> cases F (zB + j) <;>
    cases carryAtB (addC ctl K F) (zWord zB nL F) j <;> rfl

/-- reverse cell `j` releases carry `j` and completes sum bit `j` -/
theorem rev_step {F : Nat → Bool} {j : Nat} (h1 : 1 ≤ j) (hj : j + 1 < nL)
    (hF : F (cB + j) = false) :
    revCellA zB cB ctl K j (revLab zB cB nL ctl K F (j + 1)) = revLab zB cB nL ctl K F j := by
  unfold ChainW at hctl
  funext w
  unfold revCellA
  simp only [togA, testBit_addC]
  by_cases hw1 : w = cB + j
  · subst hw1
    simp (disch := omega) only [update_at, update_neq, revLab, ite_eq_left, ite_eq_right]
    exact hF.symm
  by_cases hw2 : w = cB + j - 1
  · subst hw2
    simp (disch := omega) only [update_at, update_neq, revLab, ite_eq_left, ite_eq_right]
    simp
  by_cases hw3 : w = zB + j
  · subst hw3
    simp (disch := omega) only [update_at, update_neq, revLab, ite_eq_left, ite_eq_right]
    rw [show zB + j - zB = j by omega, sum_bit F (by omega)]
    cases F ctl <;> cases K.testBit j <;> cases F (zB + j) <;>
      cases cin zB nL (addC ctl K) F j <;> rfl
  · simp (disch := omega) only [update_neq]
    unfold revLab
    split_ifs <;> first | rfl | omega

/-- the last release's condition: with the constant odd, carry `0` is the control AND bit `0` -/
theorem final_release {F : Nat → Bool} (h2 : 2 ≤ nL) (hK : K.testBit 0 = true) :
    revLab zB cB nL ctl K F 1 cB =
      (revLab zB cB nL ctl K F 1 ctl && revLab zB cB nL ctl K F 1 zB) := by
  unfold ChainW at hctl
  have hZ : (zWord zB nL F).testBit 0 = F zB := by
    rw [testBit_bitWord _ _ _ (by omega), Nat.add_zero]
  simp (disch := omega) only [revLab, ite_eq_left, ite_eq_right]
  rw [show cB - cB + 1 = 1 by omega]
  simp only [cin, hZ, testBit_addC, hK, carryAtB, maj3B]
  cases F ctl <;> cases F zB <;> rfl

/-- the last release clears carry `0` and adds the control into bit `0` -/
theorem final_step {F : Nat → Bool} (h2 : 2 ≤ nL) (hK : K.testBit 0 = true) (hF0 : F cB = false) :
    finalA zB cB ctl (revLab zB cB nL ctl K F 1) = revLab zB cB nL ctl K F 0 := by
  unfold ChainW at hctl
  funext w
  unfold finalA
  by_cases hw1 : w = cB
  · rw [hw1]
    simp (disch := omega) only [update_at, update_neq, revLab, ite_eq_right]
    exact hF0.symm
  by_cases hw2 : w = zB
  · rw [hw2]
    simp (disch := omega) only [update_at, update_neq, revLab, ite_eq_left, ite_eq_right]
    rw [show zB - zB = 0 by omega, sum_bit F (by omega), hK]
    simp only [cin, carryAtB, Nat.add_zero]
    cases F ctl <;> cases F zB <;> rfl
  · simp (disch := omega) only [update_neq]
    unfold revLab
    split_ifs <;> first | rfl | omega

omit hctl hsep in
/-- the first cell takes the first carry -/
theorem init_step {F : Nat → Bool} (h1 : 1 ≤ nL) (hF0 : F cB = false) :
    initA zB cB ctl K F = fwdLab zB cB nL (addC ctl K) F 1 := by
  have hZ : (zWord zB nL F).testBit 0 = F zB := by
    rw [testBit_bitWord _ _ _ (by omega), Nat.add_zero]
  funext w
  unfold initA fwdLab
  by_cases hw : w = cB
  · rw [hw]
    simp (disch := omega) only [ite_eq_left]
    rw [show cB - cB + 1 = 1 by omega]
    simp only [cin, carryAtB, hZ, testBit_addC, maj3B]
    cases hK : K.testBit 0 <;> cases F ctl <;> cases F zB <;> simp [hF0]
  · cases K.testBit 0 <;> simp (disch := omega) [update_neq, ite_eq_right]

omit hctl in
/-- with the constant even there is no first carry to release -/
theorem final_skip {F : Nat → Bool} (h2 : 2 ≤ nL) (hK : K.testBit 0 = false) (hF0 : F cB = false) :
    revLab zB cB nL ctl K F 1 = revLab zB cB nL ctl K F 0 := by
  have hZ : (zWord zB nL F).testBit 0 = F zB := by
    rw [testBit_bitWord _ _ _ (by omega), Nat.add_zero]
  funext w
  by_cases hw1 : w = cB
  · rw [hw1]
    simp (disch := omega) only [revLab, ite_eq_left, ite_eq_right]
    rw [show cB - cB + 1 = 1 by omega]
    simp only [cin, carryAtB, hZ, testBit_addC, hK, maj3B, hF0]
    cases F ctl <;> cases F zB <;> rfl
  by_cases hw2 : w = zB
  · rw [hw2]
    simp (disch := omega) only [revLab, ite_eq_left, ite_eq_right]
    rw [show zB - zB = 0 by omega, sum_bit F (by omega), hK]
    simp only [cin, carryAtB, Nat.add_zero]
    cases F ctl <;> cases F zB <;> rfl
  · unfold revLab
    split_ifs <;> first | rfl | omega

end Labels

/-! ## The commands, on pairs of labels -/

section Commands

variable {dim : Nat} (zB cB nL ctl K : Nat)

/-- the toggle of bit `i`: `CX(ctl, c_{i-1})` where `K`'s bit `i` is set -/
noncomputable def ctlTog (i : Nat) : BaseCom dim :=
  if K.testBit i then Com.embedU (BaseUCom.CNOT ctl (cB + i - 1)) else Com.cskip

/-- the first carry: `CCX(ctl, z_0, c_0)` when the constant is odd -/
noncomputable def initC : BaseCom dim :=
  if K.testBit 0 then Com.embedU (BaseUCom.CCX ctl zB cB) else Com.cskip

/-- the top bit's addend: `CX(ctl, z_{nL-1})` where `K`'s top bit is set -/
noncomputable def topTog : BaseCom dim :=
  if K.testBit (nL - 1) then Com.embedU (BaseUCom.CNOT ctl (zB + nL - 1)) else Com.cskip

/-- the toggle back and the addend's bit `j` into the register -/
noncomputable def ctlTog2 (j : Nat) : BaseCom dim :=
  if K.testBit j then
    Com.useq (Com.embedU (BaseUCom.CNOT ctl (cB + j - 1))) (Com.embedU (BaseUCom.CNOT ctl (zB + j)))
  else Com.cskip

/-- reverse cell `j`, its record on `r` -/
noncomputable def revC (j r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (cB + j - 1) (cB + j)))
    (Com.useq (ctlTog cB ctl K j) (Com.useq (Com.embedU (BaseUCom.H (cB + j)))
      (Com.useq (writeCell dim (cB + j) r)
        (Com.useq (Com.meas r (Com.useq (czCom dim (cB + j - 1) (zB + j))
            (Com.embedU (BaseUCom.X (cB + j)))) Com.cskip)
          (ctlTog2 zB cB ctl K j)))))

/-- the last release, its record on `r`, when the constant is odd -/
noncomputable def finC (r : Nat) : BaseCom dim :=
  if K.testBit 0 then
    Com.useq (Com.embedU (BaseUCom.H cB)) (Com.useq (writeCell dim cB r)
      (Com.useq (Com.meas r (Com.useq (czCom dim ctl zB) (Com.embedU (BaseUCom.X cB))) Com.cskip)
        (Com.embedU (BaseUCom.CNOT ctl zB))))
  else Com.cskip

variable {zB cB nL ctl K}

theorem ctlTog_pair (hc : ctl < dim) {i : Nat} (hw : cB + i - 1 < dim) (hne : ctl ≠ cB + i - 1)
    (G G' : Nat → Bool) :
    c_eval (ctlTog (dim := dim) cB ctl K i) (outerOf dim G G') =
      outerOf dim (togA cB (addC ctl K) i G) (togA cB (addC ctl K) i G') := by
  unfold ctlTog togA
  simp only [testBit_addC]
  cases hK : K.testBit i
  · simp only [Bool.and_false, Bool.xor_false, update_self]
    exact c_eval_skip _
  · simp only [Bool.and_true, ite_true]
    rw [embedU_CNOT_pair dim _ _ hc hw hne, one_smul]

theorem ctlTog2_pair (hc : ctl < dim) {j : Nat} (hw : cB + j - 1 < dim) (hz : zB + j < dim)
    (hne : ctl ≠ cB + j - 1) (hne' : ctl ≠ zB + j) (G G' : Nat → Bool) :
    c_eval (ctlTog2 (dim := dim) zB cB ctl K j) (outerOf dim G G') =
      outerOf dim
        (update (togA cB (addC ctl K) j G) (zB + j)
          (xor (togA cB (addC ctl K) j G (zB + j)) (togA cB (addC ctl K) j G ctl && K.testBit j)))
        (update (togA cB (addC ctl K) j G') (zB + j)
          (xor (togA cB (addC ctl K) j G' (zB + j))
          (togA cB (addC ctl K) j G' ctl && K.testBit j))) := by
  unfold ctlTog2 togA
  simp only [testBit_addC]
  cases hK : K.testBit j
  · simp only [Bool.and_false, Bool.xor_false, update_self]
    exact c_eval_skip _
  · simp only [Bool.and_true, ite_true, c_eval_useq]
    rw [embedU_CNOT_pair dim _ _ hc hw hne, one_smul, embedU_CNOT_pair dim _ _ hc hz hne', one_smul,
      update_neq _ _ _ _ hne, update_neq _ _ _ _ hne]

/-- The adder's wires: register, carries, control and records apart and below `dim`. -/
structure AddLay (dim zB cB nL ctl r0 : Nat) : Prop where
  h2 : 2 ≤ nL
  dz : zB + nL ≤ dim
  dc : cB + (nL - 1) ≤ dim
  dctl : ctl < dim
  dr : r0 + (nL - 1) ≤ dim
  sep : zB + nL ≤ cB ∨ cB + (nL - 1) ≤ zB
  cz : ctl < zB ∨ zB + nL ≤ ctl
  cc : ctl < cB ∨ cB + (nL - 1) ≤ ctl
  rz : r0 + (nL - 1) ≤ zB ∨ zB + nL ≤ r0
  rc : r0 + (nL - 1) ≤ cB ∨ cB + (nL - 1) ≤ r0
  rctl : ctl < r0 ∨ r0 + (nL - 1) ≤ ctl

set_option hygiene false in
/-- the layout's facts, for `omega` -/
macro "add_facts" ly:term : tactic => `(tactic| (
  have := ($ly).h2; have := ($ly).dz; have := ($ly).dc; have := ($ly).dctl; have := ($ly).dr
  have := ($ly).sep; have := ($ly).cz; have := ($ly).cc; have := ($ly).rz; have := ($ly).rc
  have := ($ly).rctl))

variable {r0 : Nat}

/-- reverse cell `j` on a pair whose carry `j`, after the spread and the toggle, is the AND of
the toggled carry below and the register bit: carry `j` released, its record a fair bit -/
theorem revC_pair (Ly : AddLay dim zB cB nL ctl r0) {j k : Nat} (h1 : 1 ≤ j) (hj : j + 1 < nL)
    (hk : k < nL - 1) (L L' : Nat → Bool) (hLr : L (r0 + k) = false) (hLr' : L' (r0 + k) = false)
    (hL : (togA cB (addC ctl K) j (update L (cB + j) (xor (L (cB + j)) (L (cB + j - 1)))))
    (cB + j) =
      ((togA cB (addC ctl K) j (update L (cB + j) (xor (L (cB + j)) (L (cB + j - 1)))))
      (cB + j - 1) &&
        (togA cB (addC ctl K) j (update L (cB + j) (xor (L (cB + j)) (L (cB + j - 1))))) (zB + j)))
    (hL' : (togA cB (addC ctl K) j (update L' (cB + j) (xor (L' (cB + j)) (L' (cB + j - 1)))))
    (cB + j) =
      ((togA cB (addC ctl K) j (update L' (cB + j) (xor (L' (cB + j)) (L' (cB + j - 1)))))
      (cB + j - 1) &&
        (togA cB (addC ctl K) j (update L' (cB + j) (xor (L' (cB + j)) (L' (cB + j - 1)))))
        (zB + j))) :
    c_eval (revC (dim := dim) zB cB ctl K j (r0 + k)) (outerOf dim L L') =
      (1 / 2 : ℂ) • mix dim [r0 + k]
        (outerOf dim (revCellA zB cB ctl K j L) (revCellA zB cB ctl K j L')) := by
  add_facts Ly
  have e : ∀ ρ, c_eval (revC (dim := dim) zB cB ctl K j (r0 + k)) ρ =
      c_eval (ctlTog2 (dim := dim) zB cB ctl K j)
        (c_eval (relCell (czCom dim (cB + j - 1) (zB + j)) (cB + j) (r0 + k))
          (c_eval (ctlTog (dim := dim) cB ctl K j)
            (c_eval (Com.embedU (BaseUCom.CNOT (cB + j - 1) (cB + j))) ρ))) := fun ρ ↦ by
    simp only [revC, relCell, c_eval_useq]
  have hX : ∀ w ∈ [r0 + k], XCov dim w (ctlTog2 (dim := dim) zB cB ctl K j) := by
    intro w hw
    rw [List.mem_singleton] at hw
    subst hw
    unfold ctlTog2
    split
    · exact XCov_useq dim _ _ _ (XCov_CNOT dim _ _ _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) (XCov_CNOT dim _ _ _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
    · exact XCov_skip dim _
  rw [e, embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul,
    ctlTog_pair (by omega) (by omega) (by omega),
    FormalRV.Audit.Shared.MeasAdder.relCZ_pair (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ _
      (by unfold togA; simp (disch := omega) only [update_neq]; exact hLr)
      (by unfold togA; simp (disch := omega) only [update_neq]; exact hLr') hL hL',
    c_eval_smul, cEval_mix dim _ [r0 + k] _ _ hX
      (ctlTog2_pair (by omega) (by omega) (by omega) (by omega) (by omega) _ _)]
  rfl

/-- the last release on a pair whose carry `0` is the control AND bit `0` -/
theorem finC_pair (Ly : AddLay dim zB cB nL ctl r0) (hK : K.testBit 0 = true) (L L' : Nat → Bool)
    (hLr : L (r0 + (nL - 2)) = false) (hLr' : L' (r0 + (nL - 2)) = false)
    (hL : L cB = (L ctl && L zB)) (hL' : L' cB = (L' ctl && L' zB)) :
    c_eval (finC (dim := dim) zB cB ctl K (r0 + (nL - 2))) (outerOf dim L L') =
      (1 / 2 : ℂ) • mix dim [r0 + (nL - 2)]
        (outerOf dim (finalA zB cB ctl L) (finalA zB cB ctl L')) := by
  add_facts Ly
  have e : ∀ ρ, c_eval (finC (dim := dim) zB cB ctl K (r0 + (nL - 2))) ρ =
      c_eval (Com.embedU (BaseUCom.CNOT ctl zB))
        (c_eval (relCell (czCom dim ctl zB) cB (r0 + (nL - 2))) ρ) := fun ρ ↦ by
    simp only [finC, hK, ite_true, relCell, c_eval_useq]
  have hX : ∀ w ∈ [r0 + (nL - 2)],
    XCov dim w (Com.embedU (BaseUCom.CNOT ctl zB) : BaseCom dim) := by
    intro w hw
    rw [List.mem_singleton] at hw
    subst hw
    exact XCov_CNOT dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [e, FormalRV.Audit.Shared.MeasAdder.relCZ_pair (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ _ hLr hLr' hL hL',
    c_eval_smul, cEval_mix dim _ [r0 + (nL - 2)] _ _ hX
      (embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega) _ _), one_smul]
  rfl


theorem initC_pair (Ly : AddLay dim zB cB nL ctl r0) (L L' : Nat → Bool) :
    c_eval (initC (dim := dim) zB cB ctl K) (outerOf dim L L') =
      outerOf dim (initA zB cB ctl K L) (initA zB cB ctl K L') := by
  add_facts Ly
  unfold initC initA
  split
  · exact embedU_CCX_pair dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) _ _
  · exact c_eval_skip _

theorem top_pair (Ly : AddLay dim zB cB nL ctl r0) (L L' : Nat → Bool) :
    c_eval (topTog (dim := dim) zB nL ctl K)
        (c_eval (Com.embedU (BaseUCom.CNOT (cB + nL - 2) (zB + nL - 1))) (outerOf dim L L')) =
      outerOf dim (topA zB cB nL ctl K L) (topA zB cB nL ctl K L') := by
  add_facts Ly
  rw [embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]
  unfold topTog topA
  cases hK : K.testBit (nL - 1)
  · simp only [Bool.and_false, Bool.xor_false, update_self]
    exact c_eval_skip _
  · simp only [Bool.and_true, ite_true]
    rw [embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]

/-- reverse cell `j` does not see an `X` on a wire it does not touch -/
theorem revC_xcov (Ly : AddLay dim zB cB nL ctl r0) {j r w : Nat} (h1 : 1 ≤ j) (hj : j + 1 < nL)
    (hw : w < dim) (hwz : w ≠ zB + j) (hwc : w ≠ cB + j) (hwc' : w ≠ cB + j - 1) (hwctl : w ≠ ctl)
    (hwr : w ≠ r) : XCov dim w (revC (dim := dim) zB cB ctl K j r) := by
  add_facts Ly
  have hT : XCov dim w (ctlTog (dim := dim) cB ctl K j) := by
    unfold ctlTog; split
    · exact XCov_CNOT dim _ _ _ hw (by omega) (by omega) (by omega) hwctl hwc'
    · exact XCov_skip dim _
  have hT2 : XCov dim w (ctlTog2 (dim := dim) zB cB ctl K j) := by
    unfold ctlTog2; split
    · exact XCov_useq dim _ _ _ (XCov_CNOT dim _ _ _ hw (by omega) (by omega) (by omega) hwctl hwc')
        (XCov_CNOT dim _ _ _ hw (by omega) (by omega) (by omega) hwctl hwz)
    · exact XCov_skip dim _
  exact XCov_useq dim _ _ _ (XCov_CNOT dim _ _ _ hw (by omega) (by omega) (by omega) hwc' hwc)
    (XCov_useq dim _ _ _ hT (XCov_useq dim _ _ _ (XCov_H dim _ _ hwc)
      (XCov_useq dim _ _ _ (XCov_writeCell hwc hwr) (XCov_useq dim _ _ _
        (XCov_meas dim _ _ _ _ hwr (XCov_useq dim _ _ _
          (XCov_czCom hw (by omega) (by omega) (by omega) hwc' hwz) (XCov_X dim _ _ hwc))
          (XCov_skip dim _)) hT2))))

theorem finC_xcov (Ly : AddLay dim zB cB nL ctl r0) {r w : Nat} (hw : w < dim)
    (hwz : w ≠ zB) (hwc : w ≠ cB) (hwctl : w ≠ ctl) (hwr : w ≠ r) :
    XCov dim w (finC (dim := dim) zB cB ctl K r) := by
  add_facts Ly
  unfold finC; split
  · exact XCov_useq dim _ _ _ (XCov_H dim _ _ hwc) (XCov_useq dim _ _ _ (XCov_writeCell hwc hwr)
      (XCov_useq dim _ _ _ (XCov_meas dim _ _ _ _ hwr (XCov_useq dim _ _ _
        (XCov_czCom hw (by omega) (by omega) (by omega) hwctl hwz) (XCov_X dim _ _ hwc))
        (XCov_skip dim _)) (XCov_CNOT dim _ _ _ hw (by omega) (by omega) (by omega) hwctl hwz)))
  · exact XCov_skip dim _

end Commands

/-! ## The whole adder -/

section Whole

variable {dim : Nat} (zB cB nL ctl K r0 : Nat)

/-- **The controlled constant adder**, as `jcScCtrlAddConst` lowers: the first carry, the forward
sweep, the top bit, the reverse sweep (records `r0 + k`), the last release (record `r0 + nL - 2`) -/
noncomputable def ctrlAddCom : BaseCom dim :=
  Com.useq (initC zB cB ctl K)
    (Com.useq (FormalRV.QParam.ExE.comAsc
    (fun k ↦ fwdCell zB cB (ctlTog (dim := dim) cB ctl K) (1 + k))
        (nL - 2))
      (Com.useq (Com.embedU (BaseUCom.CNOT (cB + nL - 2) (zB + nL - 1)))
        (Com.useq (topTog zB nL ctl K)
          (Com.useq (FormalRV.QParam.ExE.comAsc (fun k ↦ revC zB cB ctl K (nL - 2 - k) (r0 + k))
              (nL - 2))
            (finC zB cB ctl K (r0 + (nL - 2)))))))

/-- its records: the reverse sweep's, then the last release's when the constant is odd -/
def addRecs : List Nat :=
  FormalRV.QParamSpec.Hoare.loopRecs (fun k ↦ [r0 + k]) (nL - 2) ++
    (if K.testBit 0 then [r0 + (nL - 2)] else [])

/-- the labels it admits: carries and records clear -/
def AddClean (F : Nat → Bool) : Prop :=
  CarriesClear cB (nL - 1) F ∧ ∀ k, k < nL - 1 → F (r0 + k) = false

variable {zB cB nL ctl K r0}

/-- **The controlled constant adder as a measuring relabelling**: on labels with clear carries
and records, the register gains `K` when the control is set (`revLab … 0`), modulo `2^nL`; its
records are a uniform mixture -/
theorem ctrlAdd_mix (Ly : AddLay dim zB cB nL ctl r0) :
    MixAct (ctrlAddCom (dim := dim) zB cB nL ctl K r0) (AddClean cB nL r0) (addRecs nL K r0)
      (fun F ↦ revLab zB cB nL ctl K F 0) := by
  add_facts Ly
  have hctl : ¬ ChainW zB cB nL (nL - 1) ctl := by unfold ChainW; omega
  have hsep := Ly.sep
  have hT : TogPair cB (nL - 1) (addC ctl K) (ctlTog (dim := dim) cB ctl K) :=
    fun i h1 hi G G' ↦ ctlTog_pair (by omega) (by omega) (by omega) G G'
  have hoff : ∀ (F : Nat → Bool) j k, j ≤ nL - 1 → k < nL - 1 →
      revLab zB cB nL ctl K F j (r0 + k) = F (r0 + k) :=
    fun F j k hj hk ↦ by unfold revLab; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  intro F G hF hG
  have hF0 : F cB = false := by simpa using! hF.1 0 (by omega)
  have hG0 : G cB = false := by simpa using! hG.1 0 (by omega)
  simp only [ctrlAddCom, c_eval_useq]
  rw [initC_pair Ly, init_step (nL := nL) (by omega) hF0, init_step (nL := nL) (by omega) hG0,
    fwd_sweep hT (local_addC hctl) hsep (by omega) (by omega) (nL - 2) (by omega) (by omega) F G hF.1
      hG.1, show 1 + (nL - 2) = nL - 1 by omega, top_pair Ly, top_step hctl hsep (by omega),
    top_step hctl hsep (by omega)]
  have hrev := FormalRV.QParamSpec.Hoare.MixAct.chain (dim := dim)
    (fun k ↦ revC (dim := dim) zB cB ctl K (nL - 2 - k) (r0 + k)) (AddClean cB nL r0)
    (fun k ↦ [r0 + k]) (fun k F ↦ revLab zB cB nL ctl K F (nL - 1 - k)) (nL - 2)
    (fun k hk F G hF hG ↦ by
      have e1 : nL - 1 - k = (nL - 2 - k) + 1 := by omega
      have e2 : nL - 1 - (k + 1) = nL - 2 - k := by omega
      rw [e1, e2, revC_pair Ly (by omega) (by omega) (by omega) _ _
        (by rw [hoff F _ k (by omega) (by omega)]; exact hF.2 k (by omega))
        (by rw [hoff G _ k (by omega) (by omega)]; exact hG.2 k (by omega))
        (rev_release hctl hsep (by omega) (by omega)) (rev_release hctl hsep (by omega) (by omega)),
        rev_step hctl hsep (by omega) (by omega) (hF.1 _ (by omega)),
        rev_step hctl hsep (by omega) (by omega) (hG.1 _ (by omega)), List.length_singleton,
        pow_one])
    (fun k hk w hw ↦ by
      obtain ⟨k', hk', hw'⟩ := FormalRV.QParamSpec.Hoare.mem_loopRecs hw
      rw [List.mem_singleton] at hw'
      subst hw'
      exact revC_xcov Ly (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) (nL - 2) le_rfl F G hF hG
  simp only [Nat.sub_zero, show nL - 1 - (nL - 2) = 1 by omega] at hrev
  rw [hrev]
  unfold addRecs
  cases hK0 : K.testBit 0
  · have e : finC (dim := dim) zB cB ctl K (r0 + (nL - 2)) = Com.cskip := by simp [finC, hK0]
    rw [e, c_eval_skip, final_skip hsep (by omega) hK0 hF0, final_skip hsep (by omega) hK0 hG0]
    simp
  · rw [c_eval_smul, cEval_mix dim _ _ _ _ (fun w hw ↦ by
        obtain ⟨k', hk', hw'⟩ := FormalRV.QParamSpec.Hoare.mem_loopRecs hw
        rw [List.mem_singleton] at hw'
        subst hw'
        exact finC_xcov Ly (by omega) (by omega) (by omega) (by omega) (by omega))
      (finC_pair Ly hK0 _ _ (by rw [hoff F _ _ (by omega) (by omega)]; exact hF.2 _ (by omega))
        (by rw [hoff G _ _ (by omega) (by omega)]; exact hG.2 _ (by omega))
        (final_release hctl hsep (by omega) hK0) (final_release hctl hsep (by omega) hK0)),
      final_step hctl hsep (by omega) hK0 hF0, final_step hctl hsep (by omega) hK0 hG0, mix_smul, smul_smul,
      ← FormalRV.QParamSpec.Basis.mix_append]
    simp only [ite_true, List.length_append, List.length_singleton, pow_succ]

/-- the adder never touches a wire off its register, carries, control and records -/
theorem ctrlAdd_avoids (Ly : AddLay dim zB cB nL ctl r0) {w : Nat} (hwz : w < zB ∨ zB + nL ≤ w)
    (hwc : w < cB ∨ cB + (nL - 1) ≤ w) (hwctl : w ≠ ctl) (hwr : w < r0 ∨ r0 + (nL - 1) ≤ w) :
    FormalRV.QParamSpec.Hoare.ComAvoids w (ctrlAddCom (dim := dim) zB cB nL ctl K r0) := by
  add_facts Ly
  open FormalRV.QParamSpec.Hoare in
  have hT : ∀ i, 1 ≤ i → i < nL → ComAvoids w (ctlTog (dim := dim) cB ctl K i) := fun i h1 hi ↦ by
    unfold ctlTog; split
    · exact ComAvoids_CNOT hwctl (by omega)
    · exact .cskip
  open FormalRV.QParamSpec.Hoare in
  refine .useq ?_ (.useq (ComAvoids_comAsc _ _ (fun k hk ↦ fwdCell_avoids (hT _ (by omega) (by omega))
    (by omega) (by omega) (by omega))) (.useq (ComAvoids_CNOT (by omega) (by omega)) (.useq ?_
      (.useq (ComAvoids_comAsc _ _ (fun k hk ↦ ?_)) ?_))))
  · unfold initC; split
    · exact ComAvoids_CCX hwctl (by omega) (by omega)
    · exact .cskip
  · unfold topTog; split
    · exact ComAvoids_CNOT hwctl (by omega)
    · exact .cskip
  · unfold revC ctlTog2
    refine .useq (ComAvoids_CNOT (by omega) (by omega)) (.useq (hT _ (by omega) (by omega))
      (.useq (ComAvoids_H (by omega)) (.useq (FormalRV.QParamSpec.Hoare.ComAvoids.writeCell _ _ _ (by omega) (by omega))
        (.useq (.meas _ (by omega) (.useq (ComAvoids_czCom (by omega) (by omega))
          (ComAvoids_X (by omega))) .cskip) ?_))))
    split
    · exact .useq (ComAvoids_CNOT hwctl (by omega)) (ComAvoids_CNOT hwctl (by omega))
    · exact .cskip
  · unfold finC; split
    · exact .useq (ComAvoids_H (by omega)) (.useq (FormalRV.QParamSpec.Hoare.ComAvoids.writeCell _ _ _ (by omega) (by omega))
        (.useq (.meas _ (by omega) (.useq (ComAvoids_czCom hwctl (by omega)) (ComAvoids_X (by omega)))
          .cskip) (ComAvoids_CNOT hwctl (by omega))))
    · exact .cskip

end Whole

#verify_clean ctrlAdd_mix
#verify_clean ctrlAdd_avoids

end FormalRV.Audit.Shared.ConstCarry
