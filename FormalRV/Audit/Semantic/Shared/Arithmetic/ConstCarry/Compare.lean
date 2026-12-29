import FormalRV.Audit.Semantic.Shared.Arithmetic.ConstCarry.CtrlAdd

/-!
# The constant comparator's phase, with measured carry release

Jacinto2026's `jcScComparePhase(nL, r, xB, cB, cb)` puts the sign `(−1)^c` on a label, `c` the
carry out of the register `[xB, xB + nL)` plus the constant `Kb = KCbar[r]` (so `c` is
`x ≥ 2^nL − Kb`): the first carry, the forward sweep with the constant toggled into the carry
below by `X(c)` (`Chain`, all `nL` carries), a `Z` on the top carry, then a reverse sweep that
releases each carry by measurement and restores the register bit (`cmp_rev_step`), and the first
carry uncomputed (`cmp_init_back`).  `cmp_pair`: on labels with clear carries and records, the
command is that sign, its records a uniform mixture.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.ConstCarry

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf embedU_X_pair embedU_Rz_pair rzPhase)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.Hoare (embedU_CNOT_pair MixAct XCov_czCom XCov_writeCell)
open FormalRV.QParamSpec.BasisCZ (czCom)
open FormalRV.QParamSpec.Basis
  (mix mix_smul cEval_mix XCov XCov_useq XCov_skip XCov_CNOT XCov_H XCov_X XCov_meas)
open FormalRV.Audit.Shared.WordContract (relCell)
open FormalRV.QParamSpec.BasisCarryTree (carryAtB carryAtB_succ maj3B)
open FormalRV.QParamSpec.BasisRail (bitWord testBit_bitWord)

section Labels

variable (xB cB nL Kb : Nat)

/-- the first carry's action, and its uncompute: `CX(x_0, c_0)` where `Kb` is odd -/
def cmpInitA (G : Nat → Bool) : Nat → Bool :=
  if Kb.testBit 0 then update G cB (xor (G cB) (G xB)) else G

/-- reverse cell `j`'s action: the spread back, the toggle, the release, the toggle back, the
register bit restored -/
def cmpRevA (j : Nat) (G : Nat → Bool) : Nat → Bool :=
  let G1 := update G (cB + j) (xor (G (cB + j)) (G (cB + j - 1)))
  let G2 := togA cB (fun _ ↦ Kb) j G1
  let G3 := update G2 (cB + j) false
  let G4 := togA cB (fun _ ↦ Kb) j G3
  update G4 (xB + j) (xor (G4 (xB + j)) (G4 (cB + j - 1)))

variable {xB cB nL Kb}

variable (hsep : xB + nL ≤ cB ∨ cB + nL ≤ xB)
include hsep

omit hsep in
/-- the first carry -/
theorem cmp_init {F : Nat → Bool} (h1 : 1 ≤ nL) (hF0 : F cB = false) :
    cmpInitA xB cB Kb F = fwdLab xB cB nL (fun _ ↦ Kb) F 1 := by
  have hZ : (zWord xB nL F).testBit 0 = F xB := by
    rw [testBit_bitWord _ _ _ (by omega), Nat.add_zero]
  funext w
  unfold cmpInitA fwdLab
  by_cases hw : w = cB
  · rw [hw]
    simp (disch := omega) only [ite_eq_left]
    rw [show cB - cB + 1 = 1 by omega]
    simp only [cin, carryAtB, hZ, maj3B]
    cases hK : Kb.testBit 0 <;> cases F xB <;> simp [hF0]
  · cases Kb.testBit 0 <;> simp (disch := omega) [update_neq, ite_eq_right]

/-- the first carry uncomputed -/
theorem cmp_init_back {F : Nat → Bool} (h1 : 1 ≤ nL) (hF0 : F cB = false) :
    cmpInitA xB cB Kb (fwdLab xB cB nL (fun _ ↦ Kb) F 1) = F := by
  have hZ : (zWord xB nL F).testBit 0 = F xB := by
    rw [testBit_bitWord _ _ _ (by omega), Nat.add_zero]
  funext w
  unfold cmpInitA
  by_cases hw : w = cB
  · rw [hw]
    cases hK : Kb.testBit 0
    · simp (disch := omega) only [fwdLab, ite_eq_left, ite_false, Bool.false_eq_true]
      rw [show cB - cB + 1 = 1 by omega]
      simp only [cin, carryAtB, hZ, maj3B, hK, hF0]
      cases F xB <;> rfl
    · simp (disch := omega) only [fwdLab, update_at, ite_eq_left, ite_eq_right, ite_true]
      rw [show cB - cB + 1 = 1 by omega]
      simp only [cin, carryAtB, hZ, maj3B, hK, hF0]
      cases F xB <;> rfl
  · cases Kb.testBit 0 <;> simp (disch := omega) [update_neq, fwdLab, ite_eq_right]

/-- the release condition of reverse cell `j` -/
theorem cmp_release {F : Nat → Bool} {j : Nat} (h1 : 1 ≤ j) (hj : j < nL) :
    let G1 := update (fwdLab xB cB nL (fun _ ↦ Kb) F (j + 1)) (cB + j)
      (xor (fwdLab xB cB nL (fun _ ↦ Kb) F (j + 1) (cB + j))
        (fwdLab xB cB nL (fun _ ↦ Kb) F (j + 1) (cB + j - 1)))
    let G2 := togA cB (fun _ ↦ Kb) j G1
    G2 (cB + j) = (G2 (cB + j - 1) && G2 (xB + j)) := by
  have hZ : (zWord xB nL F).testBit j = F (xB + j) := testBit_bitWord _ _ _ (by omega)
  simp only [togA]
  simp (disch := omega) only [update_at, update_neq, fwdLab, ite_eq_left, ite_eq_right]
  rw [show cB + j - cB + 1 = j + 1 by omega, show cB + j - 1 - cB + 1 = j by omega,
    show xB + j - xB = j by omega]
  simp only [cin, carryAtB_succ, hZ]
  cases Kb.testBit j <;> cases F (xB + j) <;> cases carryAtB Kb (zWord xB nL F) j <;> rfl

/-- reverse cell `j` releases carry `j` and restores register bit `j` -/
theorem cmp_rev_step {F : Nat → Bool} {j : Nat} (h1 : 1 ≤ j) (hj : j < nL)
    (hF : F (cB + j) = false) :
    cmpRevA xB cB Kb j (fwdLab xB cB nL (fun _ ↦ Kb) F (j + 1)) =
    fwdLab xB cB nL (fun _ ↦ Kb) F j := by
  funext w
  unfold cmpRevA
  simp only [togA]
  by_cases hw1 : w = cB + j
  · subst hw1
    simp (disch := omega) only [update_at, update_neq, fwdLab, ite_eq_left, ite_eq_right]
    exact hF.symm
  by_cases hw2 : w = cB + j - 1
  · subst hw2
    simp (disch := omega) only [update_at, update_neq, fwdLab, ite_eq_left, ite_eq_right]
    simp
  by_cases hw3 : w = xB + j
  · subst hw3
    simp (disch := omega) only [update_at, update_neq, fwdLab, ite_eq_left, ite_eq_right]
    rw [show cB + j - 1 - cB + 1 = j by omega, show xB + j - xB = j by omega]
    simp
  · simp (disch := omega) only [update_neq]
    unfold fwdLab
    split_ifs <;> first | rfl | omega

end Labels

/-! ## The commands, on pairs of labels -/

section Commands

variable {dim : Nat} (xB cB nL Kb : Nat)

/-- the toggle of bit `i`: `X(c_{i-1})` where `Kb`'s bit `i` is set -/
noncomputable def constTog (i : Nat) : BaseCom dim :=
  if Kb.testBit i then Com.embedU (BaseUCom.X (cB + i - 1)) else Com.cskip

/-- the first carry, and its uncompute: `CX(x_0, c_0)` where `Kb` is odd -/
noncomputable def cmpInitC : BaseCom dim :=
  if Kb.testBit 0 then Com.embedU (BaseUCom.CNOT xB cB) else Com.cskip

/-- reverse cell `j`, its record on `r` -/
noncomputable def cmpRevC (j r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (cB + j - 1) (cB + j)))
    (Com.useq (constTog cB Kb j) (Com.useq (Com.embedU (BaseUCom.H (cB + j)))
      (Com.useq (writeCell dim (cB + j) r)
        (Com.useq (Com.meas r (Com.useq (czCom dim (cB + j - 1) (xB + j))
            (Com.embedU (BaseUCom.X (cB + j)))) Com.cskip)
          (Com.useq (constTog cB Kb j) (Com.embedU (BaseUCom.CNOT (cB + j - 1) (xB + j))))))))

/-- **The comparator's phase**, as `jcScComparePhase` lowers: the first carry, the forward
sweep, `Z` on the top carry, the reverse sweep (records `r0 + k`), the first carry uncomputed -/
noncomputable def cmpCom (r0 : Nat) : BaseCom dim :=
  Com.useq (cmpInitC xB cB Kb)
    (Com.useq (FormalRV.QParam.ExE.comAsc
    (fun k ↦ fwdCell xB cB (constTog (dim := dim) cB Kb) (1 + k))
        (nL - 1))
      (Com.useq (Com.embedU (BaseUCom.Rz (-Real.pi) (cB + nL - 1)))
        (Com.useq (FormalRV.QParam.ExE.comAsc (fun k ↦ cmpRevC xB cB Kb (nL - 1 - k) (r0 + k))
        (nL - 1)) (cmpInitC xB cB Kb))))

/-- The comparator's wires. -/
structure CmpLay (dim xB cB nL r0 : Nat) : Prop where
  h2 : 2 ≤ nL
  dx : xB + nL ≤ dim
  dc : cB + nL ≤ dim
  dr : r0 + (nL - 1) ≤ dim
  sep : xB + nL ≤ cB ∨ cB + nL ≤ xB
  rx : r0 + (nL - 1) ≤ xB ∨ xB + nL ≤ r0
  rc : r0 + (nL - 1) ≤ cB ∨ cB + nL ≤ r0

set_option hygiene false in
/-- `cmp_facts ly` puts the bounds and disjointness facts of the comparison layout `ly` in the
context, for `omega`. -/
macro "cmp_facts" ly:term : tactic => `(tactic| (
  have := ($ly).h2; have := ($ly).dx; have := ($ly).dc; have := ($ly).dr; have := ($ly).sep
  have := ($ly).rx; have := ($ly).rc))

variable {xB cB nL Kb}

theorem constTog_pair {i : Nat} (hw : cB + i - 1 < dim) (G G' : Nat → Bool) :
    c_eval (constTog (dim := dim) cB Kb i) (outerOf dim G G') =
      outerOf dim (togA cB (fun _ ↦ Kb) i G) (togA cB (fun _ ↦ Kb) i G') := by
  unfold constTog togA
  cases hK : Kb.testBit i
  · simp only [Bool.xor_false, update_self, Bool.false_eq_true, ite_false]
    exact c_eval_skip _
  · simp only [Bool.xor_true, ite_true]
    rw [embedU_X_pair dim _ hw, one_smul]

theorem cmpInitC_pair (hx : xB < dim) (hc : cB < dim) (hne : xB ≠ cB) (L L' : Nat → Bool) :
    c_eval (cmpInitC (dim := dim) xB cB Kb) (outerOf dim L L') =
      outerOf dim (cmpInitA xB cB Kb L) (cmpInitA xB cB Kb L') := by
  unfold cmpInitC cmpInitA
  split
  · rw [embedU_CNOT_pair dim _ _ hx hc hne, one_smul]
  · exact c_eval_skip _

variable {r0 : Nat}

/-- reverse cell `j` on a pair meeting its release condition -/
theorem cmpRevC_pair (Ly : CmpLay dim xB cB nL r0) {j k : Nat} (h1 : 1 ≤ j) (hj : j < nL)
    (hk : k < nL - 1) (L L' : Nat → Bool) (hLr : L (r0 + k) = false) (hLr' : L' (r0 + k) = false)
    (hL : (togA cB (fun _ ↦ Kb) j (update L (cB + j) (xor (L (cB + j)) (L (cB + j - 1)))))
    (cB + j) =
      ((togA cB (fun _ ↦ Kb) j (update L (cB + j) (xor (L (cB + j)) (L (cB + j - 1)))))
      (cB + j - 1) &&
        (togA cB (fun _ ↦ Kb) j (update L (cB + j) (xor (L (cB + j)) (L (cB + j - 1))))) (xB + j)))
    (hL' : (togA cB (fun _ ↦ Kb) j (update L' (cB + j) (xor (L' (cB + j)) (L' (cB + j - 1)))))
    (cB + j) =
      ((togA cB (fun _ ↦ Kb) j (update L' (cB + j) (xor (L' (cB + j)) (L' (cB + j - 1)))))
      (cB + j - 1) &&
        (togA cB (fun _ ↦ Kb) j (update L' (cB + j) (xor (L' (cB + j)) (L' (cB + j - 1)))))
        (xB + j))) :
    c_eval (cmpRevC (dim := dim) xB cB Kb j (r0 + k)) (outerOf dim L L') =
      (1 / 2 : ℂ) • mix dim [r0 + k]
      (outerOf dim (cmpRevA xB cB Kb j L) (cmpRevA xB cB Kb j L')) := by
  cmp_facts Ly
  have e : ∀ ρ, c_eval (cmpRevC (dim := dim) xB cB Kb j (r0 + k)) ρ =
      c_eval (Com.embedU (BaseUCom.CNOT (cB + j - 1) (xB + j)))
        (c_eval (constTog (dim := dim) cB Kb j)
          (c_eval (relCell (czCom dim (cB + j - 1) (xB + j)) (cB + j) (r0 + k))
            (c_eval (constTog (dim := dim) cB Kb j)
              (c_eval (Com.embedU (BaseUCom.CNOT (cB + j - 1) (cB + j))) ρ)))) := fun ρ ↦ by
    simp only [cmpRevC, relCell, c_eval_useq]
  have hT : XCov dim (r0 + k) (constTog (dim := dim) cB Kb j) := by
    unfold constTog; split
    · exact XCov_X dim _ _ (by omega)
    · exact XCov_skip dim _
  rw [e, embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul,
    constTog_pair (by omega),
    FormalRV.Audit.Shared.MeasAdder.relCZ_pair (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ _
      (by unfold togA; simp (disch := omega) only [update_neq]; exact hLr)
      (by unfold togA; simp (disch := omega) only [update_neq]; exact hLr') hL hL',
    c_eval_smul, cEval_mix dim _ [r0 + k] _ _ (fun w hw ↦ by
        rw [List.mem_singleton] at hw; subst hw; exact hT) (constTog_pair (by omega) _ _),
    c_eval_smul, cEval_mix dim _ [r0 + k] _ _ (fun w hw ↦ by
        rw [List.mem_singleton] at hw; subst hw
        exact XCov_CNOT dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega) _ _), one_smul]
  rfl

theorem cmpRevC_xcov (Ly : CmpLay dim xB cB nL r0) {j r w : Nat} (h1 : 1 ≤ j) (hj : j < nL)
    (hw : w < dim) (hwx : w ≠ xB + j) (hwc : w ≠ cB + j) (hwc' : w ≠ cB + j - 1) (hwr : w ≠ r) :
    XCov dim w (cmpRevC (dim := dim) xB cB Kb j r) := by
  cmp_facts Ly
  have hT : XCov dim w (constTog (dim := dim) cB Kb j) := by
    unfold constTog; split
    · exact XCov_X dim _ _ hwc'
    · exact XCov_skip dim _
  exact XCov_useq dim _ _ _ (XCov_CNOT dim _ _ _ hw (by omega) (by omega) (by omega) hwc' hwc)
    (XCov_useq dim _ _ _ hT (XCov_useq dim _ _ _ (XCov_H dim _ _ hwc)
      (XCov_useq dim _ _ _ (XCov_writeCell hwc hwr) (XCov_useq dim _ _ _
        (XCov_meas dim _ _ _ _ hwr (XCov_useq dim _ _ _
          (XCov_czCom hw (by omega) (by omega) (by omega) hwc' hwx) (XCov_X dim _ _ hwc))
          (XCov_skip dim _)) (XCov_useq dim _ _ _ hT
            (XCov_CNOT dim _ _ _ hw (by omega) (by omega) (by omega) hwc' hwx))))))

/-- the comparator does not see an `X` on a wire off its register, carries and records -/
theorem cmp_xcov (Ly : CmpLay dim xB cB nL r0) {w : Nat} (hw : w < dim)
    (hwx : w < xB ∨ xB + nL ≤ w) (hwc : w < cB ∨ cB + nL ≤ w) (hwr : w < r0 ∨ r0 + (nL - 1) ≤ w) :
    XCov dim w (cmpCom (dim := dim) xB cB nL Kb r0) := by
  cmp_facts Ly
  have hI : XCov dim w (cmpInitC (dim := dim) xB cB Kb) := by
    unfold cmpInitC; split
    · exact XCov_CNOT dim _ _ _ hw (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact XCov_skip dim _
  refine XCov_useq dim _ _ _ hI (XCov_useq dim _ _ _ (FormalRV.QParamSpec.Hoare.XCov_comAsc _ _
    (fun k hk ↦ XCov_fwdCell (by omega) hw (by omega) (by omega) (by omega) (by omega) ?_ (by omega)
      (by omega) (by omega))) (XCov_useq dim _ _ _ (FormalRV.QParamSpec.Hoare.XCov_Rz _ (by omega))
    (XCov_useq dim _ _ _ (FormalRV.QParamSpec.Hoare.XCov_comAsc _ _ (fun k hk ↦
      cmpRevC_xcov Ly (by omega) (by omega) hw (by omega) (by omega) (by omega) (by omega))) hI)))
  unfold constTog; split
  · exact XCov_X dim _ _ (by omega)
  · exact XCov_skip dim _

open FormalRV.QParamSpec.Hoare
  (ComAvoids ComAvoids_CNOT ComAvoids_CCX ComAvoids_H ComAvoids_X ComAvoids_Rz ComAvoids_czCom
  ComAvoids_comAsc) in
/-- the comparator never touches a wire off its register, carries and records -/
theorem cmp_avoids (Ly : CmpLay dim xB cB nL r0) {w : Nat} (hwx : w < xB ∨ xB + nL ≤ w)
    (hwc : w < cB ∨ cB + nL ≤ w) (hwr : w < r0 ∨ r0 + (nL - 1) ≤ w) :
    ComAvoids w (cmpCom (dim := dim) xB cB nL Kb r0) := by
  cmp_facts Ly
  have hT : ∀ i, 1 ≤ i → i ≤ nL → ComAvoids w (constTog (dim := dim) cB Kb i) := fun i h1 hi ↦ by
    unfold constTog; split
    · exact ComAvoids_X (by omega)
    · exact .cskip
  have hI : ComAvoids w (cmpInitC (dim := dim) xB cB Kb) := by
    unfold cmpInitC; split
    · exact ComAvoids_CNOT (by omega) (by omega)
    · exact .cskip
  refine .useq hI (.useq (ComAvoids_comAsc _ _
    (fun k hk ↦ fwdCell_avoids (hT _ (by omega) (by omega))
    (by omega) (by omega) (by omega))) (.useq (ComAvoids_Rz _ (by omega)) (.useq
      (ComAvoids_comAsc _ _ (fun k hk ↦ ?_)) hI)))
  unfold cmpRevC
  exact .useq (ComAvoids_CNOT (by omega) (by omega)) (.useq (hT _ (by omega) (by omega))
    (.useq (ComAvoids_H (by omega))
    (.useq (FormalRV.QParamSpec.Hoare.ComAvoids.writeCell _ _ _ (by omega) (by omega))
      (.useq (.meas _ (by omega) (.useq (ComAvoids_czCom (by omega) (by omega))
        (ComAvoids_X (by omega))) .cskip) (.useq (hT _ (by omega) (by omega))
          (ComAvoids_CNOT (by omega) (by omega)))))))

/-- the comparator's sign on a label: `−1` when the register plus `Kb` carries out -/
noncomputable def cmpSign (xB nL Kb : Nat) (F : Nat → Bool) : ℂ :=
  rzPhase (-Real.pi) (cin xB nL (fun _ ↦ Kb) F nL)

/-- **The comparator's phase**: on labels with clear carries and records, the command
multiplies `|F⟩⟨G|` by the two labels' signs, its records a uniform mixture; nothing else moves -/
theorem cmp_pair (Ly : CmpLay dim xB cB nL r0) (F G : Nat → Bool)
    (hF : CarriesClear cB nL F ∧ ∀ k, k < nL - 1 → F (r0 + k) = false)
    (hG : CarriesClear cB nL G ∧ ∀ k, k < nL - 1 → G (r0 + k) = false) :
    c_eval (cmpCom (dim := dim) xB cB nL Kb r0) (outerOf dim F G) =
      (cmpSign xB nL Kb F * star (cmpSign xB nL Kb G)) •
        ((1 / 2 : ℂ) ^ (FormalRV.QParamSpec.Hoare.loopRecs (fun k ↦ [r0 + k]) (nL - 1)).length •
          mix dim (FormalRV.QParamSpec.Hoare.loopRecs (fun k ↦ [r0 + k]) (nL - 1))
          (outerOf dim F G)) := by
  cmp_facts Ly
  have hsep := Ly.sep
  have hT : TogPair cB nL (fun _ ↦ Kb) (constTog (dim := dim) cB Kb) :=
    fun i h1 hi G G' ↦ constTog_pair (by omega) G G'
  have hA : Local xB cB nL nL (fun _ ↦ Kb) := fun _ _ _ ↦ rfl
  have hoff : ∀ (F : Nat → Bool) j k, j ≤ nL → k < nL - 1 →
      fwdLab xB cB nL (fun _ ↦ Kb) F j (r0 + k) = F (r0 + k) :=
    fun F j k hj hk ↦ by unfold fwdLab; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have htop : ∀ F : Nat → Bool, fwdLab xB cB nL (fun _ ↦ Kb) F nL (cB + nL - 1) =
      cin xB nL (fun _ ↦ Kb) F nL := fun F ↦ by
    unfold fwdLab; rw [ite_eq_left (by omega), show cB + nL - 1 - cB + 1 = nL by omega]
  have hF0 : F cB = false := by simpa using hF.1 0 (by omega)
  have hG0 : G cB = false := by simpa using hG.1 0 (by omega)
  simp only [cmpCom, c_eval_useq]
  rw [cmpInitC_pair (by omega) (by omega) (by omega), cmp_init (nL := nL) (by omega) hF0,
    cmp_init (nL := nL) (by omega) hG0,
    fwd_sweep hT hA hsep (by omega) (by omega) (nL - 1) (by omega) (by omega) F G hF.1 hG.1,
    show 1 + (nL - 1) = nL by omega, embedU_Rz_pair dim _ (by omega), htop, htop, c_eval_smul]
  have hrev := FormalRV.QParamSpec.Hoare.MixAct.chain (dim := dim)
    (fun k ↦ cmpRevC (dim := dim) xB cB Kb (nL - 1 - k) (r0 + k))
    (fun F ↦ CarriesClear cB nL F ∧ ∀ k, k < nL - 1 → F (r0 + k) = false)
    (fun k ↦ [r0 + k]) (fun k F ↦ fwdLab xB cB nL (fun _ ↦ Kb) F (nL - k)) (nL - 1)
    (fun k hk F G hF hG ↦ by
      have e1 : nL - k = (nL - 1 - k) + 1 := by omega
      have e2 : nL - (k + 1) = nL - 1 - k := by omega
      rw [e1, e2, cmpRevC_pair Ly (by omega) (by omega) (by omega) _ _
        (by rw [hoff F _ k (by omega) (by omega)]; exact hF.2 k (by omega))
        (by rw [hoff G _ k (by omega) (by omega)]; exact hG.2 k (by omega))
        (cmp_release hsep (by omega) (by omega)) (cmp_release hsep (by omega) (by omega)),
        cmp_rev_step hsep (by omega) (by omega) (hF.1 _ (by omega)),
        cmp_rev_step hsep (by omega) (by omega) (hG.1 _ (by omega)), List.length_singleton,
          pow_one])
    (fun k hk w hw ↦ by
      obtain ⟨k', hk', hw'⟩ := FormalRV.QParamSpec.Hoare.mem_loopRecs hw
      rw [List.mem_singleton] at hw'
      subst hw'
      exact cmpRevC_xcov Ly (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) (nL - 1) le_rfl F G hF hG
  simp only [Nat.sub_zero, show nL - (nL - 1) = 1 by omega] at hrev
  rw [hrev]
  simp only [c_eval_smul]
  rw [cEval_mix dim _ _ _ _ (fun w hw ↦ by
      obtain ⟨k', hk', hw'⟩ := FormalRV.QParamSpec.Hoare.mem_loopRecs hw
      rw [List.mem_singleton] at hw'
      subst hw'
      unfold cmpInitC; split
      · exact XCov_CNOT dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact XCov_skip dim _)
    (cmpInitC_pair (by omega) (by omega) (by omega) _ _),
    cmp_init_back hsep (by omega) hF0, cmp_init_back hsep (by omega) hG0]
  rfl

end Commands

#verify_clean cmp_pair
#verify_clean cmp_avoids

end FormalRV.Audit.Shared.ConstCarry
