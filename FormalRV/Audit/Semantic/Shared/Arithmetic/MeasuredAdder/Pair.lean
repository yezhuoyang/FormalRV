import FormalRV.Audit.Semantic.Shared.Arithmetic.MeasuredAdder.Command
import FormalRV.Audit.Semantic.Shared.Arithmetic.MeasuredAdder.Labels
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.ParityGridPair
import FormalRV.QParamSpec.QParam.QParamBridge
import FormalRV.QParamSpec.Hoare.Record.RecordCovariance
import FormalRV.QParamSpec.Hoare.MixAction
import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract

/-!
# The measured adder on a pair of labels

`Command.adderCom` on a pair of basis labels `|F⟩⟨G|` whose carries and records are clear.  The
forward sweep, the tail's ripple and top bit, and the cascade permute basis labels; each measured
release is GE2021's phase-corrected cell `relCell` (`relCell_pair`), whose phase cancels because
the released carry cell holds the phase's predicate on every label (`Labels.tail_release`,
`Labels.rev_release`).  The record becomes a fresh fair bit, and later cells ride through the
earlier records' mixture (`cEval_mix`), since they never touch an earlier record (`XCov`).

`adder_pair`: the target becomes `(X + Y) mod 2^L`, the addend is restored, the carries are clear,
and the `L - 1` records `[r0, r0 + L - 1)` are a uniform mixture.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Shared.MeasAdder

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf embedU_X_pair)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.Hoare (embedU_CNOT_pair embedU_CCX_pair XCov_czCom XCov_writeCell
  XCov_comAsc)
open FormalRV.QParamSpec.Basis (mix mix_nil mix_append mix_smul XCov XCov_useq XCov_meas XCov_skip XCov_H XCov_X XCov_CNOT XCov_CCX cEval_mix)
open FormalRV.Examples.MeasAdder.Spec (cxA ccxA)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.QParamSpec.BasisCZ (czCom czUCom)
open FormalRV.QParamSpec.QParamSpec.Bridge (recWires)
open FormalRV.QParamSpec.BasisCarryTree (carryAtB)
open FormalRV.Shor.ProgramAdapters.ParityGridPair (czCom_pair ind)
open GEWordContract (relCell relCell_pair)

/-! ## §1 The phases and the releases -/

section Releases

variable {dim : Nat}

/-- `CZ(x, y)` on a pair: the sign of `x ∧ y` on each label -/
theorem czCom_phase {x y : Nat} (hx : x < dim) (hy : y < dim) (hxy : x ≠ y) (a b : Nat → Bool) :
    c_eval (czCom dim x y) (outerOf dim a b) =
      ((if a x && a y then (-1 : ℂ) else 1) * star (if b x && b y then (-1 : ℂ) else 1)) •
        outerOf dim a b := by
  rw [czCom_pair dim x y hx hy hxy]
  congr 1
  cases a x <;> cases a y <;> cases b x <;> cases b y <;> simp [ind]

/-- `X y; CZ(x, y); X y` on a pair: the sign of `x ∧ ¬y` -/
theorem xczx_phase {x y : Nat} (hx : x < dim) (hy : y < dim) (hxy : x ≠ y) (a b : Nat → Bool) :
    c_eval (Com.useq (Com.embedU (BaseUCom.X y))
        (Com.useq (czCom dim x y) (Com.embedU (BaseUCom.X y)))) (outerOf dim a b) =
      ((if a x && !a y then (-1 : ℂ) else 1) * star (if b x && !b y then (-1 : ℂ) else 1)) •
        outerOf dim a b := by
  simp only [c_eval_useq]
  rw [embedU_X_pair dim y hy, one_smul, czCom_phase hx hy hxy, c_eval_smul, embedU_X_pair dim y hy,
    one_smul]
  simp only [update_eq, update_neq _ _ _ _ hxy, update_idem, Bool.not_not, update_self]

/-- a release whose phase is `CZ(x, y)`, on labels whose cell `q` holds `x ∧ y` -/
theorem relCZ_pair {x y q r : Nat} (hx : x < dim) (hy : y < dim) (hq : q < dim) (hr : r < dim)
    (hxy : x ≠ y) (hxq : x ≠ q) (hyq : y ≠ q) (hxr : x ≠ r) (hyr : y ≠ r) (hqr : q ≠ r)
    (F G : Nat → Bool) (hFr : F r = false) (hGr : G r = false)
    (hF : F q = (F x && F y)) (hG : G q = (G x && G y)) :
    c_eval (relCell (czCom dim x y) q r) (outerOf dim F G) =
      (1 / 2 : ℂ) • mix dim [r] (outerOf dim (update F q false) (update G q false)) :=
  relCell_pair (ω := fun a ↦ if a x && a y then (-1 : ℂ) else 1) hq hr hqr
    (czCom_phase hx hy hxy)
    (fun a v ↦ by simp only [update_neq _ _ _ _ hxq, update_neq _ _ _ _ hyq])
    (fun a v ↦ by simp only [update_neq _ _ _ _ hxr, update_neq _ _ _ _ hyr]) F G hFr hGr
    (by rw [hF]) (by rw [hG])

/-- a release whose phase is `X y; CZ(x, y); X y`, on labels whose cell `q` holds `x ∧ ¬y` -/
theorem relXCZX_pair {x y q r : Nat} (hx : x < dim) (hy : y < dim) (hq : q < dim) (hr : r < dim)
    (hxy : x ≠ y) (hxq : x ≠ q) (hyq : y ≠ q) (hxr : x ≠ r) (hyr : y ≠ r) (hqr : q ≠ r)
    (F G : Nat → Bool) (hFr : F r = false) (hGr : G r = false)
    (hF : F q = (F x && !F y)) (hG : G q = (G x && !G y)) :
    c_eval (relCell (Com.useq (Com.embedU (BaseUCom.X y))
        (Com.useq (czCom dim x y) (Com.embedU (BaseUCom.X y)))) q r) (outerOf dim F G) =
      (1 / 2 : ℂ) • mix dim [r] (outerOf dim (update F q false) (update G q false)) :=
  relCell_pair (ω := fun a ↦ if a x && !a y then (-1 : ℂ) else 1) hq hr hqr
    (xczx_phase hx hy hxy)
    (fun a v ↦ by simp only [update_neq _ _ _ _ hxq, update_neq _ _ _ _ hyq])
    (fun a v ↦ by simp only [update_neq _ _ _ _ hxr, update_neq _ _ _ _ hyr]) F G hFr hGr
    (by rw [hF]) (by rw [hG])

/-- the reverse release is the phase-corrected cell with phase `X b; CZ(a, b); X b` -/
theorem revRelease_eq (aB bB cB i r : Nat) (ρ : DensityMat dim) :
    c_eval (revRelease dim aB bB cB i r) ρ =
      c_eval (relCell (Com.useq (Com.embedU (BaseUCom.X (bB + i)))
        (Com.useq (czCom dim (aB + i) (bB + i)) (Com.embedU (BaseUCom.X (bB + i))))) (cB + i) r)
        ρ := by
  simp only [revRelease, revFix, relCell, c_eval_useq, c_eval_meas]

/-! ### Covariance: a cell does not see an `X` on a wire it never touches -/

theorem XCov_relCell {w q r : Nat} {P : BaseCom dim} (hP : XCov dim w P) (hwq : w ≠ q)
    (hwr : w ≠ r) : XCov dim w (relCell P q r) :=
  XCov_useq dim w _ _ (XCov_H dim w q hwq) (XCov_useq dim w _ _ (XCov_writeCell hwq hwr)
    (XCov_meas dim w r _ _ hwr (XCov_useq dim w _ _ hP (XCov_X dim w q hwq)) (XCov_skip dim w)))

end Releases

/-! ## §2 The layout -/

/-- The adder's wires: three disjoint registers and the records `[r0, r0 + L - 1)` beside them,
all below `dim`; `2 ≤ n < L`. -/
structure Layout (dim aB bB cB r0 n L : Nat) : Prop where
  sep : Sep aB bB cB n L
  hn : 2 ≤ n
  hnL : n < L
  da : aB + n ≤ dim
  db : bB + L ≤ dim
  dc : cB + (L - 1) ≤ dim
  dr : r0 + (L - 1) ≤ dim
  ar : aB + n ≤ r0 ∨ r0 + (L - 1) ≤ aB
  br : bB + L ≤ r0 ∨ r0 + (L - 1) ≤ bB
  cr : cB + (L - 1) ≤ r0 ∨ r0 + (L - 1) ≤ cB

/-- the fact set of a layout, for `omega` -/
macro "lay_facts" lay:term : tactic => `(tactic| (
  have := ($lay).sep.ab; have := ($lay).sep.ac; have := ($lay).sep.bc; have := ($lay).hn
  have := ($lay).hnL; have := ($lay).da; have := ($lay).db; have := ($lay).dc
  have := ($lay).dr; have := ($lay).ar; have := ($lay).br; have := ($lay).cr))

/-! ## §3 The forward sweep -/

section Forward

variable {dim aB bB cB r0 n L : Nat} (lay : Layout dim aB bB cB r0 n L) (X Y X' Y' : Nat)
  (f g : Nat → Bool)

include lay

theorem fwdFirst_pair :
    c_eval (fwdFirst dim aB bB cB) (outerOf dim (fwdLab aB bB cB n L X Y f 1 1 0)
        (fwdLab aB bB cB n L X' Y' g 1 1 0)) =
      outerOf dim (fwdLab aB bB cB n L X Y f 2 2 1) (fwdLab aB bB cB n L X' Y' g 2 2 1) := by
  lay_facts lay
  simp only [fwdFirst, c_eval_useq]
  rw [embedU_CCX_pair dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul,
    embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]
  exact congrArg₂ (outerOf dim) (first_lab f lay.sep lay.hn lay.hnL)
    (first_lab g lay.sep lay.hn lay.hnL)

theorem fwdInt_pair {k : Nat} (hk : 1 ≤ k) (hkn : k + 1 < n) :
    c_eval (fwdInt dim aB bB cB k) (outerOf dim (fwdLab aB bB cB n L X Y f (k + 1) (k + 1) k)
        (fwdLab aB bB cB n L X' Y' g (k + 1) (k + 1) k)) =
      outerOf dim (fwdLab aB bB cB n L X Y f (k + 1 + 1) (k + 1 + 1) (k + 1))
        (fwdLab aB bB cB n L X' Y' g (k + 1 + 1) (k + 1 + 1) (k + 1)) := by
  lay_facts lay
  simp only [fwdInt, c_eval_useq]
  rw [embedU_CCX_pair dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul,
    embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul,
    embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]
  exact congrArg₂ (outerOf dim) (int_lab f lay.sep hk hkn lay.hnL)
    (int_lab g lay.sep hk hkn lay.hnL)

theorem fwdSweep_pair : ∀ m, m + 1 ≤ n →
    c_eval (comAsc (fwdCell dim aB bB cB) m) (outerOf dim (fwdLab aB bB cB n L X Y f 1 1 0)
        (fwdLab aB bB cB n L X' Y' g 1 1 0)) =
      outerOf dim (fwdLab aB bB cB n L X Y f (m + 1) (m + 1) m)
        (fwdLab aB bB cB n L X' Y' g (m + 1) (m + 1) m)
  | 0, _ => c_eval_skip _
  | m + 1, hm => by
      show c_eval (fwdCell dim aB bB cB m) (c_eval (comAsc (fwdCell dim aB bB cB) m) _) = _
      rw [fwdSweep_pair m (by omega)]
      unfold fwdCell
      by_cases h0 : m = 0
      · subst h0
        rw [if_neg (by omega)]
        exact fwdFirst_pair lay X Y X' Y' f g
      · rw [if_pos h0]
        exact fwdInt_pair lay X Y X' Y' f g (by omega) (by omega)

theorem fwdLast_pair :
    c_eval (fwdLast dim aB bB cB (n - 1)) (outerOf dim (fwdLab aB bB cB n L X Y f n n (n - 1))
        (fwdLab aB bB cB n L X' Y' g n n (n - 1))) =
      outerOf dim (fwdLab aB bB cB n L X Y f n n n) (fwdLab aB bB cB n L X' Y' g n n n) := by
  lay_facts lay
  unfold fwdLast
  rw [if_pos (show n - 1 ≠ 0 by omega), c_eval_useq,
    embedU_CCX_pair dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]
  exact congrArg₂ (outerOf dim) (last_lab f lay.sep lay.hn lay.hnL)
    (last_lab g lay.sep lay.hn lay.hnL)

/-- the forward sweep: every carry of the addend computed -/
theorem fwdCom_pair :
    c_eval (fwdCom dim aB bB cB n) (outerOf dim (fwdLab aB bB cB n L X Y f 1 1 0)
        (fwdLab aB bB cB n L X' Y' g 1 1 0)) =
      outerOf dim (fwdLab aB bB cB n L X Y f n n n) (fwdLab aB bB cB n L X' Y' g n n n) := by
  have hn := lay.hn
  rw [fwdCom, c_eval_useq, fwdSweep_pair lay X Y X' Y' f g (n - 1) (by omega),
    Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact fwdLast_pair lay X Y X' Y' f g

end Forward

/-! ## §4 The tail -/

section Tail

variable {dim aB bB cB r0 n L : Nat} (lay : Layout dim aB bB cB r0 n L) {X Y X' Y' : Nat}
  (hX : X < 2 ^ n) (hX' : X' < 2 ^ n) (f g : Nat → Bool)

include lay hX hX'

theorem tailCell_pair {p : Nat} (hp : n ≤ p) (hpL : p + 1 < L) :
    c_eval (tailCell dim bB cB p) (outerOf dim (fwdLab aB bB cB n L X Y f n p p)
        (fwdLab aB bB cB n L X' Y' g n p p)) =
      outerOf dim (fwdLab aB bB cB n L X Y f n (p + 1) (p + 1))
        (fwdLab aB bB cB n L X' Y' g n (p + 1) (p + 1)) := by
  lay_facts lay
  have hb : ∀ {Z : Nat}, Z < 2 ^ n → Z.testBit p = false := fun hZ ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ (Nat.pow_le_pow_right (by norm_num) hp))
  simp only [tailCell, c_eval_useq]
  rw [embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul,
    embedU_CCX_pair dim _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]
  exact congrArg₂ (outerOf dim) (tail_lab f lay.sep hp hpL lay.hn (hb hX))
    (tail_lab g lay.sep hp hpL lay.hn (hb hX'))

theorem tailSweep_pair : ∀ t, n + t + 1 ≤ L →
    c_eval (comAsc (fun k ↦ tailCell dim bB cB (n + k)) t)
        (outerOf dim (fwdLab aB bB cB n L X Y f n n n) (fwdLab aB bB cB n L X' Y' g n n n)) =
      outerOf dim (fwdLab aB bB cB n L X Y f n (n + t) (n + t))
        (fwdLab aB bB cB n L X' Y' g n (n + t) (n + t))
  | 0, _ => c_eval_skip _
  | t + 1, ht => by
      show c_eval (tailCell dim bB cB (n + t))
        (c_eval (comAsc (fun k ↦ tailCell dim bB cB (n + k)) t) _) = _
      rw [tailSweep_pair t (by omega)]
      exact tailCell_pair lay hX hX' f g (by omega) (by omega)

omit hX hX' in
theorem top_pair :
    c_eval (Com.embedU (BaseUCom.CNOT (cB + (L - 2)) (bB + (L - 1))) : BaseCom dim)
        (outerOf dim (fwdLab aB bB cB n L X Y f n (L - 1) (L - 1))
          (fwdLab aB bB cB n L X' Y' g n (L - 1) (L - 1))) =
      outerOf dim (fwdLab aB bB cB n L X Y f n L (L - 1))
        (fwdLab aB bB cB n L X' Y' g n L (L - 1)) := by
  lay_facts lay
  rw [embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]
  exact congrArg₂ (outerOf dim) (top_lab f lay.sep lay.hn lay.hnL)
    (top_lab g lay.sep lay.hn lay.hnL)

end Tail

#verify_clean relCZ_pair
#verify_clean relXCZX_pair
#verify_clean fwdCom_pair
#verify_clean tailSweep_pair

/-! ## §5 Records off the registers -/

/-- a wire off the three registers -/
def OffRegs (aB bB cB n L w : Nat) : Prop :=
  (w < aB ∨ aB + n ≤ w) ∧ (w < bB ∨ bB + L ≤ w) ∧ (w < cB ∨ cB + (L - 1) ≤ w)

theorem rec_off {dim aB bB cB r0 n L : Nat} (lay : Layout dim aB bB cB r0 n L) {k : Nat}
    (hk : k < L - 1) : r0 + k < dim ∧ OffRegs aB bB cB n L (r0 + k) := by
  lay_facts lay
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem regLab_offRegs {aB bB cB n L w : Nat} {f a b c : Nat → Bool}
    (h : OffRegs aB bB cB n L w) : regLab aB bB cB n L f a b c w = f w :=
  regLab_off h.1 h.2.1 h.2.2

theorem mem_recWires {r t w : Nat} (hw : w ∈ recWires r t) : ∃ k, k < t ∧ w = r + k := by
  simp only [recWires, List.mem_map, List.mem_range] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  exact ⟨k, hk, rfl⟩

theorem recWires_succ (r t : Nat) : recWires r (t + 1) = recWires r t ++ [r + t] := by
  simp [recWires, List.range_succ]

theorem recWires_append (r m k : Nat) :
    recWires r m ++ recWires (r + m) k = recWires r (m + k) := by
  simp only [recWires, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp]
  omega

/-! ## §6 The tail's releases -/

section TailRelease

variable {dim aB bB cB r0 n L : Nat} (lay : Layout dim aB bB cB r0 n L) {X Y X' Y' : Nat}
  (hX : X < 2 ^ n) (hX' : X' < 2 ^ n) (f g : Nat → Bool)
  (hfr : ∀ k, k < L - 1 → f (r0 + k) = false) (hgr : ∀ k, k < L - 1 → g (r0 + k) = false)

include lay

/-- after a tail release, the label with that carry cell clear -/
theorem tailPost_lab {j : Nat} (hjL : j + 1 < L) (h : Nat → Bool) (Z W : Nat) (v : Bool) :
    update (regLab aB bB cB n L h (sA Z W n) (sB Z W L) (update (sC Z W (j + 1)) j v)) (cB + j)
      false = fwdLab aB bB cB n L Z W h n L j := by
  rw [upd_c lay.sep (by omega), update_idem, sC_drop]
  rfl

theorem tailRel_xcov {k w : Nat} (hk : k + 1 + n ≤ L - 1) (hw : w < dim)
    (hwo : OffRegs aB bB cB n L w) (hwr : w ≠ r0 + k) : XCov dim w (tailRel dim bB cB L r0 k) := by
  lay_facts lay
  obtain ⟨-, hwb, hwc⟩ := hwo
  show XCov dim w (Com.useq (Com.embedU (BaseUCom.CNOT (cB + (L - 3 - k)) (cB + (L - 2 - k))))
    (relCell (czCom dim (cB + (L - 3 - k)) (bB + (L - 2 - k))) (cB + (L - 2 - k)) (r0 + k)))
  exact XCov_useq dim w _ _
    (XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega) (by omega))
    (XCov_relCell (XCov_czCom hw (by omega) (by omega) (by omega) (by omega) (by omega))
      (by omega) hwr)

include hX hX' hfr hgr

/-- a tail release: the carry of bit `j = L - 2 - k` into the fresh record `r0 + k` -/
theorem tailRel_pair {k : Nat} (hk : k + 1 + n ≤ L - 1) :
    c_eval (tailRel dim bB cB L r0 k) (outerOf dim (fwdLab aB bB cB n L X Y f n L (L - 1 - k))
        (fwdLab aB bB cB n L X' Y' g n L (L - 1 - k))) =
      (1 / 2 : ℂ) • mix dim [r0 + k] (outerOf dim
        (fwdLab aB bB cB n L X Y f n L (L - 1 - (k + 1)))
        (fwdLab aB bB cB n L X' Y' g n L (L - 1 - (k + 1)))) := by
  lay_facts lay
  obtain ⟨j, hj⟩ : ∃ j, L - 2 - k = j := ⟨_, rfl⟩
  have hb : ∀ {Z : Nat}, Z < 2 ^ n → Z.testBit j = false := fun hZ ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have ho := (rec_off lay (k := k) (by omega)).2
  show c_eval (Com.useq (Com.embedU (BaseUCom.CNOT (cB + (L - 3 - k)) (cB + (L - 2 - k))))
    (relCell (czCom dim (cB + (L - 3 - k)) (bB + (L - 2 - k))) (cB + (L - 2 - k)) (r0 + k))) _ = _
  rw [show L - 3 - k = j - 1 by omega, hj, show L - 1 - k = j + 1 by omega,
    show L - 1 - (k + 1) = j by omega, c_eval_useq,
    embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]
  change c_eval _ (outerOf dim (cxA (cB + (j - 1)) (cB + j) (fwdLab aB bB cB n L X Y f n L (j + 1)))
    (cxA (cB + (j - 1)) (cB + j) (fwdLab aB bB cB n L X' Y' g n L (j + 1)))) = _
  rw [tailPre_lab f lay.sep (by omega) (by omega), tailPre_lab g lay.sep (by omega) (by omega),
    relCZ_pair (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) _ _ ?fr ?gr ?fv ?gv,
    tailPost_lab lay (by omega), tailPost_lab lay (by omega)]
  case fr => rw [regLab_offRegs ho]; exact hfr k (by omega)
  case gr => rw [regLab_offRegs ho]; exact hgr k (by omega)
  case fv =>
    rw [regLab_c lay.sep (by omega), update_eq, regLab_c lay.sep (by omega),
      update_neq _ _ _ _ (by omega), regLab_b lay.sep (by omega), sC_lt (by omega : j - 1 < j + 1),
      Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact tail_release (by omega) (hb hX)
  case gv =>
    rw [regLab_c lay.sep (by omega), update_eq, regLab_c lay.sep (by omega),
      update_neq _ _ _ _ (by omega), regLab_b lay.sep (by omega), sC_lt (by omega : j - 1 < j + 1),
      Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact tail_release (by omega) (hb hX')

/-- the tail's releases: `t` carries into the fresh records `[r0, r0 + t)` -/
theorem tailRels_pair : ∀ t, t + n ≤ L - 1 →
    c_eval (comAsc (tailRel dim bB cB L r0) t) (outerOf dim (fwdLab aB bB cB n L X Y f n L (L - 1))
        (fwdLab aB bB cB n L X' Y' g n L (L - 1))) =
      (1 / 2 : ℂ) ^ t • mix dim (recWires r0 t) (outerOf dim
        (fwdLab aB bB cB n L X Y f n L (L - 1 - t)) (fwdLab aB bB cB n L X' Y' g n L (L - 1 - t)))
  | 0, _ => by
      rw [pow_zero, one_smul, Nat.sub_zero, show recWires r0 0 = [] from rfl, mix_nil]
      exact c_eval_skip _
  | t + 1, ht => by
      show c_eval (tailRel dim bB cB L r0 t) (c_eval (comAsc (tailRel dim bB cB L r0) t) _) = _
      rw [tailRels_pair t (by omega), c_eval_smul,
        cEval_mix dim _ (recWires r0 t) _ _ (fun w hw ↦ ?_)
          (tailRel_pair lay hX hX' f g hfr hgr (k := t) (by omega)),
        mix_smul, smul_smul, ← pow_succ, recWires_succ, mix_append]
      obtain ⟨k, hk, rfl⟩ := mem_recWires hw
      have ho := rec_off lay (k := k) (by omega)
      exact tailRel_xcov lay (by omega) ho.1 ho.2 (by omega)

end TailRelease

/-! ## §7 The cascade -/

section Cascade

variable {dim aB bB cB r0 n L : Nat} (lay : Layout dim aB bB cB r0 n L) (f g : Nat → Bool)

include lay

theorem cas_pair (a b c a' b' c' : Nat → Bool) : ∀ m, m ≤ n →
    c_eval (comAsc (fun i ↦ Com.embedU (BaseUCom.CNOT (aB + i) (bB + i)) : Nat → BaseCom dim) m)
        (outerOf dim (regLab aB bB cB n L f a b c) (regLab aB bB cB n L g a' b' c')) =
      outerOf dim (regLab aB bB cB n L f a (casB a b m) c) (regLab aB bB cB n L g a' (casB a' b' m) c')
  | 0, _ => by
      rw [casB_zero, casB_zero]
      exact c_eval_skip _
  | m + 1, hm => by
      lay_facts lay
      show c_eval (Com.embedU (BaseUCom.CNOT (aB + m) (bB + m)))
        (c_eval (comAsc (fun i ↦ Com.embedU (BaseUCom.CNOT (aB + i) (bB + i)) : Nat → BaseCom dim) m)
          _) = _
      rw [cas_pair a b c a' b' c' m (by omega),
        embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]
      exact congrArg₂ (outerOf dim) (cas_lab f lay.sep (by omega) lay.hnL a b c)
        (cas_lab g lay.sep (by omega) lay.hnL a' b' c')

theorem cas_xcov {w : Nat} (hw : w < dim) (hwo : OffRegs aB bB cB n L w) :
    XCov dim w (casCom dim aB bB n) := by
  lay_facts lay
  obtain ⟨hwa, hwb, -⟩ := hwo
  exact XCov_comAsc _ n (fun i hi ↦
    XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega) (by omega))

end Cascade

/-! ## §8 The reverse sweep -/

section Reverse

variable {dim aB bB cB r0 n L : Nat} (lay : Layout dim aB bB cB r0 n L) {X Y X' Y' : Nat}
  (f g : Nat → Bool)

include lay

theorem revRelease_xcov {i r w : Nat} (hi : i < n) (hw : w < dim)
    (hwo : OffRegs aB bB cB n L w) (hwr : w ≠ r) : XCov dim w (revRelease dim aB bB cB i r) := by
  lay_facts lay
  obtain ⟨hwa, hwb, hwc⟩ := hwo
  exact XCov_useq dim w _ _ (XCov_H dim w _ (by omega)) (XCov_useq dim w _ _
    (XCov_writeCell (by omega) hwr) (XCov_meas dim w r _ _ hwr (XCov_useq dim w _ _
      (XCov_X dim w _ (by omega)) (XCov_useq dim w _ _
        (XCov_czCom hw (by omega) (by omega) (by omega) (by omega) (by omega))
        (XCov_useq dim w _ _ (XCov_X dim w _ (by omega)) (XCov_X dim w _ (by omega)))))
      (XCov_skip dim w)))

theorem revInt_xcov {i r w : Nat} (hi1 : 1 ≤ i) (hi : i + 1 < n) (hw : w < dim)
    (hwo : OffRegs aB bB cB n L w) (hwr : w ≠ r) : XCov dim w (revInt dim aB bB cB i r) := by
  have h := revRelease_xcov lay (by omega : i < n) hw hwo hwr
  lay_facts lay
  obtain ⟨hwa, hwb, hwc⟩ := hwo
  unfold revInt
  refine XCov_useq dim w _ _ ?_ (XCov_useq dim w _ _ ?_ (XCov_useq dim w _ _ ?_ h)) <;>
    exact XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega) (by omega)

theorem revFirst_xcov {r w : Nat} (hw : w < dim) (hwo : OffRegs aB bB cB n L w)
    (hwr : w ≠ r) : XCov dim w (revFirst dim aB bB cB r) := by
  have h := revRelease_xcov lay (i := 0) (by have := lay.hn; omega) hw hwo hwr
  lay_facts lay
  obtain ⟨hwa, hwb, hwc⟩ := hwo
  exact XCov_useq dim w _ _ (XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega)
    (by omega)) (XCov_useq dim w _ _ (XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega)
      (by omega) (by omega)) h)

theorem revLast_xcov {r w : Nat} (hw : w < dim) (hwo : OffRegs aB bB cB n L w)
    (hwr : w ≠ r) : XCov dim w (revLast dim aB bB cB (n - 1) r) := by
  have h := revRelease_xcov lay (i := n - 1) (by have := lay.hn; omega) hw hwo hwr
  lay_facts lay
  obtain ⟨hwa, hwb, hwc⟩ := hwo
  unfold revLast
  rw [if_pos (by omega)]
  exact XCov_useq dim w _ _ (XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega)
    (by omega)) h

/-- the reverse sweep with records `[r, r + n)` avoids every other wire off the registers -/
theorem revCom_xcov {r w : Nat} (hw : w < dim) (hwo : OffRegs aB bB cB n L w)
    (hwr : ∀ k, k < n → w ≠ r + k) : XCov dim w (revCom dim aB bB cB n r) := by
  have hn := lay.hn
  exact XCov_useq dim w _ _ (revLast_xcov lay hw hwo (by simpa using hwr 0 (by omega)))
    (XCov_useq dim w _ _ (XCov_comAsc _ _ (fun k hk ↦ revInt_xcov lay (by omega) (by omega) hw hwo
      (by have := hwr (1 + k) (by omega); omega)))
      (revFirst_xcov lay hw hwo (by have := hwr (n - 1) (by omega); omega)))

/-- a reverse release, on a label whose carry cell `i` holds `κ (i + 1) ⊕ κ i` -/
theorem revRel_pair {i r : Nat} (hi : i + 1 ≤ n) (hr : r < dim) (hro : OffRegs aB bB cB n L r)
    (hfr : f r = false) (hgr : g r = false) :
    c_eval (revRelease dim aB bB cB i r) (outerOf dim
      (regLab aB bB cB n L f (sA X Y (i + 1)) (uB X Y (i + 1))
        (update (sC X Y (i + 1)) i (xor (carryAtB X Y (i + 1)) (carryAtB X Y i))))
      (regLab aB bB cB n L g (sA X' Y' (i + 1)) (uB X' Y' (i + 1))
        (update (sC X' Y' (i + 1)) i (xor (carryAtB X' Y' (i + 1)) (carryAtB X' Y' i))))) =
      (1 / 2 : ℂ) • mix dim [r] (outerOf dim (revLab aB bB cB n L X Y f (i + 1) i)
        (revLab aB bB cB n L X' Y' g (i + 1) i)) := by
  lay_facts lay
  obtain ⟨hra, hrb, hrc⟩ := hro
  rw [revRelease_eq, relXCZX_pair (by omega) (by omega) (by omega) hr (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) _ _ ?fr ?gr ?fv ?gv,
    upd_c lay.sep (by omega), update_idem, sC_drop, upd_c lay.sep (by omega), update_idem, sC_drop]
  · rfl
  case fr => rw [regLab_off hra hrb hrc]; exact hfr
  case gr => rw [regLab_off hra hrb hrc]; exact hgr
  case fv =>
    rw [regLab_c lay.sep (by omega), update_eq, regLab_a (by omega), regLab_b lay.sep (by omega)]
    exact rev_release (Nat.lt_succ_self i)
  case gv =>
    rw [regLab_c lay.sep (by omega), update_eq, regLab_a (by omega), regLab_b lay.sep (by omega)]
    exact rev_release (Nat.lt_succ_self i)

theorem revLast_pair {r : Nat} (hr : r < dim) (hro : OffRegs aB bB cB n L r) (hfr : f r = false)
    (hgr : g r = false) :
    c_eval (revLast dim aB bB cB (n - 1) r) (outerOf dim (revLab aB bB cB n L X Y f n n)
        (revLab aB bB cB n L X' Y' g n n)) =
      (1 / 2 : ℂ) • mix dim [r] (outerOf dim (revLab aB bB cB n L X Y f n (n - 1))
        (revLab aB bB cB n L X' Y' g n (n - 1))) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by have := lay.hn; omega⟩
  simp only [Nat.add_sub_cancel]
  lay_facts lay
  unfold revLast
  rw [if_pos (by omega), c_eval_useq, embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega),
    one_smul]
  change c_eval _ (outerOf dim (cxA (cB + (i - 1)) (cB + i) (revLab aB bB cB (i + 1) L X Y f (i + 1)
    (i + 1))) (cxA (cB + (i - 1)) (cB + i) (revLab aB bB cB (i + 1) L X' Y' g (i + 1) (i + 1)))) = _
  rw [revLastPre_lab f lay.sep (by omega) (by omega), revLastPre_lab g lay.sep (by omega) (by omega)]
  exact revRel_pair lay f g le_rfl hr hro hfr hgr

theorem revInt_pair {i r : Nat} (hi : 1 ≤ i) (hin : i + 2 ≤ n) (hr : r < dim)
    (hro : OffRegs aB bB cB n L r) (hfr : f r = false) (hgr : g r = false) :
    c_eval (revInt dim aB bB cB i r) (outerOf dim (revLab aB bB cB n L X Y f (i + 1 + 1) (i + 1))
        (revLab aB bB cB n L X' Y' g (i + 1 + 1) (i + 1))) =
      (1 / 2 : ℂ) • mix dim [r] (outerOf dim (revLab aB bB cB n L X Y f (i + 1) i)
        (revLab aB bB cB n L X' Y' g (i + 1) i)) := by
  lay_facts lay
  simp only [revInt, c_eval_useq]
  rw [embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul,
    embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul,
    embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]
  change c_eval _ (outerOf dim (cxA (cB + (i - 1)) (cB + i) (cxA (cB + i) (aB + (i + 1))
    (cxA (cB + i) (bB + (i + 1)) (revLab aB bB cB n L X Y f (i + 1 + 1) (i + 1)))))
    (cxA (cB + (i - 1)) (cB + i) (cxA (cB + i) (aB + (i + 1))
      (cxA (cB + i) (bB + (i + 1)) (revLab aB bB cB n L X' Y' g (i + 1 + 1) (i + 1)))))) = _
  rw [revIntPre_lab f lay.sep hi hin lay.hnL, revIntPre_lab g lay.sep hi hin lay.hnL]
  exact revRel_pair lay f g (by omega) hr hro hfr hgr

theorem revFirst_pair {r : Nat} (hr : r < dim) (hro : OffRegs aB bB cB n L r) (hfr : f r = false)
    (hgr : g r = false) :
    c_eval (revFirst dim aB bB cB r) (outerOf dim (revLab aB bB cB n L X Y f (1 + 1) 1)
        (revLab aB bB cB n L X' Y' g (1 + 1) 1)) =
      (1 / 2 : ℂ) • mix dim [r] (outerOf dim (revLab aB bB cB n L X Y f 1 0)
        (revLab aB bB cB n L X' Y' g 1 0)) := by
  lay_facts lay
  simp only [revFirst, c_eval_useq]
  rw [embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul,
    embedU_CNOT_pair dim _ _ (by omega) (by omega) (by omega), one_smul]
  change c_eval _ (outerOf dim (cxA cB (aB + 1) (cxA cB (bB + 1)
    (revLab aB bB cB n L X Y f (1 + 1) 1))) (cxA cB (aB + 1) (cxA cB (bB + 1)
      (revLab aB bB cB n L X' Y' g (1 + 1) 1)))) = _
  have hc : ∀ Z W : Nat, sC Z W 1 =
      update (sC Z W 1) 0 (xor (carryAtB Z W 1) (carryAtB Z W 0)) := fun Z W ↦ by
    rw [FormalRV.QParamSpec.BasisCarryTree.carryAtB_zero, Bool.xor_false,
      ← sC_lt Nat.zero_lt_one, update_self]
  rw [revFirstPre_lab f lay.sep lay.hn lay.hnL, revFirstPre_lab g lay.sep lay.hn lay.hnL]
  unfold revLab
  rw [hc X Y, hc X' Y']
  exact revRel_pair lay f g (i := 0) (by omega) hr hro hfr hgr

end Reverse

#verify_clean tailRels_pair
#verify_clean cas_pair
#verify_clean revLast_pair
#verify_clean revInt_pair
#verify_clean revFirst_pair

/-! ## §10 The adder on any labels -/

section Words

variable (aB bB cB n L : Nat)

/-- the addend and the target a label holds, as words -/
abbrev addendOf (F : Nat → Bool) : Nat := FormalRV.QParamSpec.BasisRail.bitWord (fun i ↦ F (aB + i)) n
abbrev targetOf (F : Nat → Bool) : Nat := FormalRV.QParamSpec.BasisRail.bitWord (fun j ↦ F (bB + j)) L

/-- the adder's output on a label: the target the sum's low `L` bits, the carries clear -/
def addOut (F : Nat → Bool) : Nat → Bool :=
  regLab aB bB cB n L F (fun i ↦ F (aB + i)) (addendOf aB n F + targetOf bB L F).testBit
    (fun _ ↦ false)

variable {aB bB cB n L} in
/-- off the target, the adder's output is its input, when the carries were clear -/
theorem addOut_off (hs : Sep aB bB cB n L) {F : Nat → Bool}
    (hc : ∀ j, j < L - 1 → F (cB + j) = false) {w : Nat} (hw : w < bB ∨ bB + L ≤ w) :
    addOut aB bB cB n L F w = F w := by
  have := hs.ab; have := hs.ac; have := hs.bc
  unfold addOut regLab
  split_ifs with h1 h2 h3
  · show F (aB + (w - aB)) = F w
    congr 1; omega
  · omega
  · have := hc (w - cB) (by omega)
    rw [show cB + (w - cB) = w by omega] at this
    exact this.symm
  · rfl

end Words

/-! ## §9 The reverse sweep, and the whole adder -/

section Whole

variable {dim aB bB cB r0 n L : Nat} (lay : Layout dim aB bB cB r0 n L) {X Y X' Y' : Nat}
  (f g : Nat → Bool)

include lay

/-- the interior reverse cells: `t` carries into the records `[r + 1, r + 1 + t)` -/
theorem revInts_pair {r : Nat} (hR : ∀ k, k < n → r + k < dim ∧ OffRegs aB bB cB n L (r + k) ∧
      f (r + k) = false ∧ g (r + k) = false) : ∀ t, t + 2 ≤ n →
    c_eval (comAsc (fun k ↦ revInt dim aB bB cB (n - 2 - k) (r + 1 + k)) t)
        (outerOf dim (revLab aB bB cB n L X Y f n (n - 1)) (revLab aB bB cB n L X' Y' g n (n - 1))) =
      (1 / 2 : ℂ) ^ t • mix dim (recWires (r + 1) t) (outerOf dim
        (revLab aB bB cB n L X Y f (n - t) (n - 1 - t))
        (revLab aB bB cB n L X' Y' g (n - t) (n - 1 - t)))
  | 0, _ => by
      rw [pow_zero, one_smul, show recWires (r + 1) 0 = [] from rfl, mix_nil, Nat.sub_zero,
        Nat.sub_zero]
      exact c_eval_skip _
  | t + 1, ht => by
      show c_eval (revInt dim aB bB cB (n - 2 - t) (r + 1 + t))
        (c_eval (comAsc (fun k ↦ revInt dim aB bB cB (n - 2 - k) (r + 1 + k)) t) _) = _
      obtain ⟨i, hi⟩ : ∃ i, n - 2 - t = i := ⟨_, rfl⟩
      obtain ⟨hrd, hro, hfr, hgr⟩ := hR (1 + t) (by omega)
      rw [show r + (1 + t) = r + 1 + t by omega] at hrd hro hfr hgr
      rw [revInts_pair hR t (by omega), c_eval_smul, hi, show n - t = i + 1 + 1 by omega,
        show n - 1 - t = i + 1 by omega, show n - (t + 1) = i + 1 by omega,
        show n - 1 - (t + 1) = i by omega,
        cEval_mix dim _ (recWires (r + 1) t) _ _ (fun w hw ↦ ?_)
          (revInt_pair lay f g (by omega) (by omega) hrd hro hfr hgr),
        mix_smul, smul_smul, ← pow_succ, recWires_succ, mix_append]
      obtain ⟨k, hk, rfl⟩ := mem_recWires hw
      obtain ⟨hwd, hwo, -, -⟩ := hR (1 + k) (by omega)
      rw [show r + (1 + k) = r + 1 + k by omega] at hwd hwo
      exact revInt_xcov lay (by omega) (by omega) hwd hwo (by omega)

/-- the reverse sweep: `n` carries into the records `[r, r + n)`, the addend restored and the
sum written -/
theorem revCom_pair {r : Nat} (hR : ∀ k, k < n → r + k < dim ∧ OffRegs aB bB cB n L (r + k) ∧
      f (r + k) = false ∧ g (r + k) = false) :
    c_eval (revCom dim aB bB cB n r) (outerOf dim (revLab aB bB cB n L X Y f n n)
        (revLab aB bB cB n L X' Y' g n n)) =
      (1 / 2 : ℂ) ^ n • mix dim (recWires r n) (outerOf dim (revLab aB bB cB n L X Y f 1 0)
        (revLab aB bB cB n L X' Y' g 1 0)) := by
  have hn := lay.hn
  obtain ⟨hr0d, hr0o, hfr0, hgr0⟩ := hR 0 (by omega)
  obtain ⟨hrLd, hrLo, hfrL, hgrL⟩ := hR (n - 1) (by omega)
  rw [Nat.add_zero] at hr0d hr0o hfr0 hgr0
  rw [show r + (n - 1) = r + n - 1 by omega] at hrLd hrLo hfrL hgrL
  have hl : ([r] ++ recWires (r + 1) (n - 2)) ++ [r + n - 1] = recWires r n := by
    have e2 : recWires r n = recWires r 1 ++ recWires (r + 1) (n - 2 + 1) := by
      rw [recWires_append]
      congr 1
      omega
    rw [show r + n - 1 = r + 1 + (n - 2) by omega, List.append_assoc, ← recWires_succ, e2]
    rfl
  rw [revCom, c_eval_useq, c_eval_useq, revLast_pair lay f g hr0d hr0o hfr0 hgr0, c_eval_smul,
    cEval_mix dim _ [r] _ _ (fun w hw ↦ ?_) (revInts_pair lay f g hR (n - 2) (by omega)),
    show n - (n - 2) = 1 + 1 by omega, show n - 1 - (n - 2) = 1 by omega, mix_smul, smul_smul,
    c_eval_smul, ← mix_append,
    cEval_mix dim _ ([r] ++ recWires (r + 1) (n - 2)) _ _ (fun w hw ↦ ?_)
      (revFirst_pair lay f g hrLd hrLo hfrL hgrL),
    mix_smul, smul_smul, ← mix_append, hl, ← pow_succ', ← pow_succ,
    show n - 2 + 1 + 1 = n by omega]
  · rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton] at hw
      subst hw
      exact revFirst_xcov lay hr0d hr0o (by omega)
    · obtain ⟨k, hk, rfl⟩ := mem_recWires hw
      obtain ⟨hwd, hwo, -, -⟩ := hR (1 + k) (by omega)
      rw [show r + (1 + k) = r + 1 + k by omega] at hwd hwo
      exact revFirst_xcov lay hwd hwo (by omega)
  · rw [List.mem_singleton] at hw
    subst hw
    exact XCov_comAsc _ _ (fun k hk ↦ revInt_xcov lay (by omega) (by omega) hr0d hr0o (by omega))

/-- **The measured adder with its carry tail on a pair of labels**: with clear carries and
clear records `[r0, r0 + L - 1)`, an `n`-bit addend `X` and a target `Y`, the target becomes the
sum's low `L` bits, the addend stays, the carries are clear, and the `L - 1` records are a uniform
mixture.  Nothing else of either label moves. -/
theorem adder_pair (hX : X < 2 ^ n) (hX' : X' < 2 ^ n)
    (hfr : ∀ k, k < L - 1 → f (r0 + k) = false) (hgr : ∀ k, k < L - 1 → g (r0 + k) = false) :
    c_eval (adderCom dim aB bB cB n L r0) (outerOf dim
        (regLab aB bB cB n L f X.testBit Y.testBit (fun _ ↦ false))
        (regLab aB bB cB n L g X'.testBit Y'.testBit (fun _ ↦ false))) =
      (1 / 2 : ℂ) ^ (L - 1) • mix dim (recWires r0 (L - 1)) (outerOf dim
        (regLab aB bB cB n L f X.testBit (X + Y).testBit (fun _ ↦ false))
        (regLab aB bB cB n L g X'.testBit (X' + Y').testBit (fun _ ↦ false))) := by
  lay_facts lay
  have hb : ∀ {Z : Nat}, Z < 2 ^ n → ∀ i, n ≤ i → Z.testBit i = false := fun hZ i hi ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hZ (Nat.pow_le_pow_right (by norm_num) hi))
  have hin : ∀ (h : Nat → Bool) (Z W : Nat), regLab aB bB cB n L h Z.testBit W.testBit
      (fun _ ↦ false) = fwdLab aB bB cB n L Z W h 1 1 0 := by
    intro h Z W
    unfold fwdLab
    rw [sA_one, sB_one, sA_zero, sB_zero, sC_zero]
  have hout : ∀ (h : Nat → Bool) (Z W : Nat), revLab aB bB cB n L Z W h 1 0 =
      regLab aB bB cB n L h Z.testBit (Z + W).testBit (fun _ ↦ false) := by
    intro h Z W
    unfold revLab
    rw [sA_one, uB_one, sA_zero, uB_zero, sC_zero]
  have hR : ∀ k, k < n → r0 + (L - 1 - n) + k < dim ∧
      OffRegs aB bB cB n L (r0 + (L - 1 - n) + k) ∧ f (r0 + (L - 1 - n) + k) = false ∧
      g (r0 + (L - 1 - n) + k) = false := fun k hk ↦ by
    rw [Nat.add_assoc]
    have ho := rec_off lay (k := L - 1 - n + k) (by omega)
    exact ⟨ho.1, ho.2, hfr _ (by omega), hgr _ (by omega)⟩
  rw [hin, hin, ← hout, ← hout]
  simp only [adderCom, tailCom, casCom, c_eval_useq]
  rw [fwdCom_pair lay X Y X' Y' f g, tailSweep_pair lay hX hX' f g (L - 1 - n) (by omega),
    show n + (L - 1 - n) = L - 1 by omega, top_pair lay f g,
    tailRels_pair lay hX hX' f g hfr hgr (L - 1 - n) (by omega),
    show L - 1 - (L - 1 - n) = n by omega, c_eval_smul]
  unfold fwdLab
  rw [cEval_mix dim _ (recWires r0 (L - 1 - n)) _ _ (fun w hw ↦ ?_)
      (cas_pair lay f g _ _ _ _ _ _ n le_rfl),
    casEnd_lab f (hb hX), casEnd_lab g (hb hX'), c_eval_smul,
    show r0 + L - n - 1 = r0 + (L - 1 - n) by omega,
    cEval_mix dim _ (recWires r0 (L - 1 - n)) _ _ (fun w hw ↦ ?_) (revCom_pair lay f g hR),
    mix_smul, smul_smul, ← pow_add, ← mix_append, recWires_append,
    show L - 1 - n + n = L - 1 by omega]
  · obtain ⟨k, hk, rfl⟩ := mem_recWires hw
    have ho := rec_off lay (k := k) (by omega)
    exact revCom_xcov lay (r := r0 + (L - 1 - n)) ho.1 ho.2 (fun k' hk' ↦ by omega)
  · obtain ⟨k, hk, rfl⟩ := mem_recWires hw
    have ho := rec_off lay (k := k) (by omega)
    exact cas_xcov lay ho.1 ho.2


/-- the adder does not see an `X` on a wire off its registers and its records -/
theorem adder_xcov {w : Nat} (hw : w < dim) (hwo : OffRegs aB bB cB n L w)
    (hwr : ∀ k, k < L - 1 → w ≠ r0 + k) : XCov dim w (adderCom dim aB bB cB n L r0) := by
  have hs := lay.sep
  lay_facts lay
  obtain ⟨hwa, hwb, hwc⟩ := hwo
  have hcell : ∀ k, k < n - 1 → XCov dim w (fwdCell dim aB bB cB k) := fun k hk ↦ by
    unfold fwdCell
    split
    · exact XCov_useq dim w _ _ (XCov_CCX dim w _ _ _ hw (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (XCov_useq dim w _ _ (XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega)
          (by omega)) (XCov_useq dim w _ _ (XCov_CNOT dim w _ _ hw (by omega) (by omega)
            (by omega) (by omega) (by omega)) (XCov_CNOT dim w _ _ hw (by omega) (by omega)
              (by omega) (by omega) (by omega))))
    · exact XCov_useq dim w _ _ (XCov_CCX dim w _ _ _ hw (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (XCov_useq dim w _ _ (XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega)
          (by omega)) (XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega)
            (by omega)))
  have hfwd : XCov dim w (fwdCom dim aB bB cB n) := by
    refine XCov_useq dim w _ _ (XCov_comAsc _ _ hcell) ?_
    unfold fwdLast
    rw [if_pos (by omega)]
    exact XCov_useq dim w _ _ (XCov_CCX dim w _ _ _ hw (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega) (by omega))
  have htail : XCov dim w (tailCom dim bB cB n L r0) := by
    refine XCov_useq dim w _ _ (XCov_comAsc _ _ (fun k hk ↦ ?_)) (XCov_useq dim w _ _
      (XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega) (by omega))
      (XCov_comAsc _ _ (fun k hk ↦ tailRel_xcov lay (by omega) hw ⟨hwa, hwb, hwc⟩
        (hwr k (by omega)))))
    exact XCov_useq dim w _ _ (XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega)
      (by omega)) (XCov_useq dim w _ _ (XCov_CCX dim w _ _ _ hw (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (XCov_CNOT dim w _ _ hw (by omega) (by omega) (by omega) (by omega) (by omega)))
  exact XCov_useq dim w _ _ hfwd (XCov_useq dim w _ _ htail (XCov_useq dim w _ _
    (cas_xcov lay hw ⟨hwa, hwb, hwc⟩) (revCom_xcov lay hw ⟨hwa, hwb, hwc⟩
      (fun k hk ↦ by have := hwr (L - 1 - n + k) (by omega); omega))))

omit lay in
theorem recWires_length (r t : Nat) : (recWires r t).length = t := by
  simp [recWires]

omit lay in
theorem regLab_words (F : Nat → Bool) (hc : ∀ j, j < L - 1 → F (cB + j) = false) :
    regLab aB bB cB n L F (addendOf aB n F).testBit (targetOf bB L F).testBit (fun _ ↦ false) = F := by
  conv_rhs => rw [← regLab_self (aB := aB) (bB := bB) (cB := cB) (n := n) (L := L) F]
  exact regLab_congr (fun i hi ↦ FormalRV.QParamSpec.BasisRail.testBit_bitWord _ n i hi)
    (fun j hj ↦ FormalRV.QParamSpec.BasisRail.testBit_bitWord _ L j hj) (fun j hj ↦ (hc j hj).symm)

/-- **the measured adder on any pair of labels** with clear carries and records -/
theorem adder_label_pair (hfc : ∀ j, j < L - 1 → f (cB + j) = false)
    (hgc : ∀ j, j < L - 1 → g (cB + j) = false)
    (hfr : ∀ k, k < L - 1 → f (r0 + k) = false) (hgr : ∀ k, k < L - 1 → g (r0 + k) = false) :
    c_eval (adderCom dim aB bB cB n L r0) (outerOf dim f g) =
      (1 / 2 : ℂ) ^ (L - 1) • mix dim (recWires r0 (L - 1))
        (outerOf dim (addOut aB bB cB n L f) (addOut aB bB cB n L g)) := by
  have hX := FormalRV.QParamSpec.BasisRail.bitWord_lt (fun i ↦ f (aB + i)) n
  have hX' := FormalRV.QParamSpec.BasisRail.bitWord_lt (fun i ↦ g (aB + i)) n
  have ef := regLab_words (aB := aB) (bB := bB) (cB := cB) (n := n) (L := L) f hfc
  have eg := regLab_words (aB := aB) (bB := bB) (cB := cB) (n := n) (L := L) g hgc
  rw [show outerOf dim f g = outerOf dim
      (regLab aB bB cB n L f (addendOf aB n f).testBit (targetOf bB L f).testBit (fun _ ↦ false))
      (regLab aB bB cB n L g (addendOf aB n g).testBit (targetOf bB L g).testBit (fun _ ↦ false))
    by rw [ef, eg], adder_pair lay f g hX hX' hfr hgr]
  unfold addOut
  congr 2
  exact congrArg₂ (outerOf dim)
    (regLab_congr (fun i hi ↦ FormalRV.QParamSpec.BasisRail.testBit_bitWord _ n i hi)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
    (regLab_congr (fun i hi ↦ FormalRV.QParamSpec.BasisRail.testBit_bitWord _ n i hi)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

/-- the measured adder as a measuring relabelling -/
theorem adder_mix :
    FormalRV.QParamSpec.Hoare.MixAct (adderCom dim aB bB cB n L r0)
      (fun F ↦ (∀ j, j < L - 1 → F (cB + j) = false) ∧ ∀ k, k < L - 1 → F (r0 + k) = false)
      (recWires r0 (L - 1)) (addOut aB bB cB n L) := by
  intro F G hF hG
  rw [adder_label_pair lay F G hF.1 hG.1 hF.2 hG.2, recWires_length]

end Whole

#verify_clean revCom_pair
#verify_clean adder_pair
#verify_clean adder_label_pair
#verify_clean adder_xcov
#verify_clean adder_mix

end FormalRV.Audit.Shared.MeasAdder
