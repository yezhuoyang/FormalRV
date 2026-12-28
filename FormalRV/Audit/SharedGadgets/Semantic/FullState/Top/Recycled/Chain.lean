import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Recycled.Word
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Lower
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Reference
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.HoldCtrl
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.TopRwPrefix

/-!
# The window loop and the prefix, lowered

The lowered loop (`zLoopCom`) is the shared recycled-window loop (`loopCom_eq`,
`Semiclassical.qpeLoop`): window `k` has width `qpeW wE nE k = min(wE, nE − k·wE)` and reads
from position `k·wE` (`Semiclassical.qpeRead`).  The prefix (the two runway preparations and the
control flip) leaves the branch family before any window (`prefix_state`), and with the window
loop the final branch family (`zh_chain`), for any preparations, Hadamards and multiplications
with the rows' actions.
-/

set_option autoImplicit false

namespace FormalRV.Audit.SharedGadgets.Driver

open FormalRV.Audit.Shared FormalRV.Audit.SharedGadgets
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam.GateLang
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParam.Ex1 (hBandCom)
open FormalRV.Audit.Shared.Runway (ixSet)
open FormalRV.Audit.SharedGadgets.Runway (mrPreN)
open FormalRV.Audit.Shared.FullState (hadS)
open FormalRV.Audit.Shared.WordContract (word setRegN PairAction MargAction mem_gapRest gapWires)
open FormalRV.Audit.Shared.Semiclassical (qpeW qpeRead qpeLoop qpePhi qpeRegs semiAmp)
open Matrix
open scoped ComplexOrder

/-! ## The loop, evaluated -/

/-- The variables of stage `i` of window `k`. -/
theorem stage_var (env0 : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name) (k i : Nat)
    (s : String) (hs : s ≠ "dim") (hm : s ≠ "m") (hi : s ≠ "i") :
    (GExpr.var s).eval (("i", i) :: winEnv env0 k) aenv = v s := by
  have hb : ("i" == s) = false := by simpa using Ne.symm hi
  have h1 : (GExpr.var s).eval (("i", i) :: winEnv env0 k) aenv =
      (GExpr.var s).eval (winEnv env0 k) aenv := by
    simp only [Symbolic.NExpr.eval, FormalRV.Core.Symbolic.ScalarEnv.get_varEnv, List.find?, hb]
  rw [h1, win_var env0 aenv v k hargs s hs hm]

theorem width_eval (env0 : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name) (k : Nat) :
    zWidth.eval (winEnv env0 k) aenv = qpeW (v "wExp") (v "nA" + v "ehL") k := by
  have e := fun s hs hm ↦ win_var env0 aenv v k hargs s hs hm
  have hk : (GExpr.var "m").eval (winEnv env0 k) aenv = k := by
    simp [winEnv, FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.ScalarEnv.get_varEnv]
  simp only [zWidth, FormalRV.Core.Symbolic.NExpr.eval] at hk e ⊢
  simp only [hk, e "wExp" (by decide) (by decide), e "nA" (by decide) (by decide),
    e "ehL" (by decide) (by decide)]
  rfl

/-- **Window `k`'s readout, evaluated.** -/
theorem winCells_eq (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name) (c0 k : Nat) :
    zWinCells dim aenv env0 c0 k = qpeRead dim (v "expWire") (c0 + v "readBase") (v "nA")
      (k * v "wExp") (qpeW (v "wExp") (v "nA" + v "ehL") k) := by
  have e := fun i s hs hm hi ↦ stage_var env0 aenv v hargs k i s hs hm hi
  unfold zWinCells
  refine FormalRV.Audit.Shared.Semiclassical.rdRead_qpe dim aenv (winEnv env0 k) c0 zStart zWidth
    (width_eval env0 aenv v hargs k) (fun i ↦ e i "expWire" (by decide) (by decide) (by decide))
    (fun i ↦ e i "readBase" (by decide) (by decide) (by decide))
    (fun i ↦ e i "nA" (by decide) (by decide) (by decide)) (fun i ↦ ?_)
  have h2 := e i "wExp" (by decide) (by decide) (by decide)
  have h3 : (GExpr.var "m").eval (("i", i) :: winEnv env0 k) aenv = k := by
    simp [winEnv, FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.ScalarEnv.get_varEnv]
  simp only [zStart, FormalRV.Core.Symbolic.NExpr.eval] at h2 h3 ⊢
  rw [h2, h3]

/-- **The lowered loop is the evaluated loop.** -/
theorem loopCom_eq (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name) (nM c0 : Nat)
    (Mf : Nat → BaseCom dim) :
    zLoopCom dim nM (v "expWire") aenv env0 c0 Mf =
      qpeLoop dim (v "expWire") (c0 + v "readBase") (v "nA") (v "wExp") (v "nA" + v "ehL") Mf
      nM := by
  unfold zLoopCom qpeLoop
  congr 1
  funext acc k
  rw [width_eval env0 aenv v hargs k, winCells_eq dim aenv env0 v hargs c0 k]

/-! ## The prefix -/

section Prefix

open FormalRV.Audit.SharedGadgets.Runway (rwU4 rwV4 rw_prefix prZ0N prOut)
open FormalRV.Audit.Shared.Runway (rtwN rtw_bit cosetEnc cosetEnc_lt rsStateN physT)
open FormalRV.Audit.Shared.FullState (topB4)
open FormalRV.Audit.Shared.WordContract (testBit_setRegN)
open FormalRV.QParamSpec.BasisRail (gateCom)

/-- The prepared word, its exponent band empty, is the driver's word before any window. -/
theorem prefix_word {G cm P N pb wb xw wE ctrl R0 nE : Nat} (T : Nat → Nat) (wM nW tSize : Nat)
    (hpw : pb + P * (G + cm) ≤ wb) (hwx : wb + P * (G + cm) ≤ xw) (hxc : xw + wE ≤ ctrl)
    (hcR : ctrl < R0) (x : (Nat × Nat) × Nat) (hx : x.2 = 0) :
    rwU4 G cm P N pb wb xw 0 ctrl x = zhWord pb wb xw wE ctrl (P * (G + cm)) R0 nE
      (qpeRegs T P G (G + cm) cm N wE wM nW tSize 0 x) 0 0 := by
  have hr := FormalRV.Audit.Shared.Semiclassical.qpeRegs_zero T P G (G + cm) cm N wE wM nW tSize
    rfl x
  rw [hr]
  apply Nat.eq_of_testBit_eq
  intro q
  rw [rwU4, rtw_bit, zhWord_bit, hx]
  simp only [Nat.zero_testBit]
  split_ifs <;> first | rfl | omega | (simp; omega)

/-- **The prefix**: the two runway preparations and the control flip leave the branch family
before any window, one branch with no read bit. -/
theorem prefix_state {dim bits cm N G pb wb ob add xw wE ctrl R0 nE : Nat} (T : Nat → Nat)
    (wM nW tSize nA : Nat)
    (hpw : pb + (bits + G - 1) / G * (G + cm) ≤ wb)
    (hwa : wb + (bits + G - 1) / G * (G + cm) ≤ ob) (hacc : ob + bits + cm ≤ add)
    (hwx : wb + (bits + G - 1) / G * (G + cm) ≤ xw) (hxc : xw + wE ≤ ctrl) (hcR : ctrl < R0)
    (hcd : ctrl < dim) (hfitPL : bits + cm ≤ (bits + G - 1) / G * (G + cm)) (C1 C2 : BaseCom dim)
    (p1 : PairAction C1 (fun z ↦ prZ0N bits cm G pb ob add z) (prOut dim bits cm G N 1 pb ob add))
    (p2 : PairAction C2 (fun z ↦ prZ0N bits cm G wb ob add z) (prOut dim bits cm G N 0 wb ob add)) :
    c_eval (Com.embedU (BaseUCom.X ctrl)) (c_eval C2 (c_eval C1 (word dim 0 * (word dim 0)ᴴ))) =
      qpePhi dim (2 ^ ctrl) pb wb ((bits + G - 1) / G * (G + cm)) xw wE R0 nE
          (qpeRegs T ((bits + G - 1) / G) G (G + cm) cm N wE wM nW tSize 0)
          ((bits + G - 1) / G * cm) nA 0 0 *
        (qpePhi dim (2 ^ ctrl) pb wb ((bits + G - 1) / G * (G + cm)) xw wE R0 nE
          (qpeRegs T ((bits + G - 1) / G) G (G + cm) cm N wE wM nW tSize 0)
          ((bits + G - 1) / G * cm) nA 0 0)ᴴ := by
  have h0 : ∀ z v, setRegN z xw 0 v = z := fun z v ↦ by
    apply Nat.eq_of_testBit_eq
    intro q
    rw [testBit_setRegN, ite_eq_right (by omega)]
  have p3 : PairAction (dim := dim) Com.cskip (fun z ↦ setRegN z xw 0 0)
      (fun z ↦ hadS 0 • ∑ x ∈ Finset.range (2 ^ 0), word dim (setRegN z xw 0 x)) := by
    intro z z' _ _
    simp only [c_eval_skip, h0, hadS, pow_zero, Finset.sum_range_one, one_smul]
  have p4 := WordContract.gate_pairAction dim (Gate.X ctrl) (by show ctrl < dim; omega)
    (fun z ↦ z ^^^ 2 ^ ctrl) (fun z q _ ↦ FullState.x_gate_bits ctrl z q)
  have h := rw_prefix (N := N) (acc := ob) (add := add) (xw := xw) (n := 0) (ctrl := ctrl)
    (dim := dim) (pb := pb) (wb := wb) hpw hwa hacc hwx (by omega) hcd hfitPL C1 C2 Com.cskip
    (gateCom dim (Gate.X ctrl)) p1 p2 p3 (fun z ↦ z ^^^ 2 ^ ctrl) p4
    (fun z hz ↦ FormalRV.Audit.SharedGadgets.FullState.x_gate_set ctrl z hz)
  rw [c_eval_skip] at h
  have hv : rwV4 dim G cm ((bits + G - 1) / G) N pb wb xw 0 ctrl =
      qpePhi dim (2 ^ ctrl) pb wb ((bits + G - 1) / G * (G + cm)) xw wE R0 nE
        (qpeRegs T ((bits + G - 1) / G) G (G + cm) cm N wE wM nW tSize 0)
        ((bits + G - 1) / G * cm) nA 0 0 := by
    unfold rwV4 qpePhi
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    have hx2 : x.2 = 0 := by
      simp only [ixSet, Finset.mem_product, Finset.mem_range, pow_zero] at hx
      omega
    rw [prefix_word (nE := nE) T wM nW tSize hpw (by omega) hxc hcR x hx2]
    simp [topB4, semiAmp, hadS]
  rw [hv] at h
  exact h

end Prefix

section Chain

open FormalRV.Audit.Shared.Semiclassical (qpeW_le qpeRecs qpePos qpeRegs_lt qpeRegs_succ qpe_loop
  c_eval_qpeLoop)

/-! ## The chain -/

/-- **The prefix and the window loop leave the final branch family**: all `nE` exponent bits
read, the multiplications' records forgotten, the registers GE2021's `physT` after `nM` windows. -/
theorem zh_chain {dim : Nat} (T : Nat → Nat) {bits G cm N pb wb ob add az xw wE ctrl R0 nE : Nat}
    {P L nZ X wM nW tSize nM nA : Nat} (hP : P = (bits + G - 1) / G) (hL : L = G + cm)
    (hpw : pb + P * (L + 1) ≤ wb) (hwo : wb + P * (L + 1) ≤ ob) (hoz : ob + P * (L + 1) ≤ az)
    (hzx : az + nZ ≤ xw) (hxc : xw + wE ≤ ctrl) (hoa : ob + bits + cm ≤ add)
    (hrec : ctrl + 1 + nM * X ≤ R0) (hfit : R0 + nE ≤ dim) (hfitPL : bits + cm ≤ P * L)
    (hnA : 0 < nA) (h2 : nE ≤ 2 * nA) (hcov : ∀ k < nM, k * wE < nE) (hexp : nE ≤ nM * wE)
    (C1 C2 : BaseCom dim) (Mf : Nat → BaseCom dim)
    (p1 : PairAction C1 (fun z ↦ FormalRV.Audit.SharedGadgets.Runway.prZ0N bits cm G pb ob add z)
      (FormalRV.Audit.SharedGadgets.Runway.prOut dim bits cm G N 1 pb ob add))
    (p2 : PairAction C2 (fun z ↦ FormalRV.Audit.SharedGadgets.Runway.prZ0N bits cm G wb ob add z)
      (FormalRV.Audit.SharedGadgets.Runway.prOut dim bits cm G N 0 wb ob add))
    (hH : ∀ k < nM, PairAction (FormalRV.QParam.Ex1.hBandCom dim xw (qpeW wE nE k))
      (fun z ↦ FormalRV.Audit.Shared.WordContract.setRegN z xw (qpeW wE nE k) 0)
      (fun z ↦ FullState.hadS (qpeW wE nE k) • ∑ a ∈ Finset.range (2 ^ qpeW wE nE k),
        word dim (FormalRV.Audit.Shared.WordContract.setRegN z xw (qpeW wE nE k) a)))
    (hM : ∀ k < nM, FormalRV.Audit.Shared.WordContract.MargAction (Mf k)
      (FormalRV.Audit.SharedGadgets.Runway.mrPreN P L pb wb ob az nZ ctrl (ctrl + 1 + k * X) X)
      (restWires dim (WordContract.gapWires dim (ctrl + 1 + k * X) (ctrl + 1 + k * X + X)))
      (mulOut T P G L pb wb ob az nZ ctrl xw k nW tSize wE wM (ctrl + 1 + k * X) X)) :
    forgetRest dim (qpeRecs dim (ctrl + 1) X nM)
        (c_eval (qpeLoop dim xw R0 nA wE nE Mf nM) (c_eval (Com.embedU (BaseUCom.X ctrl))
          (c_eval C2 (c_eval C1 (word dim 0 * (word dim 0)ᴴ))))) =
      ∑ r ∈ Finset.range (2 ^ nE),
        qpePhi dim (2 ^ ctrl) pb wb (P * L) xw wE R0 nE (qpeRegs T P G L cm N wE wM nW tSize nM)
            (P * cm) nA nE r *
          (qpePhi dim (2 ^ ctrl) pb wb (P * L) xw wE R0 nE
            (qpeRegs T P G L cm N wE wM nW tSize nM) (P * cm) nA nE r)ᴴ := by
  subst hL
  have hPL1 : P * (G + cm + 1) = P * (G + cm) + P := by ring
  have h0 := prefix_state (bits := bits) (G := G) (cm := cm) (N := N) (pb := pb) (wb := wb)
    (ob := ob) (add := add) (xw := xw) (wE := wE) (ctrl := ctrl) (R0 := R0) (nE := nE) (dim := dim)
    T wM nW tSize nA (by rw [← hP]; omega) (by rw [← hP]; omega) hoa (by rw [← hP]; omega) hxc
    (by omega) (by omega) (by rw [← hP]; exact hfitPL) C1 C2 p1 p2
  rw [← hP] at h0
  have LY := zh_layout (pb := pb) (wb := wb) (xw := xw) (wE := wE) (ctrl := ctrl)
    (PL := P * (G + cm)) (R0 := R0) (nE := nE) (by omega) (by omega) hxc (by omega)
  have hnot : ∀ k (q : Nat), ctrl < q → q < ctrl + 1 + k * X →
      ¬ MulWrites P (G + cm) pb wb ob az nZ ctrl (ctrl + 1 + k * X) X q := by
    intro k q h1 h2 h
    unfold MulWrites at h
    omega
  have hloop := qpe_loop (dim := dim) (K := 2 ^ ctrl) LY (Nat.pow_lt_pow_right (by norm_num)
      (by omega)) (by omega) (by omega) (by omega) hfit (Pcm := P * cm) (nM := nM)
    (b0 := ctrl + 1) (c0 := ctrl + 1) (X := X) hnA h2 hcov (by omega) (Or.inr (by omega))
    (Or.inl (by omega)) le_rfl [] (fun q hq ↦ by simp at hq)
    (qpeRegs T P G (G + cm) cm N wE wM nW tSize) Mf
    (fun k ↦ Runway.mrPreN P (G + cm) pb wb ob az nZ ctrl (ctrl + 1 + k * X) X)
    (fun k ↦ mulOut T P G (G + cm) pb wb ob az nZ ctrl xw k nW tSize wE wM (ctrl + 1 + k * X) X)
    (fun k ↦ mulCells P (G + cm) pb wb ob az nZ ctrl (ctrl + 1 + k * X) X) hH hM
    (fun k hk regs a r ↦ zhWord_cells rfl hpw hwo hoz hzx hxc (by omega) (by
      have : (k + 1) * X ≤ nM * X := Nat.mul_le_mul_right X hk
      rw [show (k + 1) * X = k * X + X by ring] at this
      omega) regs a r)
    (fun k _ c hc ↦ by
      unfold mulCells at hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with ((((hc | hc) | hc) | hc) | hc) | hc
      all_goals first
        | (obtain ⟨j, hj, rfl⟩ := (FormalRV.QParamSpec.Hoare.mem_zeroBandCells _ _ _).mp hc;
            dsimp only; omega)
        | (subst hc; dsimp only; omega))
    (fun k _ x _ hx ↦ mulCells_pre x hx)
    (fun k _ x _ _ q hq1 hq2 ↦ mulOut_off x q (hnot k q (by omega) hq2))
    (fun k _ B hB x _ _ ↦ mulOut_clrN B x (fun q hq ↦ ⟨hnot k q (by have := hB q hq; omega)
      (hB q hq).2, Or.inr (by have := hB q hq; omega)⟩))
    (fun k _ x _ _ q hq1 hq2 ↦ mulOut_band x q hq1 hq2)
    (fun k hk x hx a ha r ↦ by
      obtain ⟨hp, -⟩ := FormalRV.Audit.Shared.Semiclassical.qpePos_window (hcov k hk)
      have hx2 : x.2 < 2 ^ (k * wE) := by
        simp only [FormalRV.Audit.Shared.Runway.ixSet, Finset.mem_product, Finset.mem_range] at hx
        rw [← hp]; exact hx.2
      have ha' : a < 2 ^ wE := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num)
        (qpeW_le wE nE k))
      obtain ⟨b1, b2⟩ := qpeRegs_lt T P G (G + cm) cm N wE wM nW tSize rfl k x
      have hkX : (k + 1) * X ≤ nM * X := Nat.mul_le_mul_right X hk
      rw [show (k + 1) * X = k * X + X by ring] at hkX
      simp only [mulOut]
      rw [zhWord_mult T rfl hpw hwo hoz hzx hxc (by omega) (by omega) _ b1 b2 a r ha', hp,
        qpeRegs_succ T P G (G + cm) cm N wE wM nW tSize k x a hx2 ha'])
    _ (FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving _ _
      (FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving _ _
      (FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving _ _
      (Matrix.posSemidef_self_mul_conjTranspose _))))
    (by rw [forgetRest_nil]; exact h0) nM le_rfl
  rw [show qpePos wE nE nM = nE by unfold qpePos; omega, List.append_nil] at hloop
  rw [c_eval_qpeLoop]
  exact hloop

end Chain

#verify_clean width_eval
#verify_clean winCells_eq
#verify_clean loopCom_eq
#verify_clean prefix_word
#verify_clean prefix_state
#verify_clean zh_chain

end FormalRV.Audit.SharedGadgets.Driver
