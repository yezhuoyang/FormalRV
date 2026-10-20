import FormalRV.Audit.Zhou2025.Semantic.Driver.State

/-!
# The window loop and the prefix, lowered

The lowered loop (`Lower.zLoopCom`) is the shared recycled-window loop (`loopCom_eq`,
`Semiclassical.qpeLoop`): window `k` has width `qpeW wE nE k = min(wE, nE − k·wE)` and reads
from position `k·wE` (`Semiclassical.qpeRead`).  The prefix (the two runway preparations and the
control flip) leaves the branch family before any window (`prefix_state`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Zhou2025.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam.Ex1 (hBandCom)
open GERunway (ixSet mrPreN)
open GEFullStatePilot (hadS)
open GEWordContract (word setRegN PairAction MargAction mem_gapRest gapWires c_eval_posSemidef)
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
    simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.find?, hb]
  rw [h1, win_var env0 aenv v k hargs s hs hm]

theorem width_eval (env0 : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name) (k : Nat) :
    zWidth.eval (winEnv env0 k) aenv = qpeW (v "wExp") (v "nA" + v "ehL") k := by
  have e := fun s hs hm ↦ win_var env0 aenv v k hargs s hs hm
  have hk : (GExpr.var "m").eval (winEnv env0 k) aenv = k := by
    simp [winEnv, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv]
  simp only [zWidth, FormalRV.Symbolic.NExpr.eval] at hk e ⊢
  rw [hk, e "wExp" (by decide) (by decide), e "nA" (by decide) (by decide),
    e "ehL" (by decide) (by decide)]
  rfl

/-- ★ **Window `k`'s readout, evaluated.** -/
theorem winCells_eq (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name) (c0 k : Nat) :
    zWinCells dim aenv env0 c0 k = qpeRead dim (v "expWire") (c0 + v "readBase") (v "nA")
      (k * v "wExp") (qpeW (v "wExp") (v "nA" + v "ehL") k) := by
  have e := fun i s hs hm hi ↦ stage_var env0 aenv v hargs k i s hs hm hi
  have hk : ∀ i, (GExpr.var "m").eval (("i", i) :: winEnv env0 k) aenv = k := by
    intro i; simp [winEnv, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv]
  have hi : ∀ i, (GExpr.var "i").eval (("i", i) :: winEnv env0 k) aenv = i := by
    intro i; simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv]
  have hq : (fun i ↦ (zQ).eval (("i", i) :: winEnv env0 k) aenv) = fun i ↦ v "expWire" + i := by
    funext i
    have h1 := e i "expWire" (by decide) (by decide) (by decide)
    have h2 := hi i
    simp only [zQ, FormalRV.Symbolic.NExpr.eval] at h1 h2 ⊢
    rw [h1, h2]
  have hr : (fun i ↦ (zRec (.lit c0)).eval (("i", i) :: winEnv env0 k) aenv) =
      fun i ↦ c0 + v "readBase" + k * v "wExp" + i := by
    funext i
    have h1 := e i "readBase" (by decide) (by decide) (by decide)
    have h2 := e i "wExp" (by decide) (by decide) (by decide)
    have h3 := hk i
    have h4 := hi i
    simp only [zRec, FormalRV.Symbolic.NExpr.eval] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]
  have hd : (fun i ↦ (GExpr.mod (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "nA")).eval
      (("i", i) :: winEnv env0 k) aenv) = fun i ↦ (k * v "wExp" + i) % v "nA" := by
    funext i
    have h1 := e i "nA" (by decide) (by decide) (by decide)
    have h2 := e i "wExp" (by decide) (by decide) (by decide)
    have h3 := hk i
    have h4 := hi i
    simp only [FormalRV.Symbolic.NExpr.eval] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]
  have hr' := fun i ↦ congrFun hr i
  simp only at hr'
  unfold zWinCells qpeRead
  rw [width_eval env0 aenv v hargs k, hq, hr, hd]
  simp only [hr']

/-- ★ **The lowered loop is the evaluated loop.** -/
theorem loopCom_eq (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name) (nM c0 : Nat)
    (Mf : Nat → BaseCom dim) :
    zLoopCom dim nM (v "expWire") aenv env0 c0 Mf =
      qpeLoop dim (v "expWire") (c0 + v "readBase") (v "nA") (v "wExp") (v "nA" + v "ehL") Mf nM := by
  unfold zLoopCom qpeLoop
  congr 1
  funext acc k
  rw [width_eval env0 aenv v hargs k, winCells_eq dim aenv env0 v hargs c0 k]

/-! ## The prefix -/

section Prefix

open GERunway (rwU4 rwV4 rw_prefix prZ0N prOut rtwN rtw_bit cosetEnc cosetEnc_lt rsStateN physT)
open GEFullStatePilot (topB4)
open GEWordContract (testBit_setRegN)
open FormalRV.QParamSpec.BasisRail (gateCom)

/-- The prepared word, its exponent band empty, is the driver's word before any window. -/
theorem prefix_word {G cm P N pb wb xw wE ctrl R0 nE : Nat} (T : Nat → Nat) (wM nW tSize : Nat)
    (hpw : pb + P * (G + cm) ≤ wb) (hwx : wb + P * (G + cm) ≤ xw) (hxc : xw + wE ≤ ctrl)
    (hcR : ctrl < R0) (x : (Nat × Nat) × Nat) (hx : x.2 = 0) :
    rwU4 G cm P N pb wb xw 0 ctrl x = zhWord pb wb xw wE ctrl (P * (G + cm)) R0 nE
      (qpeRegs T P G (G + cm) cm N wE wM nW tSize 0 x) 0 0 := by
  have h1 := cosetEnc_lt G cm P N 1 x.1.1
  have hr : qpeRegs T P G (G + cm) cm N wE wM nW tSize 0 x =
      (cosetEnc G cm P N 1 x.1.1, cosetEnc G cm P N 0 x.1.2) := by
    refine Prod.ext ?_ ?_
    · show (cosetEnc G cm P N 1 x.1.1 + 2 ^ (P * (G + cm)) * cosetEnc G cm P N 0 x.1.2) %
        2 ^ (P * (G + cm)) = _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · show (cosetEnc G cm P N 1 x.1.1 + 2 ^ (P * (G + cm)) * cosetEnc G cm P N 0 x.1.2) /
        2 ^ (P * (G + cm)) = _
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h1, zero_add]
  rw [hr]
  apply Nat.eq_of_testBit_eq
  intro q
  rw [rwU4, rtw_bit, zhWord_bit, hx]
  simp only [Nat.zero_testBit]
  split_ifs <;> first | rfl | omega | (simp; omega) | simp

/-- ★★ **The prefix**: the two runway preparations and the control flip leave the branch family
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
    rw [testBit_setRegN, if_neg (by omega)]
  have p3 : PairAction (dim := dim) Com.cskip (fun z ↦ setRegN z xw 0 0)
      (fun z ↦ hadS 0 • ∑ x ∈ Finset.range (2 ^ 0), word dim (setRegN z xw 0 x)) := by
    intro z z' _ _
    simp only [c_eval_skip, h0, hadS, pow_zero, Finset.sum_range_one, one_smul]
  have p4 := GEWordContract.gate_pairAction dim (Gate.X ctrl) (by show ctrl < dim; omega)
    (fun z ↦ z ^^^ 2 ^ ctrl) (fun z q _ ↦ GEFullStatePilot.x_gate_bits ctrl z q)
  have h := rw_prefix (N := N) (acc := ob) (add := add) (xw := xw) (n := 0) (ctrl := ctrl)
    (dim := dim) (pb := pb) (wb := wb) hpw hwa hacc hwx (by omega) hcd hfitPL C1 C2 Com.cskip
    (gateCom dim (Gate.X ctrl)) p1 p2 p3 (fun z ↦ z ^^^ 2 ^ ctrl) p4
    (fun z hz ↦ GEFullStatePilot.x_gate_set ctrl z hz)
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

#verify_clean width_eval
#verify_clean winCells_eq
#verify_clean loopCom_eq
#verify_clean prefix_word
#verify_clean prefix_state

end FormalRV.Audit.Zhou2025.Driver
