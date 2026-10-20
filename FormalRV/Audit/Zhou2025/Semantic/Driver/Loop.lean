import FormalRV.Audit.Zhou2025.Semantic.Driver.Window

/-!
# The window loop on the branch family

The lowered loop (`Lower.zLoopCom`) evaluated (`loopCom_eq`): window `k` has width
`zW wE nE k = min(wE, nE − k·wE)` and reads from position `k·wE` (`zhRead`).  After `m` windows,
the multiplications' records `zhRecs m` forgotten, the state is the sum over the record words
`r < 2^pos m` of the branches `zhPhi`, the registers GE2021's `physT` after `m` windows
(`loop_family`).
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
open Matrix
open scoped ComplexOrder

/-! ## The loop, evaluated -/

/-- Window `k`'s width: the exponent's remaining bits, at most `wE`. -/
def zW (wE nE k : Nat) : Nat := if wE < nE - k * wE then wE else nE - k * wE

theorem zW_le (wE nE k : Nat) : zW wE nE k ≤ wE := by
  unfold zW; split_ifs <;> omega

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
    zWidth.eval (winEnv env0 k) aenv = zW (v "wExp") (v "nA" + v "ehL") k := by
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
    zWinCells dim aenv env0 c0 k = zhRead dim (v "expWire") (c0 + v "readBase") (v "nA")
      (k * v "wExp") (zW (v "wExp") (v "nA" + v "ehL") k) := by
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
  unfold zWinCells zhRead
  rw [width_eval env0 aenv v hargs k, hq, hr, hd]
  simp only [hr']

/-- The first `m` windows of the loop, evaluated: the window's Hadamards, its multiplication
`Mf k` and its readout. -/
noncomputable def zhLoop (dim xw R0 nA wE nE : Nat) (Mf : Nat → BaseCom dim) (m : Nat) :
    BaseCom dim :=
  (List.range m).foldl (fun acc k ↦ Com.useq acc
    (Com.useq (hBandCom dim xw (zW wE nE k))
      (Com.useq (Mf k) (zhRead dim xw R0 nA (k * wE) (zW wE nE k))))) Com.cskip

/-- ★ **The lowered loop is the evaluated loop.** -/
theorem loopCom_eq (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name) (nM c0 : Nat)
    (Mf : Nat → BaseCom dim) :
    zLoopCom dim nM (v "expWire") aenv env0 c0 Mf =
      zhLoop dim (v "expWire") (c0 + v "readBase") (v "nA") (v "wExp") (v "nA" + v "ehL") Mf nM := by
  unfold zLoopCom zhLoop
  congr 1
  funext acc k
  rw [width_eval env0 aenv v hargs k, winCells_eq dim aenv env0 v hargs c0 k]

theorem zhLoop_succ (dim xw R0 nA wE nE : Nat) (Mf : Nat → BaseCom dim) (m : Nat) :
    zhLoop dim xw R0 nA wE nE Mf (m + 1) = Com.useq (zhLoop dim xw R0 nA wE nE Mf m)
      (Com.useq (hBandCom dim xw (zW wE nE m))
        (Com.useq (Mf m) (zhRead dim xw R0 nA (m * wE) (zW wE nE m)))) := by
  simp only [zhLoop, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## The loop on the branch family -/

/-- The multiplications' records of the first `m` windows, window `k`'s at `[c0 + k·X, c0 +
(k+1)·X)`. -/
noncomputable def zhRecs (dim c0 X : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => restWires dim (gapWires dim (c0 + m * X) (c0 + m * X + X)) ++ zhRecs dim c0 X m

theorem zhRecs_mem (dim c0 X : Nat) : ∀ m, c0 + m * X ≤ dim → ∀ q ∈ zhRecs dim c0 X m,
    c0 ≤ q ∧ q < c0 + m * X
  | 0, _, q, hq => by simp [zhRecs] at hq
  | m + 1, h, q, hq => by
      have hmX : (m + 1) * X = m * X + X := by ring
      rcases List.mem_append.mp hq with hq | hq
      · have := (mem_gapRest (by rw [hmX] at h; omega) q).mp hq
        rw [hmX]; omega
      · have := zhRecs_mem dim c0 X m (by rw [hmX] at h; omega) q hq
        rw [hmX]; omega

/-- The read position after `m` windows. -/
def zhPos (wE nE m : Nat) : Nat := min (m * wE) nE

theorem pos_window {wE nE m : Nat} (hm : m * wE < nE) :
    zhPos wE nE m = m * wE ∧ zhPos wE nE m + zW wE nE m = zhPos wE nE (m + 1) := by
  unfold zhPos zW
  have hmw : (m + 1) * wE = m * wE + wE := by ring
  refine ⟨by omega, ?_⟩
  split_ifs <;> rw [hmw] <;> omega

/-- ★★★★ **The window loop on the branch family.**  From the prepared state, `m` windows (each
through its Hadamards' and multiplication's actions) leave, with their multiplications' records
forgotten, the sum over the records `r < 2^pos m` of the branches whose registers are GE2021's
`physT` after `m` windows. -/
theorem loop_family {dim : Nat} (T : Nat → Nat) {pb wb xw wE ctrl PL R0 nE : Nat}
    {P G L cm N ob az nZ X wM nW tSize nM nA c0 : Nat}
    (hPL : PL = P * L) (hL : L = G + cm)
    (hpw : pb + P * (L + 1) ≤ wb) (hwo : wb + P * (L + 1) ≤ ob) (hoz : ob + P * (L + 1) ≤ az)
    (hzx : az + nZ ≤ xw) (hxc : xw + wE ≤ ctrl) (hcc : ctrl < c0) (hrec : c0 + nM * X ≤ R0)
    (hfit : R0 + nE ≤ dim) (hnA : 0 < nA) (h2 : nE ≤ 2 * nA)
    (hcov : ∀ k < nM, k * wE < nE)
    (Mf : Nat → BaseCom dim)
    (hH : ∀ k < nM, PairAction (hBandCom dim xw (zW wE nE k)) (fun z ↦ setRegN z xw (zW wE nE k) 0)
      (fun z ↦ hadS (zW wE nE k) • ∑ a ∈ Finset.range (2 ^ zW wE nE k),
        word dim (setRegN z xw (zW wE nE k) a)))
    (hM : ∀ k < nM, MargAction (Mf k) (mrPreN P L pb wb ob az nZ ctrl (c0 + k * X) X)
      (restWires dim (gapWires dim (c0 + k * X) (c0 + k * X + X)))
      (mulOut T P G L pb wb ob az nZ ctrl xw k nW tSize wE wM (c0 + k * X) X))
    (ρ0 : DensityMat dim) (hρ0 : ρ0.PosSemidef)
    (h0 : ρ0 = zhPhi dim pb wb xw wE ctrl PL R0 nE (zhRegs T P G L cm N wE wM nW tSize 0) (P * cm)
      nA 0 0 * (zhPhi dim pb wb xw wE ctrl PL R0 nE (zhRegs T P G L cm N wE wM nW tSize 0) (P * cm)
        nA 0 0)ᴴ) :
    ∀ m ≤ nM, forgetRest dim (zhRecs dim c0 X m) (c_eval (zhLoop dim xw R0 nA wE nE Mf m) ρ0) =
      ∑ r ∈ Finset.range (2 ^ zhPos wE nE m),
        zhPhi dim pb wb xw wE ctrl PL R0 nE (zhRegs T P G L cm N wE wM nW tSize m) (P * cm) nA
            (zhPos wE nE m) r *
          (zhPhi dim pb wb xw wE ctrl PL R0 nE (zhRegs T P G L cm N wE wM nW tSize m) (P * cm) nA
            (zhPos wE nE m) r)ᴴ := by
  intro m
  induction m with
  | zero =>
      intro _
      simp only [zhRecs, zhLoop, List.range_zero, List.foldl_nil, zhPos, Nat.zero_mul,
        Nat.zero_le, min_eq_left, pow_zero, Finset.sum_range_one]
      rw [h0]
      rfl
  | succ m ih =>
      intro hm
      have IH := ih (by omega)
      obtain ⟨hp, hpw'⟩ := pos_window (hcov m (by omega))
      have hmX : c0 + m * X + X ≤ R0 := by
        have : (m + 1) * X ≤ nM * X := Nat.mul_le_mul_right X hm
        rw [show (m + 1) * X = m * X + X by ring] at this
        omega
      have hρ : (c_eval (zhLoop dim xw R0 nA wE nE Mf m) ρ0).PosSemidef :=
        c_eval_posSemidef _ hρ0
      have hreg : ∀ x ∈ ixSet (P * cm) (zhPos wE nE m), ∀ a < 2 ^ zW wE nE m, ∀ r,
          mulOut T P G L pb wb ob az nZ ctrl xw m nW tSize wE wM (c0 + m * X) X
              (zhWord pb wb xw wE ctrl PL R0 nE (zhRegs T P G L cm N wE wM nW tSize m x) a r) =
            zhWord pb wb xw wE ctrl PL R0 nE (zhRegs T P G L cm N wE wM nW tSize (m + 1)
              (x.1, x.2 + 2 ^ zhPos wE nE m * a)) a r := by
        intro x hx a ha r
        have hx2 : x.2 < 2 ^ (m * wE) := by
          simp only [ixSet, Finset.mem_product, Finset.mem_range] at hx
          rw [← hp]; exact hx.2
        have ha' : a < 2 ^ wE := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num)
          (zW_le wE nE m))
        obtain ⟨b1, b2⟩ := zhRegs_lt T P G L cm N wE wM nW tSize hL m x
        rw [← hPL] at b1 b2
        unfold mulOut
        rw [zhWord_mult T hPL hpw hwo hoz hzx hxc (by omega) hmX _ b1 b2 a r ha', hp,
          zhRegs_succ T P G L cm N wE wM nW tSize m x a hx2 ha']
      have hS := window_step T hPL hpw hwo hoz hzx hxc (by omega) hmX hfit (Mf m)
        (zhRegs T P G L cm N wE wM nW tSize m) (zhRegs T P G L cm N wE wM nW tSize (m + 1))
        (P * cm) nA (zhPos wE nE m) (zW wE nE m) hnA (zW_le wE nE m)
        (by have := hcov m (by omega); unfold zhPos zW at *; split_ifs <;> omega)
        (by have := hcov m (by omega); unfold zhPos zW at *; split_ifs <;> omega)
        (hH m (by omega)) (hM m (by omega)) hreg (zhRecs dim c0 X m)
        (fun q hq ↦ by
          have := zhRecs_mem dim c0 X m (by omega) q hq
          omega)
        _ hρ IH
      rw [zhLoop_succ, zhRecs, c_eval_useq, c_eval_useq, c_eval_useq]
      rw [hpw'] at hS
      rw [hp] at hS
      exact hS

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
      (zhRegs T P G (G + cm) cm N wE wM nW tSize 0 x) 0 0 := by
  have h1 := cosetEnc_lt G cm P N 1 x.1.1
  have hr : zhRegs T P G (G + cm) cm N wE wM nW tSize 0 x =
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
  split_ifs <;> first | rfl | omega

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
      zhPhi dim pb wb xw wE ctrl ((bits + G - 1) / G * (G + cm)) R0 nE
          (zhRegs T ((bits + G - 1) / G) G (G + cm) cm N wE wM nW tSize 0)
          ((bits + G - 1) / G * cm) nA 0 0 *
        (zhPhi dim pb wb xw wE ctrl ((bits + G - 1) / G * (G + cm)) R0 nE
          (zhRegs T ((bits + G - 1) / G) G (G + cm) cm N wE wM nW tSize 0)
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
      zhPhi dim pb wb xw wE ctrl ((bits + G - 1) / G * (G + cm)) R0 nE
        (zhRegs T ((bits + G - 1) / G) G (G + cm) cm N wE wM nW tSize 0)
        ((bits + G - 1) / G * cm) nA 0 0 := by
    unfold rwV4 zhPhi
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    have hx2 : x.2 = 0 := by
      simp only [ixSet, Finset.mem_product, Finset.mem_range, pow_zero] at hx
      omega
    rw [prefix_word (nE := nE) T wM nW tSize hpw (by omega) hxc hcR x hx2]
    simp [topB4, zhAmp, hadS]
  rw [hv] at h
  exact h

end Prefix

#verify_clean width_eval
#verify_clean winCells_eq
#verify_clean loopCom_eq
#verify_clean zhRecs_mem
#verify_clean loop_family
#verify_clean prefix_word
#verify_clean prefix_state

end FormalRV.Audit.Zhou2025.Driver
