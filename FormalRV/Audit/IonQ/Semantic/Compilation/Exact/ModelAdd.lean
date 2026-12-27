import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.Model
import FormalRV.Audit.IonQ.Semantic.Compilation.Admission.TopReq

/-!
# The model reads the point additions' runs

`iq_add`: the point additions' runs meet `Contracts.IqAdd` for the model the runs define
(`Model.iqMdl`), at every point whose values meet the top `requires` (`Admission/TopReq.IqAdm`)
and four facts the paper's point meets (`2 ≤ kappa`, `2 ≤ delta`, `2 ≤ gTr`,
`tcD0 ≤ hwid`).  `iq_contracts`: the named premise `IqContracts` for that model.

* `iq_aff_params`, `iq_aff_env`: the sizes a point addition runs at (`Run/AffineAdd.AffParams`)
  and the constants it reads (`AffEnv`);
* `addWord`: the word after the point addition of window `m + 1`, from a word and a tape
  position; `addLive`, `addCoef`, `addRest`: the tapes on which it is live, its coefficient and
  the records it leaves, functions of the tape (and of the records before) alone.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Exact

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Descent.Passes.GroundExec (WState WRun exec)
open FormalRV.Audit.IonQ.Compilation.Run
open FormalRV.Audit.IonQ.Compilation.Admission (IqAdm sq_budget aff_budget lenAffine lenSqLow
  lenSqHigh lenSqCross)
open FormalRV.Audit.IonQ.Driver (iqQ iqR0 iqNE iqRb iqXw iqAnc iqCtl IqModel addCall)
open FormalRV.Audit.Shared.Semiclassical (blkWord blkWord_bit)
open FormalRV.Audit.Shared.MeasAdder (regVal regVal_testBit regVal_lt seg seg_in seg_out
  seg_point)
open FormalRV.Symbolic (tableOf)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)

/-! ## The sizes and the constants -/

set_option maxHeartbeats 4000000 in
/-- **The sizes a point addition runs at**, from the top `requires` and four facts of the
paper's point. -/
theorem iq_aff_params (v : String → Nat) (A : IqAdm v) (hk2 : 2 ≤ v "kappa")
    (hd2 : 2 ≤ v "delta") (ht2 : 2 ≤ v "gTr") (hth : v "tcD0" ≤ v "hwid") :
    AffParams (v "nb") (v "gM") (v "w0") (v "wWin") (v "kappa") (v "delta") (v "tauz") (v "rho")
      (v "cc") (v "gPad") (v "gTr") (v "gG") (v "gwid") (v "hwid") (v "bRec") (v "bRpl") (v "bSq")
      (v "bAff") (v "nb" + 2) (iqZw v) (iqTc v) := by
  have := A.nb4; have := A.even; have := A.kapHalf; have := A.delHalf; have := A.tau3
  have := A.tauFit; have := A.dFit; have := A.hw2; have := A.gw; have := A.gwFit
  have := A.trFit; have := A.mKap; have := A.mRho; have := A.mGw; have := A.mG
  have htc : ∀ k < 5, iqTc v k ≤ v "tcD0" := by
    intro k hk
    have := A.d1; have := A.d2; have := A.d3; have := A.d4
    interval_cases k <;> simp only [iqTc] <;> omega
  have hz : iqZw v = max (max (v "kappa") (v "rho")) (v "gwid") := rfl
  refine
    { kap2 := hk2, kapn := by omega, del2 := hd2, deln := by omega, tau3 := A.tau3,
      taun := by omega, w2 := A.w2, ww := A.ww, tr2 := ht2, trn := A.trFit, gG2 := A.gG2,
      hj := fun j hj ↦ le_trans (Nat.div_le_div_right (by omega)) A.shrink,
      hjM := fun j hj ↦ by have := A.tape; omega,
      hP := modulus_top_eq_low (by omega) ?_ A.cc1,
      sqn := by omega, sqh := by omega, sqkh := by omega, sqdh := by omega,
      sqtn := fun k hk ↦ by have := htc k hk; omega,
      sqkw := fun k hk ↦ by have := htc k hk; omega,
      sqdw := fun k hk ↦ by have := htc k hk; omega,
      sqth := fun k hk ↦ by have := htc k hk; omega, sqhw := A.hw2,
      sqdg := fun k hk ↦ by have := htc k hk; omega,
      sqgw := fun k hk ↦ by have := htc k hk; omega,
      sqgr := by omega, vwEq := rfl, zwk := by omega, zwr := by omega, zwg := by omega,
      zwFit := by omega, gwFit := A.mG, hwFit := by omega,
      bRecW := le_of_eq_of_le (by ring) A.bRec,
      bRplW := le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)) A.bRpl,
      bSqW := ?_, bAffW := ?_ }
  · have h1 : 2 ^ v "kappa" = 2 * 2 ^ (v "kappa" - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h2 : 2 ^ (v "kappa" - 1) ≤ 2 ^ (v "nb" - v "tauz") :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have := A.cck
    omega
  · have h := sq_budget _ _ _ _ _ _ _ A.even A.bSq
    unfold lenSqLow lenSqHigh lenSqCross at h
    unfold squareSubK sqLowK sqHighK sqCrossK
    rw [sqRel_eq (n := v "nb" / 2) (by omega), sqRel_eq (n := v "nb" / 2 + 1) (by omega)]
    omega
  · have h := aff_budget _ _ _ _ _ _ _ _ _ A.bAff
    unfold lenAffine at h
    unfold affCx
    generalize 2 ^ v "wWin" - 1 = P1 at h ⊢
    generalize 2 ^ (v "wWin" - 1) * (v "wWin" - 1) = P2 at h ⊢
    omega

/-- **The constants a point addition reads** from the program's environment, under the loop's
binder `m`. -/
theorem iq_aff_env (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (hv : ∀ s, s ≠ "dim" → (GExpr.var s).eval env0 aenv = v s) (m : Nat) :
    AffEnv aenv (("m", m) :: env0) (v "nb") (v "gM") (v "w0") (v "wWin") (v "kappa") (v "delta")
      (v "tauz") (v "rho") (v "cc") (v "gPad") (v "gTr") (v "gG") (v "gFix") (v "gwid") (v "hwid")
      (v "bRec") (v "bRpl") (v "bSq") (iqSg v) (iqTc v) := by
  have hm : ∀ s, s ≠ "dim" → s ≠ "m" → (GExpr.var s).eval (("m", m) :: env0) aenv = v s := by
    intro s hd hm'
    show FormalRV.Symbolic.ScalarEnv.get (("m", m) :: env0) s = v s
    rw [FormalRV.Symbolic.ScalarEnv.get_cons, ite_eq_right (Ne.symm hm')]
    exact hv s hd
  exact ⟨hm _ (by decide) (by decide), hm _ (by decide) (by decide), hm _ (by decide) (by decide),
    hm _ (by decide) (by decide), hm _ (by decide) (by decide), hm _ (by decide) (by decide),
    hm _ (by decide) (by decide), hm _ (by decide) (by decide), hm _ (by decide) (by decide),
    hm _ (by decide) (by decide), hm _ (by decide) (by decide), hm _ (by decide) (by decide),
    hm _ (by decide) (by decide), hm _ (by decide) (by decide), hm _ (by decide) (by decide),
    hm _ (by decide) (by decide), hm _ (by decide) (by decide), hm _ (by decide) (by decide),
    hm _ (by decide) (by decide), hm _ (by decide) (by decide), hm _ (by decide) (by decide),
    hm _ (by decide) (by decide), hm _ (by decide) (by decide), hm _ (by decide) (by decide),
    hm _ (by decide) (by decide), hm _ (by decide) (by decide), hm _ (by decide) (by decide),
    hm _ (by decide) (by decide)⟩

/-! ## The word a point addition leaves -/

/-- The record base of window `m + 1`. -/
abbrev iqCb (v : String → Nat) (m : Nat) : Nat := iqQ v + iqRec v (m + 1)

/-- The tables' offset of window `m + 1`. -/
abbrev iqTOff (v : String → Nat) (m : Nat) : Nat := 2 ^ v "w0" + m * 2 ^ v "wWin"

/-- The clearings' first record of window `m + 1`. -/
abbrev iqCX (v : String → Nat) (m : Nat) : Nat :=
  affCx (iqCb v m) (v "nb") (v "wWin") (v "kappa") (v "delta") (v "tauz") (v "bRec") (v "bRpl")
    (v "bSq")

/-- The tape positions the steps of window `m + 1`'s repair read. -/
noncomputable abbrev iqPCN (aenv : ArrEnv) (v : String → Nat) (m : Nat) : Nat → Nat :=
  pfCn (v "wWin" - 1) (v "nb") (affTab aenv "Tx" (iqTOff v m) (v "wWin" - 1) 0)
    (affTab aenv "Ty" (iqTOff v m) (v "wWin" - 1) 0)
    (affTab aenv "T3" (iqTOff v m) (v "wWin" - 1) 0)
    (affTab aenv "Tx" (iqTOff v m) (v "wWin" - 1) 1)
    (affTab aenv "Ty" (iqTOff v m) (v "wWin" - 1) 1)
    (affTab aenv "T3" (iqTOff v m) (v "wWin" - 1) 1)

/-- **The word after the point addition of window `m + 1`** from the word `R`, the tape read from
the position `p`. -/
noncomputable def addWord (aenv : ArrEnv) (tape : Nat → Bool) (v : String → Nat) (m p : Nat)
    (R : Word) : Word :=
  seg (iqCX v m + 5 * v "nb" + 2 ^ (v "wWin" - 1) * (v "wWin" - 1)) (v "wWin" - 1)
    (relOut tape (p + stepsN (iqS aenv tape v m) p (iqCb v m) +
      relSum (iqPCN aenv v m) (2 ^ (v "wWin" - 1))))
    (seg (iqAnc v) (v "wWin" - 1) (fun _ ↦ false)
      (pfRecs tape (iqCX v m + 5 * v "nb") (v "wWin" - 1)
        (p + stepsN (iqS aenv tape v m) p (iqCb v m)) (iqPCN aenv v m) (2 ^ (v "wWin" - 1))
        (stepsW tape (iqS aenv tape v m) p (iqCb v m) (iqCX v m) R)))

/-- **The tapes on which the point addition of window `m + 1` is live.** -/
def addLive (aenv : ArrEnv) (tape : Nat → Bool) (v : String → Nat) (m : Nat) : Prop :=
  stepsL tape (iqS aenv tape v m) 0 (iqCb v m) ∧
    ((∀ k < 2 ^ (v "wWin" - 1), pfLive tape (v "wWin" - 1) (iqCX v m) (v "nb")
        (fun u ↦ stepsO tape (iqS aenv tape v m) 0 (iqCb v m) (iqCX v m) u)
        (affTab aenv "Tx" (iqTOff v m) (v "wWin" - 1) 0)
        (affTab aenv "Ty" (iqTOff v m) (v "wWin" - 1) 0)
        (affTab aenv "T3" (iqTOff v m) (v "wWin" - 1) 0)
        (affTab aenv "Tx" (iqTOff v m) (v "wWin" - 1) 1)
        (affTab aenv "Ty" (iqTOff v m) (v "wWin" - 1) 1)
        (affTab aenv "T3" (iqTOff v m) (v "wWin" - 1) 1) k
        (0 + stepsN (iqS aenv tape v m) 0 (iqCb v m) + relSum (iqPCN aenv v m) k)) ∧
      relLive tape (0 + stepsN (iqS aenv tape v m) 0 (iqCb v m) +
        relSum (iqPCN aenv v m) (2 ^ (v "wWin" - 1))) (v "wWin" - 1))

/-- **Its coefficient**: releases only, no sign. -/
noncomputable def addCoef (aenv : ArrEnv) (tape : Nat → Bool) (v : String → Nat) (m : Nat) : ℂ :=
  (Real.sqrt 2 / 2 : ℂ) ^ stepsR (iqS aenv tape v m) 0 (iqCb v m) *
    (Real.sqrt 2 / 2 : ℂ) ^ (relSum (fun k ↦ pfT k (v "wWin" - 1)) (2 ^ (v "wWin" - 1)) +
      (v "wWin" - 1))

/-- The word whose records are `r` and whose quantum wires are clear. -/
def recW (v : String → Nat) (r : Nat) : Word := fun u ↦
  if iqQ v ≤ u then r.testBit (u - iqQ v) else false

/-- **The records it leaves**, from the records `r` before. -/
noncomputable def addRest (aenv : ArrEnv) (v : String → Nat) (dim m : Nat) (tape : Nat → Bool)
    (r : Nat) : Nat :=
  regVal 0 (dim - iqQ v) (fun j ↦ addWord aenv tape v m 0 (recW v r) (iqQ v + j))

set_option maxHeartbeats 8000000 in
/-- **The model reads the point additions' runs** (`Contracts.IqAdd`): for each window, on the
call depth `wWin + 14`, the run of `iqAffineAdd` from a clean admitted word is zero off the live
tapes `addLive`, and on them it has the coefficient `addCoef` and leaves a clean word whose data
is the model's step, whose window holds the exponent value, and whose records are `addRest` of
the records before. -/
theorem iq_add (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat) (dim : Nat)
    (hv : ∀ s, s ≠ "dim" → (GExpr.var s).eval env0 aenv = v s) (A : IqAdm v)
    (hk2 : 2 ≤ v "kappa") (hd2 : 2 ≤ v "delta") (ht2 : 2 ≤ v "gTr") (hth : v "tcD0" ≤ v "hwid")
    (hdim : iqR0 v + iqNE v ≤ dim) :
    IqAdd dim aenv env0 v (iqMdl aenv v dim) := by
  refine ⟨fun m hm ↦ ⟨v "wWin" + 14, fun tape ↦ addLive aenv tape v m,
    fun tape ↦ addCoef aenv tape v m, addRest aenv v dim m, ⟨falseTape, ?_⟩,
    fun tape a z ha hz hblk hcl hG ↦ ?_⟩⟩
  · exact ⟨steps_live falseTape falseTape_eq _ _ _ (affDesc_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _), fun k _ ↦ pfLive_false _ _ _ _ (fun u ↦ stepsO_false _ _ _ _ u) _ _ _ _ _ _
      _ _, relLive_false _ _⟩
  -- the sizes and the layout
  have hA := iq_aff_params v A hk2 hd2 ht2 hth
  have hAff := hA.bAffW
  have hw2 := A.w2
  have hww := A.ww
  have hnb := A.nb4
  have hmG := A.mG
  have hrec : (m + 1) * v "bAff" ≤ v "nWin" * v "bAff" := Nat.mul_le_mul_right _ hm
  rw [Nat.succ_mul] at hrec
  have hcbR : iqCb v m + v "bAff" ≤ iqR0 v := by
    simp only [iqCb, iqRec, iqR0, iqRb]; omega
  have hXbase := affCx_base (iqCb v m) (v "nb") (v "wWin") (v "kappa") (v "delta") (v "tauz")
    (v "bRec") (v "bRpl") (v "bSq")
  have hCXe : iqCX v m = iqCb v m + affCx 0 (v "nb") (v "wWin") (v "kappa") (v "delta") (v "tauz")
      (v "bRec") (v "bRpl") (v "bSq") := hXbase
  have hQcb : iqQ v ≤ iqCb v m := by simp only [iqCb]; omega
  have hQ0 : 3 * v "nb" + 10 + 2 * v "gM" + 2 * v "w0" = iqQ v := rfl
  -- the word the run starts from
  set st : WState := ⟨1, Nat.testBit (blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) a 0 z), none, 0⟩
    with hst
  have hw : ∀ w, st.word w = if iqR0 v ≤ w ∧ w < iqR0 v + iqNE v then false
      else if iqXw v ≤ w ∧ w < iqXw v + v "w0" then a.testBit (w - iqXw v) else z.testBit w :=
    fun w ↦ by
      show (blkWord (iqXw v) (v "w0") (iqR0 v) (iqNE v) a 0 z).testBit w = _
      rw [blkWord_bit, Nat.zero_testBit]
  have hzb : ∀ w, dim ≤ w → z.testBit w = false := fun w h ↦
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) h))
  have hzR : ∀ w, iqR0 v ≤ w → w < iqR0 v + iqNE v → z.testBit w = false := fun w h1 h2 ↦ by
    have := congrArg (fun x ↦ x.testBit w) hblk
    simp only [blkWord_bit, ite_eq_left (And.intro h1 h2), Nat.zero_testBit] at this
    exact this.symm
  have hT : ∀ w, w < iqQ v ∨ dim ≤ w → st.word w = iqW v (z % 2 ^ iqQ v) a w := by
    intro w hw'
    rw [hw]
    unfold iqW
    rcases hw' with h | h
    · rw [ite_eq_right (by simp only [iqR0, iqRb] at *; omega)]
      split_ifs
      · rfl
      · rw [Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and]
    · rw [ite_eq_right (by omega), ite_eq_right (by simp only [iqXw, iqR0, iqRb, iqQ] at *; omega),
        ite_eq_right (by simp only [iqXw, iqR0, iqRb, iqQ] at *; omega),
        ite_eq_right (by simp only [iqR0, iqRb] at *; omega)]
      exact hzb w h
  have hG' : AddOk aenv v dim m a (z % 2 ^ iqQ v) := hG.1
  obtain ⟨hP0, hN0, hH0, hWin0, hCl0⟩ := hG' st.word hT
  -- the steps at the run's tape have the data of the all-false tape
  have hsh := affDesc_shape aenv falseTape tape (v "nb") (v "gM") (v "w0") (v "wWin") (v "kappa")
    (v "delta") (v "tauz") (v "rho") (v "cc") (v "gPad") (v "gTr") (v "gG") (v "gFix") (v "gwid")
    (v "hwid") (v "bRec") (v "bRpl") (v "bSq") (v "nb" + 2) (iqZw v) m (iqTOff v m) (iqSg v)
    (iqTc v)
  have hdatT : ∀ T, stepsT (iqS aenv falseTape v m) T = stepsT (iqS aenv tape v m) T :=
    stepsT_shape _ _ hsh
  have hP : stepsP (iqS aenv tape v m) st.word := (stepsP_shape _ _ hsh _).mp hP0
  have hN : ∀ i < v "wWin" - 1, stepsT (iqS aenv tape v m) st.word (iqAnc v + i) = false :=
    fun i hi ↦ by rw [← hdatT]; exact hN0 i hi
  have hH : AffHold aenv tape (v "nb") (v "gM") (v "w0") (v "wWin") (v "kappa") (v "delta")
      (v "tauz") (v "rho") (v "cc") (v "gPad") (v "gTr") (v "gG") (v "gFix") (v "gwid") (v "hwid")
      (v "bRec") (v "bRpl") (v "bSq") (v "nb" + 2) (iqZw v) m (iqTOff v m) (iqCb v m) (iqSg v)
      (iqTc v) st.word := by
    unfold AffHold at hH0 ⊢
    simp only [] at hH0 ⊢
    rw [← hdatT]
    exact (stepsHold_shape _ _ hsh _ _).mp hH0
  have hC : ∀ i < v "nb" + 2, st.word (v "nb" + 7 + 2 * v "gM" + i) = false := fun i hi ↦ by
    rw [hw, ite_eq_right (by simp only [iqR0, iqRb, iqQ] at *; omega),
      ite_eq_right (by simp only [iqXw]; omega)]
    refine hcl.1 _ (by simp only [iqQ]; omega) ?_
    rintro (h | h)
    · omega
    · simp only [iqCtl, iqXw] at h; omega
  have hR : ∀ u, iqCb v m ≤ u → u < dim → st.word u = false := fun u h1 h2 ↦ by
    rw [hw]
    split_ifs with hr hx
    · rfl
    · exfalso; simp only [iqXw, iqCb, iqRec, iqQ] at *; omega
    · exact hcl.2 u h1
  obtain ⟨hIs, hParts, hFar⟩ := affineAdd_run aenv dim tape (v "wWin" + 12) (("m", m) :: env0)
    ([m, 2 ^ v "w0" + m * 2 ^ v "wWin", iqQ v + (2 ^ v "w0" - 1 + m * v "bAff")].map GExpr.lit)
    m (iqTOff v m) (iqCb v m) (iqQ v) (v "nb") (v "gM") (v "w0") (v "wWin") (v "kappa")
    (v "delta") (v "tauz") (v "rho") (v "cc") (v "gPad") (v "gTr") (v "gG") (v "gFix") (v "gwid")
    (v "hwid") (v "bRec") (v "bRpl") (v "bSq") (v "bAff") (v "nb" + 2) (iqZw v) (iqSg v) (iqTc v)
    rfl (iq_aff_env aenv env0 v hv m) hA le_rfl hQ0.le hQcb (by omega) st rfl hC hR hP hN hH
  -- bounds of the record blocks
  have hX : iqCX v m + 5 * v "nb" + 2 ^ (v "wWin" - 1) * (v "wWin" - 1) + (v "wWin" - 1) ≤
      iqCb v m + v "bAff" := by rw [hCXe]; omega
  have hcbCX : iqCb v m ≤ iqCX v m := by rw [hCXe]; omega
  have hanc : iqAnc v + (v "wWin" - 1) < iqQ v := by simp only [iqAnc, iqXw, iqQ]; omega
  -- the word the run leaves, off its records, on the records above its block, on the records
  have hA1 : ∀ w < iqQ v, addWord aenv tape v m 0 st.word w =
      if iqAnc v ≤ w ∧ w < iqAnc v + (v "wWin" - 1) then false
      else stepsT (iqS aenv tape v m) st.word w := by
    intro w hw'
    unfold addWord
    rw [seg_out (Or.inl (by omega))]
    by_cases hin : iqAnc v ≤ w ∧ w < iqAnc v + (v "wWin" - 1)
    · rw [seg_in hin.1 hin.2, ite_eq_left hin]
    · rw [seg_out (by omega), ite_eq_right hin, pfRecs_off tape _ w (Or.inl (by omega))]
      exact steps_dat tape _ _ _ _ _ _ hParts hQcb (fun _ _ ↦ rfl) w (Or.inl hw')
  have hA2 : ∀ w, iqCb v m + v "bAff" ≤ w → w < dim → addWord aenv tape v m 0 st.word w =
      st.word w := by
    intro w h1 h2
    unfold addWord
    rw [seg_out (Or.inr (by omega)), seg_out (Or.inr (by omega)),
      pfRecs_off tape _ w (Or.inr (by omega))]
    exact steps_above tape _ _ _ _ _ hParts (by omega) w
      (by rw [affSteps_cx]; omega) (by omega)
  have hagree : ∀ u, iqQ v ≤ u → u < iqQ v + (dim - iqQ v) →
      st.word u = recW v (z / 2 ^ iqQ v) u := by
    intro u h1 h2
    rw [hw]
    unfold recW
    rw [ite_eq_left h1, Nat.testBit_div_two_pow, show u - iqQ v + iqQ v = u by omega]
    split_ifs with hr hx
    · exact (hzR u hr.1 hr.2).symm
    · exfalso; simp only [iqXw, iqQ] at *; omega
    · rfl
  have hA3 : ∀ w, iqQ v ≤ w → w < dim → addWord aenv tape v m 0 st.word w =
      addWord aenv tape v m 0 (recW v (z / 2 ^ iqQ v)) w := by
    intro w h1 h2
    unfold addWord
    exact seg_point (seg_point (pfRecs_point tape (steps_rec tape _ _ _ _ _ _ hParts hQcb hagree w
      h1 (by omega)) _))
  have hWin : ∀ i < v "w0", stepsT (iqS aenv tape v m) st.word (iqXw v + i) =
      st.word (iqXw v + i) := fun i hi ↦ by rw [← hdatT]; exact hWin0 i hi
  have hClT : ∀ w < iqQ v, ¬ iqKeep v w → ¬ iqWin v w →
      ¬ (iqAnc v ≤ w ∧ w < iqAnc v + (v "wWin" - 1)) →
      stepsT (iqS aenv tape v m) st.word w = false := fun w h1 h2 h3 h4 ↦ by
    rw [← hdatT]; exact hCl0 w h1 h2 h3 h4
  have hdat : ∀ w < iqQ v, stepsT (iqS aenv tape v m) st.word w =
      stepsT (iqS aenv falseTape v m) (iqW v (z % 2 ^ iqQ v) a) w := fun w hw' ↦ by
    rw [hdatT, ← steps_dat tape _ 0 _ _ st.word _ hParts hQcb (fun _ _ ↦ rfl) w (Or.inl hw'),
      steps_dat tape _ 0 _ _ st.word _ hParts hQcb (fun u hu ↦ hT u (by omega)) w (Or.inl hw')]
  -- the live tapes are the run's
  have hFar' : ∀ i < 5 * v "nb", stepsW tape (iqS aenv tape v m) st.pos (iqCb v m) (iqCX v m)
      st.word (iqCX v m + i) =
      stepsO tape (iqS aenv tape v m) 0 (iqCb v m) (iqCX v m) (iqCX v m + i) :=
    fun i hi ↦ hFar _ (by omega) (by omega)
  have hrun : addRun dim aenv env0 v m (v "wWin" + 14) tape a z =
      exec iqGadgets aenv dim true tape (v "wWin" + 12 + 2)
        (.call "iqAffineAdd" ([m, 2 ^ v "w0" + m * 2 ^ v "wWin",
          iqQ v + (2 ^ v "w0" - 1 + m * v "bAff")].map GExpr.lit) MapExpr.idM)
        (("m", m) :: env0) (fun w ↦ w) st := rfl
  refine ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩
  · rw [hrun]
    exact hIs.dead fun h ↦ hl ⟨h.1, fun k hk ↦ (pfLive_congr tape hFar' _ _ _ _ _ _ k _).mp
      (h.2.1 k hk), h.2.2⟩
  · have hz'bit : ∀ w, (regVal 0 dim (fun w ↦ if iqWin v w then false
        else addWord aenv tape v m 0 st.word w)).testBit w =
        if w < dim then (if iqWin v w then false else addWord aenv tape v m 0 st.word w)
        else false := fun w ↦ by
      by_cases hwd : w < dim
      · rw [regVal_testBit 0 _ hwd, Nat.zero_add, ite_eq_left hwd]
      · rw [ite_eq_right hwd, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (regVal_lt _ _ _)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    refine ⟨_, regVal 0 dim (fun w ↦ if iqWin v w then false
      else addWord aenv tape v m 0 st.word w), by
        rw [hrun]
        exact hIs.live ⟨hl.1, fun k hk ↦ (pfLive_congr tape hFar' _ _ _ _ _ _ k _).mpr
          (hl.2.1 k hk), hl.2.2⟩, rfl, ?_, regVal_lt _ _ _, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact one_mul _
    · apply Nat.eq_of_testBit_eq
      intro w
      rw [blkWord_bit, Nat.zero_testBit, Nat.zero_testBit, hz'bit]
      split_ifs <;> first
        | rfl
        | (rw [hA2 w (by omega) (by omega), hw, ite_eq_left (by omega)])
    · intro w hw' hk
      rw [hz'bit, ite_eq_left (by simp only [iqR0, iqRb] at *; omega)]
      split_ifs with hwin
      · rfl
      · rw [hA1 w hw']
        split_ifs with hanc'
        · rfl
        · exact hClT w hw' hk hwin hanc'
    · intro w hw'
      have hb : iqQ v + iqRec v (m + 1 + 1) = iqCb v m + v "bAff" := by
        simp only [iqCb, iqRec, Nat.succ_mul]; omega
      rw [hz'bit]
      split_ifs with h1 h2
      · rfl
      · rw [hA2 w (by omega) h1]
        exact hR w (by omega) h1
      · rfl
    · show regVal 0 dim _ % 2 ^ iqQ v = addNx aenv v m a (z % 2 ^ iqQ v)
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, hz'bit]
      by_cases hi : i < iqQ v
      · rw [decide_eq_true hi, Bool.true_and, ite_eq_left (by simp only [iqR0, iqRb] at *; omega),
          addNx, regVal_testBit 0 _ hi, Nat.zero_add]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (Or.inl h1) h2
        · rw [hA1 i hi, ite_eq_left (by tauto)]
        · rw [hA1 i hi, ite_eq_right (fun h ↦ h2 (Or.inr h)), hdat i hi]
      · rw [decide_eq_false hi, Bool.false_and, addNx, Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le (regVal_lt _ _ _) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    · show regVal 0 dim _ / 2 ^ iqQ v = addRest aenv v dim m tape (z / 2 ^ iqQ v)
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_div_two_pow, hz'bit, addRest]
      by_cases hj : j < dim - iqQ v
      · rw [ite_eq_left (by omega), ite_eq_right (by simp only [iqWin, iqXw, iqQ] at *; omega),
          regVal_testBit 0 _ hj, Nat.zero_add, Nat.add_comm j, hA3 _ (by omega) (by omega)]
      · rw [ite_eq_right (by omega), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (regVal_lt _ _ _)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    · intro w hwd
      show addWord aenv tape v m 0 st.word w = _
      rw [blkWord_bit, Nat.zero_testBit, hz'bit, ite_eq_left hwd]
      split_ifs with hr hx
      · rw [hA2 w (by omega) hwd, hw, ite_eq_left hr]
      · have hwQ : w < iqQ v := by simp only [iqXw, iqQ] at hx ⊢; omega
        rw [hA1 w hwQ, ite_eq_right (by simp only [iqAnc]; omega)]
        have h := hWin (w - iqXw v) (by omega)
        rw [show iqXw v + (w - iqXw v) = w by omega] at h
        rw [h, hw, ite_eq_right (by simp only [iqR0, iqRb] at hwQ ⊢; omega), ite_eq_left hx]
      · rfl

/-- **The named premise of the callees, discharged**: `IqContracts` for the model the runs define,
at every point whose values meet the top `requires` and the four facts of the paper's point. -/
theorem iq_contracts (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat) (dim : Nat)
    (hv : ∀ s, s ≠ "dim" → (GExpr.var s).eval env0 aenv = v s) (A : IqAdm v)
    (hk2 : 2 ≤ v "kappa") (hd2 : 2 ≤ v "delta") (ht2 : 2 ≤ v "gTr") (hth : v "tcD0" ≤ v "hwid")
    (hdim : iqR0 v + iqNE v ≤ dim) : IqContracts dim aenv env0 v (iqMdl aenv v dim) :=
  ⟨iq_first aenv v dim (by have := A.mG; have := A.hw2; have := A.gw; omega) hdim,
    iq_add aenv env0 v dim hv A hk2 hd2 ht2 hth hdim, iq_init aenv v dim,
    fun z z' _ _ _ _ hd hr ↦ iq_inj aenv v dim z z' hd hr⟩

#verify_clean iq_aff_params
#verify_clean iq_aff_env
#verify_clean iq_add
#verify_clean iq_contracts

end FormalRV.Audit.IonQ.Compilation.Exact
