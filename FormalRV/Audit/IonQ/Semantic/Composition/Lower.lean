import FormalRV.Audit.IonQ.Semantic.Composition.Contracts
import FormalRV.QParam.ExE_Loops

/-!
# `ionq`, as parsed and as lowered

The program body is pinned statement by statement to its parse (`program_body`): the flip of the
flag, the Hadamards of the first window, the first lookup `iqQrom2(w0, …)` and the readout of its
`w0` bits, then for each of the `nWin` windows its Hadamards, the point addition
`iqAffineAdd(m, …)` and the readout of its `wWin` bits, and the flip of the flag again.  The
readouts are the shared readout text with the program's index expressions
(`Blocks/Lower.blkReadT`).

`prog_lower_at`: at a fuel where the two callees lower, the program lowers to `iqProgCom`;
`prog_lower`: with the two callees eventually lowered as the contracts state
(`Contracts.IqWindows`), so is the program; `c_eval_iqProgCom`: that command is the flip, the
shared window loop of `nWin + 1` windows (`Blocks/Loop.blkLoop`, window `k` of width `iqWid v k`)
and the flip.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Driver

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Descent.Passes (GAt)
open FormalRV.QParamSpecPPM.SourceExecution (At)
open FormalRV.QParamSpec.BasisRail (toBaseCom_seq)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets iqProgram)
open FormalRV.Audit.Shared.Semiclassical
open FormalRV.QParam.Ex1 (hBandCom)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.Audit.Shared.WordContract (call_args_any)
open FormalRV.Core.Symbolic (ScalarEnv)

/-! ## The parsed program, statement by statement -/

def eXw : GExpr := .add (.add (.mul (.lit 3) (.var "nb")) (.lit 9)) (.mul (.lit 2) (.var "gM"))

def eCtl : GExpr := .add eXw (.mul (.lit 2) (.var "w0"))

def eQ : GExpr :=
  .add (.add (.add (.mul (.lit 3) (.var "nb")) (.lit 10)) (.mul (.lit 2) (.var "gM")))
    (.mul (.lit 2) (.var "w0"))

/-- Window wire `i`. -/
def eWire : GExpr := .add eXw (.var "i")

def eRb : GExpr :=
  .add (.sub (.pow (.lit 2) (.var "w0")) (.lit 1)) (.mul (.var "nWin") (.var "bAff"))

/-- The record of readout bit `i` of the first window, and the guard `d` places below. -/
def eRec0 : GExpr := .add eQ (.add eRb (.var "i"))

def eGuard0 : GExpr := .add eQ (.sub (.add eRb (.var "i")) (.var "d"))

def eDep0 : GExpr := .mod (.var "i") (.add (.var "nb") (.lit 1))

/-- The record of readout bit `i` of window `m + 1`, and the guard `d` places below. -/
def ePosM : GExpr := .add (.add eRb (.var "w0")) (.mul (.var "m") (.var "wWin"))

def eRecM : GExpr := .add eQ (.add ePosM (.var "i"))

def eGuardM : GExpr := .add eQ (.sub (.add ePosM (.var "i")) (.var "d"))

def eDepM : GExpr :=
  .mod (.add (.add (.var "w0") (.mul (.var "m") (.var "wWin"))) (.var "i"))
    (.add (.var "nb") (.lit 1))

/-- The first lookup, as written. -/
def eFirst : Circ :=
  .call "iqQrom2" [.var "w0", .var "nb", eXw, .add eXw (.var "w0"),
    .add (.var "nb") (.lit 1), .lit 0, eCtl, .lit 0, .lit 0, eQ] (MapExpr.gen (.var "#i"))

/-- The point addition of window `m + 1`, as written. -/
def eAdd : Circ :=
  .call "iqAffineAdd" [.var "m",
    .add (.pow (.lit 2) (.var "w0")) (.mul (.var "m") (.pow (.lit 2) (.var "wWin"))),
    .add eQ (.add (.sub (.pow (.lit 2) (.var "w0")) (.lit 1)) (.mul (.var "m") (.var "bAff")))]
    (MapExpr.gen (.var "#i"))

/-- Window `m + 1`: its Hadamards, its point addition, its readout. -/
def eWin : Circ :=
  .seq (blkHadT eWire (.var "wWin"))
    (.seq eAdd (blkReadT eGuardM eWire eRecM eDepM (.var "wWin")))

def iqBody : Circ :=
  .seq (.X eCtl) (.seq (blkHadT eWire (.var "w0")) (.seq eFirst
    (.seq (blkReadT eGuard0 eWire eRec0 eDep0 (.var "w0"))
      (.seq (.forRange "m" (.lit 0) (.var "nWin") eWin) (.X eCtl)))))

/-- **The program is these statements, text for text.** -/
theorem program_body : iqProgram = iqBody := rfl

/-! ## The lowered program -/

/-- Window `m + 1`, lowered. -/
noncomputable def iqWinCom (dim : Nat) (v : String → Nat) (M : Nat → BaseCom dim) (m : Nat) :
    BaseCom dim :=
  Com.useq (hBandCom dim (iqXw v) (v "wWin"))
    (Com.useq (M (m + 1)) (qpeRead dim (iqXw v) (iqR0 v) (iqNA v) (v "w0" + m * v "wWin")
      (v "wWin")))

/-- The lowered program: the flip, the first window, the `nWin` windows, the flip. -/
noncomputable def iqProgCom (dim : Nat) (v : String → Nat) (M : Nat → BaseCom dim) :
    BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X (iqCtl v))) (Com.useq (hBandCom dim (iqXw v) (v "w0"))
    (Com.useq (M 0) (Com.useq (qpeRead dim (iqXw v) (iqR0 v) (iqNA v) 0 (v "w0"))
      (Com.useq (comAsc (iqWinCom dim v M) (v "nWin")) (Com.embedU (BaseUCom.X (iqCtl v)))))))

/-- The first window and `m` more run as the shared window loop of `m + 1` windows. -/
theorem c_eval_iqLoop (dim : Nat) (v : String → Nat) (M : Nat → BaseCom dim)
    (ρ : DensityMat dim) : ∀ m,
    c_eval (comAsc (iqWinCom dim v M) m)
        (c_eval (qpeRead dim (iqXw v) (iqR0 v) (iqNA v) 0 (v "w0"))
          (c_eval (M 0) (c_eval (hBandCom dim (iqXw v) (v "w0")) ρ))) =
      c_eval (blkLoop dim (iqXw v) (iqR0 v) (iqNA v) (iqWid v) M (m + 1)) ρ
  | 0 => by
      simp only [comAsc, blkLoop, c_eval_useq, c_eval_skip, iqWid_zero, blkPos]
  | m + 1 => by
      have h := c_eval_iqLoop dim v M ρ m
      rw [show blkLoop dim (iqXw v) (iqR0 v) (iqNA v) (iqWid v) M (m + 1 + 1) =
        Com.useq (blkLoop dim (iqXw v) (iqR0 v) (iqNA v) (iqWid v) M (m + 1))
          (Com.useq (hBandCom dim (iqXw v) (iqWid v (m + 1)))
            (Com.useq (M (m + 1)) (qpeRead dim (iqXw v) (iqR0 v) (iqNA v)
              (blkPos (iqWid v) (m + 1)) (iqWid v (m + 1))))) from rfl,
        c_eval_useq, ← h, iqWid_succ, iqPos_succ]
      simp only [comAsc, iqWinCom, c_eval_useq]

/-- **The lowered program is the flip, the shared window loop and the flip.** -/
theorem c_eval_iqProgCom (dim : Nat) (v : String → Nat) (M : Nat → BaseCom dim)
    (ρ : DensityMat dim) :
    c_eval (iqProgCom dim v M) ρ =
      c_eval (Com.embedU (BaseUCom.X (iqCtl v)))
        (c_eval (blkLoop dim (iqXw v) (iqR0 v) (iqNA v) (iqWid v) M (v "nWin" + 1))
          (c_eval (Com.embedU (BaseUCom.X (iqCtl v))) ρ)) := by
  rw [← c_eval_iqLoop]
  simp only [iqProgCom, c_eval_useq]

/-! ## The index expressions, evaluated -/

section Eval

variable {env : VarEnv} {v : String → Nat} (aenv : ArrEnv)

theorem eval_var (he : IqEnv env v) (s : String) (h1 : s ≠ "dim") (h2 : s ≠ "m") (h3 : s ≠ "i")
    (h4 : s ≠ "d") : (GExpr.var s).eval env aenv = v s := he s h1 h2 h3 h4

theorem eval_eXw (he : IqEnv env v) : eXw.eval env aenv = iqXw v := by
  show 3 * ScalarEnv.get env "nb" + 9 + 2 * ScalarEnv.get env "gM" = _
  rw [he "nb" (by decide) (by decide) (by decide) (by decide),
    he "gM" (by decide) (by decide) (by decide) (by decide)]

theorem eval_eCtl (he : IqEnv env v) : eCtl.eval env aenv = iqCtl v := by
  show eXw.eval env aenv + 2 * ScalarEnv.get env "w0" = _
  rw [eval_eXw aenv he, he "w0" (by decide) (by decide) (by decide) (by decide)]

theorem eval_eQ (he : IqEnv env v) : eQ.eval env aenv = iqQ v := by
  show 3 * ScalarEnv.get env "nb" + 10 + 2 * ScalarEnv.get env "gM" +
    2 * ScalarEnv.get env "w0" = _
  rw [he "nb" (by decide) (by decide) (by decide) (by decide),
    he "gM" (by decide) (by decide) (by decide) (by decide),
    he "w0" (by decide) (by decide) (by decide) (by decide)]

theorem eval_eRb (he : IqEnv env v) : eRb.eval env aenv = iqRb v := by
  show 2 ^ ScalarEnv.get env "w0" - 1 + ScalarEnv.get env "nWin" * ScalarEnv.get env "bAff" = _
  rw [he "w0" (by decide) (by decide) (by decide) (by decide),
    he "nWin" (by decide) (by decide) (by decide) (by decide),
    he "bAff" (by decide) (by decide) (by decide) (by decide)]

/-- The window wire under the binder `i`, and under `d` in front of it. -/
theorem eval_eWire (he : IqEnv env v) (i : Nat) :
    eWire.eval (("i", i) :: env) aenv = iqXw v + i := by
  show eXw.eval (("i", i) :: env) aenv + ScalarEnv.get (("i", i) :: env) "i" = _
  rw [eval_eXw aenv (he.cons "i" i (Or.inr (Or.inl rfl))), ScalarEnv.get_cons,
    ite_eq_left rfl]

theorem eval_eWire_d (he : IqEnv env v) (i t : Nat) :
    eWire.eval (("d", 1 + t) :: ("i", i) :: env) aenv = iqXw v + i := by
  show eXw.eval (("d", 1 + t) :: ("i", i) :: env) aenv +
    ScalarEnv.get (("d", 1 + t) :: ("i", i) :: env) "i" = _
  rw [eval_eXw aenv ((he.cons "i" i (Or.inr (Or.inl rfl))).cons "d" (1 + t) (Or.inr (Or.inr rfl))),
    FormalRV.Core.Symbolic.ScalarEnv.get_cons, ite_eq_right (by decide),
    FormalRV.Core.Symbolic.ScalarEnv.get_cons, ite_eq_left rfl]

end Eval

/-! ## The readouts, lowered -/

/-- The first window's readout lowers to `qpeRead` from position `0`. -/
theorem read0_lower (dim N : Nat) (aenv : ArrEnv) (env venv : VarEnv) (v : String → Nat)
    (he : IqEnv env v) :
    (elabAt iqGadgets aenv (N + 6) env
        (blkReadT eGuard0 eWire eRec0 eDep0 (.var "w0"))).toBaseCom aenv dim venv 0 =
      some (qpeRead dim (iqXw v) (iqR0 v) (iqNA v) 0 (v "w0")) := by
  have hi : ∀ i, IqEnv (("i", i) :: env) v := fun i ↦ he.cons "i" i (Or.inr (Or.inl rfl))
  have hd : ∀ i t, IqEnv (("d", 1 + t) :: ("i", i) :: env) v :=
    fun i t ↦ (hi i).cons "d" (1 + t) (Or.inr (Or.inr rfl))
  refine blkReadT_qpe iqGadgets dim N aenv env venv eGuard0 eWire eRec0 eDep0 (.var "w0")
    (he "w0" (by decide) (by decide) (by decide) (by decide)) (fun i ↦ ?_) (fun i t ht ↦ ?_)
    (eval_eWire_d aenv he) (eval_eWire aenv he) (fun i ↦ ?_)
  · show ScalarEnv.get (("i", i) :: env) "i" % (ScalarEnv.get (("i", i) :: env) "nb" + 1) = _
    rw [FormalRV.Core.Symbolic.ScalarEnv.get_cons, ite_eq_left rfl,
      hi i "nb" (by decide) (by decide) (by decide) (by decide), Nat.zero_add]
  · show eQ.eval _ aenv + (eRb.eval _ aenv + ScalarEnv.get (("d", 1 + t) :: ("i", i) :: env) "i" -
      ScalarEnv.get (("d", 1 + t) :: ("i", i) :: env) "d") = _
    rw [eval_eQ aenv (hd i t), eval_eRb aenv (hd i t), FormalRV.Core.Symbolic.ScalarEnv.get_cons,
      ite_eq_right (by decide), FormalRV.Core.Symbolic.ScalarEnv.get_cons, ite_eq_left rfl,
      FormalRV.Core.Symbolic.ScalarEnv.get_cons, ite_eq_left rfl]
    have := Nat.mod_le (0 + i) (iqNA v)
    have hR : iqR0 v = iqQ v + iqRb v := rfl
    omega
  · show eQ.eval _ aenv + (eRb.eval _ aenv + ScalarEnv.get (("i", i) :: env) "i") = _
    rw [eval_eQ aenv (hi i), eval_eRb aenv (hi i), FormalRV.Core.Symbolic.ScalarEnv.get_cons,
      ite_eq_left rfl]
    have hR : iqR0 v = iqQ v + iqRb v := rfl
    omega

/-- The readout of window `k + 1` lowers to `qpeRead` from position `w0 + k·wWin`. -/
theorem readM_lower (dim N : Nat) (aenv : ArrEnv) (env venv : VarEnv) (v : String → Nat)
    (he : IqEnv env v) (k : Nat) :
    (elabAt iqGadgets aenv (N + 6) (("m", k) :: env)
        (blkReadT eGuardM eWire eRecM eDepM (.var "wWin"))).toBaseCom aenv dim venv 0 =
      some (qpeRead dim (iqXw v) (iqR0 v) (iqNA v) (v "w0" + k * v "wWin") (v "wWin")) := by
  have hm : IqEnv (("m", k) :: env) v := he.cons "m" k (Or.inl rfl)
  have hi : ∀ i, IqEnv (("i", i) :: ("m", k) :: env) v :=
    fun i ↦ hm.cons "i" i (Or.inr (Or.inl rfl))
  have hd : ∀ i t, IqEnv (("d", 1 + t) :: ("i", i) :: ("m", k) :: env) v :=
    fun i t ↦ (hi i).cons "d" (1 + t) (Or.inr (Or.inr rfl))
  have hpos : ∀ e : VarEnv, IqEnv e v → ScalarEnv.get e "m" = k →
      ePosM.eval e aenv = iqRb v + v "w0" + k * v "wWin" := by
    intro e hev hmk
    show eRb.eval e aenv + ScalarEnv.get e "w0" + ScalarEnv.get e "m" * ScalarEnv.get e "wWin" = _
    rw [eval_eRb aenv hev, hev "w0" (by decide) (by decide) (by decide) (by decide),
      hev "wWin" (by decide) (by decide) (by decide) (by decide), hmk]
  have hmi : ∀ i, ScalarEnv.get (("i", i) :: ("m", k) :: env) "m" = k := fun i ↦ by
    rw [FormalRV.Core.Symbolic.ScalarEnv.get_cons, ite_eq_right (by decide),
      FormalRV.Core.Symbolic.ScalarEnv.get_cons, ite_eq_left rfl]
  have hmd : ∀ i t, ScalarEnv.get (("d", 1 + t) :: ("i", i) :: ("m", k) :: env) "m" = k :=
    fun i t ↦ by
      rw [FormalRV.Core.Symbolic.ScalarEnv.get_cons, ite_eq_right (by decide), hmi]
  refine blkReadT_qpe iqGadgets dim N aenv (("m", k) :: env) venv eGuardM eWire eRecM eDepM
    (.var "wWin") (hm "wWin" (by decide) (by decide) (by decide) (by decide)) (fun i ↦ ?_)
    (fun i t ht ↦ ?_) (eval_eWire_d aenv hm) (eval_eWire aenv hm) (fun i ↦ ?_)
  · show (ScalarEnv.get (("i", i) :: ("m", k) :: env) "w0" +
        ScalarEnv.get (("i", i) :: ("m", k) :: env) "m" *
          ScalarEnv.get (("i", i) :: ("m", k) :: env) "wWin" +
        ScalarEnv.get (("i", i) :: ("m", k) :: env) "i") %
      (ScalarEnv.get (("i", i) :: ("m", k) :: env) "nb" + 1) = _
    rw [hmi, hi i "w0" (by decide) (by decide) (by decide) (by decide),
      hi i "wWin" (by decide) (by decide) (by decide) (by decide),
      hi i "nb" (by decide) (by decide) (by decide) (by decide),
      FormalRV.Core.Symbolic.ScalarEnv.get_cons, ite_eq_left rfl]
  · show eQ.eval _ aenv + (ePosM.eval _ aenv +
        ScalarEnv.get (("d", 1 + t) :: ("i", i) :: ("m", k) :: env) "i" -
      ScalarEnv.get (("d", 1 + t) :: ("i", i) :: ("m", k) :: env) "d") = _
    rw [eval_eQ aenv (hd i t), hpos _ (hd i t) (hmd i t), FormalRV.Core.Symbolic.ScalarEnv.get_cons,
      ite_eq_right (by decide), FormalRV.Core.Symbolic.ScalarEnv.get_cons, ite_eq_left rfl,
      FormalRV.Core.Symbolic.ScalarEnv.get_cons, ite_eq_left rfl]
    have := Nat.mod_le (v "w0" + k * v "wWin" + i) (iqNA v)
    have hR : iqR0 v = iqQ v + iqRb v := rfl
    omega
  · show eQ.eval _ aenv + (ePosM.eval _ aenv +
      ScalarEnv.get (("i", i) :: ("m", k) :: env) "i") = _
    rw [eval_eQ aenv (hi i), hpos _ (hi i) (hmi i), FormalRV.Core.Symbolic.ScalarEnv.get_cons,
      ite_eq_left rfl]
    have hR : iqR0 v = iqQ v + iqRb v := rfl
    omega

/-! ## The program, lowered -/

/-- **The program lowers to the flip, the windows and the flip**, at a fuel where both callees
lower. -/
theorem prog_lower_at (dim fuel f0 : Nat) (aenv : ArrEnv) (env0 venv : VarEnv)
    (v : String → Nat) (Mf : Nat → BaseCom dim)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name)
    (hl0 : (elabAt iqGadgets aenv ((fuel + 11) + f0) env0 (firstCall v)).toBaseCom aenv dim venv
      0 = some (Mf 0))
    (hlw : ∀ m < v "nWin",
      (elabAt iqGadgets aenv ((fuel + 6) + f0) (("m", m) :: env0) (addCall v m)).toBaseCom aenv
        dim venv 0 = some (Mf (m + 1))) :
    (elabAt iqGadgets aenv (fuel + f0 + 14) env0 iqProgram).toBaseCom aenv dim venv 0 =
      some (iqProgCom dim v Mf) := by
  have e : IqEnv env0 v := fun name hn _ _ _ ↦ hargs name hn
  rw [program_body, show fuel + f0 + 14 = (fuel + f0 + 13) + 1 by rfl, iqBody,
    FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show fuel + f0 + 13 = (fuel + f0 + 12) + 1 by rfl, FormalRV.QParam.elab_X,
      eval_eCtl aenv e]
    simp [Circ.toBaseCom, FormalRV.Core.Symbolic.NExpr.eval]
  rw [show fuel + f0 + 13 = (fuel + f0 + 12) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show fuel + f0 + 12 = (fuel + f0 + 10) + 2 by rfl]
    exact blkHadT_lower iqGadgets dim _ aenv env0 venv eWire (.var "w0")
      (e "w0" (by decide) (by decide) (by decide) (by decide)) (eval_eWire aenv e)
  rw [show fuel + f0 + 12 = (fuel + f0 + 11) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · -- the first lookup
    rw [show fuel + f0 + 11 = (fuel + f0 + 10) + 1 by rfl, eFirst,
      call_args_any iqGadgets "iqQrom2" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
        [v "w0", v "nb", iqXw v, iqAnc v, v "nb" + 1, 0, iqCtl v, 0, 0, iqQ v]
        (by
          simp only [List.map_cons, List.map_nil]
          rw [eval_var aenv e "w0" (by decide) (by decide) (by decide) (by decide),
            eval_var aenv e "nb" (by decide) (by decide) (by decide) (by decide),
            eval_eXw aenv e, eval_eCtl aenv e, eval_eQ aenv e]
          have h1 : (GExpr.add eXw (.var "w0")).eval env0 aenv = iqAnc v := by
            show eXw.eval env0 aenv + ScalarEnv.get env0 "w0" = _
            rw [eval_eXw aenv e, e "w0" (by decide) (by decide) (by decide) (by decide)]
          have h2 : (GExpr.add (.var "nb") (.lit 1)).eval env0 aenv = v "nb" + 1 := by
            show ScalarEnv.get env0 "nb" + 1 = _
            rw [e "nb" (by decide) (by decide) (by decide) (by decide)]
          rw [h1, h2]
          rfl)]
    rw [show fuel + f0 + 10 + 1 = (fuel + 11) + f0 by omega]
    exact hl0
  rw [show fuel + f0 + 11 = (fuel + f0 + 10) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show fuel + f0 + 10 = (fuel + f0 + 4) + 6 by rfl]
    exact read0_lower dim _ aenv env0 venv v e
  rw [show fuel + f0 + 10 = (fuel + f0 + 9) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · -- the windows
    rw [show fuel + f0 + 9 = (fuel + f0 + 8) + 1 by rfl, FormalRV.QParam.elab_forRange]
    have hn : (GExpr.var "nWin").eval env0 aenv - (GExpr.lit 0).eval env0 aenv = v "nWin" := by
      show ScalarEnv.get env0 "nWin" - 0 = _
      rw [e "nWin" (by decide) (by decide) (by decide) (by decide), Nat.sub_zero]
    rw [hn]
    refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
    have ek : IqEnv (("m", k) :: env0) v := e.cons "m" k (Or.inl rfl)
    simp only [show (GExpr.lit 0).eval env0 aenv = 0 from rfl, Nat.zero_add]
    rw [show fuel + f0 + 8 = (fuel + f0 + 7) + 1 by rfl, eWin, FormalRV.QParam.elab_seq]
    refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
    · rw [show fuel + f0 + 7 = (fuel + f0 + 5) + 2 by rfl]
      exact blkHadT_lower iqGadgets dim _ aenv _ venv eWire (.var "wWin")
        (ek "wWin" (by decide) (by decide) (by decide) (by decide)) (eval_eWire aenv ek)
    rw [show fuel + f0 + 7 = (fuel + f0 + 6) + 1 by rfl, FormalRV.QParam.elab_seq]
    refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
    · rw [show fuel + f0 + 6 = (fuel + f0 + 5) + 1 by rfl, eAdd,
        call_args_any iqGadgets "iqAffineAdd" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
          [k, 2 ^ v "w0" + k * 2 ^ v "wWin", iqQ v + (2 ^ v "w0" - 1 + k * v "bAff")]
          (by
            simp only [List.map_cons, List.map_nil]
            have hmk : ScalarEnv.get (("m", k) :: env0) "m" = k := by
              rw [FormalRV.Core.Symbolic.ScalarEnv.get_cons, ite_eq_left rfl]
            have h1 : (GExpr.var "m").eval (("m", k) :: env0) aenv = k := hmk
            have h2 : (GExpr.add (.pow (.lit 2) (.var "w0"))
                (.mul (.var "m") (.pow (.lit 2) (.var "wWin")))).eval (("m", k) :: env0) aenv =
                2 ^ v "w0" + k * 2 ^ v "wWin" := by
              show 2 ^ ScalarEnv.get (("m", k) :: env0) "w0" +
                ScalarEnv.get (("m", k) :: env0) "m" *
                  2 ^ ScalarEnv.get (("m", k) :: env0) "wWin" = _
              rw [hmk, ek "w0" (by decide) (by decide) (by decide) (by decide),
                ek "wWin" (by decide) (by decide) (by decide) (by decide)]
            have h3 : (GExpr.add eQ (.add (.sub (.pow (.lit 2) (.var "w0")) (.lit 1))
                (.mul (.var "m") (.var "bAff")))).eval (("m", k) :: env0) aenv =
                iqQ v + (2 ^ v "w0" - 1 + k * v "bAff") := by
              show eQ.eval (("m", k) :: env0) aenv +
                (2 ^ ScalarEnv.get (("m", k) :: env0) "w0" - 1 +
                  ScalarEnv.get (("m", k) :: env0) "m" *
                    ScalarEnv.get (("m", k) :: env0) "bAff") = _
              rw [eval_eQ aenv ek, hmk, ek "w0" (by decide) (by decide) (by decide) (by decide),
                ek "bAff" (by decide) (by decide) (by decide) (by decide)]
            rw [h1, h2, h3])]
      rw [show fuel + f0 + 5 + 1 = (fuel + 6) + f0 by omega]
      exact hlw k hk
    · rw [show fuel + f0 + 6 = (fuel + f0) + 6 by rfl]
      exact readM_lower dim _ aenv env0 venv v e k
  · rw [show fuel + f0 + 9 = (fuel + f0 + 8) + 1 by rfl, FormalRV.QParam.elab_X,
      eval_eCtl aenv e]
    simp [Circ.toBaseCom, FormalRV.Core.Symbolic.NExpr.eval]

/-- **The program eventually lowers to the flip, the windows and the flip**, both callees as the
contracts state. -/
theorem prog_lower (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (v : String → Nat)
    (P : Nat → BaseCom dim → Prop)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name)
    (hcon : IqWindows dim aenv env0 v P) :
    ∃ M : Nat → BaseCom dim, (∀ k < v "nWin" + 1, P k (M k)) ∧
      GAt iqGadgets aenv dim env0 0 iqProgram (iqProgCom dim v M) := by
  -- the callees, each from its own fuel on
  obtain ⟨M0, ⟨f1, hl0⟩, hP0⟩ := hcon.first
  have hw : ∀ m, ∃ (M : BaseCom dim) (f : Nat), m < v "nWin" →
      (∀ g, f ≤ g → At iqGadgets g aenv dim (("m", m) :: env0) 0 (addCall v m) M) ∧
        P (m + 1) M := by
    intro m
    by_cases hm : m < v "nWin"
    · obtain ⟨M, ⟨f, hf⟩, h2⟩ := hcon.add m hm
      exact ⟨M, f, fun _ ↦ ⟨hf, h2⟩⟩
    · exact ⟨Com.cskip, 0, fun h ↦ absurd h hm⟩
  choose Mw fw hMw using hw
  -- a fuel above every callee's
  obtain ⟨f0, hf1, hfw⟩ : ∃ f0, f1 ≤ f0 ∧ ∀ m < v "nWin", fw m ≤ f0 :=
    ⟨max f1 ((Finset.range (v "nWin")).sup fw), le_max_left _ _, fun m hm ↦
      le_trans (Finset.le_sup (Finset.mem_range.mpr hm)) (le_max_right _ _)⟩
  obtain ⟨Mf, hMf⟩ : ∃ Mf : Nat → BaseCom dim, Mf = fun k ↦ if k = 0 then M0 else Mw (k - 1) :=
    ⟨_, rfl⟩
  have hM0 : Mf 0 = M0 := by rw [hMf]; simp
  have hMs : ∀ m, Mf (m + 1) = Mw m := fun m ↦ by rw [hMf]; simp
  refine ⟨Mf, fun k hk ↦ ?_, f0 + 14, fun g hg venv ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, hM0]; exact hP0
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hMs]
      exact (hMw m (by omega)).2
  · obtain ⟨fuel, rfl⟩ : ∃ fuel, g = fuel + f0 + 14 := ⟨g - f0 - 14, by omega⟩
    refine prog_lower_at dim fuel f0 aenv env0 venv v Mf hargs ?_ (fun m hm ↦ ?_)
    · rw [hM0]
      exact hl0 _ (by omega) venv
    · rw [hMs]
      exact (hMw m hm).1 _ (le_trans (hfw m hm) (by omega)) venv

#verify_clean program_body
#verify_clean c_eval_iqLoop
#verify_clean c_eval_iqProgCom
#verify_clean read0_lower
#verify_clean readM_lower
#verify_clean prog_lower_at
#verify_clean prog_lower

end FormalRV.Audit.IonQ.Driver
