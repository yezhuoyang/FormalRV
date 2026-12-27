import FormalRV.Audit.Jacinto2026.Semantic.Composition.LookupLower
import FormalRV.Audit.Semantic.Shared.Lookup.Unlookup

/-!
# The measured unlookup, lowered

`jcUnlookup`'s parts lower to the shared measured unlookup's (`Shared/Lookup/Unlookup`): the
`X`-measurement of the looked-up register `jcMeasureX` to GE2021's `relLoop0` (`measX_lower`), the
unary encoding `jcUnaryInit` to `unaryInitCom` (`uinit_lower`) and its measured release
`jcUnaryDeinit` to `unaryDeinitCom` (`udeinit_lower`).  The whole gadget `jcUnlookup(D + 1, sB, tOff,
cb)`, its globals `bits`, `tBase`, `wExp`, `expWire`, `cBase` read from the environment, lowers to
those parts with the AND ladder and the `2^(D+1)` steps of the flat sweep in between (`unl_lower`,
`jcUnlCom`): the sweep's address is the source register `[sB, sB + D]`, its ladder on
`[cBase + 2^wExp, …)`, its leaf the phase leaf over the table entries `T[tOff + j + 2^wExp b]`, its
records level-grouped from `cb + bits` (`levelRec`).  Its channel is the shared `unlookupCom`'s
(`jcUnl_eval`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Jacinto2026.Semantic (jcGadgets)
open FormalRV.Audit.Shared.UnaryQROM (unaryInitCom initCell unaryDeinitCom deinitCell dRec ladCell
  togCell relStep flatStep flatCom ctlQ phaseLeaf unlMask levelRec phaseLeaf_lower unlookupCom
  unlPhaseCom)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.QParamSpec.BasisRail (toBaseCom_seq)
open FormalRV.QParamSpec.BasisCZ (czCom czUCom)
open GEWordContract (relLoop0 relCell0 relCell)

/-- the gadget's control of level `k`'s AND, `(1 - (k+2)//hq)·(anc + k + 1) + ((k+2)//hq)·msb`, is
the flat iteration's `ctlQ` at `k + 1` -/
theorem jcCtl_eval (anc msb D k : Nat) (hk : k < D) :
    (1 - (k + 2) / (D + 1)) * (anc + k + 1) + (k + 2) / (D + 1) * msb = ctlQ anc msb D (k + 1) := by
  unfold ctlQ
  by_cases h : k + 1 < D
  · rw [ite_eq_left h, Nat.div_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right h, show k + 2 = D + 1 by omega, Nat.div_self (by omega)]
    omega

/-- the leaf's control, `(1 - 1//hq)·anc + (1//hq)·msb`, is `ctlQ` at `0` -/
theorem jcCtl0_eval (anc msb D : Nat) : (1 - 1 / (D + 1)) * anc + 1 / (D + 1) * msb = ctlQ anc msb D 0 := by
  unfold ctlQ
  by_cases h : 0 < D
  · rw [ite_eq_left h, Nat.div_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right h, show D = 0 by omega]
    omega

/-- `jcCtl_eval` at a window `hq = D + 1`, as the admission obligations state it -/
theorem jcCtl_pos (anc msb hq k : Nat) (hk : k + 1 < hq) :
    (1 - (k + 2) / hq) * (anc + k + 1) + (k + 2) / hq * msb = ctlQ anc msb (hq - 1) (k + 1) := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show hq ≠ 0 by omega)
  rw [Nat.add_sub_cancel]
  exact jcCtl_eval anc msb D k (by omega)

/-- `jcCtl0_eval` at a window `hq = D + 1` -/
theorem jcCtl0_pos (anc msb hq : Nat) (h : hq ≠ 0) :
    (1 - 1 / hq) * anc + 1 / hq * msb = ctlQ anc msb (hq - 1) 0 := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h
  rw [Nat.add_sub_cancel]
  exact jcCtl0_eval anc msb D

section Lower

variable (aenv : ArrEnv) (env venv : VarEnv) (dim : Nat)

/-- `jcMeasureX(W, tB, cb)`: each wire of `[tB, tB + W)` measured in the `X` basis into
`cb + i` and reset -/
theorem measX_lower (W tB cb F : Nat) :
    (elabAt jcGadgets aenv (F + 8) env
        (.call "jcMeasureX" ([W, tB, cb].map GExpr.lit) MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (relLoop0 (tB + ·) cb W) := by
  rw [show F + 8 = (F + 7) + 1 by rfl, FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
  simp only [Circ.substE]
  rw [show F + 7 = (F + 6) + 1 by rfl, FormalRV.QParam.elab_forRange]
  simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, List.zip, List.zipWith,
    List.map, List.find?, Nat.sub_zero]
  rw [relLoop0, ← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
  gate_simp
  simp [relCell0, FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell]

/-- `jcUnaryInit(L, aB, uB)`: the unary encoding of `[aB, aB + L)` into `[uB, uB + 2^L)` -/
theorem uinit_lower (L aB uB F : Nat) :
    (elabAt jcGadgets aenv (F + 8) env
        (.call "jcUnaryInit" ([L, aB, uB].map GExpr.lit) MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (unaryInitCom aB uB L) := by
  rw [show F + 8 = (F + 7) + 1 by rfl, FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
  simp only [Circ.substE]
  rw [show F + 7 = (F + 6) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ (by gate_simp) ?_
  rw [show F + 6 = (F + 5) + 1 by rfl, FormalRV.QParam.elab_forRange]
  simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, List.zip, List.zipWith,
    List.map, List.find?, Nat.sub_zero]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun j hj ↦ ?_)
  rw [show F + 5 = (F + 4) + 1 by rfl, FormalRV.QParam.elab_forRange]
  simp [FormalRV.Symbolic.NExpr.eval]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun p hp ↦ ?_)
  gate_simp
  simp [initCell]

/-- `jcUnaryDeinit(L, aB, uB, cb)`: the measured release of the unary register -/
theorem udeinit_lower (L aB uB cb F : Nat) :
    (elabAt jcGadgets aenv (F + 12) env
        (.call "jcUnaryDeinit" ([L, aB, uB, cb].map GExpr.lit) MapExpr.idM)).toBaseCom aenv dim
      venv 0 = some (unaryDeinitCom aB uB L cb) := by
  rw [show F + 12 = (F + 11) + 1 by rfl,
    FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
  simp only [Circ.substE]
  rw [show F + 11 = (F + 10) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ (by gate_simp)
  rw [show F + 10 = (F + 9) + 1 by rfl, FormalRV.QParam.elab_forRange]
  simp [FormalRV.Symbolic.NExpr.eval]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun jj hjj ↦ ?_)
  rw [show F + 9 = (F + 8) + 1 by rfl, FormalRV.QParam.elab_forRange]
  simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun p hp ↦ ?_)
  gate_simp
  have hjj' : jj < L := by simpa [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst] using! hjj
  rw [show aB + L - 1 - jj = aB + (L - 1 - jj) by omega]
  simp [deinitCell, dRec, relCell, czCom, czUCom,
    FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell]

/-- the lowered `jcUnlookup(D + 1, sB, tOff, cb)`: the measurement, the encoding, the ladder, the
`2^(D+1)` steps of the flat sweep and the release -/
noncomputable def jcUnlCom (W tB L eB cB D sB tOff cb : Nat) : BaseCom dim :=
  Com.useq (relLoop0 (tB + ·) cb W) (Com.useq (unaryInitCom eB cB L)
    (Com.useq (comAsc (fun i ↦ ladCell (sB + ·) (cB + 2 ^ L) (sB + D) D (D - 1 - i)) D)
      (Com.useq (comAsc (flatStep (sB + ·) (cB + 2 ^ L) (sB + D) D
          (phaseLeaf (unlMask L (jcEntry aenv tOff)) W cb cB (2 ^ L)) (levelRec (cb + W) D))
          (2 ^ (D + 1)))
        (unaryDeinitCom eB cB L (cb + W + 2 ^ (D + 1) - 2)))))

/-- **`jcUnlookup` lowers to the measured unlookup's parts** -/
theorem unl_lower (W tB L eB cB D sB tOff cb F : Nat)
    (hW : (GExpr.var "bits").eval env aenv = W) (htB : (GExpr.var "tBase").eval env aenv = tB)
    (hL : (GExpr.var "wExp").eval env aenv = L) (heB : (GExpr.var "expWire").eval env aenv = eB)
    (hcB : (GExpr.var "cBase").eval env aenv = cB) :
    (elabAt jcGadgets aenv (F + 40) env
        (.call "jcUnlookup" ([D + 1, sB, tOff, cb].map GExpr.lit) MapExpr.idM)).toBaseCom aenv dim
      venv 0 = some (jcUnlCom aenv dim W tB L eB cB D sB tOff cb) := by
  simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv] at hW htB hL heB hcB
  rw [show F + 40 = (F + 39) + 1 by rfl, FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
  simp only [Circ.substE]
  rw [show F + 39 = (F + 38) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 38 = (F + 37) + 1 by rfl, call_lits aenv env rfl _ [W, tB, cb] (M' := MapExpr.idM)
      (by rfl) rfl (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, hW, htB]) _
      rfl]
    exact measX_lower aenv env venv dim W tB cb (F + 30)
  rw [show F + 38 = (F + 37) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 37 = (F + 36) + 1 by rfl, call_lits aenv env rfl _ [L, eB, cB] (M' := MapExpr.idM)
      (by rfl) rfl (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, hL, heB, hcB])
      _ rfl]
    exact uinit_lower aenv env venv dim L eB cB (F + 29)
  rw [show F + 37 = (F + 36) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 36 = (F + 35) + 1 by rfl, FormalRV.QParam.elab_forRangeDown,
      FormalRV.QParam.ExE.unrollDown_eq_unrollAsc_rev]
    simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]
    refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun i hi ↦ ?_)
    gate_simp
    simp only [hcB, hL, ladCell, jcCtl_eval _ _ _ _ (show D - 1 - i < D by omega)]
  rw [show F + 36 = (F + 35) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 35 = (F + 34) + 1 by rfl, FormalRV.QParam.elab_forRange]
    simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]
    refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun t ht ↦ ?_)
    rw [flatStep, show F + 34 = (F + 33) + 1 by rfl, FormalRV.QParam.elab_seq]
    refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
    · rw [show F + 33 = (F + 29) + 4 by rfl]
      refine phaseLeaf_lower jcGadgets dim (F + 29) aenv _ venv _ _ _ _ _ _ _ W cb cB (2 ^ L) _ _
        (by simp [FormalRV.Symbolic.NExpr.eval, hL]) (fun j ↦ by simp [FormalRV.Symbolic.NExpr.eval, hW])
        (fun j k ↦ by simp [FormalRV.Symbolic.NExpr.eval]) (fun j k ↦ ?_)
        (fun j ↦ ?_) (fun j ↦ by simp [FormalRV.Symbolic.NExpr.eval, hcB]) rfl
      · simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval,
          unlMask, jcEntry, hL]
        rw [← Nat.add_assoc]
        unfold FormalRV.Symbolic.tableOf
        cases List.find? (fun p => p.1 == "T") aenv <;> rfl
      · simp [FormalRV.Symbolic.NExpr.eval, hcB, hL]
        exact jcCtl0_eval _ _ _
    rw [show F + 33 = (F + 32) + 1 by rfl, FormalRV.QParam.elab_seq]
    refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
    · rw [show F + 32 = (F + 31) + 1 by rfl, FormalRV.QParam.elab_forRange]
      simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]
      refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
      rw [show F + 31 = (F + 30) + 1 by rfl, FormalRV.QParam.elab_ite]
      by_cases hc : (t + 1) % 2 ^ (k + 1) = 0
      · simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval, hc]
        gate_simp
        simp only [hcB, hL, hW, jcCtl_eval _ _ _ _ hk]
        simp [relStep, togCell, levelRec, FormalRV.Examples.Lookup.SegCohGeneric.blockComg,
          FormalRV.Examples.Lookup.SegCohGeneric.bodyComg]
      · simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval, hc]
        gate_simp
    rw [show F + 32 = (F + 31) + 1 by rfl, FormalRV.QParam.elab_seq]
    refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
    · rw [show F + 31 = (F + 30) + 1 by rfl, FormalRV.QParam.elab_ite]
      by_cases hc : (t + 1) % 2 ^ D = 0
      · simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval, hc]
        gate_simp
      · simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval, hc]
        gate_simp
    rw [show F + 31 = (F + 30) + 1 by rfl, FormalRV.QParam.elab_seq]
    refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
    · rw [show F + 30 = (F + 29) + 1 by rfl, FormalRV.QParam.elab_forRange]
      simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]
      refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
      rw [show F + 29 = (F + 28) + 1 by rfl, FormalRV.QParam.elab_ite]
      by_cases hc1 : (t + 1) % 2 ^ k = 0
      · simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval, hc1]
        rw [show F + 28 = (F + 27) + 1 by rfl, FormalRV.QParam.elab_ite]
        by_cases hc2 : (t + 1) % 2 ^ (k + 1) = 0
        · simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval, hc2]
          gate_simp
        · simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval, hc2]
          gate_simp
          simp only [hcB, hL, jcCtl_eval _ _ _ _ hk, togCell]
      · simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval, hc1]
        gate_simp
    rw [show F + 30 = (F + 29) + 1 by rfl, FormalRV.QParam.elab_ite]
    by_cases hc : (t + 1) % 2 ^ (D + 1) = 0
    · simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval, hc]
      gate_simp
    · simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval, hc]
      rw [show F + 29 = (F + 28) + 1 by rfl, FormalRV.QParam.elab_forRangeDown,
        FormalRV.QParam.ExE.unrollDown_eq_unrollAsc_rev]
      simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]
      refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun i hi ↦ ?_)
      rw [show F + 28 = (F + 27) + 1 by rfl, FormalRV.QParam.elab_ite]
      by_cases hc' : (t + 1) % 2 ^ (D - 1 - i + 1) = 0
      · simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval, hc']
        gate_simp
        simp only [hcB, hL, ladCell, jcCtl_eval _ _ _ _ (show D - 1 - i < D by omega)]
      · simp [GPred.eval, GPred.subst, FormalRV.Symbolic.NExpr.subst, FormalRV.Symbolic.NExpr.eval, hc']
        gate_simp
  · rw [show F + 35 = (F + 34) + 1 by rfl, call_lits aenv env rfl _
      [L, eB, cB, cb + W + 2 ^ (D + 1) - 2] (M' := MapExpr.idM) (by rfl) rfl
      (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, hW, hL, heB, hcB]) _ rfl]
    exact udeinit_lower aenv env venv dim L eB cB _ (F + 23)

/-- the lowered command is the shared measured unlookup -/
theorem jcUnl_eval (W tB L eB cB D sB tOff cb : Nat) (ρ : DensityMat dim) :
    c_eval (jcUnlCom aenv dim W tB L eB cB D sB tOff cb) ρ =
      c_eval (unlookupCom (dim := dim) (tB + ·) W cb eB L cB (sB + ·) (cB + 2 ^ L) (sB + D) D
        (levelRec (cb + W) D) (cb + W + 2 ^ (D + 1) - 2) (jcEntry aenv tOff)) ρ := by
  simp only [jcUnlCom, unlookupCom, unlPhaseCom, flatCom, c_eval_useq]

end Lower

#verify_clean unl_lower
#verify_clean jcUnl_eval
#verify_clean measX_lower
#verify_clean uinit_lower
#verify_clean udeinit_lower

end FormalRV.Audit.Jacinto2026.Driver
