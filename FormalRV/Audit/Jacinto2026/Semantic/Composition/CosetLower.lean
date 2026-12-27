import FormalRV.Audit.Jacinto2026.Semantic.Composition.LookupLower
import FormalRV.Audit.Semantic.Shared.Preparation.SemiCoset.Loop
import FormalRV.Examples.Lookup.SegCohLowering

/-!
# The coset initialiser, lowered

`jcCosetInit`'s parts lower to the shared semiclassical preparation's
(`Shared/Preparation/SemiCoset`, `Shared/Arithmetic/ConstCarry`): the measured reverse sweep
`jcScUncompute` to the adder's reverse cells (`uncompute_lower`), the controlled constant adder
`jcScCtrlAddConst(nL, odd, r, …)` to `ctrlAddCom` with the constant `KC[r]` (`ctrlAdd_lower`; its
`odd` argument is that constant's low bit), the comparator `jcScComparePhase(nL, r, …)` to
`cmpCom` with `KCbar[r]` (`cmp_lower`), and the initialiser `jcCosetInit(nL, nc, N, zB, ctl, cB,
cb)`, where the tables hold `KC[k] = 2^k·N` and `KCbar[k] = 2^nL − 2^k·N` below `nc`, to the
preparation's `nc` steps `cosetCom` (`coset_lower`).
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
open FormalRV.QParam.ExE (comAsc)
open FormalRV.QParamSpec.BasisRail (toBaseCom_seq)
open FormalRV.QParamSpec.BasisCZ (czCom czUCom)
open FormalRV.Audit.Shared.ConstCarry
open FormalRV.Audit.Shared.SemiCoset (stepCom cosetStep cosetCom)

/-- the table `KC` -/
abbrev kcT (aenv : ArrEnv) (r : Nat) : Nat := FormalRV.Symbolic.tableOf aenv "KC" r

/-- the table `KCbar` -/
abbrev kcbT (aenv : ArrEnv) (r : Nat) : Nat := FormalRV.Symbolic.tableOf aenv "KCbar" r

section Lower

variable (aenv : ArrEnv) (env venv : VarEnv) (dim : Nat)

/-- `jcScUncompute(nL, r, ctl, zB, cB, cb)`: the adder's reverse cells `nL − 2 − k`, recording
on `cb + k` -/
theorem uncompute_lower (nL r ctl zB cB cb F : Nat) (h2 : 2 ≤ nL) :
    (elabAt jcGadgets aenv (F + 12) env
        (.call "jcScUncompute" ([nL, r, ctl, zB, cB, cb].map GExpr.lit) MapExpr.idM)).toBaseCom
      aenv dim venv 0 =
      some (comAsc (fun k ↦ revC (dim := dim) zB cB ctl (kcT aenv r) (nL - 2 - k) (cb + k))
        (nL - 2)) := by
  rw [show F + 12 = (F + 11) + 1 by rfl, FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
  simp only [Circ.substE]
  rw [show F + 11 = (F + 10) + 1 by rfl, FormalRV.QParam.elab_forRange]
  simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, List.zip, List.zipWith,
    List.map, List.find?, Nat.sub_zero]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
  have hk' : k < nL - 2 := by simpa using! hk
  have e1 : cB + (nL - 2 - k) - 1 = cB + nL - 3 - k := by omega
  have e2 : cB + (nL - 2 - k) = cB + nL - 2 - k := by omega
  have e1' : cB + nL - 2 - k - 1 = cB + nL - 3 - k := by omega
  have e3 : zB + (nL - 2 - k) = zB + nL - 2 - k := by omega
  simp [↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom,
    FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst]
  split_ifs with hb <;> simp [hb, revC, ctlTog, ctlTog2, kcT, e1, e2, e1', e3,
    FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell, czCom, czUCom, elabAt,
    Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval]

/-- the simp set that lowers an elaborated gate node, its table reads kept as `tableOf` -/
macro "tab_simp" : tactic => `(tactic| simp [↓FormalRV.Symbolic.NExpr.eval_idx, elabAt,
  Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst,
  GPred.eval, GPred.subst])

/-- `jcScCtrlAddConst(nL, odd, r, ctl, zB, cB, cb)`, `odd` the low bit of `KC[r]`: the controlled
addition of `KC[r]`, its records from `cb` -/
theorem ctrlAdd_lower (nL odd r ctl zB cB cb F : Nat) (h2 : 2 ≤ nL)
    (hodd : odd ≠ 0 ↔ (kcT aenv r).testBit 0 = true) :
    (elabAt jcGadgets aenv (F + 24) env
        (.call "jcScCtrlAddConst" ([nL, odd, r, ctl, zB, cB, cb].map GExpr.lit) MapExpr.idM)).toBaseCom
      aenv dim venv 0 = some (ctrlAddCom (dim := dim) zB cB nL ctl (kcT aenv r) cb) := by
  rw [show F + 24 = (F + 23) + 1 by rfl, FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
  simp only [Circ.substE]
  rw [show F + 23 = (F + 22) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · unfold initC
    by_cases hb : (kcT aenv r).testBit 0 = true
    · simp [hodd.mpr hb, hb, ↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst]
    · simp [show odd = 0 by by_contra h; exact hb (hodd.mp h), hb, ↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst]
  rw [show F + 22 = (F + 21) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 21 = (F + 20) + 1 by rfl, FormalRV.QParam.elab_forRange]
    simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]
    rw [show nL - 1 - 1 = nL - 2 by omega]
    refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
    tab_simp
    split_ifs with hb <;> simp [hb, fwdCell, ctlTog, kcT, ↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst]
  rw [show F + 21 = (F + 20) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ (by tab_simp) ?_
  rw [show F + 20 = (F + 19) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · unfold topTog
    by_cases hb : (kcT aenv r).testBit (nL - 1) = true
    · simp [hb, ↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst]
    · simp [hb, ↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst]
  rw [show F + 19 = (F + 18) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 18 = (F + 17) + 1 by rfl, call_lits aenv env rfl _ [nL, r, ctl, zB, cB, cb]
      (M' := MapExpr.idM) (by rfl) rfl (by simp [FormalRV.Symbolic.NExpr.eval,
        FormalRV.Symbolic.NExpr.subst]) _ rfl]
    exact uncompute_lower aenv env venv dim nL r ctl zB cB cb (F + 6) h2
  unfold finC
  have e : cb + nL - 2 = cb + (nL - 2) := by omega
  by_cases hb : (kcT aenv r).testBit 0 = true
  · simp [hodd.mpr hb, hb, e, FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell, czCom,
      czUCom, ↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst]
  · simp [show odd = 0 by by_contra h; exact hb (hodd.mp h), hb, ↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst]

/-- `jcScComparePhase(nL, r, xB, cB, cb)`: the comparator's phase with `KCbar[r]`, its records
from `cb` -/
theorem cmp_lower (nL r xB cB cb F : Nat) (h2 : 2 ≤ nL) :
    (elabAt jcGadgets aenv (F + 16) env
        (.call "jcScComparePhase" ([nL, r, xB, cB, cb].map GExpr.lit) MapExpr.idM)).toBaseCom
      aenv dim venv 0 = some (cmpCom (dim := dim) xB cB nL (kcbT aenv r) cb) := by
  rw [show F + 16 = (F + 15) + 1 by rfl, FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
  simp only [Circ.substE]
  rw [show F + 15 = (F + 14) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ (by
    unfold cmpInitC
    by_cases hb : (kcbT aenv r).testBit 0 = true
    · simp [hb, ↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst]
    · simp [hb, ↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst]) ?_
  rw [show F + 14 = (F + 13) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 13 = (F + 12) + 1 by rfl, FormalRV.QParam.elab_forRange]
    simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]
    refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
    tab_simp
    split_ifs with hb <;> simp [hb, fwdCell, constTog, kcbT, ↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst]
  rw [show F + 13 = (F + 12) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ (by tab_simp) ?_
  rw [show F + 12 = (F + 11) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ (by
    unfold cmpInitC
    by_cases hb : (kcbT aenv r).testBit 0 = true
    · simp [hb, ↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst]
    · simp [hb, ↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst])
  rw [show F + 11 = (F + 10) + 1 by rfl, FormalRV.QParam.elab_forRange]
  simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
  have e1 : cB + (nL - 1 - k) - 1 = cB + nL - 2 - k := by omega
  have e2 : cB + (nL - 1 - k) = cB + nL - 1 - k := by omega
  have e1' : cB + nL - 1 - k - 1 = cB + nL - 2 - k := by omega
  have e3 : xB + (nL - 1 - k) = xB + nL - 1 - k := by omega
  tab_simp
  split_ifs with hb <;> simp [hb, cmpRevC, constTog, kcbT, e1, e2, e1', e3,
    FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell, czCom, czUCom, ↓FormalRV.Symbolic.NExpr.eval_idx, elabAt, Circ.instantiate, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, GPred.eval, GPred.subst]

/-- **`jcCosetInit` lowers to the shared semiclassical preparation**: where the tables hold
`KC[k] = 2^k·N` and `KCbar[k] = 2^nL − 2^k·N` below `nc`, the call
`jcCosetInit(nL, nc, N, zB, ctl, cB, cb)` lowers to `cosetCom zB cB nL ctl N cb nc` -/
theorem coset_lower (nL nc N zB ctl cB cb F : Nat) (h2 : 2 ≤ nL)
    (hKC : ∀ k, k < nc → kcT aenv k = 2 ^ k * N)
    (hKCb : ∀ k, k < nc → kcbT aenv k = 2 ^ nL - 2 ^ k * N) :
    (elabAt jcGadgets aenv (F + 40) env
        (.call "jcCosetInit" ([nL, nc, N, zB, ctl, cB, cb].map GExpr.lit) MapExpr.idM)).toBaseCom
      aenv dim venv 0 = some (cosetCom (dim := dim) zB cB nL ctl N cb nc) := by
  rw [show F + 40 = (F + 39) + 1 by rfl, FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
  simp only [Circ.substE]
  rw [show F + 39 = (F + 38) + 1 by rfl, FormalRV.QParam.elab_forRange]
  simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
  rw [cosetStep, stepCom, show F + 38 = (F + 37) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ (by tab_simp) ?_
  rw [show F + 37 = (F + 36) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 36 = (F + 35) + 1 by rfl, call_lits aenv _ rfl _
      [nL, 2 ^ k * N % 2, k, ctl, zB, cB, cb + k * (2 * nL)] (M' := MapExpr.idM) ?_ rfl ?_ _ rfl,
      ← hKC k hk]
    · exact ctrlAdd_lower aenv _ venv dim nL _ k ctl zB cB _ (F + 12) h2
        (by rw [hKC k hk, Nat.testBit_zero]; simp)
    · rfl
    · simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]
  rw [show F + 36 = (F + 35) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ (by tab_simp) ?_
  rw [show F + 35 = (F + 34) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _
    (by tab_simp; simp [FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell]) ?_
  rw [show F + 34 = (F + 33) + 1 by rfl, FormalRV.QParam.elab_cif]
  refine FormalRV.Examples.Lookup.SegCohLowering.toBaseCom_cif aenv dim venv _ _ _ ?_
  rw [show F + 33 = (F + 32) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ (by tab_simp) ?_
  rw [show F + 32 = (F + 31) + 1 by rfl, call_lits aenv _ rfl _
    [nL, k, zB, cB, cb + k * (2 * nL) + nL] (M' := MapExpr.idM) ?_ rfl ?_ _ rfl,
    show 2 ^ nL - 2 ^ k * N = kcbT aenv k from (hKCb k hk).symm]
  · exact cmp_lower aenv _ venv dim nL k zB cB _ (F + 15) h2
  · rfl
  · simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]

end Lower

#verify_clean uncompute_lower
#verify_clean ctrlAdd_lower
#verify_clean cmp_lower
#verify_clean coset_lower

end FormalRV.Audit.Jacinto2026.Driver
