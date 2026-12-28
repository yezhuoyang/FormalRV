import FormalRV.Audit.Jacinto2026.Semantic.Bindings.Source
import FormalRV.Audit.Semantic.Shared.Arithmetic.MeasuredAdder.Command

/-!
# The placed measured adder, lowered

`jcAdder` places Examples/MeasAdder's members (interleaved: addend `3i`, target `3i + 1`, carry
`3i + 2`) on three separate registers by the map `jcTri(tB, yB, cB)` (`triMap`).  Elaborating a
placed call places the member's body, its inner `@ id()` calls keeping the same map, and the
map's value at `3i`, `3i + 1`, `3i + 2` is `tB + i`, `yB + i`, `cB + i`.  So each placed member
lowers to the shared separate-register command (`Shared/Arithmetic/MeasuredAdder/Command`):
the forward cells and sweeps (`first_lower`, `int_lower`, `last_lower`, `prop_lower`,
`fwd_lower`), the cascade (`cas_lower`), the reverse cells and sweep (`lastRev_lower`,
`intRev_lower`, `firstRev_lower`, `rev_lower`) and Jacinto's own carry tail (`tail_lower`).
`adder_lower`: the placed adder `jcAdder(nn, nL, tB, yB, cB, cb)`, `2 ≤ nn < nL`, lowers to
`adderCom` with the addend on `tB`, the target on `yB` and the carries on `cB`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Jacinto2026.Semantic (jcGadgets)
open FormalRV.Audit.Shared.MeasAdder
open FormalRV.QParam.ExE (comAsc)
open FormalRV.QParamSpec.BasisCZ (czCom czUCom)

/-- The body of `jcTri(a, b, c)` at literal register bases. -/
def triE (a b c : Nat) : GExpr :=
  .add (.add (.mul (.sub (.lit 1) (.mod (.var "#i") (.lit 3)))
    (.add (.lit a) (.div (.var "#i") (.lit 3))))
    (.mul (.mod (.mod (.var "#i") (.lit 3)) (.lit 2)) (.add (.lit b) (.div (.var "#i") (.lit 3)))))
    (.mul (.div (.mod (.var "#i") (.lit 3)) (.lit 2)) (.add (.lit c) (.div (.var "#i") (.lit 3))))

/-- The placement `jcTri(a, b, c)`. -/
abbrev triMap (a b c : Nat) : MapExpr := .gen (triE a b c)

theorem div3_0 (k : Nat) : 3 * k / 3 = k := by omega
theorem div3_1 (k : Nat) : (3 * k + 1) / 3 = k := by omega
theorem div3_2 (k : Nat) : (3 * k + 2) / 3 = k := by omega

section Members

variable (a b c : Nat) (aenv : ArrEnv) (env venv : VarEnv) (dim : Nat)

/-- The simp set that evaluates a placed body's wires. -/
macro "tri_simp" : tactic => `(tactic| simp [elabAt, Circ.instantiate, Circ.toBaseCom, triE,
  FormalRV.Core.Symbolic.NExpr.eval, MapExpr.freeVars, FormalRV.Core.Symbolic.NExpr.freeVars,
  FormalRV.Core.Symbolic.NExpr.subst, idxVar, GPred.eval, GPred.subst, div3_1, div3_2])

theorem first_lower (M : MapExpr) (hM : M = triMap a b c) (F : Nat) :
    (elabAt jcGadgets aenv (F + 4) env (.call "gidneyFirst" [] M)).toBaseCom aenv dim
      venv 0 = some (fwdFirst dim a b c) := by
  subst hM
  rw [show F + 4 = (F + 3) + 1 by rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (F + 3) env (h := rfl) _ (hm := rfl)
    (hp := rfl)]
  tri_simp
  simp [fwdFirst]

theorem int_lower (M : MapExpr) (hM : M = triMap a b c) (e : GExpr) (i F : Nat)
    (he : e.eval env aenv = i) (hi : i ≠ 0) :
    (elabAt jcGadgets aenv (F + 5) env (.call "gidneyInterior" [e] M)).toBaseCom
      aenv dim venv 0 = some (fwdInt dim a b c i) := by
  subst hM he
  rw [show F + 5 = (F + 4) + 1 by rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (F + 4) env (h := rfl) _ (hm := rfl)
    (hp := rfl)]
  tri_simp
  simp [fwdInt]

theorem last_lower (M : MapExpr) (hM : M = triMap a b c) (e : GExpr) (i F : Nat)
    (he : e.eval env aenv = i) :
    (elabAt jcGadgets aenv (F + 4) env (.call "gidneyLast" [e] M)).toBaseCom
      aenv dim venv 0 = some (fwdLast dim a b c i) := by
  subst hM he
  rw [show F + 4 = (F + 3) + 1 by rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (F + 3) env (h := rfl) _ (hm := rfl)
    (hp := rfl)]
  by_cases hi : e.eval env aenv = 0
  · tri_simp; simp [fwdLast, hi, Circ.toBaseCom]
  · tri_simp; simp [fwdLast, hi, Circ.toBaseCom, FormalRV.Core.Symbolic.NExpr.eval]

theorem prop_lower (M : MapExpr) (hM : M = triMap a b c) (e : GExpr) (m F : Nat)
    (he : e.eval env aenv = m) :
    (elabAt jcGadgets aenv (F + 8) env (.call "gidneyForwardProp" [e] M)).toBaseCom
      aenv dim venv 0 = some (comAsc (fwdCell dim a b c) m) := by
  subst hM he
  rw [show F + 8 = (F + 7) + 1 by rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (F + 7) env (h := rfl) _ (hm := rfl)
    (hp := rfl)]
  rw [show F + 7 = (F + 6) + 1 by rfl, FormalRV.QParam.elab_forRange]
  simp only [FormalRV.Core.Symbolic.NExpr.eval]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
  rw [show F + 6 = (F + 5) + 1 by rfl, FormalRV.QParam.elab_ite]
  by_cases hk0 : k = 0
  · subst hk0
    have h := first_lower a b c aenv (("i", 0) :: env) venv dim _ rfl F
    simp only [GPred.eval, GPred.subst] at h ⊢
    simpa [fwdCell, FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.NExpr.subst] using! h
  · have h := int_lower a b c aenv (("i", 0 + k) :: env) venv dim _ rfl (.var "i") k (F + 0)
      (by simp [FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.ScalarEnv.get]) hk0
    simp [GPred.eval, GPred.subst, Symbolic.NExpr.eval, FormalRV.Core.Symbolic.NExpr.subst,
      fwdCell, hk0] at h ⊢
    exact h

theorem fwd_lower (M : MapExpr) (hM : M = triMap a b c) (e : GExpr) (n F : Nat)
    (he : e.eval env aenv = n) :
    (elabAt jcGadgets aenv (F + 10) env (.call "gidneyForward" [e] M)).toBaseCom
      aenv dim venv 0 = some (fwdCom dim a b c n) := by
  subst hM he
  rw [show F + 10 = (F + 9) + 1 by rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (F + 9) env (h := rfl) _ (hm := rfl)
    (hp := rfl), show F + 9 = (F + 8) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine FormalRV.QParamSpec.BasisRail.toBaseCom_seq aenv venv 0 _ _ _ _
    (prop_lower a b c aenv env venv dim _ rfl _ _ F (by simp [FormalRV.Core.Symbolic.NExpr.eval,
      FormalRV.Core.Symbolic.NExpr.subst])) ?_
  rw [show F + 8 = (F + 4) + 4 by rfl]
  exact last_lower a b c aenv env venv dim _ rfl _ _ (F + 4) (by simp [Symbolic.NExpr.eval,
    FormalRV.Core.Symbolic.NExpr.subst])

theorem cas_lower (M : MapExpr) (hM : M = triMap a b c) (e : GExpr) (n F : Nat)
    (he : e.eval env aenv = n) :
    (elabAt jcGadgets aenv (F + 3) env (.call "finalCxCascade" [e] M)).toBaseCom
      aenv dim venv 0 = some (casCom dim a b n) := by
  subst hM he
  rw [show F + 3 = (F + 2) + 1 by rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (F + 2) env (h := rfl) _ (hm := rfl)
    (hp := rfl), show F + 2 = (F + 1) + 1 by rfl, FormalRV.QParam.elab_forRange]
  simp only [FormalRV.Core.Symbolic.NExpr.eval]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k _ ↦ ?_)
  tri_simp

theorem lastRev_lower (M : MapExpr) (hM : M = triMap a b c) (e r : GExpr) (i ri F : Nat)
    (he : e.eval env aenv = i) (hr : r.eval env aenv = ri) :
    (elabAt jcGadgets aenv (F + 9) env (.call "gidneyMeasLastRev" [e, r] M)).toBaseCom
      aenv dim venv 0 = some (revLast dim a b c i ri) := by
  subst hM he hr
  rw [show F + 9 = (F + 8) + 1 by rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (F + 8) env (h := rfl) _ (hm := rfl)
    (hp := rfl)]
  by_cases hi : e.eval env aenv = 0
  · tri_simp
    simp [revLast, revRelease, revFix, czCom, czUCom, hi, Circ.toBaseCom,
      FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell]
  · tri_simp
    simp [revLast, revRelease, revFix, czCom, czUCom, hi, Circ.toBaseCom,
      Symbolic.NExpr.eval, FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell]

theorem intRev_lower (M : MapExpr) (hM : M = triMap a b c) (e r : GExpr) (i ri F : Nat)
    (he : e.eval env aenv = i) (hr : r.eval env aenv = ri) (hi : i ≠ 0) :
    (elabAt jcGadgets aenv (F + 11) env (.call "gidneyMeasInteriorRev" [e, r] M)).toBaseCom
      aenv dim venv 0 = some (revInt dim a b c i ri) := by
  subst hM he hr
  rw [show F + 11 = (F + 10) + 1 by rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (F + 10) env (h := rfl) _ (hm := rfl)
    (hp := rfl)]
  tri_simp
  simp [revInt, revRelease, revFix, czCom, czUCom,
    FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell]

theorem firstRev_lower (M : MapExpr) (hM : M = triMap a b c) (r : GExpr) (ri F : Nat)
    (hr : r.eval env aenv = ri) :
    (elabAt jcGadgets aenv (F + 10) env (.call "gidneyMeasFirstRev" [r] M)).toBaseCom
      aenv dim venv 0 = some (revFirst dim a b c ri) := by
  subst hM hr
  rw [show F + 10 = (F + 9) + 1 by rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (F + 9) env (h := rfl) _ (hm := rfl)
    (hp := rfl)]
  tri_simp
  simp [revFirst, revRelease, revFix, czCom, czUCom,
    FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell]

theorem rev_lower (M : MapExpr) (hM : M = triMap a b c) (e r : GExpr) (n ri F : Nat)
    (he : e.eval env aenv = n) (hr : r.eval env aenv = ri) (hn : 2 ≤ n) :
    (elabAt jcGadgets aenv (F + 15) env (.call "gidneyMeasReverse" [e, r] M)).toBaseCom
      aenv dim venv 0 = some (revCom dim a b c n ri) := by
  subst hM he hr
  rw [show F + 15 = (F + 14) + 1 by rfl,
    FormalRV.QParam.elab_call_placed jcGadgets aenv (F + 14) env (h := rfl) _ (hm := rfl)
    (hp := rfl), show F + 14 = (F + 13) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine FormalRV.QParamSpec.BasisRail.toBaseCom_seq aenv venv 0 _ _ _ _
    (by rw [show F + 13 = (F + 4) + 9 by rfl]
        exact lastRev_lower a b c aenv env venv dim _ rfl _ _ _ _ (F + 4)
          (by simp [FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.NExpr.subst])
          (by simp [FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.NExpr.subst])) ?_
  rw [show F + 13 = (F + 12) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine FormalRV.QParamSpec.BasisRail.toBaseCom_seq aenv venv 0 _ _ _ _ ?_
    (by rw [show F + 12 = (F + 2) + 10 by rfl]
        exact firstRev_lower a b c aenv env venv dim _ rfl _ _ (F + 2)
          (by simp [FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.NExpr.subst]))
  rw [show F + 12 = (F + 11) + 1 by rfl, FormalRV.QParam.elab_forRange]
  simp only [Symbolic.NExpr.eval, FormalRV.Core.Symbolic.NExpr.subst, List.zip, List.zipWith,
    List.map, List.filter, List.find?, FormalRV.Core.Symbolic.ScalarEnv.get]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
  exact intRev_lower a b c aenv _ venv dim _ rfl _ _ (e.eval env aenv - 2 - k)
    (r.eval env aenv + 1 + k) (F + 0)
    (by simp [FormalRV.Core.Symbolic.NExpr.eval,
      FormalRV.Core.Symbolic.ScalarEnv.get])
    (by simp [FormalRV.Core.Symbolic.NExpr.eval,
      FormalRV.Core.Symbolic.ScalarEnv.get])
    (by simp [FormalRV.Core.Symbolic.NExpr.eval] at hk; omega)

theorem tail_lower (nn nL yB cB cb F : Nat) (h2 : 2 ≤ nn) (hlt : nn < nL) :
    (elabAt jcGadgets aenv (F + 12) env
        (.call "jcCarryTail" ([nn, nL, yB, cB, cb].map GExpr.lit) MapExpr.idM)).toBaseCom aenv dim
      venv 0 = some (tailCom dim yB cB nn nL cb) := by
  rw [show F + 12 = (F + 11) + 1 by rfl, FormalRV.QParam.elab_call_idM (h := rfl) _ (hm := rfl)]
  simp only [Circ.substE]
  rw [show F + 11 = (F + 10) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine FormalRV.QParamSpec.BasisRail.toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 10 = (F + 9) + 1 by rfl, FormalRV.QParam.elab_forRange]
    simp only [FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.NExpr.subst, List.zip,
      List.zipWith, List.map, List.find?]
    refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
    tri_simp
    rw [show cB + (nn + k) - 1 = cB + (nn + k - 1) by omega]
    rfl
  · rw [show F + 10 = (F + 9) + 1 by rfl, FormalRV.QParam.elab_seq]
    refine FormalRV.QParamSpec.BasisRail.toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
    · tri_simp
      rw [show cB + nL - 2 = cB + (nL - 2) by omega, show yB + nL - 1 = yB + (nL - 1) by omega]
    · rw [show F + 9 = (F + 8) + 1 by rfl, FormalRV.QParam.elab_forRange]
      simp only [FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.NExpr.subst, List.zip,
        List.zipWith, List.map, List.find?]
      refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
      have hk' : k < nL - 1 - nn := by simpa [FormalRV.Core.Symbolic.NExpr.eval] using hk
      tri_simp
      rw [show cB + nL - 3 - k = cB + (nL - 3 - k) by omega,
        show cB + nL - 2 - k = cB + (nL - 2 - k) by omega,
        show yB + nL - 2 - k = yB + (nL - 2 - k) by omega]
      simp [tailRel, czCom, czUCom,
        FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell]

/-- **The placed measured adder lowers to the shared separate-register command**: the
addend on `[tB, tB + nn)`, the target on `[yB, yB + nL)`, the carries on `[cB, cB + nL - 1)`. -/
theorem adder_lower (nn nL tB yB cB cb F : Nat) (h2 : 2 ≤ nn) (hlt : nn < nL) :
    (elabAt jcGadgets aenv (F + 20) env
        (.call "jcAdder" ([nn, nL, tB, yB, cB, cb].map GExpr.lit) MapExpr.idM)).toBaseCom aenv dim
      venv 0 = some (adderCom dim tB yB cB nn nL cb) := by
  rw [show F + 20 = (F + 19) + 1 by rfl, FormalRV.QParam.elab_call_idM (h := rfl) _ (hm := rfl)]
  simp only [Circ.substE]
  rw [show F + 19 = (F + 18) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine FormalRV.QParamSpec.BasisRail.toBaseCom_seq aenv venv 0 _ _ _ _
    (by rw [show F + 18 = (F + 8) + 10 by rfl]
        exact fwd_lower tB yB cB aenv env venv dim _ rfl _ nn (F + 8)
          (by simp [FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.NExpr.subst])) ?_
  rw [show F + 18 = (F + 17) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine FormalRV.QParamSpec.BasisRail.toBaseCom_seq aenv venv 0 _ _ _ _
    (by rw [show F + 17 = (F + 5) + 12 by rfl]
        simp only [FormalRV.Core.Symbolic.NExpr.subst, List.zip, List.zipWith, List.find?, List.map]
        exact tail_lower aenv env venv dim nn nL yB cB cb (F + 5) h2 hlt) ?_
  rw [show F + 17 = (F + 16) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine FormalRV.QParamSpec.BasisRail.toBaseCom_seq aenv venv 0 _ _ _ _
    (by rw [show F + 16 = (F + 13) + 3 by rfl]
        exact cas_lower tB yB cB aenv env venv dim _ rfl _ nn (F + 13)
          (by simp [FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.NExpr.subst]))
    (by rw [show F + 16 = (F + 1) + 15 by rfl]
        exact rev_lower tB yB cB aenv env venv dim _ rfl _ _ nn (cb + nL - nn - 1) (F + 1)
          (by simp [FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.NExpr.subst])
          (by simp [FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.NExpr.subst]) h2)

end Members

#verify_clean first_lower
#verify_clean int_lower
#verify_clean last_lower
#verify_clean prop_lower
#verify_clean fwd_lower
#verify_clean cas_lower
#verify_clean lastRev_lower
#verify_clean intRev_lower
#verify_clean firstRev_lower
#verify_clean rev_lower
#verify_clean tail_lower
#verify_clean adder_lower

end FormalRV.Audit.Jacinto2026.Driver
