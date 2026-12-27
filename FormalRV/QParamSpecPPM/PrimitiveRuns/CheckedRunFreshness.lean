import FormalRV.QParamSpecPPM.PrimitiveRuns.CheckedRunCompilation

/-!
# Freshness of private resource wires from checked operands

This module proves that the checked source operands, rather than a client assertion about a whole
represented command, establish freshness of every private resource wire: `check_mono`, `leaf_fresh`,
`admitted_fresh` and `source_fresh`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CheckedRunFreshness

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RunCertificateProducer

theorem check_mono {D dim : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} {c : Circ}
    (hD : D ≤ dim) (h : check D env ae off c = true) :
    check dim env ae off c = true := by
  have ha := checked D env ae off c h
  clear h
  induction ha with
  | leaf h => cases h <;> simp [check] <;> omega
  | seq ha hb iha ihb => simp only [check, iha, ihb, Bool.and_self]

theorem leaf_fresh {D dim : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} {c : Circ}
    (h : GateDictionary.ValidRunLeaf D env ae off c) (Cs : BaseCom dim)
    (hs : c.toBaseCom ae dim env off = some Cs) (w : Nat) (hw : D ≤ w) :
    ComFresh w Cs := by
  cases h <;> simp only [Circ.toBaseCom, Option.some.injEq] at hs <;> subst Cs
  all_goals
    simp only [ComFresh, FormalRV.Arithmetic.Gate.toUCom, BaseUCom.X, BaseUCom.H,
      BaseUCom.Rz, BaseUCom.CCX, BaseUCom.T, BaseUCom.TDAG,
      BaseUCom.controlled_Rz, BaseUCom.CNOT, BaseUCom.is_fresh]
  all_goals omega

theorem admitted_fresh {D dim : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} {c : Circ}
    (h : Admitted D env ae off c) (Cs : BaseCom dim)
    (hs : c.toBaseCom ae dim env off = some Cs) (w : Nat) (hw : D ≤ w) :
    ComFresh w Cs := by
  induction h generalizing Cs with
  | leaf h => exact leaf_fresh h Cs hs w hw
  | @seq a b ha hb iha ihb =>
    cases hA : a.toBaseCom ae dim env off with
    | none => simp only [Circ.toBaseCom, hA, Option.bind_none] at hs; contradiction
    | some A =>
      cases hB : b.toBaseCom ae dim env off with
      | none => simp only [Circ.toBaseCom, hA, hB, Option.bind_some, Option.bind_none] at hs; contradiction
      | some B =>
        have he : Com.useq A B = Cs := by
          simpa only [Circ.toBaseCom, hA, hB, Option.bind_some, Option.some.injEq] using! hs
        subst Cs
        exact ⟨iha A hA, ihb B hB⟩

theorem source_fresh {D dim : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} {c : Circ}
    (h : check D env ae off c = true) (Cs : BaseCom dim)
    (hs : c.toBaseCom ae dim env off = some Cs) :
    ∀ w, D ≤ w → ComFresh w Cs :=
  admitted_fresh (checked D env ae off c h) Cs hs

#verify_clean check_mono
#verify_clean leaf_fresh
#verify_clean source_fresh

end FormalRV.QParamSpecPPM.CheckedRunFreshness
