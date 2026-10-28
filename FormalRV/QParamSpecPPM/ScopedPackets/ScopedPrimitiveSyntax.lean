import FormalRV.QParamPPM.ScopedCalls
import FormalRV.Verifier.ProofGate

/-!
# Resource-scoping syntax of a primitive rotation

This module gives the exact syntax of resource scoping for a production primitive rotation. The input
handle is local, and each preparation receives the scoper's `next` fresh address. Positive T injection
consumes two preparation sites, while negative T consumes three (`frame_inline`, `quarter_inline`,
`injection_inline`). The compiler's conservative raw reservation is left unchanged.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedPrimitiveSyntax

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent FormalRV.PPM.Prog
open FormalRV.QParamPPM.ScopedCalls

def next (base : GExpr) : GExpr := addIndex base (.lit 1)

theorem next_eval (base : GExpr) (env : VarEnv) (ae : ArrEnv) :
    (next base).eval env ae = base.eval env ae + 1 := by
  simpa only [next, nexpr_eval] using addIndex_eval base (.lit 1) env ae

theorem axis_data (am : AMap) (P : List PFactorS) (hq : ∀ f ∈ P, f.reg = .q) :
    axis am P = some P := by
  induction P with
  | nil => rfl
  | cons f P ih =>
    have hf := hq f (by simp)
    have ht := ih (fun g hg ↦ hq g (by simp [hg]))
    have hh : factor am f = some f := by simp only [factor, hf]
    change P.mapM (factor am) = some P at ht
    simp only [axis, List.mapM_cons, hh, Option.bind_eq_bind, Option.pure_def,
      Option.bind_some, ht]

theorem axis_joint (am : AMap) (a base : GExpr) (P : List PFactorS)
    (hq : ∀ f ∈ P, f.reg = .q) :
    axis ((a,base)::am) (P ++ [⟨a,.z,.anc⟩]) = some (P ++ [⟨base,.z,.anc⟩]) := by
  have hp := axis_data ((a,base)::am) P hq
  change P.mapM (factor ((a,base)::am)) = some P at hp
  simp [axis, List.mapM_append, hp, factor]

theorem axis_anc (am : AMap) (a base : GExpr) (k : PKind) :
    axis ((a,base)::am) [⟨a,k,.anc⟩] = some [⟨base,k,.anc⟩] := by
  simp [axis, factor]

theorem frame_inline (gs : PPMGadgetEnv) (fuel : Nat) (base : GExpr) (am : AMap)
    (P : List PFactorS) (hq : ∀ f ∈ P, f.reg = .q) :
    inlineAt gs (fuel + 1) base am (.frameP P) = some (.frameP P,base,am) := by
  simp only [inlineAt, axis_data am P hq, Option.bind_eq_bind, Option.pure_def, Option.bind_some]

theorem quarter_inline (gs : PPMGadgetEnv) (fuel : Nat) (base a : GExpr) (am : AMap)
    (m0 m1 : Nat) (r : RotSym) (hq : ∀ f ∈ r.axis, f.reg = .q) :
    inlineAt gs (fuel + 16) base am (quarterRot a m0 m1 r) =
      some (quarterRot base m0 m1 r, next base, []) := by
  have hp := fun am' ↦ axis_data am' r.axis hq
  have hj := axis_joint am a base r.axis hq
  have hx := axis_anc am a base .x
  have hy : (MagicSpecies.yState == MagicSpecies.cczState) = false := rfl
  cases hn : r.neg <;>
    simp only [quarterRot, hn, Bool.false_eq_true, if_false, if_true,
      List.append_nil, List.cons_append, List.nil_append, QParamPPMAST.seqAll,
      inlineAt, hy, hp, hj, hx, Option.bind_eq_bind, Option.pure_def, Option.bind_some, next,
      addIndex_lit_beq, ne_eq, one_ne_zero, not_false_eq_true, readsAnc_frameP_data hq,
      beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, if_false]

theorem injection_inline (gs : PPMGadgetEnv) (fuel : Nat) (base a b c : GExpr)
    (am : AMap) (r : RotSym) (hq : ∀ f ∈ r.axis, f.reg = .q) :
    inlineAt gs (fuel + 16) base am (injectTRot a b c r) =
      some (injectTRot base (next base) (next (next base)) r,
        (if r.neg then next (next (next base)) else next (next base)), []) := by
  have hp := fun am' ↦ axis_data am' r.axis hq
  have hj := axis_joint am a base r.axis hq
  have hx := axis_anc am a base .x
  have hjAll := fun am' a' base' ↦ axis_joint am' a' base' r.axis hq
  have hy : (MagicSpecies.yState == MagicSpecies.cczState) = false := rfl
  have ht : (MagicSpecies.tState == MagicSpecies.cczState) = false := rfl
  cases hn : r.neg <;>
    simp only [injectTRot, quarterRot, hn, Bool.false_eq_true, if_false, if_true,
      List.append_nil, List.cons_append, List.nil_append, QParamPPMAST.seqAll,
      inlineAt, hy, ht, hp, hj, hx, hjAll, axis_anc,
      Option.bind_eq_bind, Option.pure_def, Option.bind_some, next,
      addIndex_lit_beq, ne_eq, one_ne_zero, not_false_eq_true, readsAnc_frameP_data hq,
      beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, if_false]

#verify_clean axis_data
#verify_clean quarter_inline
#verify_clean injection_inline

end FormalRV.QParamSpecPPM.ScopedPrimitiveSyntax
