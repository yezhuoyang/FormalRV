import FormalRV.QParamSpecPPM.ClosedScopeSpine

/-! Preserve the actual output context when appending a scoped continuation. This exposes
the saved sequence shape for later allocation and semantic composition, without assuming
that two programs with the same resource count have the same behavior. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ClosedScopeContinuation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM ScopedCalls ClosedScopeSpine

theorem shape (gs : PPMGadgetEnv) (fuel : Nat) (xs : List QParamPPMAST)
    (base mid last : GExpr) (am middle finalMap : AMap)
    (prefixOut tail tailOut : QParamPPMAST)
    (hp : ClosedBranchScoping.inlineAt gs (fuel+xs.length) base am (plug xs .nop) =
      some (prefixOut,mid,middle))
    (ht : ClosedBranchScoping.inlineAt gs fuel mid middle tail =
      some (tailOut,last,finalMap)) :
    ∃ ys, prefixOut = plug ys .nop ∧
      ClosedBranchScoping.inlineAt gs (fuel+xs.length) base am (plug xs tail) =
        some (plug ys tailOut,last,finalMap) := by
  induction xs generalizing base am prefixOut with
  | nil =>
      cases fuel with
      | zero => simp [ClosedBranchScoping.inlineAt, plug] at hp
      | succ fuel =>
        have he : (QParamPPMAST.nop,base,am) = (prefixOut,mid,middle) := Option.some.inj hp
        cases he
        exact ⟨[], rfl, ht⟩
  | cons x xs ih =>
      rw [List.length_cons, ← Nat.add_assoc, plug, List.foldr_cons,
        ClosedBranchScoping.inlineAt] at hp
      change (do
        let (a,next,map) ← ClosedBranchScoping.inlineAt gs (fuel+xs.length) base am x
        let (b,last,finalMap) ← ClosedBranchScoping.inlineAt gs (fuel+xs.length)
          next map (plug xs .nop)
        pure (.app a b,last,finalMap)) = some (prefixOut,mid,middle) at hp
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
      obtain ⟨⟨a,next,map⟩, ha, ⟨⟨b,last',map'⟩, hb, he⟩⟩ := hp
      cases he
      obtain ⟨ys, hy, ho⟩ := ih next map b hb
      refine ⟨a::ys, by simp only [plug, List.foldr_cons, hy], ?_⟩
      simpa only [List.length_cons, ← Nat.add_assoc, plug, List.foldr_cons] using
        ClosedBranchScoping.app gs (fuel+xs.length) base next last am map finalMap x
          (plug xs tail) a (plug ys tailOut) ha ho

#verify_clean shape

end FormalRV.QParamSpecPPM.ClosedScopeContinuation
