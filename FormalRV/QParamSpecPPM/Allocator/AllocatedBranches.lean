import FormalRV.QParamSpecPPM.Allocator.ContextualAllocation

/-!
# Allocation of a guarded branch

This module proves `AllocatedAs.ite`: if the two arms of `.ite guard a b` are allocated as commands `A`
and `B`, the second starting at the first arm's base with the entry cursor map, then the conditional is
allocated as the command that selects `A` or `B` by `guard.eval`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ContextualAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.AllocatorStructure

theorem AllocatedAs.ite {cfg : Placement} {before first second : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} (guard : GPred)
    {a b : QParamPPMAST} {A B : BaseCom dim}
    (ha : AllocatedAs cfg before first ae dim env a A)
    (hb : AllocatedAs cfg ⟨first.base, before.cmap⟩ second ae dim env b B) :
    AllocatedAs cfg before ⟨second.base, before.cmap⟩ ae dim env (.ite guard a b)
      (if guard.eval env ae then A else B) := by
  obtain ⟨a, Ca, hallocA, hA, heA⟩ := ha
  obtain ⟨b, Cb, hallocB, hB, heB⟩ := hb
  refine ⟨.ite guard a b, if guard.eval env ae then Ca else Cb,
    alloc_ite_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hallocA hallocB, ?_, ?_⟩
  · cases hg : guard.eval env ae <;> simp [Circ.toBaseCom, hg, hA, hB]
  · intro ρ
    cases hg : guard.eval env ae <;> simp [hg, heA, heB]

#verify_clean AllocatedAs.ite

end FormalRV.QParamSpecPPM.ContextualAllocation
