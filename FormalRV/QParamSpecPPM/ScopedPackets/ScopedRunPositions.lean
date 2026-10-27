import FormalRV.QParamSpecPPM.ScopedPackets.ScopedRunAccounting
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveInterval

/-!
# Prefix positions in the compact scoped item stream

This module proves arithmetic facts about prefix positions in the actual compact scoped item stream:
`preps_eq`, `count_cons`, `offsets`, `bounds` and `record_order`. These are parametric arithmetic
theorems, independent of any quantum-channel premise.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedRunPositions

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation (Item)
open FormalRV.QParamSpecPPM.ScopedRunAllocation (items preparationCount)
open FormalRV.QParamSpecPPM.PrimitiveInterval (preps records)

theorem preps_eq (r : RotSym) : preps r = ScopedPrimitiveRotation.preparationCount r := rfl

theorem count_cons (r : RotSym) (rs : List RotSym) :
    preparationCount (r :: rs) = preps r + preparationCount rs := rfl

theorem offsets (cfg : Placement) (env : VarEnv) (ae : ArrEnv)
    (base : GExpr) (st : Cursor) (rs : List RotSym) (i : Item)
    (hi : i ∈ items cfg base st rs) :
    ∃ p : Nat, p + preps i.rotation ≤ preparationCount rs ∧
      i.site.eval env ae = base.eval env ae + p ∧
      i.before.base.eval env ae = st.base.eval env ae + 3 * p := by
  induction rs generalizing base st with
  | nil => simp [items] at hi
  | cons r rs ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨0, by simp only [count_cons, Nat.zero_add]; omega,
        (Nat.add_zero _).symm, by simp⟩
    · obtain ⟨p, hp, ha, hr⟩ := ih _ _ hi
      refine ⟨preps r + p, ?_, ?_, ?_⟩
      · rw [count_cons]; omega
      · simpa only [ScopedPrimitiveRotation.nextBase_eval, ← preps_eq, Nat.add_assoc] using ha
      · simpa only [ScopedRunAccounting.leaf_record_advance, ← preps_eq,
          Nat.mul_add, Nat.add_assoc] using hr

theorem bounds (cfg : Placement) (env : VarEnv) (ae : ArrEnv)
    (base : GExpr) (st : Cursor) (rs : List RotSym) (i : Item)
    (hi : i ∈ items cfg base st rs) :
    cfg.ancBase.eval env ae + base.eval env ae ≤
        PrimitiveRotation.ancilla cfg env ae i.site 0 ∧
      PrimitiveRotation.ancilla cfg env ae i.site 0 + preps i.rotation ≤
        cfg.ancBase.eval env ae + base.eval env ae + preparationCount rs ∧
      cfg.mBase.eval env ae + st.base.eval env ae ≤
        PrimitiveRotation.slot cfg i.before env ae 0 ∧
      PrimitiveRotation.slot cfg i.before env ae 0 + records i.rotation ≤
        cfg.mBase.eval env ae + st.base.eval env ae + 3 * preparationCount rs := by
  obtain ⟨p, hp, ha, hr⟩ := offsets cfg env ae base st rs i hi
  simp only [PrimitiveRotation.ancilla, PrimitiveRotation.slot, Nat.add_zero, ha, hr, records]
  omega

theorem record_order (cfg : Placement) (env : VarEnv) (ae : ArrEnv)
    (base : GExpr) (st : Cursor) (rs : List RotSym) :
    (items cfg base st rs).Pairwise (fun a b ↦
      PrimitiveRotation.slot cfg a.before env ae 0 + records a.rotation ≤
        PrimitiveRotation.slot cfg b.before env ae 0) := by
  induction rs generalizing base st with
  | nil => simp [items]
  | cons r rs ih =>
    rw [items, List.pairwise_cons]
    refine ⟨?_, ih _ _⟩
    intro i hi
    obtain ⟨p, _, _, hr⟩ := offsets cfg env ae _ _ rs i hi
    simp only [ScopedRunAccounting.leaf_record_advance, ← preps_eq] at hr
    simp only [PrimitiveRotation.slot, Nat.add_zero, hr, records]
    omega

#verify_clean offsets
#verify_clean bounds
#verify_clean record_order

end FormalRV.QParamSpecPPM.ScopedRunPositions
