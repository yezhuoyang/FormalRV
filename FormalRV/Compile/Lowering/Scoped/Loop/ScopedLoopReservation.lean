import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopPortReturn

/-!
# Logical allocation envelope of a loop at the caller depth

This module retains a loop's full logical allocation envelope at the caller's depth (`next`, `close`,
`envelope`). This allocation phase preserves the record field for the separately proved family-return phase,
and individual body reservations, including skipped preparations, are covered by the returned envelope
(`allocated`, `depths`, `reenter`, `body_reservation`, `ready`).
-/

namespace FormalRV.Compile.ScopedLoopReservation

open TranslationValidation (Environment)
open FormalRV.QEC.Parametric (IdxExpr)
open ScopedAllocationContext (State Allocated)

def next (caller : State) (lo hi pitch : IdxExpr) : IdxExpr :=
  .add caller.next (.mul (.sub hi lo) pitch)

def close (caller : State) (depth : Nat) (lo hi pitch : IdxExpr)
    (before after : ScopedSequenceRecords.State) : State :=
  { caller with
    ports := ScopedLoopPortReturn.ports depth lo hi before after caller.ports
    next := next caller lo hi pitch
    ledger := ⟨depth, ⟨caller.next, next caller lo hi pitch⟩⟩ :: caller.ledger }

theorem next_eval (env : Environment) (caller : State) (lo hi pitch : IdxExpr) :
    env.eval (next caller lo hi pitch) =
      env.eval caller.next + (env.eval hi - env.eval lo) * env.eval pitch := rfl

theorem allocated (valid : Allocated env above depth caller) (lo hi pitch : IdxExpr)
    (before after : ScopedSequenceRecords.State) :
    Allocated env above depth (close caller depth lo hi pitch before after) := by
  have monotone : env.eval caller.next ≤ env.eval (next caller lo hi pitch) := by
    rw [next_eval]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro source patch origin member
    obtain ⟨r, present, same, lower, upper⟩ := valid.covered source patch origin
      (ScopedLoopPortReturn.prepared_member depth lo hi before after caller.ports
        source patch origin member)
    exact ⟨r, List.mem_cons_of_mem _ present, same, lower, upper⟩
  · intro a ha b hb different region
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · exact False.elim (different rfl)
    · exact Or.inr (valid.room b hb region.symm)
    · exact Or.inl (valid.room a ha region)
    · exact valid.separated a ha b hb different region
  · intro r member region
    rcases List.mem_cons.mp member with rfl | member
    · exact le_rfl
    · exact (valid.room r member region).trans monotone

theorem depths (caller : State) (depth : Nat) (lo hi pitch : IdxExpr)
    (before after : ScopedSequenceRecords.State) (old : ∀ r ∈ caller.ledger, r.depth ≤ depth) :
    ∀ r ∈ (close caller depth lo hi pitch before after).ledger, r.depth ≤ depth := by
  intro r member
  rcases List.mem_cons.mp member with rfl | member
  · exact le_rfl
  · exact old r member

theorem reenter (valid : Allocated env depth depth caller) (lo hi pitch : IdxExpr)
    (before after : ScopedSequenceRecords.State) (old : ∀ r ∈ caller.ledger, r.depth ≤ depth) :
    Allocated env depth (depth + 1) (close caller depth lo hi pitch before after).enter :=
  (allocated valid lo hi pitch before after).enter (depth + 1) (by omega)
    (depths caller depth lo hi pitch before after old)

theorem envelope (env : Environment) (caller : State) (depth : Nat) (lo hi pitch : IdxExpr)
    (before after : ScopedSequenceRecords.State) (i slot : Nat)
    (inside : i < env.eval hi - env.eval lo)
    (lower : env.eval caller.next + i * env.eval pitch ≤ slot)
    (upper : slot < env.eval caller.next + (i + 1) * env.eval pitch) :
    ∃ r ∈ (close caller depth lo hi pitch before after).ledger,
      r.depth = depth ∧ env.eval r.band.lo ≤ slot ∧ slot < env.eval r.band.hi := by
  refine ⟨⟨depth, ⟨caller.next, next caller lo hi pitch⟩⟩,
    List.mem_cons_self, rfl, (Nat.le_add_right _ _).trans lower, ?_⟩
  change slot < env.eval (next caller lo hi pitch)
  rw [next_eval]
  exact upper.trans_le (Nat.add_le_add_left
    (Nat.mul_le_mul_right (env.eval pitch) (by omega)) _)

theorem body_reservation (env : Environment) (caller body : State) (depth above bodyDepth : Nat)
    (lo hi pitch : IdxExpr) (before after : ScopedSequenceRecords.State) (i : Nat)
    (inside : i < env.eval hi - env.eval lo)
    (valid : Allocated bodyEnv above bodyDepth body) (r : OriginAllocationLedger.Reservation)
    (member : r ∈ body.ledger) (region : above < r.depth ↔ above < bodyDepth)
    (start : env.eval caller.next + i * env.eval pitch ≤ bodyEnv.eval r.band.lo)
    (bound : bodyEnv.eval body.next ≤ env.eval caller.next + (i + 1) * env.eval pitch)
    (slot : Nat) (lower : bodyEnv.eval r.band.lo ≤ slot) (upper : slot < bodyEnv.eval r.band.hi) :
    ∃ returned ∈ (close caller depth lo hi pitch before after).ledger,
      returned.depth = depth ∧ env.eval returned.band.lo ≤ slot ∧
        slot < env.eval returned.band.hi :=
  envelope env caller depth lo hi pitch before after i slot inside (start.trans lower)
    (upper.trans_le ((valid.room r member region).trans bound))

theorem ready (valid : PlacedAllocation.Ready env base above caller)
    (fresh : above < depth) (lo hi pitch : IdxExpr)
    (before after : ScopedSequenceRecords.State) :
    PlacedAllocation.Ready env base above (close caller depth lo hi pitch before after) := by
  have growth : env.eval caller.next ≤ env.eval (next caller lo hi pitch) := by
    rw [next_eval]
    omega
  refine ⟨(allocated (valid.allocated fresh) lo hi pitch before after).covered, ?_, ?_⟩
  · intro a ha b hb different
    change a ∈ OriginAllocationLedger.move base above ⟨depth, ⟨caller.next,
      next caller lo hi pitch⟩⟩ :: caller.ledger.map (OriginAllocationLedger.move base above) at ha
    change b ∈ OriginAllocationLedger.move base above ⟨depth, ⟨caller.next,
      next caller lo hi pitch⟩⟩ :: caller.ledger.map (OriginAllocationLedger.move base above) at hb
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · exact False.elim (different rfl)
    · exact Or.inr (by simpa [OriginAllocationLedger.move, fresh,
        FormalRV.QParamQEC.Syntax.Band.at, Environment.eval, nexpr_eval] using! valid.room b hb)
    · exact Or.inl (by simpa [OriginAllocationLedger.move, fresh,
        FormalRV.QParamQEC.Syntax.Band.at, Environment.eval, nexpr_eval] using! valid.room a ha)
    · exact valid.separated a ha b hb different
  · intro r member
    change r ∈ OriginAllocationLedger.move base above ⟨depth, ⟨caller.next,
      next caller lo hi pitch⟩⟩ :: caller.ledger.map (OriginAllocationLedger.move base above)
      at member
    rcases List.mem_cons.mp member with rfl | member
    · simp [OriginAllocationLedger.move, fresh, close, Environment.eval, nexpr_eval]
    · exact (valid.room r member).trans (Nat.add_le_add_left growth _)

#verify_clean ready
#verify_clean next_eval
#verify_clean allocated
#verify_clean depths
#verify_clean reenter
#verify_clean envelope
#verify_clean body_reservation

end FormalRV.Compile.ScopedLoopReservation
