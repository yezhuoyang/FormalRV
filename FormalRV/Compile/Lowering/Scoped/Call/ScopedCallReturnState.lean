import FormalRV.Compile.Lowering.Calls.CallReturn
import FormalRV.Compile.Lowering.Scoped.Placed.PlacedAllocation
import FormalRV.Compile.Lowering.Scoped.Port.ScopedPortHistory

/-!
# Callee allocation state returned with argument substitution

This module returns a callee's local allocation state with simultaneous argument substitution (`port`, `next`,
`close`). The callee's entire reserved extent is retained, independently of which ports a branch delivered
(`Local`, `next_eval`, `patch_bound`, `covered`, `ready`), and `represents`, `history` and `tracks` give the
returned port tracking. Flat record selectors are cleared, and the recursive record summary is returned
separately.
-/

namespace FormalRV.Compile.ScopedCallReturnState

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ScopedAllocationContext (State)
open CallSubstitution (index bind)
open ScopedPortRelocation (Export move)

def port (args : List (String × IdxExpr)) (base : IdxExpr) (depth : Nat)
    (item : Export) : Export := ⟨CallReturn.port args base item.entry, depth⟩

def next (args : List (String × IdxExpr)) (caller callee : State) : IdxExpr :=
  .add caller.next (index args callee.next)

def close (args : List (String × IdxExpr)) (depth : Nat) (caller callee : State) : State :=
  { ports := callee.ports.map (port args caller.next depth) ++ caller.ports
    next := next args caller callee
    ledger := ⟨depth, ⟨caller.next, next args caller callee⟩⟩ :: caller.ledger }

def Local (above : Nat) (callee : State) : Prop :=
  ∀ item ∈ callee.ports, above < item.depth

instance (above : Nat) (callee : State) : Decidable (Local above callee) :=
  inferInstanceAs (Decidable (∀ item ∈ callee.ports, above < item.depth))

theorem next_eval (env : Environment) (args : List (String × IdxExpr)) (caller callee : State) :
    env.eval (next args caller callee) = env.eval caller.next + (bind env args).eval callee.next :=
  congrArg (env.eval caller.next + ·) (CallSubstitution.index_eval env args callee.next)

theorem patch_bound (valid : PlacedAllocation.Ready env base above callee)
    (localPorts : Local above callee) (source patch : IdxExpr) (depth : Nat)
    (member : (⟨.prepared source patch, depth⟩ : Export) ∈ callee.ports) :
    env.eval patch < env.eval callee.next := by
  obtain ⟨reservation, present, same, _, upper⟩ := valid.covered source patch depth member
  have shifted : above < reservation.depth := same ▸ localPorts _ member
  have room := valid.room (OriginAllocationLedger.move base above reservation)
    (List.mem_map.mpr ⟨reservation, present, rfl⟩)
  simp only [OriginAllocationLedger.move, shifted, ↓reduceIte, Environment.eval, nexpr_eval,
    Nat.add_le_add_iff_left] at room
  exact upper.trans_le room

theorem covered (callerReady : PlacedAllocation.Ready env base above caller)
    (calleeReady : PlacedAllocation.Ready (bind env args) innerBase innerAbove callee)
    (localPorts : Local innerAbove callee) (depth : Nat) :
    OriginAllocationLedger.Covers env (close args depth caller callee).ledger
      (close args depth caller callee).ports := by
  intro source patch origin member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨item, present, same⟩ := List.mem_map.mp member
    rcases item with ⟨entry, oldDepth⟩
    cases entry with
    | barrier source => cases same
    | prepared s p =>
        cases same
        have bound := patch_bound calleeReady localPorts s p oldDepth present
        refine ⟨⟨depth, ⟨caller.next, next args caller callee⟩⟩, List.mem_cons_self,
          rfl, ?_, ?_⟩
        · change env.eval caller.next ≤ env.eval caller.next + env.eval (index args p)
          omega
        · change env.eval caller.next + env.eval (index args p) <
            env.eval (next args caller callee)
          rw [next_eval, CallSubstitution.index_eval]
          omega
  · obtain ⟨r, present, same, lower, upper⟩ := callerReady.covered source patch origin member
    exact ⟨r, List.mem_cons_of_mem _ present, same, lower, upper⟩

theorem ready (callerReady : PlacedAllocation.Ready env base above caller)
    (calleeReady : PlacedAllocation.Ready (bind env args) innerBase innerAbove callee)
    (localPorts : Local innerAbove callee) (fresh : above < depth) :
    PlacedAllocation.Ready env base above (close args depth caller callee) := by
  have growth : env.eval caller.next ≤ env.eval (next args caller callee) := by
    rw [next_eval]
    omega
  refine ⟨covered callerReady calleeReady localPorts depth, ?_, ?_⟩
  · intro a ha b hb different
    change a ∈ OriginAllocationLedger.move base above ⟨depth, ⟨caller.next,
      next args caller callee⟩⟩ :: caller.ledger.map (OriginAllocationLedger.move base above) at ha
    change b ∈ OriginAllocationLedger.move base above ⟨depth, ⟨caller.next,
      next args caller callee⟩⟩ :: caller.ledger.map (OriginAllocationLedger.move base above) at hb
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · exact False.elim (different rfl)
    · exact Or.inr (by simpa [OriginAllocationLedger.move, fresh,
        FormalRV.QParamQEC.Syntax.Band.at, Environment.eval, nexpr_eval]
        using! callerReady.room b hb)
    · exact Or.inl (by simpa [OriginAllocationLedger.move, fresh,
        FormalRV.QParamQEC.Syntax.Band.at, Environment.eval, nexpr_eval]
        using! callerReady.room a ha)
    · exact callerReady.separated a ha b hb different
  · intro r member
    change r ∈ OriginAllocationLedger.move base above ⟨depth, ⟨caller.next,
      next args caller callee⟩⟩ :: caller.ledger.map (OriginAllocationLedger.move base above)
      at member
    rcases List.mem_cons.mp member with rfl | member
    · simp [OriginAllocationLedger.move, fresh, close, Environment.eval, nexpr_eval]
    · exact (callerReady.room r member).trans (Nat.add_le_add_left growth _)

theorem represents (env : Environment) (args : List (String × IdxExpr))
    (base start inner : IdxExpr) (above depth innerAbove : Nat) (family : String)
    (item : Export) (writes : List PortHistory.Write)
    (fresh : above < depth) (localPort : innerAbove < item.depth)
    (aligned : (bind env args).eval inner = env.eval base + env.eval start)
    (valid : SymbolicPorts.Represents (bind env args) family
      (move inner innerAbove item).entry writes) :
    SymbolicPorts.Represents env family (move base above (port args start depth item)).entry
      writes := by
  rcases item with ⟨entry, origin⟩
  cases entry with
  | prepared source patch =>
      simp only [move, ScopedPortRelocation.movePair, port, CallReturn.port, fresh, localPort,
        ↓reduceIte, SymbolicPorts.Represents] at valid ⊢
      change writes = [⟨env.eval (index args source), family,
        env.eval base + (env.eval start + env.eval (index args patch)), 0⟩]
      change writes = [⟨(bind env args).eval source, family,
        (bind env args).eval inner + (bind env args).eval patch, 0⟩] at valid
      simpa only [CallSubstitution.index_eval, aligned, Nat.add_assoc] using! valid
  | barrier source =>
      cases source with
      | none => trivial
      | some source =>
          simpa [move, port, CallReturn.port, fresh, localPort, SymbolicPorts.Represents,
            CallSubstitution.index_eval] using! valid

theorem history (env : Environment) (args : List (String × IdxExpr))
    (base inner : IdxExpr) (above depth innerAbove : Nat) (family : String)
    (caller callee : State) (input output : PortHistory.Map)
    (fresh : above < depth) (localPorts : Local innerAbove callee)
    (aligned : (bind env args).eval inner = env.eval base + env.eval caller.next)
    (valid : ScopedPortHistory.Delta (bind env args) inner innerAbove family [] callee.ports
      input output) :
    ScopedPortHistory.Delta env base above family caller.ports
      (close args depth caller callee).ports input output := by
  obtain ⟨actual, shape, represented, same⟩ := valid
  refine ⟨actual.map (fun item ↦ (port args caller.next depth item.1, item.2)), ?_, ?_, ?_⟩
  · simp only [close, shape, List.append_nil, List.map_map, Function.comp_def]
  · intro item member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    have originalMember : original.1 ∈ callee.ports := by
      simp only [shape, List.append_nil]
      exact List.mem_map.mpr ⟨original, present, rfl⟩
    exact represents env args base caller.next inner above depth innerAbove family original.1
      original.2 fresh (localPorts _ originalMember) aligned (represented original present)
  · simpa only [ScopedPortHistory.writes, List.flatMap_map, Function.comp_def] using! same

theorem tracks (valid : ScopedPortHistory.Delta env base above family before after input output)
    (tracked : SymbolicPorts.Tracks env family
      (ScopedPortRelocation.erase (before.map (move base above))) input) :
    SymbolicPorts.Tracks env family (ScopedPortRelocation.erase (after.map (move base above)))
      output := by
  obtain ⟨actual, shape, represented, same⟩ := valid
  have result := tracked.prepend env family _ input
    (actual.map (fun item ↦ ((move base above item.1).entry, item.2))) (by
      intro item member
      obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
      exact represented original present)
  simpa only [shape, same, ScopedPortRelocation.erase, List.map_append, List.map_map,
    Function.comp_def, SymbolicPorts.history, ScopedPortHistory.writes, List.flatMap_map]
    using! result

#verify_clean next_eval
#verify_clean patch_bound
#verify_clean covered
#verify_clean ready
#verify_clean represents
#verify_clean history
#verify_clean tracks

end FormalRV.Compile.ScopedCallReturnState
