import FormalRV.QParamSpecSys.Execution.Protocol
import FormalRV.QParamSpecSys.Execution.LifetimeInterleaving

/-!
# Framing protocol transitions with unrelated records and routes

This module frames canonical protocol transitions with unrelated classical records and route
capabilities. `traffic` and `invalidates` name what an operation touches, `framed` joins a foreign
state with a local one, and `Separate` is the side condition; `foreign_reads`, `foreign_writes`,
`foreign_routes`, `valid_framed` and `advance_framed` are the framing results.
-/
namespace FormalRV.QParamSpecSys.ProtocolFraming
open FormalRV.System.SysProg Protocol
set_option autoImplicit false
set_option maxHeartbeats 1600000

def traffic (env : String → Nat) (op : SysOp) : List RecordKey :=
  recordKeys env op.reads ++ recordKeys env op.writes

def invalidates (env : String → Nat) (op : SysOp) : List Lifetimes.Key :=
  Lifetimes.releasedKeys env op ++ Lifetimes.allocationKeys env op ++
    Lifetimes.workspaceKeys env op ++
    (match op.kind with | .route => Lifetimes.keysOf env 1 op.qubits | _ => [])

def framed (foreign localState : State) : State :=
  ⟨foreign.records ++ localState.records, foreign.routes ++ localState.routes,
    localState.lastStart⟩

/-- Foreign records cannot be read, written, or decoded; foreign routes cannot be invalidated. -/
def Separate (env : String → Nat) (foreign : State) (op : SysOp) : Prop :=
  (∀ record ∈ foreign.records, record.key ∉ traffic env op) ∧
  (∀ route ∈ foreign.routes, ∀ key ∈ route.keys, key ∉ invalidates env op)

theorem foreign_reads {env : String → Nat} {foreign : State} {op : SysOp}
    (separate : Separate env foreign op) (record : Record) (member : record ∈ foreign.records) :
    (recordKeys env op.reads).contains record.key = false := by
  apply Bool.eq_false_iff.mpr
  intro present
  have present : record.key ∈ recordKeys env op.reads := by simpa using! present
  exact separate.1 record member (List.mem_append_left _ present)

theorem foreign_writes {env : String → Nat} {foreign : State} {op : SysOp}
    (separate : Separate env foreign op) (key : RecordKey)
    (member : key ∈ recordKeys env op.writes) :
    foreign.records.any (fun record ↦ record.key == key) = false := by
  simp only [List.any_eq_false, beq_iff_eq]
  intro record present equal
  exact separate.1 record present (equal.symm ▸ List.mem_append_right _ member)

theorem foreign_routes {env : String → Nat} {foreign : State} {op : SysOp}
    (separate : Separate env foreign op) (route : Route) (member : route ∈ foreign.routes) :
    route.keys.any (invalidates env op).contains = false := by
  simp only [List.any_eq_false, List.contains_iff_mem]
  exact separate.2 route member

/-- Local readiness and routing witnesses remain valid after adding an unrelated frame. -/
theorem valid_framed {env : String → Nat} {foreign localState : State} {op : SysOp}
    (separate : Separate env foreign op) (valid : validStep env localState op = true) :
    validStep env (framed foreign localState) op = true := by
  have raw (t : Nat) (key : RecordKey) (ready : rawReady localState t key = true) :
      rawReady (framed foreign localState) t key = true := by
    simp only [rawReady, framed, List.any_append] at ready ⊢
    simp only [ready, Bool.or_true]
  have control (t : Nat) (key : RecordKey) (ready : controlReady localState t key = true) :
      controlReady (framed foreign localState) t key = true := by
    simp only [controlReady, framed, List.any_append] at ready ⊢
    simp only [ready, Bool.or_true]
  have frame (t : Nat) (key : RecordKey) (ready : frameReady localState t key = true) :
      frameReady (framed foreign localState) t key = true := by
    simp only [frameReady, framed, List.any_append] at ready ⊢
    simp only [ready, Bool.or_true]
  have route (t : Nat) (keys : List Lifetimes.Key)
      (ready : routeReady localState t keys = true) :
      routeReady (framed foreign localState) t keys = true := by
    simp only [routeReady, framed, List.any_append] at ready ⊢
    simp only [ready, Bool.or_true]
  simp only [validStep, Bool.and_eq_true] at valid ⊢
  refine ⟨⟨?_, ?_⟩, valid.2⟩
  · have localRoute := valid.1.1
    cases kind : op.kind <;> simp only [routeOK, kind] at localRoute ⊢
    all_goals try exact localRoute
    simp only [Bool.and_eq_true] at localRoute ⊢
    exact ⟨localRoute.1, route _ _ localRoute.2⟩
  · have fresh := foreign_writes separate
    have readsRaw : (recordKeys env op.reads).all (rawReady localState (op.startAt.toNs env)) =
        true → (recordKeys env op.reads).all
          (rawReady (framed foreign localState) (op.startAt.toNs env)) = true := by
      simp only [List.all_eq_true]; exact fun h key member ↦ raw _ _ (h key member)
    have readsControl : (recordKeys env op.reads).all
        (controlReady localState (op.startAt.toNs env)) = true →
        (recordKeys env op.reads).all
          (controlReady (framed foreign localState) (op.startAt.toNs env)) = true := by
      simp only [List.all_eq_true]; exact fun h key member ↦ control _ _ (h key member)
    have readsFrame : (recordKeys env op.reads).all
        (frameReady localState (op.startAt.toNs env)) = true →
        (recordKeys env op.reads).all
          (frameReady (framed foreign localState) (op.startAt.toNs env)) = true := by
      simp only [List.all_eq_true]; exact fun h key member ↦ frame _ _ (h key member)
    have writes : (recordKeys env op.writes).all
        (fun k ↦ !localState.records.any (fun r ↦ r.key == k)) = true →
        (recordKeys env op.writes).all
          (fun k ↦ !(framed foreign localState).records.any (fun r ↦ r.key == k)) = true := by
      simp only [List.all_eq_true]
      intro h key member
      simpa [framed, List.any_append, fresh key member] using! h key member
    have localRecords := valid.1.2
    simp only [recordsOK, Bool.and_eq_true] at localRecords ⊢
    obtain ⟨⟨⟨⟨readBands, writeBands⟩, adaptive⟩, freshLocal⟩, body⟩ := localRecords
    refine ⟨⟨⟨⟨readBands, writeBands⟩, adaptive⟩, writes freshLocal⟩, ?_⟩
    cases kind : op.kind <;> simp only [kind, Bool.and_eq_true] at body ⊢
    all_goals first
      | exact body
      | exact readsControl body
      | exact ⟨body.1, readsFrame body.2⟩
      | exact ⟨body.1, readsControl body.2⟩
      | exact ⟨body.1, readsRaw body.2⟩

theorem advance_framed (timing : SysParams) (env : String → Nat)
    (foreign localState : State) (op : SysOp) (separate : Separate env foreign op) :
    advance timing env (framed foreign localState) op =
      framed foreign (advance timing env localState op) := by
  have reads := foreign_reads separate
  have routes : foreign.routes.filter (fun r ↦ !r.keys.any (invalidates env op).contains) =
      foreign.routes := by
    apply List.filter_eq_self.mpr
    intro r member
    simp [foreign_routes separate r member]
  have records : foreign.records.map (fun r ↦
      if (recordKeys env op.reads).contains r.key then
        { r with decodedAt := some (op.startAt.toNs env + opHoldNsAt timing env op.kind) }
      else r) = foreign.records := by
    apply List.map_congr_left (f := _) (g := id)
      (fun r member ↦ by simp only [reads r member, Bool.false_eq_true, ↓reduceIte, id_eq]) |>.trans
        (List.map_id _)
  change (⟨_, _, _⟩ : State) = ⟨_, _, _⟩
  congr 1
  · cases kind : op.kind <;> simp only [kind] at records <;>
      simp only [advance, framed, kind, List.map_append, records, List.append_assoc]
  · cases kind : op.kind <;> simp only [invalidates, kind, List.append_assoc] at routes <;>
      simp only [advance, framed, kind, List.filter_append, routes, List.append_assoc]

#verify_clean foreign_reads
#verify_clean foreign_writes
#verify_clean foreign_routes
#verify_clean valid_framed
#verify_clean advance_framed
end FormalRV.QParamSpecSys.ProtocolFraming
