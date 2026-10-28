import FormalRV.Compile.Lowering.Scoped.ScopedAllocationContext
import FormalRV.Compile.Lowering.Loops.CompiledLoopContext
import FormalRV.Compile.Lowering.Loops.LoopBodySlots

/-!
# Ports and reservations returned by a scoped loop

This module returns a loop's caller-known ports and one barrier summary (`ports`, `close`). Its complete
logical reservation is retained at the caller's depth, so a sibling loop can reuse the body's depth
(`allocated`, `depths`, `envelope`, `body_reservation`, `reenter`), and `bindings` shows that the returned
bindings are exactly those of `CompiledLoopContext.close`. `context` shows the returned state
satisfies the scoped allocation context invariant.
-/

namespace FormalRV.Compile.ScopedLoopReturn

open FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ScopedAllocationContext (State Allocated)
open OriginAllocationLedger (Reservation Covers Separated)

def ports (depth : Nat) (lo hi : IdxExpr) (before after : LocalLowering.State)
    (older : List ScopedPortRelocation.Export) : List ScopedPortRelocation.Export :=
  if ArtifactSurface.foldIndex (.sub hi lo) = .lit 0 then older
  else (ChoiceContext.ports before after).map (fun e ↦ ⟨LoopPortReturn.escape e, depth⟩) ++ older

def close (caller : State) (depth : Nat) (binder : String) (lo hi : IdxExpr)
    (before after : LocalLowering.State) : State :=
  let next := (LoopExitPosition.close binder lo hi before).bindings.next
  { ports := ports depth lo hi before after caller.ports
    records := .loop (CompiledLoopRecords.family binder lo hi before after) :: caller.records
    next := next
    ledger := ⟨depth, ⟨caller.next, next⟩⟩ :: caller.ledger }

theorem ports_erase (depth : Nat) (lo hi : IdxExpr) (before after : LocalLowering.State)
    (older : List ScopedPortRelocation.Export) :
    ScopedPortRelocation.erase (ports depth lo hi before after older) =
      LoopPortReturn.summary lo hi before after (ScopedPortRelocation.erase older) := by
  simp only [ports, LoopPortReturn.summary]
  split <;> simp [ScopedPortRelocation.erase, List.map_map, Function.comp_def]

theorem prepared_member (depth : Nat) (lo hi : IdxExpr) (before after : LocalLowering.State)
    (older : List ScopedPortRelocation.Export) (source patch : IdxExpr) (origin : Nat)
    (member : (⟨.prepared source patch, origin⟩ : ScopedPortRelocation.Export) ∈
      ports depth lo hi before after older) :
    (⟨.prepared source patch, origin⟩ : ScopedPortRelocation.Export) ∈ older := by
  unfold ports at member
  split at member
  · exact member
  · rcases List.mem_append.mp member with marker | old
    · obtain ⟨e, _, impossible⟩ := List.mem_map.mp marker
      have equal := congrArg ScopedPortRelocation.Export.entry impossible
      cases equal
    · exact old

theorem bindings (caller : State) (depth : Nat) (binder : String) (lo hi : IdxExpr)
    (before after : LocalLowering.State) :
    (close caller depth binder lo hi before after).toFamily =
      (CompiledLoopContext.close binder lo hi before after
        (ScopedPortRelocation.erase caller.ports) caller.records).bindings := by
  simp only [close, State.toFamily, CompiledLoopContext.close, FamilySparseContext.ofLocal,
    ports_erase]

theorem allocated (valid : Allocated env above depth caller) (binder : String)
    (lo hi : IdxExpr) (before after : LocalLowering.State)
    (monotone : env.eval caller.next ≤
      env.eval (LoopExitPosition.close binder lo hi before).bindings.next) :
    Allocated env above depth (close caller depth binder lo hi before after) := by
  refine ⟨?_, ?_, ?_⟩
  · intro source patch origin member
    obtain ⟨r, present, same, lower, upper⟩ := valid.covered source patch origin
      (prepared_member depth lo hi before after caller.ports source patch origin member)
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

theorem depths (caller : State) (depth : Nat) (binder : String) (lo hi : IdxExpr)
    (before after : LocalLowering.State) (old : ∀ r ∈ caller.ledger, r.depth ≤ depth) :
    ∀ r ∈ (close caller depth binder lo hi before after).ledger, r.depth ≤ depth := by
  intro r member
  rcases List.mem_cons.mp member with rfl | member
  · exact le_rfl
  · exact old r member

theorem next_eval (env : Environment) (caller : State) (depth : Nat) (binder : String)
    (lo hi pitch : IdxExpr) (before after : LocalLowering.State)
    (position : before.bindings.next = LoopBodySlots.index binder lo caller.next pitch)
    (loFree : IndexScope.absent binder lo = true)
    (baseFree : IndexScope.absent binder caller.next = true)
    (pitchFree : IndexScope.absent binder pitch = true) :
    env.eval (close caller depth binder lo hi before after).next =
      env.eval caller.next + (env.eval hi - env.eval lo) * env.eval pitch := by
  change env.eval (CallSubstitution.index [(binder, LoopExitPosition.terminal lo hi)]
    before.bindings.next) = _
  rw [LoopExitPosition.evaluated, position,
    LoopBodySlots.index_eval env binder lo caller.next pitch loFree baseFree pitchFree]

theorem allocated_positioned (valid : Allocated env above depth caller) (binder : String)
    (lo hi pitch : IdxExpr) (before after : LocalLowering.State)
    (position : before.bindings.next = LoopBodySlots.index binder lo caller.next pitch)
    (loFree : IndexScope.absent binder lo = true)
    (baseFree : IndexScope.absent binder caller.next = true)
    (pitchFree : IndexScope.absent binder pitch = true) :
    Allocated env above depth (close caller depth binder lo hi before after) := by
  apply allocated valid binder lo hi before after
  change env.eval caller.next ≤ env.eval (close caller depth binder lo hi before after).next
  rw [next_eval env caller depth binder lo hi pitch before after position loFree baseFree pitchFree]
  omega

theorem next_eval_folded (env : Environment) (caller : State) (depth : Nat) (binder : String)
    (lo hi pitch : IdxExpr) (before after : LocalLowering.State)
    (position : ArtifactSurface.foldIndex before.bindings.next =
      ArtifactSurface.foldIndex (LoopBodySlots.index binder lo caller.next pitch))
    (loFree : IndexScope.absent binder lo = true)
    (baseFree : IndexScope.absent binder caller.next = true)
    (pitchFree : IndexScope.absent binder pitch = true) :
    env.eval (close caller depth binder lo hi before after).next =
      env.eval caller.next + (env.eval hi - env.eval lo) * env.eval pitch := by
  change env.eval (CallSubstitution.index [(binder, LoopExitPosition.terminal lo hi)]
    before.bindings.next) = _
  rw [LoopExitPosition.evaluated]
  let inside := EnvironmentTransport.bind env binder (env.eval lo + (env.eval hi - env.eval lo))
  have first := ArtifactSurface.foldIndex_correct before.bindings.next
    (fun name ↦ (inside.vars.lookup name).getD 0) inside.arrays
  have second := ArtifactSurface.foldIndex_correct (LoopBodySlots.index binder lo caller.next pitch)
    (fun name ↦ (inside.vars.lookup name).getD 0) inside.arrays
  rw [position] at first
  change inside.eval before.bindings.next = _
  have equal : inside.eval before.bindings.next =
      inside.eval (LoopBodySlots.index binder lo caller.next pitch) := first.symm.trans second
  exact equal.trans
    (LoopBodySlots.index_eval env binder lo caller.next pitch loFree baseFree pitchFree _)

theorem allocated_folded (valid : Allocated env above depth caller) (binder : String)
    (lo hi pitch : IdxExpr) (before after : LocalLowering.State)
    (position : ArtifactSurface.foldIndex before.bindings.next =
      ArtifactSurface.foldIndex (LoopBodySlots.index binder lo caller.next pitch))
    (loFree : IndexScope.absent binder lo = true)
    (baseFree : IndexScope.absent binder caller.next = true)
    (pitchFree : IndexScope.absent binder pitch = true) :
    Allocated env above depth (close caller depth binder lo hi before after) := by
  apply allocated valid binder lo hi before after
  change env.eval caller.next ≤ env.eval (close caller depth binder lo hi before after).next
  rw [next_eval_folded env caller depth binder lo hi pitch before after position
    loFree baseFree pitchFree]
  omega

theorem reenter (valid : Allocated env depth depth caller) (binder : String)
    (lo hi pitch : IdxExpr) (before after : LocalLowering.State)
    (position : before.bindings.next = LoopBodySlots.index binder lo caller.next pitch)
    (loFree : IndexScope.absent binder lo = true)
    (baseFree : IndexScope.absent binder caller.next = true)
    (pitchFree : IndexScope.absent binder pitch = true)
    (old : ∀ r ∈ caller.ledger, r.depth ≤ depth) :
    Allocated env depth (depth + 1) (close caller depth binder lo hi before after).enter :=
  (allocated_positioned valid binder lo hi pitch before after position loFree baseFree
    pitchFree).enter (depth + 1) (by omega) (depths caller depth binder lo hi before after old)

/-- Every iteration's complete logical envelope lies in the retained reservation, even when
the body has only uncertain ports or contains nested scopes. -/
theorem envelope (env : Environment) (caller : State) (depth : Nat) (binder : String)
    (lo hi pitch : IdxExpr) (before after : LocalLowering.State)
    (position : before.bindings.next = LoopBodySlots.index binder lo caller.next pitch)
    (loFree : IndexScope.absent binder lo = true)
    (baseFree : IndexScope.absent binder caller.next = true)
    (pitchFree : IndexScope.absent binder pitch = true)
    (i : Nat) (inside : i < env.eval hi - env.eval lo) (slot : Nat)
    (lower : env.eval caller.next + i * env.eval pitch ≤ slot)
    (upper : slot < env.eval caller.next + (i + 1) * env.eval pitch) :
    ∃ r ∈ (close caller depth binder lo hi before after).ledger,
      r.depth = depth ∧ env.eval r.band.lo ≤ slot ∧ slot < env.eval r.band.hi := by
  refine ⟨⟨depth, ⟨caller.next, (close caller depth binder lo hi before after).next⟩⟩,
    List.mem_cons_self, rfl, ?_, ?_⟩
  · exact (Nat.le_add_right _ _).trans lower
  · change slot < env.eval (close caller depth binder lo hi before after).next
    rw [next_eval env caller depth binder lo hi pitch before after position
      loFree baseFree pitchFree]
    exact lt_of_lt_of_le upper (Nat.add_le_add_left
      (Nat.mul_le_mul_right (env.eval pitch) (by omega)) _)

theorem context (cfg : LocalLowering.Config) (env : Environment) (ctx : Instrument.Context)
    (caller : State) (above depth : Nat) (binder : String) (lo hi : IdxExpr)
    (before after : LocalLowering.State) (cursor : GuardedPreparationCursor.Cursor)
    (allocation : Allocated env above depth (close caller depth binder lo hi before after))
    (semantics : FamilySparseContext.Invariant cfg env ctx
      (CompiledLoopContext.close binder lo hi before after
        (ScopedPortRelocation.erase caller.ports) caller.records) cursor) :
    ScopedAllocationContext.Invariant env ctx cfg.base above depth
      (close caller depth binder lo hi before after)
      (FamilySparseContext.staticCursor env
        (CompiledLoopContext.close binder lo hi before after
          (ScopedPortRelocation.erase caller.ports) caller.records) cursor) := by
  refine ⟨?_, allocation⟩
  rw [bindings]
  exact semantics.bindings

/-- A computed body bound and its maintained ledger account for every local reservation,
including skipped preparations and nested origins, inside the returned loop envelope. -/
theorem body_reservation (env : Environment) (caller body : State) (depth above bodyDepth : Nat)
    (binder : String) (lo hi : IdxExpr) (before after : LocalLowering.State)
    (certificate : BoundInterval.Certificate binder lo hi body.next)
    (position : ArtifactSurface.foldIndex before.bindings.next =
      ArtifactSurface.foldIndex (LoopBodySlots.index binder lo caller.next certificate.upper))
    (loFree : IndexScope.absent binder lo = true)
    (baseFree : IndexScope.absent binder caller.next = true)
    (i : Nat) (inside : i < env.eval hi - env.eval lo)
    (valid : Allocated (EnvironmentTransport.bind env binder (env.eval lo + i))
      above bodyDepth body)
    (fresh : above < bodyDepth) (r : Reservation) (member : r ∈ body.ledger)
    (localOrigin : above < r.depth) :
    let bodyEnv := EnvironmentTransport.bind env binder (env.eval lo + i)
    let placed := OriginAllocationLedger.move
      (LoopBodySlots.index binder lo caller.next certificate.upper) above r
    env.eval caller.next ≤ bodyEnv.eval placed.band.lo ∧
      bodyEnv.eval placed.band.hi ≤
        env.eval (close caller depth binder lo hi before after).next := by
  have room := valid.room r member (by simp [fresh, localOrigin])
  have bound := (certificate.bounds (fun name ↦ (env.vars.lookup name).getD 0) env.arrays
    (env.eval lo + i) (by change env.eval lo ≤ env.eval lo + i; omega)
    (by change env.eval lo + i < env.eval hi; omega)).2
  rw [← CallBinderSubstitution.bound_eval] at bound
  change (EnvironmentTransport.bind env binder (env.eval lo + i)).eval body.next ≤
    env.eval certificate.upper at bound
  dsimp only
  simp only [OriginAllocationLedger.move, localOrigin, ↓reduceIte]
  change env.eval caller.next ≤
      (EnvironmentTransport.bind env binder (env.eval lo + i)).eval
        (LoopBodySlots.index binder lo caller.next certificate.upper) +
      (EnvironmentTransport.bind env binder (env.eval lo + i)).eval r.band.lo ∧
    (EnvironmentTransport.bind env binder (env.eval lo + i)).eval
        (LoopBodySlots.index binder lo caller.next certificate.upper) +
      (EnvironmentTransport.bind env binder (env.eval lo + i)).eval r.band.hi ≤ _
  rw [LoopBodySlots.index_eval env binder lo caller.next certificate.upper loFree baseFree
    certificate.upper_free, next_eval_folded env caller depth binder lo hi certificate.upper
    before after position loFree baseFree certificate.upper_free]
  constructor
  · omega
  · have count := Nat.mul_le_mul_right (env.eval certificate.upper)
      (show i + 1 ≤ env.eval hi - env.eval lo by omega)
    rw [Nat.add_mul, Nat.one_mul] at count
    omega

#verify_clean ports_erase
#verify_clean prepared_member
#verify_clean bindings
#verify_clean allocated
#verify_clean depths
#verify_clean next_eval
#verify_clean allocated_positioned
#verify_clean next_eval_folded
#verify_clean allocated_folded
#verify_clean reenter
#verify_clean envelope
#verify_clean context
#verify_clean body_reservation

end FormalRV.Compile.ScopedLoopReturn
