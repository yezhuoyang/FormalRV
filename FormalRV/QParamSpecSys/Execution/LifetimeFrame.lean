import FormalRV.QParamSpecSys.Execution.Lifetimes

/-!
# Local admission and foreign frames for the lifetime transition

This module gives local admission and foreign-frame rules for the lifetime transition: `opened` and
`touched` name an operation's keys, `validStep_of_local_agreement` and `step_of_local_agreement` admit a
step from local agreement, and `advance_preserves_disjoint_live` and `step_preserves_disjoint_live` frame
foreign leases. The global clock is supplied separately, since independence cannot justify time going
backwards. Foreign leases keep both their keys and `busyUntil` values in their original list order.
Neither rule equates peaks or clocks, commutes operations, or introduces another interpreter.
-/

namespace FormalRV.QParamSpecSys.LifetimeFrame

open FormalRV.System.SysProg Lifetimes

def opened (env : String → Nat) (op : SysOp) : List Key :=
  allocationKeys env op ++ workspaceKeys env op

def touched (env : String → Nat) (op : SysOp) : List Key :=
  opened env op ++ usedKeys env op ++ releasedKeys env op

/-- Ownership tests transfer locally; chronological admission remains a separate global fact. -/
theorem validStep_of_local_agreement {timing : SysParams} {env : String → Nat}
    {localLedger globalLedger : Ledger} {op : SysOp}
    (localOK : validStep timing env localLedger op = true)
    (globalClock : globalLedger.lastStart ≤ Time.toNs env op.startAt)
    (openPresence : ∀ key ∈ opened env op,
      localLedger.live.any (fun lease => lease.key == key) =
        globalLedger.live.any (fun lease => lease.key == key))
    (useReadiness : ∀ key ∈ usedKeys env op ++ releasedKeys env op,
      available localLedger (Time.toNs env op.startAt) key =
        available globalLedger (Time.toNs env op.startAt) key) :
    validStep timing env globalLedger op = true := by
  simp only [validStep, Bool.and_eq_true, decide_eq_true_eq] at localOK ⊢
  have fresh : (opened env op).all
      (fun key => !globalLedger.live.any (fun lease => lease.key == key)) = true := by
    apply List.all_eq_true.mpr
    intro key member
    rw [← openPresence key member]
    exact List.all_eq_true.mp localOK.1.1.2 key member
  have ready : (usedKeys env op ++ releasedKeys env op).all
      (available globalLedger (Time.toNs env op.startAt)) = true := by
    apply List.all_eq_true.mpr
    intro key member
    rw [← useReadiness key member]
    exact List.all_eq_true.mp localOK.1.2 key member
  exact ⟨⟨⟨⟨⟨localOK.1.1.1.1.1, globalClock⟩, localOK.1.1.1.2⟩, fresh⟩, ready⟩,
    localOK.2⟩

theorem step_of_local_agreement {timing : SysParams} {env : String → Nat}
    {localLedger globalLedger : Ledger} {op : SysOp}
    (localOK : validStep timing env localLedger op = true)
    (globalClock : globalLedger.lastStart ≤ Time.toNs env op.startAt)
    (openPresence : ∀ key ∈ opened env op,
      localLedger.live.any (fun lease => lease.key == key) =
        globalLedger.live.any (fun lease => lease.key == key))
    (useReadiness : ∀ key ∈ usedKeys env op ++ releasedKeys env op,
      available localLedger (Time.toNs env op.startAt) key =
        available globalLedger (Time.toNs env op.startAt) key) :
    step timing env globalLedger op = some (advance timing env globalLedger op) := by
  simp only [step,
    validStep_of_local_agreement localOK globalClock openPresence useReadiness, ↓reduceIte]

private theorem filter_opened (keys footprint : List Key) (finish : Nat)
    (disjoint : ∀ key ∈ keys, key ∉ footprint) :
    ((keys.map fun key => (⟨key, finish⟩ : Lease)).filter
      fun lease => footprint.contains lease.key) = [] := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
      have absent := disjoint key (by simp)
      have tail := ih (fun other member => disjoint other (by simp [member]))
      simpa [absent] using! tail

private theorem filter_updated (leases : List Lease) (frees uses footprint : List Key)
    (finish : Nat) (freeDisjoint : ∀ key ∈ frees, key ∉ footprint)
    (useDisjoint : ∀ key ∈ uses, key ∉ footprint) :
    (((leases.filter fun lease => !frees.contains lease.key).map fun lease =>
        if uses.contains lease.key then { lease with busyUntil := finish } else lease).filter
      fun lease => footprint.contains lease.key) =
        leases.filter (fun lease => footprint.contains lease.key) := by
  induction leases with
  | nil => rfl
  | cons lease rest ih =>
      by_cases foreign : lease.key ∈ footprint
      · have notFree : lease.key ∉ frees := fun member => freeDisjoint _ member foreign
        have notUsed : lease.key ∉ uses := fun member => useDisjoint _ member foreign
        simpa [foreign, notFree, notUsed] using! ih
      · by_cases freed : lease.key ∈ frees <;>
          by_cases used : lease.key ∈ uses <;> simpa [foreign, freed, used] using! ih

/-- Foreign full leases are unchanged; the actual global peak and clock are left unrestricted. -/
theorem advance_preserves_disjoint_live (timing : SysParams) (env : String → Nat)
    (globalLedger : Ledger) (op : SysOp) (footprint : List Key)
    (disjoint : ∀ key ∈ touched env op, key ∉ footprint) :
    (advance timing env globalLedger op).live.filter
        (fun lease => footprint.contains lease.key) =
      globalLedger.live.filter (fun lease => footprint.contains lease.key) := by
  have openDisjoint : ∀ key ∈ opened env op, key ∉ footprint := by
    intro key member
    exact disjoint key (by simp [touched, member])
  have freeDisjoint : ∀ key ∈ releasedKeys env op, key ∉ footprint := by
    intro key member
    exact disjoint key (by simp [touched, member])
  have useDisjoint : ∀ key ∈ usedKeys env op, key ∉ footprint := by
    intro key member
    exact disjoint key (by simp [touched, member])
  have openedGone := filter_opened (allocationKeys env op ++ workspaceKeys env op) footprint
    (Time.toNs env op.startAt + opHoldNsAt timing env op.kind) openDisjoint
  simp only [advance, List.filter_append]
  rw [filter_updated _ _ _ _ _ freeDisjoint useDisjoint, openedGone, List.append_nil]

theorem step_preserves_disjoint_live {timing : SysParams} {env : String → Nat}
    {before after : Ledger} {op : SysOp} (footprint : List Key)
    (accepted : step timing env before op = some after)
    (disjoint : ∀ key ∈ touched env op, key ∉ footprint) :
    after.live.filter (fun lease => footprint.contains lease.key) =
      before.live.filter (fun lease => footprint.contains lease.key) := by
  rw [step_eq_advance accepted]
  exact advance_preserves_disjoint_live timing env before op footprint disjoint

#verify_clean validStep_of_local_agreement
#verify_clean step_of_local_agreement
#verify_clean advance_preserves_disjoint_live
#verify_clean step_preserves_disjoint_live

end FormalRV.QParamSpecSys.LifetimeFrame
