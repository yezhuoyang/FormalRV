import FormalRV.Compile.Lowering.Scoped.Placed.PlacedAllocation
import FormalRV.Compile.Lowering.Loops.LoopBodySlots
import FormalRV.Compile.Lowering.Records.SymbolicLoopAffine

/-!
# Loop admission from placed allocation readiness

A loop's retained allocation ledger is checked once for binder independence: `reservationFree` and `stable`
check that the base, every reservation band and every active port are free of the loop binder. `band_fixed`,
`moved_free` and `transfer` show that readiness then moves between binder values, and `iterations` and `enter`
give readiness at every affine slot, including table-valued pitches, without a caller-provided allocation
proof for each iteration.
-/

namespace FormalRV.Compile.PlacedLoopAdmission

open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open ScopedAllocationContext (State)
open OriginAllocationLedger (Reservation move)
open EnvironmentTransport (bind)

def reservationFree (binder : String) (reservation : Reservation) : Bool :=
  IndexScope.absent binder reservation.band.lo && IndexScope.absent binder reservation.band.hi

def stable (binder : String) (base : IdxExpr) (state : State) : Bool :=
  IndexScope.absent binder base && state.ledger.all (reservationFree binder) &&
    state.ports.all (fun item ↦ LoopBinderContext.portFree binder item.entry)

theorem band_fixed (env : Environment) (binder : String) (value : Nat) (r : Reservation)
    (unused : reservationFree binder r = true) :
    r.band.at (bind env binder value) = r.band.at env := by
  obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp unused
  simp only [FormalRV.QParamQEC.Syntax.Band.at,
    LoopBinderContext.eval_free env binder value r.band.lo lo,
    LoopBinderContext.eval_free env binder value r.band.hi hi]

theorem moved_free (binder : String) (base : IdxExpr) (above : Nat) (r : Reservation)
    (baseFree : IndexScope.absent binder base = true)
    (unused : reservationFree binder r = true) :
    reservationFree binder (move base above r) = true := by
  obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp unused
  by_cases shifted : above < r.depth <;>
    simp [move, shifted, reservationFree, IndexScope.absent, baseFree, lo, hi]

theorem transfer (env : Environment) (binder : String) (first second : Nat)
    (base : IdxExpr) (above : Nat) (state : State)
    (unused : stable binder base state = true)
    (valid : PlacedAllocation.Ready (bind env binder first) base above state)
    (advance : (bind env binder first).eval state.next ≤
      (bind env binder second).eval state.next) :
    PlacedAllocation.Ready (bind env binder second) base above state := by
  obtain ⟨ledgerFree, portsFree⟩ := Bool.and_eq_true_iff.mp unused
  obtain ⟨baseFree, ledgerFree⟩ := Bool.and_eq_true_iff.mp ledgerFree
  have bandFree (r : Reservation) (member : r ∈ state.ledger) :=
    List.all_eq_true.mp ledgerFree r member
  have movedFree (r : Reservation) (member : r ∈ state.ledger.map (move base above)) :
      reservationFree binder r = true := by
    obtain ⟨r, original, rfl⟩ := List.mem_map.mp member
    exact moved_free binder base above r baseFree (bandFree r original)
  refine ⟨?_, ?_, ?_⟩
  · intro source patch depth member
    obtain ⟨r, hr, origin, lo, hi⟩ := valid.covered source patch depth member
    have portFree := List.all_eq_true.mp portsFree _ member
    have patchFree := (Bool.and_eq_true_iff.mp portFree).2
    obtain ⟨lowerFree, upperFree⟩ := Bool.and_eq_true_iff.mp (bandFree r hr)
    refine ⟨r, hr, origin, ?_, ?_⟩
    · simpa only [LoopBinderContext.eval_free env binder _ r.band.lo lowerFree,
        LoopBinderContext.eval_free env binder _ patch patchFree] using! lo
    · simpa only [LoopBinderContext.eval_free env binder _ r.band.hi upperFree,
        LoopBinderContext.eval_free env binder _ patch patchFree] using! hi
  · intro a ha b hb different
    simpa only [band_fixed env binder _ a (movedFree a ha),
      band_fixed env binder _ b (movedFree b hb)] using! valid.separated a ha b hb different
  · intro r member
    have upperFree := (Bool.and_eq_true_iff.mp (movedFree r member)).2
    have room := valid.room r member
    simp only [LoopBinderContext.eval_free env binder _ r.band.hi upperFree,
      LoopBinderContext.eval_free env binder _ base baseFree] at room ⊢
    exact room.trans (Nat.add_le_add_left advance _)

/-- Natural-valued computed pitches give monotone allocation frontiers at every trip count. -/
theorem iterations (env : Environment) (binder : String) (lo base first pitch : IdxExpr)
    (above : Nat) (state : State) (unused : stable binder base state = true)
    (loFree : IndexScope.absent binder lo = true)
    (firstFree : IndexScope.absent binder first = true)
    (pitchFree : IndexScope.absent binder pitch = true)
    (positioned : SymbolicLoopAffine.normal state.next =
      SymbolicLoopAffine.normal (LoopBodySlots.index binder lo first pitch))
    (valid : PlacedAllocation.Ready (bind env binder (env.eval lo)) base above state) (i : Nat) :
    PlacedAllocation.Ready (bind env binder (env.eval lo + i)) base above state := by
  apply transfer env binder (env.eval lo) (env.eval lo + i) base above state unused valid
  have position (current : Environment) :
      current.eval state.next = current.eval (LoopBodySlots.index binder lo first pitch) := by
    have same := congrArg (fun e ↦ current.eval e) positioned
    simpa only [Environment.eval, SymbolicLoopAffine.normal_eval] using! same
  rw [position, position]
  have initial := LoopBodySlots.index_eval env binder lo first pitch loFree firstFree pitchFree 0
  have current := LoopBodySlots.index_eval env binder lo first pitch loFree firstFree pitchFree i
  simp only [Nat.add_zero, Nat.zero_mul] at initial
  rw [initial, current]
  omega

theorem enter (env : Environment) (binder : String) (value : Nat)
    (base : IdxExpr) (above : Nat) (state : State)
    (unused : stable binder base state = true)
    (nextFree : IndexScope.absent binder state.next = true)
    (valid : PlacedAllocation.Ready env base above state) :
    PlacedAllocation.Ready (bind env binder value) base above state := by
  let original := (env.vars.lookup binder).getD 0
  have equivalent := EnvironmentTransport.bind_equivalent env binder original rfl
  have initial : PlacedAllocation.Ready (bind env binder original) base above state := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [OriginAllocationLedger.Covers, equivalent.eval] using! valid.covered
    · simpa only [PlacedAllocation.Separated, equivalent.band] using! valid.separated
    · simpa only [equivalent.eval] using! valid.room
  exact transfer env binder original value base above state unused initial
    (by simp only [LoopBinderContext.eval_free env binder _ state.next nextFree, le_refl])

#verify_clean band_fixed
#verify_clean moved_free
#verify_clean transfer
#verify_clean iterations
#verify_clean enter

end FormalRV.Compile.PlacedLoopAdmission
