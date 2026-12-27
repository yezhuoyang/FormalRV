import FormalRV.Compile.Lowering.Scoped.Placed.PlacedLoopAdmission
import FormalRV.Compile.Lowering.RecordCompiler.LoopPairContext

/-!
# Allocation readiness for two changing bindings

This module proves allocation readiness for two simultaneously changing scalar bindings: the actual frontier
may depend on either binder, while retained reservations and ports must be independent of both. `fixed` and
`band_fixed` show that expressions and reservations free of both names are unchanged, and `transfer` carries
readiness between iterations.
-/

namespace FormalRV.Compile.PlacedPairAdmission

open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamQEC.Syntax (Band)
open TranslationValidation (Environment)
open ScopedAllocationContext (State)
open OriginAllocationLedger (Reservation move)
open PlacedLoopAdmission (stable reservationFree moved_free)
open LoopPairContext (environment)

theorem fixed (env : Environment) (counter binder : String) (i value : Nat) (e : IdxExpr)
    (counterFree : IndexScope.absent counter e = true)
    (binderFree : IndexScope.absent binder e = true) :
    (environment env counter binder i value).eval e = env.eval e := by
  simp only [environment, LoopBinderContext.eval_free _ binder value e binderFree,
    LoopBinderContext.eval_free _ counter i e counterFree]

theorem band_fixed (env : Environment) (counter binder : String) (i value : Nat) (r : Reservation)
    (counterFree : reservationFree counter r = true)
    (binderFree : reservationFree binder r = true) :
    r.band.at (environment env counter binder i value) = r.band.at env := by
  obtain ⟨cl, ch⟩ := Bool.and_eq_true_iff.mp counterFree
  obtain ⟨bl, bh⟩ := Bool.and_eq_true_iff.mp binderFree
  simp only [Band.at, fixed env counter binder i value r.band.lo cl bl,
    fixed env counter binder i value r.band.hi ch bh]

theorem transfer (env : Environment) (counter binder : String) (i j first second : Nat)
    (base : IdxExpr) (above : Nat) (state : State)
    (counterFree : stable counter base state = true)
    (binderFree : stable binder base state = true)
    (valid : PlacedAllocation.Ready (environment env counter binder i first) base above state)
    (advance : (environment env counter binder i first).eval state.next ≤
      (environment env counter binder j second).eval state.next) :
    PlacedAllocation.Ready (environment env counter binder j second) base above state := by
  obtain ⟨⟨cb, cr⟩, cp⟩ := Bool.and_eq_true_iff.mp counterFree
    |>.imp_left Bool.and_eq_true_iff.mp
  obtain ⟨⟨bb, br⟩, bp⟩ := Bool.and_eq_true_iff.mp binderFree
    |>.imp_left Bool.and_eq_true_iff.mp
  have counterBand (r : Reservation) (member : r ∈ state.ledger) :=
    List.all_eq_true.mp cr r member
  have binderBand (r : Reservation) (member : r ∈ state.ledger) :=
    List.all_eq_true.mp br r member
  have movedCounter (r : Reservation) (member : r ∈ state.ledger.map (move base above)) :
      reservationFree counter r = true := by
    obtain ⟨r, present, rfl⟩ := List.mem_map.mp member
    exact moved_free counter base above r cb (counterBand r present)
  have movedBinder (r : Reservation) (member : r ∈ state.ledger.map (move base above)) :
      reservationFree binder r = true := by
    obtain ⟨r, present, rfl⟩ := List.mem_map.mp member
    exact moved_free binder base above r bb (binderBand r present)
  refine ⟨?_, ?_, ?_⟩
  · intro source patch depth member
    obtain ⟨r, present, origin, lo, hi⟩ := valid.covered source patch depth member
    have patchC := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp cp _ member)).2
    have patchB := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp bp _ member)).2
    obtain ⟨cl, ch⟩ := Bool.and_eq_true_iff.mp (counterBand r present)
    obtain ⟨bl, bh⟩ := Bool.and_eq_true_iff.mp (binderBand r present)
    refine ⟨r, present, origin, ?_, ?_⟩
    · simpa only [fixed env counter binder _ _ r.band.lo cl bl,
        fixed env counter binder _ _ patch patchC patchB] using! lo
    · simpa only [fixed env counter binder _ _ r.band.hi ch bh,
        fixed env counter binder _ _ patch patchC patchB] using! hi
  · intro a ha b hb different
    simpa only [band_fixed env counter binder _ _ a (movedCounter a ha) (movedBinder a ha),
      band_fixed env counter binder _ _ b (movedCounter b hb) (movedBinder b hb)] using!
        valid.separated a ha b hb different
  · intro r member
    have ch := (Bool.and_eq_true_iff.mp (movedCounter r member)).2
    have bh := (Bool.and_eq_true_iff.mp (movedBinder r member)).2
    have room := valid.room r member
    simp only [fixed env counter binder _ _ r.band.hi ch bh,
      fixed env counter binder _ _ base cb bb] at room ⊢
    exact room.trans (Nat.add_le_add_left advance _)

#verify_clean fixed
#verify_clean band_fixed
#verify_clean transfer

end FormalRV.Compile.PlacedPairAdmission
