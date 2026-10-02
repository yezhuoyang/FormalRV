import FormalRV.QParamSpecPPM.ClosedScopeContinuation
import FormalRV.QParamSpecPPM.AllocatorRecordLayout

/-! Local capsules for the existing fresh allocator. These prove allocation existence,
the actual private width (including resets), and capture checks. They make no quantum
correctness or public-record uniqueness claim. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.RecordAllocationCapsule

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open ClosedScopeSpine AllocatorRecordLayout

def Allocatable (p : QParamPPMAST) : Prop :=
  ∀ ab mb ma off base cm, (allocCircAt ab mb ma off base cm p).isSome = true

structure Capsule (p : QParamPPMAST) (n : Nat) : Prop where
  closed : closedE (mWidth p) = true
  width : ∀ env ae, (mWidth p).eval env ae = n
  layout : ∀ start, closedE start = true → check start p = true
  alloc : Allocatable p

theorem nop : Capsule .nop 0 := ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩

theorem app {a b : QParamPPMAST} {n m : Nat} (ha : Capsule a n) (hb : Capsule b m) :
    Capsule (.app a b) (n+m) := by
  refine ⟨by simp [mWidth, closedE, ha.closed, hb.closed], ?_, ?_, ?_⟩
  · intro env ae
    simp only [mWidth, nexpr_eval, ha.width, hb.width]
  · intro start hs
    simp only [check, ha.layout start hs, Bool.true_and]
    exact hb.layout _ (by simp [closedE, hs, ha.closed])
  · intro ab mb ma off base cm
    obtain ⟨⟨ca,next,map⟩, hca⟩ := Option.isSome_iff_exists.mp (ha.alloc ab mb ma off base cm)
    simpa only [allocCircAt, hca, Option.isSome_map] using hb.alloc ab mb ma off next map

theorem ite (guard : GPred) {a b : QParamPPMAST} {n m : Nat}
    (ha : Capsule a n) (hb : Capsule b m) : Capsule (.ite guard a b) (n+m) := by
  refine ⟨by simp [mWidth, closedE, ha.closed, hb.closed], ?_, ?_, ?_⟩
  · intro env ae
    simp only [mWidth, nexpr_eval, ha.width, hb.width]
  · intro start hs
    simp only [check, ha.layout start hs, Bool.true_and]
    exact hb.layout _ (by simp [closedE, hs, ha.closed])
  · intro ab mb ma off base cm
    obtain ⟨⟨ca,next,map⟩, hca⟩ := Option.isSome_iff_exists.mp (ha.alloc ab mb ma off base cm)
    simpa only [allocCircAt, hca, Option.isSome_map] using hb.alloc ab mb ma off next cm

theorem plug_width (xs : List QParamPPMAST) (tail : QParamPPMAST)
    (env : VarEnv) (ae : ArrEnv) :
    (mWidth (plug xs tail)).eval env ae =
      (mWidth (plug xs .nop)).eval env ae + (mWidth tail).eval env ae := by
  induction xs with
  | nil => simp [plug, mWidth, nexpr_eval]
  | cons x xs ih => simp only [plug, List.foldr_cons, mWidth, nexpr_eval] at ih ⊢; omega

theorem plug_closed (xs : List QParamPPMAST) (tail : QParamPPMAST)
    (hp : closedE (mWidth (plug xs .nop)) = true) (ht : closedE (mWidth tail) = true) :
    closedE (mWidth (plug xs tail)) = true := by
  induction xs with
  | nil => exact ht
  | cons x xs ih =>
      simp only [plug, List.foldr_cons, mWidth, closedE, Bool.and_eq_true] at hp ⊢
      exact ⟨hp.1, ih hp.2⟩

theorem plug_layout (xs : List QParamPPMAST) (tail : QParamPPMAST) (start : GExpr)
    (hs : closedE start = true) (hw : closedE (mWidth (plug xs .nop)) = true)
    (hp : check start (plug xs .nop) = true)
    (ht : ∀ s, closedE s = true → check s tail = true) :
    check start (plug xs tail) = true := by
  induction xs generalizing start with
  | nil => exact ht start hs
  | cons x xs ih =>
      simp only [plug, List.foldr_cons, mWidth, closedE, Bool.and_eq_true] at hw
      simp only [plug, List.foldr_cons, check, Bool.and_eq_true] at hp ⊢
      exact ⟨hp.1, ih _ (by simp [closedE, hs, hw.1]) hw.2 hp.2⟩

theorem plug_alloc (xs : List QParamPPMAST) (tail : QParamPPMAST)
    (ab mb ma off base : GExpr) (cm : CMap)
    (hp : (allocCircAt ab mb ma off base cm (plug xs .nop)).isSome = true)
    (ht : Allocatable tail) :
    (allocCircAt ab mb ma off base cm (plug xs tail)).isSome = true := by
  induction xs generalizing base cm with
  | nil => exact ht ab mb ma off base cm
  | cons x xs ih =>
      simp only [plug, List.foldr_cons, allocCircAt] at hp ⊢
      cases hx : allocCircAt ab mb ma off base cm x with
      | none => simp [hx] at hp
      | some r =>
          rcases r with ⟨cx,next,map⟩
          simp only [hx, Option.isSome_map] at hp ⊢
          exact ih next map hp

theorem splice (xs : List QParamPPMAST) (tail : QParamPPMAST) {n m : Nat}
    (hp : Capsule (plug xs .nop) n) (ht : Capsule tail m) :
    Capsule (plug xs tail) (n+m) :=
  ⟨plug_closed xs tail hp.closed ht.closed,
    fun env ae ↦ by rw [plug_width, hp.width, ht.width],
    fun start hs ↦ plug_layout xs tail start hs hp.closed (hp.layout start hs) ht.layout,
    fun ab mb ma off base cm ↦ plug_alloc xs tail ab mb ma off base cm
      (hp.alloc ab mb ma off base cm) ht.alloc⟩

theorem scoped_splice (gs : PPMGadgetEnv) (fuel : Nat) (xs : List QParamPPMAST)
    (base mid last : GExpr) (am middle finalMap : ScopedCalls.AMap)
    (prefixOut tail tailOut : QParamPPMAST) (n m : Nat)
    (hp : ClosedBranchScoping.inlineAt gs (fuel+xs.length) base am (plug xs .nop) =
      some (prefixOut,mid,middle))
    (ht : ClosedBranchScoping.inlineAt gs fuel mid middle tail =
      some (tailOut,last,finalMap))
    (cp : Capsule prefixOut n) (ct : Capsule tailOut m) :
    ∃ out, ClosedBranchScoping.inlineAt gs (fuel+xs.length) base am (plug xs tail) =
      some (out,last,finalMap) ∧ Capsule out (n+m) := by
  obtain ⟨ys, hy, ho⟩ := ClosedScopeContinuation.shape gs fuel xs base mid last am middle
    finalMap prefixOut tail tailOut hp ht
  refine ⟨plug ys tailOut, ho, splice ys tailOut ?_ ct⟩
  rwa [← hy]

theorem loop (v : String) (lo hi : GExpr) {b : QParamPPMAST} {n : Nat}
    (hl : closedE lo = true) (hh : closedE hi = true) (hb : Capsule b n)
    (flat : ∀ start, check start b = true) :
    Capsule (.forRange v lo hi b) ((hi.eval [] [] - lo.eval [] [])*n) := by
  have hf : v ∉ (mWidth b).freeVars [] := by rw [closed_free _ hb.closed]; simp
  have hbound := FormalRV.QParam.ExprBounds.upperBound_of_not_free v hi (mWidth b) hf
  have hp : recordPitch v hi (mWidth b) = mWidth b := by simp [recordPitch, hbound]
  have hok : recordLayoutOK v hi b = true := by simp [recordLayoutOK, hbound]
  refine ⟨by simp [mWidth, hp, closedE, hl, hh, hb.closed], ?_, ?_, ?_⟩
  · intro env ae
    simp only [mWidth, hp, nexpr_eval, closedE_eval hi hh, closedE_eval lo hl, hb.width]
  · intro start hs
    simp [check, closed_free start hs, closed_free lo hl, flat]
  · intro ab mb ma off base cm
    simpa only [allocCircAt, hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Option.isSome_map] using
      hb.alloc ab mb ma off (.add base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth b)))) cm

#verify_clean nop
#verify_clean app
#verify_clean ite
#verify_clean plug_width
#verify_clean plug_closed
#verify_clean plug_layout
#verify_clean plug_alloc
#verify_clean splice
#verify_clean scoped_splice
#verify_clean loop

end FormalRV.QParamSpecPPM.RecordAllocationCapsule
