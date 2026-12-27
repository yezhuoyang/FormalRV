import FormalRV.Descent.Passes.Ground.Ground

/-!
# The VM scoper on a ground program

The resource scoper `inlineAt` is fuel-bounded.  This module proves that extra fuel never changes
a successful scoping (`inlineAt_mono`, for every program), and reads the scoping of a ground list
one instruction at a time (`scopeL`, `inlineAt_seqAll`), which is how the list is composed.
The per-parameter denotation of a `.qppm` body is then: instantiate (`inst`), scope, allocate
records, interpret (`groundDenote`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls

set_option linter.unnecessarySimpa false in
/-- More fuel never changes a successful scoping. -/
theorem inlineAt_mono (genv : PPMGadgetEnv) :
    ∀ (f : Nat) (base : GExpr) (am : AMap) (p : QParamPPMAST) (r : Result),
      inlineAt genv f base am p = some r → ∀ g, f ≤ g → inlineAt genv g base am p = some r := by
  intro f
  induction f with
  | zero => intro base am p r h; simp [inlineAt] at h
  | succ f ih =>
    intro base am p r h g hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have ih' : ∀ base am p r, inlineAt genv f base am p = some r →
        inlineAt genv g base am p = some r :=
      fun base am p r h ↦ ih base am p r h g (by omega)
    cases p with
    | app a b =>
      simp only [inlineAt, Option.bind_eq_bind] at h ⊢
      obtain ⟨⟨a', n1, am1⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨b', n2, am2⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
      rw [ih' _ _ _ _ ha]
      simp only [Option.bind_some]
      rw [ih' _ _ _ _ hb]
      simpa using! h
    | cond c b =>
      simp only [inlineAt, Option.bind_eq_bind] at h ⊢
      obtain ⟨⟨b', n1, am1⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
      rw [ih' _ _ _ _ hb]
      simpa using! h
    | condNot c b =>
      simp only [inlineAt, Option.bind_eq_bind] at h ⊢
      obtain ⟨⟨b', n1, am1⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
      rw [ih' _ _ _ _ hb]
      simpa using! h
    | embed o b =>
      simp only [inlineAt, Option.bind_eq_bind] at h ⊢
      obtain ⟨⟨b', n1, am1⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
      rw [ih' _ _ _ _ hb]
      simpa using! h
    | ite c a b =>
      simp only [inlineAt, Option.bind_eq_bind] at h ⊢
      obtain ⟨⟨a', n1, am1⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨b', n2, am2⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
      rw [ih' _ _ _ _ ha]
      simp only [Option.bind_some]
      rw [ih' _ _ _ _ hb]
      simpa using! h
    | forRange v lo hi b =>
      simp only [inlineAt, Option.bind_eq_bind] at h ⊢
      obtain ⟨⟨w', n1, am1⟩, hw, h⟩ := Option.bind_eq_some_iff.mp h
      rw [ih' _ _ _ _ hw]
      simp only [Option.bind_some] at h ⊢
      obtain ⟨pitch, hp, h⟩ := Option.bind_eq_some_iff.mp h
      rw [hp]
      simp only [Option.bind_some] at h ⊢
      split at h
      · simp at h
      · rename_i hl
        rw [ite_eq_right hl]
        obtain ⟨⟨b', n2, am2⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        rw [ih' _ _ _ _ hb]
        simpa using! h
    | forRangeH v lo hi b =>
      simp only [inlineAt, Option.bind_eq_bind] at h ⊢
      obtain ⟨⟨w', n1, am1⟩, hw, h⟩ := Option.bind_eq_some_iff.mp h
      rw [ih' _ _ _ _ hw]
      simp only [Option.bind_some] at h ⊢
      obtain ⟨pitch, hp, h⟩ := Option.bind_eq_some_iff.mp h
      rw [hp]
      simp only [Option.bind_some] at h ⊢
      split at h
      · simp at h
      · rename_i hl
        rw [ite_eq_right hl]
        obtain ⟨⟨b', n2, am2⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        rw [ih' _ _ _ _ hb]
        simpa using! h
    | forRangeDown v hi b =>
      simp only [inlineAt, Option.bind_eq_bind] at h ⊢
      obtain ⟨⟨w', n1, am1⟩, hw, h⟩ := Option.bind_eq_some_iff.mp h
      rw [ih' _ _ _ _ hw]
      simp only [Option.bind_some] at h ⊢
      obtain ⟨pitch, hp, h⟩ := Option.bind_eq_some_iff.mp h
      rw [hp]
      simp only [Option.bind_some] at h ⊢
      split at h
      · simp at h
      · rename_i hl
        rw [ite_eq_right hl]
        obtain ⟨⟨b', n2, am2⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        rw [ih' _ _ _ _ hb]
        simpa using! h
    | call name args place =>
      simp only [inlineAt, Option.bind_eq_bind] at h ⊢
      obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
      rw [hd]
      simp only [Option.bind_some] at h ⊢
      split at h
      · simp at h
      · rename_i har
        rw [ite_eq_right har]
        obtain ⟨⟨b', n1, am1⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        rw [ih' _ _ _ _ hb]
        simpa using! h
    | _ => simpa [inlineAt] using! h

/-! ## Scoping a ground list, instruction by instruction -/

theorem inlineAt_app (genv : PPMGadgetEnv) (f : Nat) (base : GExpr) (am : AMap)
    (a b : QParamPPMAST) :
    inlineAt genv (f + 1) base am (.app a b) =
      (inlineAt genv f base am a).bind (fun r ↦ (inlineAt genv f r.2.1 r.2.2 b).bind
        (fun r' ↦ some (.app r.1 r'.1, r'.2.1, r'.2.2))) := rfl

/-- Scope a list one instruction at a time, threading the fresh base and the binding map. -/
def scopeL (genv : PPMGadgetEnv) (fuel : Nat) :
    GExpr → AMap → List QParamPPMAST → Option (List QParamPPMAST × GExpr × AMap)
  | base, am, [] => some ([], base, am)
  | base, am, p :: ps => do
      let (p', b1, am1) ← inlineAt genv fuel base am p
      let (ps', b2, am2) ← scopeL genv fuel b1 am1 ps
      pure (p' :: ps', b2, am2)

theorem scopeL_mono (genv : PPMGadgetEnv) (f g : Nat) (hfg : f ≤ g) :
    ∀ (L : List QParamPPMAST) (base : GExpr) (am : AMap) (r),
      scopeL genv f base am L = some r → scopeL genv g base am L = some r
  | [], _, _, _, h => h
  | p :: ps, base, am, r, h => by
      simp only [scopeL, Option.bind_eq_bind] at h ⊢
      obtain ⟨⟨p', b1, am1⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ps', b2, am2⟩, hps, h⟩ := Option.bind_eq_some_iff.mp h
      rw [inlineAt_mono genv f base am p _ hp g hfg]
      simp only [Option.bind_some]
      rw [scopeL_mono genv f g hfg ps b1 am1 _ hps]
      simpa using! h

theorem scopeL_append (genv : PPMGadgetEnv) (fuel : Nat) :
    ∀ (A B A' B' : List QParamPPMAST) (b0 b1 b2 : GExpr) (am0 am1 am2 : AMap),
      scopeL genv fuel b0 am0 A = some (A', b1, am1) →
      scopeL genv fuel b1 am1 B = some (B', b2, am2) →
      scopeL genv fuel b0 am0 (A ++ B) = some (A' ++ B', b2, am2)
  | [], B, A', B', b0, b1, b2, am0, am1, am2, hA, hB => by
      simp only [scopeL, Option.some.injEq, Prod.mk.injEq] at hA
      obtain ⟨rfl, rfl, rfl⟩ := hA
      simpa using! hB
  | p :: ps, B, A', B', b0, b1, b2, am0, am1, am2, hA, hB => by
      simp only [scopeL, Option.bind_eq_bind] at hA
      obtain ⟨⟨p', c1, cm1⟩, hp, hA⟩ := Option.bind_eq_some_iff.mp hA
      obtain ⟨⟨ps', c2, cm2⟩, hps, hA⟩ := Option.bind_eq_some_iff.mp hA
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hA
      obtain ⟨rfl, rfl, rfl⟩ := hA
      have ih := scopeL_append genv fuel ps B ps' B' c1 c2 b2 cm1 cm2 am2 hps hB
      simp only [List.cons_append, scopeL, Option.bind_eq_bind, hp, Option.bind_some, ih]
      rfl

/-- A scoped list read as the scoper's own output on the sequence. -/
theorem inlineAt_seqAll (genv : PPMGadgetEnv) (F : Nat) :
    ∀ (L L' : List QParamPPMAST) (base b' : GExpr) (am am' : AMap),
      scopeL genv F base am L = some (L', b', am') →
      inlineAt genv (F + L.length + 1) base am (QParamPPMAST.seqAll L) =
        some (QParamPPMAST.seqAll L', b', am')
  | [], L', base, b', am, am', h => by
      simp only [scopeL, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  | [p], L', base, b', am, am', h => by
      simp only [scopeL, Option.bind_eq_bind] at h
      obtain ⟨⟨p', b1, am1⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simpa [QParamPPMAST.seqAll] using! inlineAt_mono genv F base am p _ hp _ (by omega)
  | p :: q :: ps, L', base, b', am, am', h => by
      simp only [scopeL, Option.bind_eq_bind] at h
      obtain ⟨⟨p', b1, am1⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨qs', b2, am2⟩, hqs, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have ih := inlineAt_seqAll genv F (q :: ps) qs' b1 b2 am1 am2 hqs
      have hlen : (q :: ps).length ≥ 1 := by simp
      obtain ⟨q', qs'', rfl⟩ : ∃ q' qs'', qs' = q' :: qs'' := by
        cases qs' with
        | nil =>
          obtain ⟨_, _, hqs⟩ := Option.bind_eq_some_iff.mp hqs
          obtain ⟨_, _, hqs⟩ := Option.bind_eq_some_iff.mp hqs
          simp at hqs
        | cons q' qs'' => exact ⟨q', qs'', rfl⟩
      show inlineAt genv (F + (ps.length + 2) + 1) base am
          (.app p (QParamPPMAST.seqAll (q :: ps))) = _
      have hpF := inlineAt_mono genv F base am p _ hp (F + (ps.length + 2)) (by omega)
      have ihF : inlineAt genv (F + (ps.length + 2)) b1 am1 (QParamPPMAST.seqAll (q :: ps)) =
          some (QParamPPMAST.seqAll (q' :: qs''), b2, am2) := by
        simpa [Nat.add_assoc] using! ih
      rw [inlineAt_app, hpF]
      simp only [Option.bind_some]
      rw [ihF]
      rfl

end FormalRV.Descent.Passes
