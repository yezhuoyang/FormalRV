import FormalRV.QParamSpecPPM.AccessCapacity

/-! Parameter-independent definite assignment. Exact expression matches establish local
dependencies before evaluating parameters. Loops require a self-contained body and export no
handles; neither kind of conditional exports handles. This is conservative and does not
assert SSA uniqueness. Successful checks imply the existing actual-path access semantics. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SymbolicAccess

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.SSAReservation (Register)
open FormalRV.QParamSpecPPM.AccessSummary (Summary Handle)

abbrev Name := Register × GExpr

structure Effect where
  required : List Name := []
  provided : List Name := []

def handle (env : VarEnv) (ae : ArrEnv) (h : Name) : Handle := (h.1, h.2.eval env ae)

def Effect.eval (env : VarEnv) (ae : ArrEnv) (s : Effect) : Summary :=
  ⟨s.required.map (handle env ae), s.provided.map (handle env ae)⟩

def Effect.then (a b : Effect) : Effect :=
  ⟨a.required ++ b.required.filter (fun h ↦ h ∉ a.provided), a.provided ++ b.provided⟩

def classical (c : CSite) : Name := (match c.reg with | .c => .c | .m => .m, c.idx)

def ancillas (P : List PFactorS) : List Name :=
  P.filterMap fun f ↦ if f.reg = .anc then some (.anc, f.qubit) else none

def leaf : QParamPPMAST → Effect
  | .meas _ c => ⟨[], [(.c, c)]⟩
  | .measP P c => ⟨ancillas P, [classical c]⟩
  | .frameP P => ⟨ancillas P, []⟩
  | .prepMagic _ a => ⟨[], [(.anc, a)]⟩
  | _ => {}

def analyze : QParamPPMAST → Option Effect
  | .app a b => do return (← analyze a).then (← analyze b)
  | .cond c b => do return ⟨classical c :: (← analyze b).required, []⟩
  | .ite _ a b => do return ⟨(← analyze a).required ++ (← analyze b).required, []⟩
  | .embed _ b => analyze b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => do
      let s ← analyze b
      if s.required.isEmpty then some {} else none
  | p => if ResourceUsage.supported p then some (leaf p) else none

private theorem refines_trans {a b c : Summary} (hab : a.Refines b) (hbc : b.Refines c) :
    a.Refines c := ⟨fun _ h ↦ hab.1 (hbc.1 h), fun _ h ↦ hbc.2 (hab.2 h)⟩

theorem eval_then (env : VarEnv) (ae : ArrEnv) (a b : Effect) :
    ((a.then b).eval env ae).Refines ((a.eval env ae).then (b.eval env ae)) := by
  constructor
  · intro h hh
    simp only [Effect.eval, Effect.then, Summary.then, List.map_append,
      List.mem_append, List.mem_filter, decide_eq_true_eq] at hh ⊢
    rcases hh with hh | ⟨hr, hn⟩
    · exact Or.inl hh
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      refine Or.inr (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, rfl⟩)
      simp only [decide_eq_true_eq]
      intro hp
      exact hn (List.mem_map.mpr ⟨x, hp, rfl⟩)
  · simp [Effect.eval, Effect.then, Summary.then]

theorem eval_leaf (env : VarEnv) (ae : ArrEnv) (p : QParamPPMAST) :
    (leaf p).eval env ae = AccessSummary.leaf env ae p := by
  have hP (P : List PFactorS) :
      (ancillas P).map (handle env ae) = AccessSummary.ancillaReads env ae P := by
    induction P with
    | nil => rfl
    | cons f fs ih =>
      by_cases hf : f.reg = .anc <;>
        simp [ancillas, AccessSummary.ancillaReads, hf, handle] at ih ⊢ <;> exact ih
  cases p <;> simp [leaf, Effect.eval, AccessSummary.leaf, Summary.write,
    hP, handle, classical, AccessSummary.classicalHandle] <;> rfl

theorem sound (p : QParamPPMAST) (s : Effect) (h : analyze p = some s)
    (env : VarEnv) (ae : ArrEnv) :
    (s.eval env ae).Refines (AccessSummary.analyze env ae p) := by
  induction p generalizing s env with
  | app a b iha ihb =>
    cases ha : analyze a with
    | none => simp [analyze, ha] at h
    | some x =>
      cases hb : analyze b with
      | none => simp [analyze, ha, hb] at h
      | some y =>
        simp only [analyze, ha, hb, bind, pure, Option.bind_some, Option.some.injEq] at h
        subst s
        exact refines_trans (eval_then env ae x y) ((iha x ha env).then (ihb y hb env))
  | cond c b ih =>
    cases hb : analyze b with
    | none => simp [analyze, hb] at h
    | some x =>
      simp only [analyze, hb, bind, pure, Option.bind_some, Option.some.injEq] at h
      subst s
      have hs := ih x hb env
      exact ⟨List.cons_subset_cons _ hs.1, by simp [Effect.eval]⟩
  | ite c a b iha ihb =>
    cases ha : analyze a with
    | none => simp [analyze, ha] at h
    | some x =>
      cases hb : analyze b with
      | none => simp [analyze, ha, hb] at h
      | some y =>
        simp only [analyze, ha, hb, bind, pure, Option.bind_some, Option.some.injEq] at h
        subst s
        constructor
        · intro q hq
          simp only [Effect.eval, List.map_append, List.mem_append]
          simp only [AccessSummary.analyze] at hq
          split at hq
          · exact Or.inl ((iha x ha env).1 hq)
          · exact Or.inr ((ihb y hb env).1 hq)
        · simp [Effect.eval]
  | embed off b ih => exact ih s h env
  | forRange v lo hi b ih | forRangeH v lo hi b ih | forRangeDown v hi b ih =>
    cases hb : analyze b with
    | none => simp [analyze, hb] at h
    | some x =>
      simp only [analyze, hb, bind, pure, Option.bind_some] at h
      split at h
      · have hx : x.required = [] := List.isEmpty_iff.mp ‹x.required.isEmpty = true›
        cases h
        constructor
        · have hc (env' : VarEnv) : (AccessSummary.analyze env' ae b).required = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro q hq
            have := (ih x hb env').1 hq
            simpa [Effect.eval, hx] using this
          have hf (xs : List Nat) (f : Nat → VarEnv) :
              (Summary.fold (xs.map fun k ↦ AccessSummary.analyze (f k) ae b)).required = [] :=
            Summary.fold_closed _ (by
              intro t ht
              obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
              exact hc _)
          simpa only [AccessSummary.analyze, hf] using (List.Subset.refl ([] : List Handle))
        · simp [Effect.eval]
      · contradiction
  | _ =>
    simp only [analyze] at h
    split at h
    · cases h
      rw [eval_leaf]
      exact Summary.Refines.refl _
    · contradiction

def check (p : QParamPPMAST) : Bool :=
  ResourceUsage.supported p && AccessSummary.parameterOnly p &&
    (analyze p).any (fun s ↦ s.required.isEmpty)

theorem check_sound {p : QParamPPMAST} (h : check p = true) (env : VarEnv) (ae : ArrEnv) :
    AccessSummary.Verified p env ae := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨hp, hparam⟩, hs⟩ := h
  cases ha : analyze p with
  | none => simp [ha] at hs
  | some s =>
    have he : s.required = [] := by simpa [ha] using hs
    refine ⟨hp, hparam, ?_⟩
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q hq
    have := (sound p s ha env ae).1 hq
    simpa [Effect.eval, he] using this

#verify_clean eval_then
#verify_clean eval_leaf
#verify_clean sound
#verify_clean check_sound

end FormalRV.QParamSpecPPM.SymbolicAccess

