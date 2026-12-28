import FormalRV.Compile.Passes.Fuse.FusePassSound
import FormalRV.Compile.Preparation.CanonicalPreparation
import FormalRV.Descent.Passes.Ground.Ground
import FormalRV.QParam.EmbedIsAMap

/-!
# The unrolled program runs as the program

`Descent.Passes.inst` unrolls a `.qppm` body at one parameter point into a flat list of ground
instructions; the first compiler's correctness theorem speaks about that list.  The branch
semantics `Instrument.eval`, which the second compiler starts from, interprets the body itself,
loops, `if`s and calls included.  `inst_run` relates the two: whenever the body unrolls to `L`, the
body and the list have the same successful runs.

The one side condition is syntactic (`shiftClean`): the offset of a placed call must not mention
the placement binder `#i`.  `inst` evaluates the offset outside the binder and `Instrument.mapAt`
inside it, so a program that broke the condition would mean two different things.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument
open FormalRV.Descent.Passes
open FormalRV.Compile.Passes.Fuse (SameOk follow_assoc follow_pureStep')

/-! ## The side condition -/

/-- A placement whose offset does not mention the binder `#i`. -/
def placeClean : MapExpr → Bool
  | .gen (.add a _) => !(a.freeVars []).contains idxVar
  | _ => true

/-- No placed call's offset mentions the placement binder `#i`. -/
def shiftClean : QParamPPMAST → Bool
  | .app a b | .ite _ a b => shiftClean a && shiftClean b
  | .cond _ b | .condNot _ b | .embed _ b | .forRange _ _ _ b | .forRangeH _ _ _ b
  | .forRangeDown _ _ b => shiftClean b
  | .call _ _ m => placeClean m
  | _ => true

section Run

variable {α : Type*}

/-- The call algebra `Instrument.eval` uses at a call depth. -/
def callAt (leaf : LeafAlgebra α) (genv : PPMGadgetEnv) : Nat → CallAlgebra α
  | 0 => fun _ name _ _ _ ↦ .error (.callFuel name)
  | fuel + 1 => fun caller name args m s ↦
      match genv.find? (fun g ↦ g.name == name) with
      | none => .error (.missingGadget name)
      | some g =>
          if g.params.length = args.length then
            eval leaf genv fuel (caller.called g args m) g.body s
          else .error (.callArity name g.params.length args.length)

theorem eval_eq_evalBody (leaf : LeafAlgebra α) (genv : PPMGadgetEnv) (fuel : Nat) (ctx : Context)
    (p : QParamPPMAST) :
    eval leaf genv fuel ctx p = evalBody leaf (callAt leaf genv fuel) ctx p := by
  cases fuel <;> rfl

/-! ## Ground lists -/

theorem evalBody_seqAll_cons (leaf : LeafAlgebra α) (ca : CallAlgebra α) (ctx : Context)
    (p : QParamPPMAST) (ps : List QParamPPMAST) (s : State α) :
    evalBody leaf ca ctx (QParamPPMAST.seqAll (p :: ps)) s =
      follow (evalBody leaf ca ctx p s) (evalBody leaf ca ctx (QParamPPMAST.seqAll ps)) := by
  cases ps with
  | nil => exact (follow_pureStep' _).symm
  | cons q ps => rfl

theorem evalBody_seqAll_append (leaf : LeafAlgebra α) (ca : CallAlgebra α) (ctx : Context) :
    ∀ A B : List QParamPPMAST,
      SameOk (evalBody leaf ca ctx (QParamPPMAST.seqAll (A ++ B)))
        (fun s ↦ follow (evalBody leaf ca ctx (QParamPPMAST.seqAll A) s)
          (evalBody leaf ca ctx (QParamPPMAST.seqAll B)))
  | [], B => SameOk.of_eq (funext fun s ↦ (pureStep_follow s _).symm)
  | p :: A, B => by
      have h1 : evalBody leaf ca ctx (QParamPPMAST.seqAll (p :: A ++ B)) =
          fun s ↦ follow (evalBody leaf ca ctx p s)
            (evalBody leaf ca ctx (QParamPPMAST.seqAll (A ++ B))) :=
        funext fun s ↦ evalBody_seqAll_cons leaf ca ctx p (A ++ B) s
      have h2 : evalBody leaf ca ctx (QParamPPMAST.seqAll (p :: A)) =
          fun s ↦ follow (evalBody leaf ca ctx p s)
            (evalBody leaf ca ctx (QParamPPMAST.seqAll A)) :=
        funext fun s ↦ evalBody_seqAll_cons leaf ca ctx p A s
      rw [h1, h2]
      exact (SameOk.seq (SameOk.refl _) (evalBody_seqAll_append leaf ca ctx A B)).trans
        (follow_assoc _ _ _).symm

/-- A loop runs as the concatenation of its iterations' lists. -/
theorem instOver_run (leaf : LeafAlgebra α) (ca : CallAlgebra α) (ctx : Context)
    {body : Nat → Step α} {g : Nat → Option (List QParamPPMAST)}
    (h : ∀ k x, g k = some x → SameOk (body k) (evalBody leaf ca ctx (QParamPPMAST.seqAll x))) :
    ∀ (ks : List Nat) (L : List QParamPPMAST), instOver ks g = some L →
      SameOk (runIndices body ks) (evalBody leaf ca ctx (QParamPPMAST.seqAll L))
  | [], L, hL => by
      cases Option.some.inj hL
      exact SameOk.refl _
  | k :: ks, L, hL => by
      simp only [instOver, Option.bind_eq_bind, Option.pure_def] at hL
      obtain ⟨x, hx, hL⟩ := Option.bind_eq_some_iff.mp hL
      obtain ⟨y, hy, hL⟩ := Option.bind_eq_some_iff.mp hL
      cases Option.some.inj hL
      exact (SameOk.seq (h k x hx) (instOver_run leaf ca ctx h ks y hy)).trans
        (evalBody_seqAll_append leaf ca ctx x y).symm

/-! ## Unrolling -/

/-- The point where a literal program is read: no scalar variable is in scope. -/
def groundCtx (ae : ArrEnv) (place : Nat → Option Nat) : Context := ⟨[], ae, place⟩

theorem groundCtx_index (env : VarEnv) (ae : ArrEnv) (place : Nat → Option Nat) (e : GExpr) :
    (groundCtx ae place).index (litE env ae e) = (Context.mk env ae place).index e := by
  simp only [Context.index, groundCtx, litE, nexpr_eval]

/-- A leaf algebra that reads an instruction only through the values of its indices. -/
def LeafGround (leaf : LeafAlgebra α) (genv : PPMGadgetEnv) : Prop :=
  ∀ (ca : CallAlgebra α) (env : VarEnv) (ae : ArrEnv) (place : Nat → Option Nat)
    (p : QParamPPMAST) (f : Nat) (L : List QParamPPMAST), IsLeaf p →
    inst genv ae (f + 1) env p = some L →
      leaf ⟨env, ae, place⟩ p =
        evalBody leaf ca (groundCtx ae place) (QParamPPMAST.seqAll L)

/-- The placement a call hands its callee, after the call's placement has been evaluated. -/
theorem called_place (ctx : Context) {m : MapExpr} {sh : Option GExpr}
    (hm : placeClean m = true) (hs : groundPlace ctx.env ctx.aenv m = some sh) :
    (fun i ↦ (mapAt ctx m i).bind ctx.place) =
      match sh with
      | none => ctx.place
      | some o => ((groundCtx ctx.aenv ctx.place).embedded o).place := by
  cases m with
  | table es => simp [groundPlace] at hs
  | gen e =>
    cases e <;> try { simp [groundPlace] at hs }
    case var v =>
      simp only [groundPlace] at hs
      split at hs
      · rename_i hv
        cases Option.some.inj hs
        funext i
        rw [beq_iff_eq] at hv
        subst hv
        simp [mapAt, nexpr_eval]
      · simp at hs
    case add a b =>
      simp only [groundPlace] at hs
      split at hs
      · rename_i hb
        cases Option.some.inj hs
        rw [beq_iff_eq] at hb
        subst hb
        have ha : idxVar ∉ a.freeVars [] := by simpa [placeClean] using hm
        funext i
        simp only [mapAt, nexpr_eval, FormalRV.QParam.EmbedMap.eval_cons_notFree a idxVar i
          ctx.env ctx.aenv ha, Option.bind_some, Context.embedded, groundCtx, Context.index, litE]
        simp
      · simp at hs

/-- **The unrolled program has the body's runs.**  At every parameter point, placement and call
depth at least the unrolling's fuel. -/
theorem inst_run {leaf : LeafAlgebra α} {genv : PPMGadgetEnv} (hleaf : LeafGround leaf genv)
    (hgenv : ∀ g ∈ genv, shiftClean g.body = true) (ca : CallAlgebra α) (ae : ArrEnv) :
    ∀ (f : Nat) (env : VarEnv) (p : QParamPPMAST) (L : List QParamPPMAST),
      shiftClean p = true → inst genv ae f env p = some L →
      ∀ (fuel : Nat), f ≤ fuel → ∀ place : Nat → Option Nat,
        SameOk (eval leaf genv fuel ⟨env, ae, place⟩ p)
          (evalBody leaf ca (groundCtx ae place) (QParamPPMAST.seqAll L)) := by
  intro f
  induction f with
  | zero => intro env p L _ h; simp [inst] at h
  | succ f ih =>
    intro env p L hp h fuel hf place
    have leafCase : IsLeaf p → SameOk (eval leaf genv fuel ⟨env, ae, place⟩ p)
        (evalBody leaf ca (groundCtx ae place) (QParamPPMAST.seqAll L)) := by
      intro hl
      rw [← hleaf ca env ae place p f L hl h, eval_eq_evalBody]
      cases p <;> first | exact hl.elim | exact SameOk.refl _
    cases p with
    | gate _ => exact leafCase trivial
    | rot _ => exact leafCase trivial
    | meas _ _ => exact leafCase trivial
    | measP _ _ => exact leafCase trivial
    | frameP _ => exact leafCase trivial
    | frameC _ => exact leafCase trivial
    | prepMagic _ _ => exact leafCase trivial
    | ppmRot _ _ _ _ _ _ _ _ => exact leafCase trivial
    | parityC _ _ _ _ _ => exact leafCase trivial
    | prepAutoCcz _ => exact leafCase trivial
    | nop =>
      cases Option.some.inj h
      rw [eval_eq_evalBody]
      exact SameOk.refl _
    | app a b =>
      simp only [shiftClean, Bool.and_eq_true] at hp
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      have h1 := ih env a x hp.1 hx fuel (by omega) place
      have h2 := ih env b y hp.2 hy fuel (by omega) place
      rw [eval_eq_evalBody] at h1 h2 ⊢
      exact (SameOk.seq h1 h2).trans (evalBody_seqAll_append leaf ca _ x y).symm
    | cond c b =>
      simp only [shiftClean] at hp
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      have h1 := ih env b x hp hx fuel (by omega) place
      rw [eval_eq_evalBody] at h1 ⊢
      intro s T
      show (if s.records c.reg ((Context.mk env ae place).index c.idx) = true then _ else _) = _ ↔
        (if s.records c.reg ((groundCtx ae place).index (litE env ae c.idx)) = true then _ else _) =
        _
      rw [groundCtx_index]
      split
      · exact h1 s T
      · exact Iff.rfl
    | condNot c b =>
      simp only [shiftClean] at hp
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      have h1 := ih env b x hp hx fuel (by omega) place
      rw [eval_eq_evalBody] at h1 ⊢
      intro s T
      show (if s.records c.reg ((Context.mk env ae place).index c.idx) = true then _ else _) = _ ↔
        (if s.records c.reg ((groundCtx ae place).index (litE env ae c.idx)) = true then _ else _) =
        _
      rw [groundCtx_index]
      split
      · exact Iff.rfl
      · exact h1 s T
    | embed o b =>
      simp only [shiftClean] at hp
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      have h1 := ih env b x hp hx fuel (by omega)
        (fun i ↦ place ((Context.mk env ae place).index o + i))
      rw [eval_eq_evalBody] at h1 ⊢
      have he : (groundCtx ae place).embedded (litE env ae o) =
          groundCtx ae (fun i ↦ place ((Context.mk env ae place).index o + i)) := by
        simp only [Context.embedded, groundCtx_index]; rfl
      show SameOk _ (evalBody leaf ca ((groundCtx ae place).embedded (litE env ae o)) _)
      rw [he]
      exact h1
    | ite c a b =>
      simp only [shiftClean, Bool.and_eq_true] at hp
      simp only [inst] at h
      have hev : eval leaf genv fuel ⟨env, ae, place⟩ (.ite c a b) =
          fun s ↦ if c.eval env ae then eval leaf genv fuel ⟨env, ae, place⟩ a s
            else eval leaf genv fuel ⟨env, ae, place⟩ b s := by
        funext s; simp only [eval_eq_evalBody]; rfl
      rw [hev]
      split at h
      · rename_i hc
        simp only [ite_eq_left hc]
        exact ih env a L hp.1 h fuel (by omega) place
      · rename_i hc
        simp only [ite_eq_right hc]
        exact ih env b L hp.2 h fuel (by omega) place
    | forRange v lo hi b =>
      simp only [shiftClean] at hp
      simp only [inst] at h
      have hev : eval leaf genv fuel ⟨env, ae, place⟩ (.forRange v lo hi b) =
          runIndices (fun i ↦ eval leaf genv fuel ⟨(v, lo.eval env ae + i) :: env, ae, place⟩ b)
            (List.range (hi.eval env ae - lo.eval env ae)) := by
        simp only [eval_eq_evalBody]; rfl
      rw [hev]
      exact instOver_run leaf ca _ (fun k x hx ↦ ih _ b x hp hx fuel (by omega) place) _ L h
    | forRangeH v lo hi b =>
      simp only [shiftClean] at hp
      simp only [inst] at h
      have hev : eval leaf genv fuel ⟨env, ae, place⟩ (.forRangeH v lo hi b) =
          runIndices (fun i ↦ eval leaf genv fuel ⟨(v, lo.eval env ae + i) :: env, ae, place⟩ b)
            (List.range (hi.eval env ae - lo.eval env ae)) := by
        simp only [eval_eq_evalBody]; rfl
      rw [hev]
      exact instOver_run leaf ca _ (fun k x hx ↦ ih _ b x hp hx fuel (by omega) place) _ L h
    | forRangeDown v hi b =>
      simp only [shiftClean] at hp
      simp only [inst] at h
      have hev : eval leaf genv fuel ⟨env, ae, place⟩ (.forRangeDown v hi b) =
          runIndices (fun i ↦ eval leaf genv fuel ⟨(v, i) :: env, ae, place⟩ b)
            (List.range (hi.eval env ae)).reverse := by
        simp only [eval_eq_evalBody]; rfl
      rw [hev]
      exact instOver_run leaf ca _ (fun k x hx ↦ ih _ b x hp hx fuel (by omega) place) _ L h
    | call name args m =>
      simp only [inst, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · simp at h
      rename_i har
      obtain ⟨sh, hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      have hlen : g.params.length = args.length := by simpa using har
      have hbody := hgenv g (List.mem_of_find?_eq_some hg)
      have hev : eval leaf genv (fuel + 1) ⟨env, ae, place⟩ (.call name args m) =
          eval leaf genv fuel ((Context.mk env ae place).called g args m) g.body := by
        funext s
        show (match genv.find? (fun g ↦ g.name == name) with
          | none => _
          | some g => _) = _
        rw [hg]
        exact ite_eq_left hlen
      rw [hev]
      have hpl := called_place ⟨env, ae, place⟩ (m := m) (sh := sh) hp hs
      have h1 := ih _ g.body x hbody hx fuel (by omega)
        (fun i ↦ (mapAt ⟨env, ae, place⟩ m i).bind place)
      cases sh with
      | none =>
        cases Option.some.inj h
        rw [show (fun i ↦ (mapAt ⟨env, ae, place⟩ m i).bind place) = place from hpl] at h1
        have hc : (Context.mk env ae place).called g args m =
            ⟨g.params.zip (args.map (fun e ↦ e.eval env ae)) ++ env, ae, place⟩ := by
          simp only [Context.called]
          rw [show (fun i ↦ (mapAt ⟨env, ae, place⟩ m i).bind place) = place from hpl]
          rfl
        rw [hc]
        exact h1
      | some o =>
        cases Option.some.inj h
        exact fun s T ↦ (h1 s T).trans (by
          show _ ↔ evalBody leaf ca ((groundCtx ae place).embedded o) _ s = _
          rw [show (fun i ↦ (mapAt ⟨env, ae, place⟩ m i).bind place) =
            ((groundCtx ae place).embedded o).place from hpl]
          exact Iff.rfl)

end Run

/-! ## The canonical leaves -/

open FormalRV.Compile
open FormalRV.Compile.CanonicalSourceExecution (sourceWords)

theorem sourceWords_lit (dc lw : Nat) (env : VarEnv) (ae : ArrEnv) (place : Nat → Option Nat)
    (P : List PFactorS) :
    sourceWords dc lw (groundCtx ae place) (P.map (litF env ae)) =
      sourceWords dc lw ⟨env, ae, place⟩ P := by
  simp only [sourceWords, List.mapM_map]
  rfl

/-- The logical leaves read an instruction through the values of its indices. -/
theorem sourceLeaf_ground (dc lw : Nat) (genv : PPMGadgetEnv) :
    LeafGround (CanonicalPreparation.sourceLeaf dc lw) genv := by
  intro ca env ae place p f L hl h
  cases p with
  | gate _ => simp [inst] at h
  | rot _ => simp [inst] at h
  | frameC _ => simp [inst] at h
  | meas q c =>
    cases Option.some.inj h
    funext s
    simp only [QParamPPMAST.seqAll, evalBody, CanonicalPreparation.sourceLeaf,
      CanonicalSourceExecution.sourceLeaf, groundCtx_index]
    rw [show ExecutionMatch.ordinaryFactors (litE env ae q) =
      (ExecutionMatch.ordinaryFactors q).map (litF env ae) from rfl, sourceWords_lit]
  | measP P d =>
    cases Option.some.inj h
    funext s
    simp only [QParamPPMAST.seqAll, evalBody, CanonicalPreparation.sourceLeaf,
      CanonicalSourceExecution.sourceLeaf, sourceWords_lit, litC, groundCtx_index]
  | frameP P =>
    cases Option.some.inj h
    funext s
    simp only [QParamPPMAST.seqAll, evalBody, CanonicalPreparation.sourceLeaf,
      CanonicalSourceExecution.sourceLeaf, sourceWords_lit]
  | prepMagic sp a =>
    cases Option.some.inj h
    funext s
    simp only [QParamPPMAST.seqAll, evalBody, CanonicalPreparation.sourceLeaf, groundCtx_index]
  | ppmRot neg P e m al ah cl ch =>
    cases Option.some.inj h
    funext s
    simp only [QParamPPMAST.seqAll, evalBody, CanonicalPreparation.sourceLeaf,
      CanonicalSourceExecution.sourceLeaf, sourceWords_lit, groundCtx_index]
  | parityC v n src q d =>
    cases Option.some.inj h
    rfl
  | prepAutoCcz a =>
    cases Option.some.inj h
    rfl
  | _ => exact hl.elim

#verify_clean inst_run
#verify_clean sourceLeaf_ground

end FormalRV.Compile.Passes.Link
