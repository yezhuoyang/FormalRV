import FormalRV.Descent.Passes.MapInline.MapInline
import FormalRV.Descent.Passes.Ground.GroundSource
import FormalRV.Contract.Instances.CircSyntax

/-!
# What map inlining's soundness reads of the canonical execution

The soundness of map inlining (`MapInlineSound`) is stated and proved on the canonical path only: a
term executes to `C` when `GAt` holds, `Circ.toBaseCom` of its elaboration `Circ.instantiate` at
every fuel from some point on (`GroundSource`).  This module collects what that proof reads:

* the covered shapes (`shapeB`: no reversed call, no primitive, no table placement, every `ctrl`
  over an `Rz`; `noEmbed`) and what substitution and placement do to them;
* the elaborator's placement of a callee body (`callBody`): the body with the formals bound to the
  arguments' values, placed by a frozen map (`callBody_frozen`);
* execution at every fuel from `f` on (`AtFrom`; `GAt` is `∃ f, AtFrom f`) and its inversions one
  node down (`atFrom_seq`, `atFrom_cif`, `atFrom_ite`, the loops, the record parity through its
  per-record loop, a call through its callee's placed body).  The witness drops by one at each
  node, so at a call it bounds the callee's unfolding, recursive callees included;
* a leaf executes as its elaboration at fuel `1` reads (`atFrom_leaf`, `gAt_leaf`), and a call as
  its callee's placed body (`gAt_call`).

The `GAt` rules of `GroundSource` (`GAt.seq`, `GAt.cif_iff`, `GAt.forRange_iff`, …) are used as
they are.  `AtFrom` and its inversions are general facts of `GAt` and belong beside it; they sit
here because `GroundSource` does not use it.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.MapInline

open FormalRV.Core FormalRV.Core.BaseCom FormalRV.QParam.GateLang
open FormalRV.QParam
open FormalRV.QParamSpecPPM.SourceExecution (At)
open FormalRV.Contract.CircIR (eval_subst eval_subst_pred)

/-! ## The covered shapes -/

/-- No reversed call, no primitive, no table placement, every `ctrl` over an `Rz`. -/
def shapeB : Circ → Bool
  | .call n _ m => !isRev n && (match m with | .gen _ => true | .table _ => false)
  | .prim _ _ => false
  | .ctrl _ b => (match b with | .Rz _ _ => true | _ => false)
  | .seq a b | .ite _ a b => shapeB a && shapeB b
  | .cif _ b | .cifPar _ _ _ _ b | .embed _ b | .forRange _ _ _ b | .forRangeH _ _ _ b
  | .forRangeDown _ _ b => shapeB b
  | _ => true

/-- Every gadget body has the covered shape. -/
def libShapeB (gs : GadgetEnv) : Bool := gs.all (fun d => shapeB d.body)

variable (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat)

/-- The callee's body at a call, as the elaborator places it: formals substituted by the
arguments' values, then placed by the map frozen at the caller's environment. -/
def callBody (env : VarEnv) (d : GadgetDef) (args : List GExpr) (m : MapExpr) : Option Circ :=
  let body := d.body.substE (d.params.zip (args.map (fun e => GExpr.lit (e.eval env ae))))
  if m.isId then some body else Circ.place (m.freeze env ae) body

theorem shapeB_substE : ∀ (c : Circ) (σ : List (String × GExpr)), shapeB (c.substE σ) =
    shapeB c := by
  intro c
  induction c with
  | call n args m => intro σ; cases m <;> rfl
  | ctrl q b ih => intro σ; cases b <;> rfl
  | seq a b iha ihb => intro σ; simp only [Circ.substE, shapeB, iha, ihb]
  | ite p a b iha ihb => intro σ; simp only [Circ.substE, shapeB, iha, ihb]
  | cif c b ih => intro σ; simp only [Circ.substE, shapeB, ih]
  | cifPar v k c q b ih => intro σ; simp only [Circ.substE, shapeB, ih]
  | embed o b ih => intro σ; simp only [Circ.substE, shapeB, ih]
  | forRange v lo hi b ih => intro σ; simp only [Circ.substE, shapeB, ih]
  | forRangeH v lo hi b ih => intro σ; simp only [Circ.substE, shapeB, ih]
  | forRangeDown v hi b ih => intro σ; simp only [Circ.substE, shapeB, ih]
  | _ => intro σ; rfl

theorem shapeB_place : ∀ (c : Circ) (e : GExpr) (c' : Circ), shapeB c = true →
    Circ.place (.gen e) c = some c' → shapeB c' = true := by
  intro c
  induction c with
  | skip => intro e c' _ h; cases h; rfl
  | X q => intro e c' _ h; simp [Circ.place, MapExpr.apply] at h; subst h; rfl
  | H q => intro e c' _ h; simp [Circ.place, MapExpr.apply] at h; subst h; rfl
  | CX a b => intro e c' _ h; simp [Circ.place, MapExpr.apply] at h; subst h; rfl
  | CCX a b d => intro e c' _ h; simp [Circ.place, MapExpr.apply] at h; subst h; rfl
  | Rz q k => intro e c' _ h; simp [Circ.place, MapExpr.apply] at h; subst h; rfl
  | measure q r => intro e c' _ h; simp [Circ.place, MapExpr.apply] at h; subst h; rfl
  | prim n args => intro e c' hs _; exact absurd hs (by simp [shapeB])
  | call n args m =>
      intro e c' hs h
      cases m with
      | gen x =>
          simp [Circ.place, MapExpr.comp, MapExpr.apply] at h
          subst h
          simpa [shapeB] using hs
      | table es => exact absurd hs (by simp [shapeB])
  | ctrl q b ih =>
      intro e c' hs h
      cases b with
      | Rz t k =>
          simp [Circ.place, MapExpr.apply] at h
          subst h; rfl
      | _ => exact absurd hs (by simp [shapeB])
  | cif r b ih =>
      intro e c' hs h
      simp only [Circ.place] at h
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih e b' hs hb'
  | cifPar v k r q b ih =>
      intro e c' hs h
      simp only [Circ.place] at h
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih e b' hs hb'
  | embed o b ih =>
      intro e c' hs h
      simp only [Circ.place, MapExpr.comp, MapExpr.shift, MapExpr.apply, Option.map_some] at h
      exact ih _ c' hs h
  | ite p a b iha ihb =>
      intro e c' hs h
      simp only [shapeB, Bool.and_eq_true] at hs
      simp only [Circ.place] at h
      split at h
      · cases h; simp only [shapeB, Bool.and_eq_true]
        exact ⟨iha e _ hs.1 (by assumption), ihb e _ hs.2 (by assumption)⟩
      · exact absurd h (by simp)
  | seq a b iha ihb =>
      intro e c' hs h
      simp only [shapeB, Bool.and_eq_true] at hs
      simp only [Circ.place] at h
      split at h
      · cases h; simp only [shapeB, Bool.and_eq_true]
        exact ⟨iha e _ hs.1 (by assumption), ihb e _ hs.2 (by assumption)⟩
      · exact absurd h (by simp)
  | forRange v lo hi b ih =>
      intro e c' hs h
      simp only [Circ.place] at h
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih e b' hs hb'
  | forRangeH v lo hi b ih =>
      intro e c' hs h
      simp only [Circ.place] at h
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih e b' hs hb'
  | forRangeDown v hi b ih =>
      intro e c' hs h
      simp only [Circ.place] at h
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih e b' hs hb'

theorem shapeB_callBody {env : VarEnv} {d : GadgetDef} {args : List GExpr} {m : MapExpr}
    {b : Circ} (hd : shapeB d.body = true) (hm : ∃ x, m = .gen x)
    (h : callBody ae env d args m = some b) : shapeB b = true := by
  unfold callBody at h
  obtain ⟨x, rfl⟩ := hm
  split at h
  · cases h; rw [shapeB_substE]; exact hd
  · simp only [MapExpr.freeze, MapExpr.subst] at h
    exact shapeB_place _ _ b (by rw [shapeB_substE]; exact hd) h

/-! ## Expressions read only what they mention -/

theorem eval_congr_mentions (ae : ArrEnv) (env₁ env₂ : VarEnv) :
    ∀ (e : GExpr), (∀ x, mentions x e = true → FormalRV.Core.Symbolic.ScalarEnv.get env₁ x =
    FormalRV.Core.Symbolic.ScalarEnv.get env₂ x) → e.eval env₁ ae = e.eval env₂ ae := by
  intro e
  induction e with
  | var s => intro h; exact h s (by simp [mentions])
  | lit n => intro _; rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | pow a b iha ihb
  | mod a b iha ihb =>
      intro h
      simp only [FormalRV.Core.Symbolic.NExpr.eval]
      rw [iha (fun x hx ↦ h x (by simp [mentions, hx])),
        ihb (fun x hx ↦ h x (by simp [mentions, hx]))]
  | idx n i ih =>
      intro h
      simp only [FormalRV.Core.Symbolic.NExpr.eval]
      rw [ih (fun x hx ↦ h x (by simp [mentions, hx]))]
  | ifLt x y a b ihx ihy iha ihb =>
      intro h
      simp only [FormalRV.Core.Symbolic.NExpr.eval]
      rw [ihx (fun z hz ↦ h z (by simp [mentions, hz])),
        ihy (fun z hz ↦ h z (by simp [mentions, hz])),
        iha (fun z hz ↦ h z (by simp [mentions, hz])),
        ihb (fun z hz ↦ h z (by simp [mentions, hz]))]
  | tableMax n b ih =>
      intro h
      simp only [FormalRV.Core.Symbolic.NExpr.eval]
      rw [ih (fun x hx ↦ h x (by simp [mentions, hx]))]
  | recBand lo hi st ihl ihh ihs =>
      intro h
      simp only [FormalRV.Core.Symbolic.NExpr.eval]
      rw [ihl (fun x hx ↦ h x (by simp [mentions, hx])),
        ihh (fun x hx ↦ h x (by simp [mentions, hx])),
        ihs (fun x hx ↦ h x (by simp [mentions, hx]))]

theorem pred_congr_mentions (ae : ArrEnv) (env₁ env₂ : VarEnv) (p : GPred)
    (h : ∀ x, (match p with
      | .testBit c n => mentions x c || mentions x n
      | .isZero e | .nonzero e => mentions x e) = true →
      FormalRV.Core.Symbolic.ScalarEnv.get env₁ x = FormalRV.Core.Symbolic.ScalarEnv.get env₂ x) :
    p.eval env₁ ae = p.eval env₂ ae := by
  cases p with
  | testBit c n =>
      simp only [GPred.eval]
      rw [eval_congr_mentions ae env₁ env₂ c (fun x hx ↦ h x (by simp [hx])),
        eval_congr_mentions ae env₁ env₂ n (fun x hx ↦ h x (by simp [hx]))]
  | isZero e =>
      simp only [GPred.eval]
      rw [eval_congr_mentions ae env₁ env₂ e (fun x hx ↦ h x hx)]
  | nonzero e =>
      simp only [GPred.eval]
      rw [eval_congr_mentions ae env₁ env₂ e (fun x hx ↦ h x hx)]

/-! ## Placement and substitution -/

/-- No `embed` node (the covered placements have none). -/
def noEmbed : Circ → Bool
  | .embed _ _ => false
  | .seq a b | .ite _ a b => noEmbed a && noEmbed b
  | .cif _ b | .cifPar _ _ _ _ b | .ctrl _ b | .forRange _ _ _ b | .forRangeH _ _ _ b
  | .forRangeDown _ _ b => noEmbed b
  | _ => true

/-- The literal substitution of a value environment. -/
def litSub (T : VarEnv) : List (String × GExpr) := T.map (fun p => (p.1, GExpr.lit p.2))

/-- The elaborator's placement of a callee body: none, or by a map. -/
def placeOpt : Option GExpr → Circ → Option Circ
  | none, c => some c
  | some e, c => Circ.place (.gen e) c

/-- A wire through a placement. -/
def placeE : Option GExpr → GExpr → GExpr
  | none, x => x
  | some e, x => e.subst [(idxVar, x)]

/-- The wire map of a frozen placement. -/
def wOf : Option GExpr → Nat → Nat
  | none => id
  | some e => fun w => e.eval [(idxVar, w)] ae

/-- A frozen placement reads only `#i`. -/
def Frozen : Option GExpr → Prop
  | none => True
  | some e => ∀ (w : Nat) (env : VarEnv), e.eval ((idxVar, w) :: env) ae = e.eval [(idxVar, w)] ae

/-- No formal is named `#i`. -/
def keysOK (T : VarEnv) : Prop := ∀ p ∈ T, p.1 ≠ idxVar

theorem litSub_eval (T D : VarEnv) (x : GExpr) :
    (x.subst (litSub T)).eval D ae = x.eval (T ++ D) ae := by
  rw [eval_subst]
  congr 1
  simp only [litSub, List.map_map]
  congr 1
  induction T with
  | nil => rfl
  | cons p T ih => simp [FormalRV.Core.Symbolic.NExpr.eval]; exact ih

theorem litSub_pred (T D : VarEnv) (q : GPred) :
    (q.subst (litSub T)).eval D ae = q.eval (T ++ D) ae := by
  rw [eval_subst_pred]
  congr 1
  simp only [litSub, List.map_map]
  congr 1
  induction T with
  | nil => rfl
  | cons p T ih => simp [FormalRV.Core.Symbolic.NExpr.eval]; exact ih

theorem litSub_filter (T : VarEnv) (v : String) :
    (litSub T).filter (fun p => p.1 != v) = litSub (T.filter (fun p => p.1 != v)) := by
  simp only [litSub, List.filter_map]
  rfl

theorem placeE_eval {M : Option GExpr} (hM : Frozen ae M) (T D : VarEnv) (x : GExpr) :
    (placeE M (x.subst (litSub T))).eval D ae = wOf ae M (x.eval (T ++ D) ae) := by
  cases M with
  | none => exact litSub_eval ae T D x
  | some e =>
      simp only [placeE, wOf]
      rw [eval_subst]
      simp only [List.map, List.cons_append, List.nil_append]
      rw [litSub_eval, hM]

/-- `#i` names no formal of the gadget. -/
def paramsOK (gs : GadgetEnv) : Prop := ∀ d ∈ gs, ∀ p ∈ d.params, p ≠ idxVar

theorem mem_freeVars_iff (x : String) : ∀ (e : GExpr) (bound : List String),
    x ∈ e.freeVars bound ↔ mentions x e = true ∧ x ∉ bound := by
  intro e
  induction e with
  | var s =>
      intro bound
      simp only [FormalRV.Core.Symbolic.NExpr.freeVars, mentions, beq_iff_eq]
      by_cases hb : bound.contains s = true
      · rw [ite_eq_left hb]
        simp only [List.not_mem_nil, false_iff, not_and, not_not]
        rintro rfl
        simpa using hb
      · rw [ite_eq_right hb]
        simp only [List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨rfl, by simpa using hb⟩
        · rintro ⟨rfl, _⟩; rfl
  | lit n => intro bound; simp [FormalRV.Core.Symbolic.NExpr.freeVars, mentions]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | pow a b iha ihb
  | mod a b iha ihb =>
      intro bound
      simp only [FormalRV.Core.Symbolic.NExpr.freeVars, mentions, List.mem_append, iha, ihb,
        Bool.or_eq_true]
      tauto
  | idx n i ih => intro bound; simp only [FormalRV.Core.Symbolic.NExpr.freeVars, mentions, ih]
  | ifLt a b c d iha ihb ihc ihd =>
      intro bound
      simp only [Symbolic.NExpr.freeVars, mentions, List.mem_append, iha, ihb, ihc, ihd,
        Bool.or_eq_true]
      tauto
  | tableMax n b ih => intro bound; simp only [FormalRV.Core.Symbolic.NExpr.freeVars, mentions, ih]
  | recBand a b c iha ihb ihc =>
      intro bound
      simp only [FormalRV.Core.Symbolic.NExpr.freeVars, mentions, List.mem_append, iha, ihb, ihc,
        Bool.or_eq_true]
      tauto

theorem find_map_pair (f : String → Nat) (x : String) : ∀ (L : List String),
    (L.map (fun v => (v, f v))).find? (fun p => p.1 == x) = if x ∈ L then some (x, f x) else none
  | [] => by simp
  | v :: L => by
      by_cases h : v = x
      · subst h; simp
      · have h' : (v == x) = false := beq_eq_false_iff_ne.mpr h
        simp only [List.map_cons, List.find?_cons, h', List.mem_cons]
        rw [find_map_pair f x L]
        by_cases hx : x ∈ L
        · simp [hx]
        · simp [hx, Ne.symm h]

/-- **A map frozen at `env`** reads `#i` and nothing else, every other name at its value in
`env`. -/
theorem freeze_eval (y : GExpr) (env env₂ : VarEnv) (w : Nat) :
    (match (MapExpr.gen y).freeze env ae with
      | .gen e => e.eval ((idxVar, w) :: env₂) ae
      | .table _ => 0) = y.eval ((idxVar, w) :: env) ae := by
  simp only [MapExpr.freeze, MapExpr.freeVars, MapExpr.subst]
  rw [eval_subst]
  have hL : List.map (fun p => (p.1, Symbolic.NExpr.eval ((idxVar, w) :: env₂) ae p.2))
      (List.filter (fun p => p.1 != idxVar) (List.map (fun v =>
        (v, GExpr.lit (FormalRV.Core.Symbolic.NExpr.eval env ae (GExpr.var v))))
          (y.freeVars [idxVar]))) =
      ((y.freeVars [idxVar]).filter (fun v => v != idxVar)).map
        (fun v => (v, (GExpr.var v).eval env ae)) := by
    simp only [List.filter_map, List.map_map]
    rfl
  rw [hL]
  apply eval_congr_mentions
  intro x hx
  simp only [FormalRV.Core.Symbolic.ScalarEnv.get_varEnv, List.find?_append, find_map_pair]
  by_cases hxi : x = idxVar
  · subst hxi
    rw [ite_eq_right (by simp)]
    simp
  · have hmem : x ∈ (y.freeVars [idxVar]).filter (fun v => v != idxVar) := by
      rw [List.mem_filter, mem_freeVars_iff]
      exact ⟨⟨hx, by simpa using hxi⟩, by simpa using hxi⟩
    rw [ite_eq_left hmem]
    have hne : (idxVar == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxi)
    simp [hne, FormalRV.Core.Symbolic.NExpr.eval]

/-- A frozen map is frozen. -/
theorem frozen_freeze (y : GExpr) (env : VarEnv) :
    Frozen ae (match (MapExpr.gen y).freeze env ae with | .gen e => some e | .table _ => none) := by
  have h := fun w env₂ ↦ (freeze_eval ae y env env₂ w).trans (freeze_eval ae y env [] w).symm
  revert h
  simp only [MapExpr.freeze, MapExpr.freeVars, MapExpr.subst]
  intro h w env₂
  exact h w env₂

/-- Placing by the identity map changes nothing, on the covered shapes. -/
theorem place_id : ∀ (c : Circ), shapeB c = true → noEmbed c = true →
    Circ.place (.gen (.var idxVar)) c = some c := by
  intro c
  induction c with
  | skip => intro _ _; rfl
  | X q => intro _ _; simp [Circ.place, MapExpr.apply, Symbolic.NExpr.subst, List.find?]
  | H q => intro _ _; simp [Circ.place, MapExpr.apply, Symbolic.NExpr.subst, List.find?]
  | CX a b => intro _ _; simp [Circ.place, MapExpr.apply, Symbolic.NExpr.subst, List.find?]
  | CCX a b d => intro _ _; simp [Circ.place, MapExpr.apply, Symbolic.NExpr.subst, List.find?]
  | Rz q k => intro _ _; simp [Circ.place, MapExpr.apply, Symbolic.NExpr.subst, List.find?]
  | measure q r => intro _ _; simp [Circ.place, MapExpr.apply, Symbolic.NExpr.subst, List.find?]
  | prim n args => intro hs _; simp [shapeB] at hs
  | call n args m =>
      intro hs _
      cases m with
      | gen x => simp [Circ.place, MapExpr.comp, MapExpr.apply, FormalRV.Core.Symbolic.NExpr.subst,
        List.find?]
      | table _ => simp [shapeB] at hs
  | ctrl q b ih =>
      intro hs _
      cases b with
      | Rz t k => simp [Circ.place, MapExpr.apply, FormalRV.Core.Symbolic.NExpr.subst, List.find?]
      | _ => simp [shapeB] at hs
  | embed o b ih => intro _ he; simp [noEmbed] at he
  | cif r b ih => intro hs he; simp only [Circ.place, ih hs he, Option.map_some]
  | cifPar v k r q b ih => intro hs he; simp only [Circ.place, ih hs he, Option.map_some]
  | ite p a b iha ihb =>
      intro hs he
      simp only [shapeB, noEmbed, Bool.and_eq_true] at hs he
      simp only [Circ.place, iha hs.1 he.1, ihb hs.2 he.2]
  | seq a b iha ihb =>
      intro hs he
      simp only [shapeB, noEmbed, Bool.and_eq_true] at hs he
      simp only [Circ.place, iha hs.1 he.1, ihb hs.2 he.2]
  | forRange v lo hi b ih => intro hs he; simp only [Circ.place, ih hs he, Option.map_some]
  | forRangeH v lo hi b ih => intro hs he; simp only [Circ.place, ih hs he, Option.map_some]
  | forRangeDown v hi b ih => intro hs he; simp only [Circ.place, ih hs he, Option.map_some]

theorem noEmbed_substE : ∀ (c : Circ) (σ : List (String × GExpr)), noEmbed (c.substE σ) =
    noEmbed c := by
  intro c
  induction c with
  | ctrl q b ih => intro σ; simp only [Circ.substE, noEmbed, ih]
  | seq a b iha ihb => intro σ; simp only [Circ.substE, noEmbed, iha, ihb]
  | ite p a b iha ihb => intro σ; simp only [Circ.substE, noEmbed, iha, ihb]
  | cif c b ih => intro σ; simp only [Circ.substE, noEmbed, ih]
  | cifPar v k c q b ih => intro σ; simp only [Circ.substE, noEmbed, ih]
  | embed o b ih => intro σ; rfl
  | forRange v lo hi b ih => intro σ; simp only [Circ.substE, noEmbed, ih]
  | forRangeH v lo hi b ih => intro σ; simp only [Circ.substE, noEmbed, ih]
  | forRangeDown v hi b ih => intro σ; simp only [Circ.substE, noEmbed, ih]
  | _ => intro σ; rfl

/-- The identity placement is frozen, and its wires are the identity. -/
theorem frozen_id : Frozen ae (some (GExpr.var idxVar)) := fun w env ↦ by
  simp [FormalRV.Core.Symbolic.NExpr.eval]

theorem wOf_id : wOf ae (some (GExpr.var idxVar)) = id := by
  funext w; simp [wOf, FormalRV.Core.Symbolic.NExpr.eval]

/-- Reading `#i` ahead of the formals, which never name it. -/
theorem eval_idx_reorder {T : VarEnv} (hT : keysOK T) (D : VarEnv) (w : Nat) (x : GExpr) :
    x.eval (T ++ (idxVar, w) :: D) ae = x.eval ((idxVar, w) :: (T ++ D)) ae := by
  apply eval_congr_mentions
  intro z _
  simp only [FormalRV.Core.Symbolic.ScalarEnv.get_varEnv, List.find?_append, List.find?_cons]
  by_cases hz : z = idxVar
  · subst hz
    have hn : T.find? (fun p => p.1 == idxVar) = none :=
      List.find?_eq_none.mpr (fun p hp ↦ by simpa using hT p hp)
    simp [hn]
  · have hne : (idxVar == z) = false := beq_eq_false_iff_ne.mpr (Ne.symm hz)
    simp [hne]

theorem zip_lit (params : List String) (vals : List Nat) :
    params.zip (vals.map GExpr.lit) = litSub (params.zip vals) := by
  induction params generalizing vals with
  | nil => rfl
  | cons p ps ih =>
      cases vals with
      | nil => rfl
      | cons v vs => simp [litSub, ih vs]

theorem keysOK_zip {params : List String} (h : ∀ p ∈ params, p ≠ idxVar) (vals : List Nat) :
    keysOK (params.zip vals) := by
  intro p hp
  exact h p.1 (List.of_mem_zip hp).1

theorem keysOK_filter {T : VarEnv} (h : keysOK T) (v : String) :
    keysOK (T.filter (fun p => p.1 != v)) := fun p hp ↦ h p (List.mem_of_mem_filter hp)

/-- Placing a covered term by a generated map succeeds. -/
theorem place_some (e : GExpr) : ∀ (c : Circ), shapeB c = true → noEmbed c = true →
    ∃ c', Circ.place (.gen e) c = some c' := by
  intro c
  induction c with
  | skip => intro _ _; exact ⟨_, rfl⟩
  | X q => intro _ _; exact ⟨_, rfl⟩
  | H q => intro _ _; exact ⟨_, rfl⟩
  | CX a b => intro _ _; exact ⟨_, rfl⟩
  | CCX a b d => intro _ _; exact ⟨_, rfl⟩
  | Rz q k => intro _ _; exact ⟨_, rfl⟩
  | measure q r => intro _ _; exact ⟨_, rfl⟩
  | prim n args => intro hs _; simp [shapeB] at hs
  | call n args m =>
      intro hs _
      cases m with
      | gen x => exact ⟨_, rfl⟩
      | table _ => simp [shapeB] at hs
  | ctrl q b ih =>
      intro hs _
      cases b with
      | Rz t k => exact ⟨_, rfl⟩
      | _ => simp [shapeB] at hs
  | embed o b ih => intro _ he; simp [noEmbed] at he
  | cif r b ih =>
      intro hs he; obtain ⟨b', hb'⟩ := ih hs he
      exact ⟨_, by simp only [Circ.place, hb', Option.map_some]; rfl⟩
  | cifPar v k r q b ih =>
      intro hs he; obtain ⟨b', hb'⟩ := ih hs he
      exact ⟨_, by simp only [Circ.place, hb', Option.map_some]; rfl⟩
  | ite p a b iha ihb =>
      intro hs he
      simp only [shapeB, noEmbed, Bool.and_eq_true] at hs he
      obtain ⟨a', ha'⟩ := iha hs.1 he.1
      obtain ⟨b', hb'⟩ := ihb hs.2 he.2
      exact ⟨_, by simp only [Circ.place, ha', hb']; rfl⟩
  | seq a b iha ihb =>
      intro hs he
      simp only [shapeB, noEmbed, Bool.and_eq_true] at hs he
      obtain ⟨a', ha'⟩ := iha hs.1 he.1
      obtain ⟨b', hb'⟩ := ihb hs.2 he.2
      exact ⟨_, by simp only [Circ.place, ha', hb']; rfl⟩
  | forRange v lo hi b ih =>
      intro hs he; obtain ⟨b', hb'⟩ := ih hs he
      exact ⟨_, by simp only [Circ.place, hb', Option.map_some]; rfl⟩
  | forRangeH v lo hi b ih =>
      intro hs he; obtain ⟨b', hb'⟩ := ih hs he
      exact ⟨_, by simp only [Circ.place, hb', Option.map_some]; rfl⟩
  | forRangeDown v hi b ih =>
      intro hs he; obtain ⟨b', hb'⟩ := ih hs he
      exact ⟨_, by simp only [Circ.place, hb', Option.map_some]; rfl⟩

/-- The library conditions adequacy reads. -/
structure LibOK (G : GadgetEnv) : Prop where
  shape : libShapeB G = true
  embed : ∀ d ∈ G, noEmbed d.body = true
  params : paramsOK G

/-- **The elaborator's placed callee body** is the body with its formals bound to the arguments'
values, placed by a frozen map whose wires are the call's map read at the caller's environment:
the identity when the map is, else the map frozen there. -/
theorem callBody_frozen {env : VarEnv} {d : GadgetDef} {args : List GExpr} {y : GExpr} {b : Circ}
    (hs : shapeB d.body = true) (hn : noEmbed d.body = true)
    (h : callBody ae env d args (.gen y) = some b) :
    ∃ e, Frozen ae (some e) ∧ (∀ w, wOf ae (some e) w = y.eval ((idxVar, w) :: env) ae) ∧
      Circ.place (.gen e)
        (d.body.substE (litSub (d.params.zip (args.map (fun a => a.eval env ae))))) = some b := by
  have hz : d.params.zip (args.map (fun e => GExpr.lit (e.eval env ae))) =
      litSub (d.params.zip (args.map (fun a => a.eval env ae))) := by
    rw [← zip_lit, List.map_map]
    rfl
  unfold callBody at h
  simp only [hz] at h
  by_cases hid : (MapExpr.gen y).isId = true
  · rw [ite_eq_left hid] at h
    cases h
    have hy : y = .var idxVar := by
      revert hid
      cases y <;> simp [MapExpr.isId]
    subst hy
    exact ⟨.var idxVar, frozen_id ae, fun w ↦ by simp [wOf, FormalRV.Core.Symbolic.NExpr.eval],
      place_id _ (by rw [shapeB_substE]; exact hs) (by rw [noEmbed_substE]; exact hn)⟩
  · rw [ite_eq_right hid] at h
    have hfz := frozen_freeze ae y env
    have hfe := fun w ↦ freeze_eval ae y env [] w
    simp only [MapExpr.freeze, MapExpr.freeVars, MapExpr.subst] at h hfz hfe
    exact ⟨_, hfz, fun w ↦ by simp only [wOf]; exact hfe w, h⟩

/-- A covered callee's body always places. -/
theorem callBody_some {env : VarEnv} {d : GadgetDef} {args : List GExpr} {y : GExpr}
    (hs : shapeB d.body = true) (hn : noEmbed d.body = true) :
    ∃ b, callBody ae env d args (.gen y) = some b := by
  unfold callBody
  split
  · exact ⟨_, rfl⟩
  · simp only [MapExpr.freeze, MapExpr.freeVars, MapExpr.subst]
    exact place_some _ _ (by rw [shapeB_substE]; exact hs) (by rw [noEmbed_substE]; exact hn)

theorem subst_nil : ∀ (e : GExpr), e.subst [] = e := by
  intro e
  induction e <;> simp_all [FormalRV.Core.Symbolic.NExpr.subst]

theorem substE_nil : ∀ (c : Circ), c.substE [] = c := by
  intro c
  induction c with
  | call n args m =>
      cases m <;> simp [Circ.substE, MapExpr.subst, subst_nil]
  | cifPar v k r q b ih =>
      cases q <;> simp [Circ.substE, GPred.subst, subst_nil, ih]
  | ite p a b iha ihb =>
      cases p <;> simp [Circ.substE, GPred.subst, subst_nil, iha, ihb]
  | _ => simp_all [Circ.substE, subst_nil]

/-! ## Execution from a fuel on -/

section Exec

variable {G : GadgetEnv} {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off : Nat} {C : BaseCom dim}

/-- **Execution at every fuel from `f` on**: `GAt` is `∃ f, AtFrom f`. -/
def AtFrom (G : GadgetEnv) (ae : ArrEnv) (dim : Nat) (f : Nat) (env : VarEnv) (off : Nat)
    (c : Circ) (C : BaseCom dim) : Prop :=
  ∀ g, f ≤ g → At G g ae dim env off c C

theorem gAt_iff_atFrom {c : Circ} : GAt G ae dim env off c C ↔ ∃ f, AtFrom G ae dim f env off c C :=
  Iff.rfl

theorem AtFrom.mono {f f' : Nat} {c : Circ} (h : AtFrom G ae dim f env off c C) (hf : f ≤ f') :
    AtFrom G ae dim f' env off c C :=
  fun g hg ↦ h g (le_trans hf hg)

theorem atFrom_skip {f : Nat} (h : AtFrom G ae dim (f + 1) env off .skip C) : C = Com.cskip :=
  (At.unique (FormalRV.QParamSpecPPM.SourceExecution.At.skip G f ae dim env off)
    (h (f + 1) le_rfl)).symm

theorem atFrom_seq {f : Nat} {a b : Circ} (h : AtFrom G ae dim (f + 1) env off (.seq a b) C) :
    ∃ A B, AtFrom G ae dim f env off a A ∧ AtFrom G ae dim f env off b B ∧ C = Com.useq A B := by
  obtain ⟨A, B, -, -, rfl⟩ :=
    FormalRV.QParamSpecPPM.SourceSequenceAssociation.seq_inv (h (f + 1) le_rfl)
  refine ⟨A, B, fun g hg ↦ ?_, fun g hg ↦ ?_, rfl⟩
  · obtain ⟨A', B', ha', _, he⟩ :=
      FormalRV.QParamSpecPPM.SourceSequenceAssociation.seq_inv (h (g + 1) (by omega))
    cases he
    exact ha'
  · obtain ⟨A', B', _, hb', he⟩ :=
      FormalRV.QParamSpecPPM.SourceSequenceAssociation.seq_inv (h (g + 1) (by omega))
    cases he
    exact hb'

theorem atFrom_cif {f : Nat} {k : GExpr} {b : Circ}
    (h : AtFrom G ae dim (f + 1) env off (.cif k b) C) :
    ∃ B, AtFrom G ae dim f env off b B ∧ C = Com.meas (k.eval env ae) B Com.cskip := by
  obtain ⟨B, -, rfl⟩ := At.cif_iff.mp (h (f + 1) le_rfl)
  refine ⟨B, fun g hg ↦ ?_, rfl⟩
  obtain ⟨B', hB', he⟩ := At.cif_iff.mp (h (g + 1) (by omega))
  injection he with _ e2 _
  rw [e2]
  exact hB'

theorem atFrom_ite {f : Nat} {p : GPred} {a b : Circ}
    (h : AtFrom G ae dim (f + 1) env off (.ite p a b) C) :
    AtFrom G ae dim f env off (if p.eval env ae then a else b) C :=
  fun g hg ↦ At.ite_iff.mp (h (g + 1) (by omega))

/-- An ascending loop at one fuel: each trip at one fuel less. -/
theorem at_forRange {g : Nat} {v : String} {lo hi : GExpr} {b : Circ} :
    At G (g + 1) ae dim env off (.forRange v lo hi b) C ↔
      ∃ X : Nat → BaseCom dim,
        (∀ k ∈ List.range (hi.eval env ae - lo.eval env ae),
          At G g ae dim ((v, lo.eval env ae + k) :: env) off b (X k)) ∧
        C = (List.range (hi.eval env ae - lo.eval env ae)).foldl
          (fun acc k ↦ Com.useq acc (X k)) Com.cskip := by
  unfold At
  rw [elab_forRange]
  exact At.foldl_iff (env := env) _ _

theorem at_forRangeH {g : Nat} {v : String} {lo hi : GExpr} {b : Circ} :
    At G (g + 1) ae dim env off (.forRangeH v lo hi b) C ↔
      ∃ X : Nat → BaseCom dim,
        (∀ k ∈ List.range (hi.eval env ae - lo.eval env ae),
          At G g ae dim ((v, lo.eval env ae + k) :: env) off b (X k)) ∧
        C = (List.range (hi.eval env ae - lo.eval env ae)).foldr
          (fun k acc ↦ Com.useq (X k) acc) Com.cskip := by
  unfold At
  rw [elab_forRangeH]
  exact At.foldr_iff (env := env) _ _

theorem at_forRangeDown {g : Nat} {v : String} {hi : GExpr} {b : Circ} :
    At G (g + 1) ae dim env off (.forRangeDown v hi b) C ↔
      ∃ X : Nat → BaseCom dim,
        (∀ k ∈ (List.range (hi.eval env ae)).reverse, At G g ae dim ((v, k) :: env) off b (X k)) ∧
        C = (List.range (hi.eval env ae)).reverse.foldl (fun acc k ↦ Com.useq acc (X k))
        Com.cskip := by
  unfold At
  rw [elab_forRangeDown]
  exact At.foldl_iff (env := env) _ _

theorem atFrom_forRange {f : Nat} {v : String} {lo hi : GExpr} {b : Circ}
    (h : AtFrom G ae dim (f + 1) env off (.forRange v lo hi b) C) :
    ∃ X : Nat → BaseCom dim,
      (∀ k < hi.eval env ae - lo.eval env ae,
        AtFrom G ae dim f ((v, lo.eval env ae + k) :: env) off b (X k)) ∧
      C = (List.range (hi.eval env ae - lo.eval env ae)).foldl
        (fun acc k ↦ Com.useq acc (X k)) Com.cskip := by
  obtain ⟨X, -, rfl⟩ := at_forRange.mp (h (f + 1) le_rfl)
  refine ⟨X, fun k hk g hg ↦ ?_, rfl⟩
  obtain ⟨X', hX', he⟩ := at_forRange.mp (h (g + 1) (by omega))
  have hk' : k ∈ List.range (hi.eval env ae - lo.eval env ae) := List.mem_range.mpr hk
  rw [(foldl_useq_inj _ X X' _ _ he).2 k hk']
  exact hX' k hk'

theorem atFrom_forRangeH {f : Nat} {v : String} {lo hi : GExpr} {b : Circ}
    (h : AtFrom G ae dim (f + 1) env off (.forRangeH v lo hi b) C) :
    ∃ X : Nat → BaseCom dim,
      (∀ k < hi.eval env ae - lo.eval env ae,
        AtFrom G ae dim f ((v, lo.eval env ae + k) :: env) off b (X k)) ∧
      C = (List.range (hi.eval env ae - lo.eval env ae)).foldr
        (fun k acc ↦ Com.useq (X k) acc) Com.cskip := by
  obtain ⟨X, -, rfl⟩ := at_forRangeH.mp (h (f + 1) le_rfl)
  refine ⟨X, fun k hk g hg ↦ ?_, rfl⟩
  obtain ⟨X', hX', he⟩ := at_forRangeH.mp (h (g + 1) (by omega))
  have hk' : k ∈ List.range (hi.eval env ae - lo.eval env ae) := List.mem_range.mpr hk
  rw [foldr_useq_inj _ X X' he k hk']
  exact hX' k hk'

theorem atFrom_forRangeDown {f : Nat} {v : String} {hi : GExpr} {b : Circ}
    (h : AtFrom G ae dim (f + 1) env off (.forRangeDown v hi b) C) :
    ∃ X : Nat → BaseCom dim,
      (∀ k < hi.eval env ae, AtFrom G ae dim f ((v, k) :: env) off b (X k)) ∧
      C = (List.range (hi.eval env ae)).reverse.foldl (fun acc k ↦ Com.useq acc (X k))
      Com.cskip := by
  obtain ⟨X, -, rfl⟩ := at_forRangeDown.mp (h (f + 1) le_rfl)
  refine ⟨X, fun k hk g hg ↦ ?_, rfl⟩
  obtain ⟨X', hX', he⟩ := at_forRangeDown.mp (h (g + 1) (by omega))
  have hk' : k ∈ (List.range (hi.eval env ae)).reverse := by simpa using hk
  rw [(foldl_useq_inj _ X X' _ _ he).2 k hk']
  exact hX' k hk'

/-- A record parity, from a fuel on, executes as its per-record loop from two fuels later. -/
theorem atFrom_cifPar {f : Nat} {v : String} {n k : GExpr} {q : GPred} {b : Circ}
    (h : AtFrom G ae dim (f + 1) env off (.cifPar v n k q b) C) :
    AtFrom G ae dim (f + 3) env off (.forRange v (.lit 0) n (.ite q (.cif k b) .skip)) C := by
  intro g hg r
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
  rw [toBaseCom_elab_cifPar_unfold]
  exact h (g + 1) (by omega) r

/-- Calls do not lower before they are elaborated. -/
theorem atFrom_call_zero {n : String} {args : List GExpr} {m : MapExpr}
    (h : AtFrom G ae dim 0 env off (.call n args m) C) : False := by
  have := h 0 le_rfl []
  simp [elab_fuel_zero, Circ.toBaseCom] at this

/-- A call to an unknown gadget never lowers. -/
theorem atFrom_call_none {f : Nat} {n : String} {args : List GExpr} {m : MapExpr}
    (hd : G.find n = none) (hr : isRev n = false)
    (h : AtFrom G ae dim f env off (.call n args m) C) : False := by
  have := h (f + 1) (by omega) []
  simp [elabAt, Circ.instantiate, hr, hd, Circ.toBaseCom] at this

/-- A call at one fuel is its callee's placed body at one fuel less. -/
theorem at_call {g : Nat} {n : String} {d : GadgetDef} {args : List GExpr} {m : MapExpr} {b : Circ}
    (hd : G.find n = some d) (hr : isRev n = false) (hb : callBody ae env d args m = some b) :
    At G (g + 1) ae dim env off (.call n args m) C ↔ At G g ae dim env off b C := by
  unfold At
  rw [elab_call (h := hd) (hr := hr)]
  unfold callBody at hb
  split at hb
  · rename_i hm
    cases hb
    simp only [hm, ite_true]
  · rename_i hm
    simp only [hm, Bool.false_eq_true, ite_false, hb, Option.getD_some]

theorem atFrom_call {f : Nat} {n : String} {d : GadgetDef} {args : List GExpr} {m : MapExpr}
    {b : Circ} (hd : G.find n = some d) (hr : isRev n = false)
    (hb : callBody ae env d args m = some b)
    (h : AtFrom G ae dim (f + 1) env off (.call n args m) C) : AtFrom G ae dim f env off b C :=
  fun g hg ↦ (at_call hd hr hb).mp (h (g + 1) (by omega))

/-- **A placed call executes as its callee's placed body.** -/
theorem gAt_call {n : String} {d : GadgetDef} {args : List GExpr} {m : MapExpr} {b : Circ}
    (hd : G.find n = some d) (hr : isRev n = false) (hb : callBody ae env d args m = some b) :
    GAt G ae dim env off (.call n args m) C ↔ GAt G ae dim env off b C := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun g hg ↦ (at_call hd hr hb).mp (hf (g + 1) (by omega))⟩
  · rintro ⟨f, hf⟩
    refine ⟨f + 1, fun g hg ↦ ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    exact (at_call hd hr hb).mpr (hf g (by omega))

/-- The leaves: gates and measurements, their indices all the elaborator reads. -/
def isLeaf : Circ → Bool
  | .X _ | .H _ | .CX _ _ | .CCX _ _ _ | .Rz _ _ | .measure _ _ => true
  | .ctrl _ (.Rz _ _) => true
  | _ => false

/-- A leaf elaborates alike from fuel `2` on (the controlled rotation's rotation takes the second),
to a term every reader lowers alike. -/
theorem leaf_elab : ∀ (L : Circ), isLeaf L = true → ∀ (g : Nat) (r : VarEnv),
    (elabAt G ae (g + 2) env L).toBaseCom ae dim r off =
      (elabAt G ae 2 env L).toBaseCom ae dim [] off
  | .X _, _, g, r => by simp [elabAt, Circ.instantiate, Circ.toBaseCom, nexpr_eval]
  | .H _, _, g, r => by simp [elabAt, Circ.instantiate, Circ.toBaseCom, nexpr_eval]
  | .CX _ _, _, g, r => by simp [elabAt, Circ.instantiate, Circ.toBaseCom, nexpr_eval]
  | .CCX _ _ _, _, g, r => by simp [elabAt, Circ.instantiate, Circ.toBaseCom, nexpr_eval]
  | .Rz _ _, _, g, r => by simp [elabAt, Circ.instantiate, Circ.toBaseCom, nexpr_eval]
  | .measure _ _, _, g, r => by simp [elabAt, Circ.instantiate, Circ.toBaseCom, nexpr_eval]
  | .ctrl _ (.Rz _ _), _, g, r => by simp [elabAt, Circ.instantiate, Circ.toBaseCom, nexpr_eval]

theorem atFrom_leaf {f : Nat} {L : Circ} (hL : isLeaf L = true)
    (h : AtFrom G ae dim f env off L C) : (elabAt G ae 2 env L).toBaseCom ae dim [] off =
    some C := by
  rw [← leaf_elab L hL f []]
  exact h (f + 2) (by omega) []

theorem gAt_leaf {L : Circ} (hL : isLeaf L = true)
    (h : (elabAt G ae 2 env L).toBaseCom ae dim [] off = some C) : GAt G ae dim env off L C := by
  refine ⟨2, fun g hg r ↦ ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  rw [leaf_elab L hL g r]
  exact h

end Exec

#verify_clean callBody_frozen
#verify_clean gAt_call
#verify_clean atFrom_cifPar

end FormalRV.Descent.Passes.MapInline
