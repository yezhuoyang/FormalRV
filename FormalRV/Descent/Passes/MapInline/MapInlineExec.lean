import FormalRV.Descent.Passes.MapInline.MapInlineSound
import FormalRV.Descent.Passes.Ground.GroundExec

/-!
# Map inlining keeps the run on words

The reference interpreter (`GroundExec.exec`) runs a source on a basis word.  With placed calls
allowed it runs the authored source: a call placed by a map runs its callee's body with the wires
sent through the map.  With placed calls refused it runs the inlined source, for which it is sound
(`GroundExec.exec_sound`).  This module proves that the two runs agree.

`walk_exec`: when the walk of map inlining sends a source term to an inlined term, and the two
contexts are related as in `MapInlineSound.Rel` (the inlined term reads its callee's formals
through their actual expressions and its wires through the composed placement), every run of the
source term that is not refused is the run of the inlined term, at every depth at least the
source's.  The induction is on the source's call depth, then on the term; a kept call runs the
inlined library's walked body, an inlined call's walked body sits in place and uses no depth.

`mapInline_exec` reads it at the top, for a file map inlining changes.  The source's conditions
are those of `mapInline_gAt` and one more (`callsOK`): every call is at its callee's arity, and
none is placed by a shift `#i + b`, which map inlining would keep and the interpreter refuses
with placed calls refused.

So a statement about the run of the authored source, in its own terms, is a statement about the
Kraus operators of the command the inlined source lowers to.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.MapInline

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.Descent.Passes.GroundExec
open FormalRV.Contract.CircIR (eval_subst)
open FormalRV.Symbolic (ScalarEnv)

variable (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat)

/-! ## Environments that read alike -/

theorem get_cons_congr {E E' : VarEnv} (h : ∀ x, ScalarEnv.get E x = ScalarEnv.get E' x)
    (p : String × Nat) (x : String) : ScalarEnv.get (p :: E) x = ScalarEnv.get (p :: E') x := by
  obtain ⟨a, v⟩ := p
  rw [ScalarEnv.get_cons, ScalarEnv.get_cons, h]

theorem get_append_congr {E E' : VarEnv} (h : ∀ x, ScalarEnv.get E x = ScalarEnv.get E' x) :
    ∀ (P : VarEnv) (x : String), ScalarEnv.get (P ++ E) x = ScalarEnv.get (P ++ E') x
  | [], x => h x
  | p :: P, x => get_cons_congr (get_append_congr h P) p x

/-- A binder in front of an environment that reads as `F ++ D`. -/
theorem get_bind (F D E : VarEnv) (h : ∀ x, ScalarEnv.get E x = ScalarEnv.get (F ++ D) x)
    (v : String) (j : Nat) (x : String) :
    ScalarEnv.get ((v, j) :: E) x =
      ScalarEnv.get (F.filter (fun p => p.1 != v) ++ (v, j) :: D) x := by
  by_cases hx : x = v
  · subst hx
    rw [ScalarEnv.get_cons, if_pos rfl, get_filter_cons_self]
  · rw [ScalarEnv.get_cons, if_neg (Ne.symm hx), get_filter_cons_ne F D hx j, h]

theorem ev_congr {E E' : VarEnv} (h : ∀ x, ScalarEnv.get E x = ScalarEnv.get E' x) (e : GExpr) :
    e.eval E ae = e.eval E' ae :=
  eval_congr_mentions ae E E' e (fun x _ ↦ h x)

theorem pr_congr {E E' : VarEnv} (h : ∀ x, ScalarEnv.get E x = ScalarEnv.get E' x) (p : GPred) :
    p.eval E ae = p.eval E' ae :=
  pred_congr_mentions ae E E' p (fun x _ ↦ h x)

/-- The local index reads itself. -/
theorem idx_eval (w : Nat) (E : VarEnv) : (GExpr.var idxVar).eval ((idxVar, w) :: E) ae = w := by
  show ScalarEnv.get ((idxVar, w) :: E) idxVar = w
  rw [ScalarEnv.get_cons, if_pos rfl]

section Read

variable {gs ae}
variable {σ : List (String × GExpr)} {π : Option GExpr} {Fi Fo D Ei Eo : VarEnv}
  {Wi Wo : Nat → Nat} {c : Circ}

/-- A wire of the term lands alike on the two sides. -/
theorem wireX (R : Rel gs ae σ π Fi Fo D Wi Wo c)
    (hEi : ∀ x, ScalarEnv.get Ei x = ScalarEnv.get (Fi ++ D) x)
    (hEo : ∀ x, ScalarEnv.get Eo x = ScalarEnv.get (Fo ++ D) x) (q : GExpr)
    (hq : ∀ x, mentions x q = true → freeIn x c = true) :
    Wi ((placeW π (q.subst σ)).eval Ei ae) = Wo (q.eval Eo ae) := by
  rw [ev_congr ae hEi, ev_congr ae hEo]
  exact Rel.wireAt gs ae R q hq

/-- An index that is not a wire reads alike. -/
theorem exprX (R : Rel gs ae σ π Fi Fo D Wi Wo c)
    (hEi : ∀ x, ScalarEnv.get Ei x = ScalarEnv.get (Fi ++ D) x)
    (hEo : ∀ x, ScalarEnv.get Eo x = ScalarEnv.get (Fo ++ D) x) (e : GExpr)
    (he : ∀ x, mentions x e = true → freeIn x c = true) :
    (e.subst σ).eval Ei ae = e.eval Eo ae := by
  rw [ev_congr ae hEi, ev_congr ae hEo]
  exact Rel.eval gs ae R e he

theorem predX (R : Rel gs ae σ π Fi Fo D Wi Wo c)
    (hEi : ∀ x, ScalarEnv.get Ei x = ScalarEnv.get (Fi ++ D) x)
    (hEo : ∀ x, ScalarEnv.get Eo x = ScalarEnv.get (Fo ++ D) x) (p : GPred)
    (hp : ∀ x, pmentions x p = true → freeIn x c = true) :
    (p.subst σ).eval Ei ae = p.eval Eo ae := by
  rw [pr_congr ae hEi, pr_congr ae hEo]
  exact Rel.pred gs ae R p hp

end Read

/-! ## Calls at their arity, none placed by a shift -/

/-- A sum with the local index as an operand. -/
def addIdx : GExpr → Bool
  | .add a b => a == .var idxVar || b == .var idxVar
  | _ => false

/-- Every call is at its callee's arity, and none is placed by a shift `#i + b`: a call's map is
`#i`, or map inlining inlines it. -/
def callsOK (gs : GadgetEnv) : Circ → Bool
  | .call g args (.gen x) => (x == .var idxVar || !addIdx x) &&
      (match gs.find g with
       | some d => d.params.length == args.length
       | none => true)
  | .seq a b | .ite _ a b => callsOK gs a && callsOK gs b
  | .cif _ b | .cifPar _ _ _ _ b | .ctrl _ b | .embed _ b | .forRange _ _ _ b
  | .forRangeH _ _ _ b | .forRangeDown _ _ b => callsOK gs b
  | _ => true

/-- An affine map mentions the local index. -/
theorem affine_mentions (e : GExpr) (h : affine (.gen e) = true) : mentions idxVar e = true := by
  cases e with
  | var v => simpa [affine, mentions] using h
  | add a b =>
      simp only [affine, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> subst h <;> simp [mentions]
  | _ => simp [affine] at h

/-- A substitution whose expressions do not mention the local index sends only the local index
to it. -/
theorem subst_eq_idx {σ : List (String × GExpr)} (hσ : ∀ p ∈ σ, mentions idxVar p.2 = false)
    (e : GExpr) (h : e.subst σ = .var idxVar) : e = .var idxVar := by
  cases e with
  | var s =>
      simp only [FormalRV.Symbolic.NExpr.subst] at h
      split at h
      · rename_i p hp
        have := hσ p (List.mem_of_find?_eq_some hp)
        rw [h] at this
        simp [mentions] at this
      · exact h
  | _ => simp [FormalRV.Symbolic.NExpr.subst] at h

/-- **A kept call's map is the identity**, for a source with no shift placement. -/
theorem kept_idx {σ : List (String × GExpr)} (hσ : ∀ p ∈ σ, mentions idxVar p.2 = false)
    (x : GExpr) (hns : (x == .var idxVar || !addIdx x) = true)
    (ha : affine (.gen (x.subst σ)) = true) : x = .var idxVar := by
  cases x with
  | var s =>
      have hm := affine_mentions _ ha
      simp only [FormalRV.Symbolic.NExpr.subst] at hm ha
      split at hm
      · rename_i p hp
        rw [hσ p (List.mem_of_find?_eq_some hp)] at hm
        exact absurd hm (by simp)
      · simp only [mentions, beq_iff_eq] at hm
        rw [hm]
  | add a b =>
      simp only [FormalRV.Symbolic.NExpr.subst, affine, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq] at ha
      have hns' : addIdx (.add a b) = false := by
        simpa using hns
      simp only [addIdx, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hns'
      rcases ha with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd (subst_eq_idx hσ a h) hns'.1
      · exact absurd (subst_eq_idx hσ b h) hns'.2
  | _ => simp [FormalRV.Symbolic.NExpr.subst, affine] at ha

/-! ## The inlined library, from the source's side -/

/-- `gs'` holds, for every gadget of `gs`, its body walked at depth `K`. -/
def InlinedFrom (gs gs' : GadgetEnv) (K : Nat) : Prop :=
  ∀ g d, gs.find g = some d → ∃ d', gs'.find g = some d' ∧ d'.params = d.params ∧
    walk gs K [g] [] none d.body = some d'.body

theorem find_of_forall₂_fwd {P : GadgetDef → GadgetDef → Prop} : ∀ {L L' : List GadgetDef},
    List.Forall₂ (fun d d' => d'.name = d.name ∧ P d d') L L' → ∀ (g : String) (d : GadgetDef),
      GadgetEnv.find L g = some d → ∃ d', GadgetEnv.find L' g = some d' ∧ P d d'
  | [], [], .nil, g, d, hd => by simp [GadgetEnv.find] at hd
  | a :: L, b :: L', .cons hab hrest, g, d, hd => by
      simp only [GadgetEnv.find, List.find?_cons] at hd ⊢
      rw [hab.1]
      by_cases hg : (a.name == g) = true
      · simp only [hg] at hd ⊢
        cases hd
        exact ⟨b, rfl, hab.2⟩
      · have hg' : (a.name == g) = false := by simpa using hg
        simp only [hg'] at hd ⊢
        exact find_of_forall₂_fwd hrest g d hd

/-! ## The walk keeps the run -/

set_option maxHeartbeats 4000000 in
/-- **The walk keeps the run on words.**  A run of the source term, its placed calls run through
their maps, that is not refused is the run of the inlined term in the inlined library, at every
depth at least the source's. -/
theorem walk_exec {gs' : GadgetEnv} {K : Nat} (hI : InlinedFrom gs gs' K) (hlib : LibOK gs)
    (hamb : AmbientOK gs) (hidx : IdxOK gs) (hns : ∀ d ∈ gs, callsOK gs d.body = true)
    (tape : Nat → Bool) :
    ∀ (d k : Nat) (st : List String) (σ : List (String × GExpr)) (π : Option GExpr) (c c' : Circ),
      walk gs k st σ π c = some c' → shapeB c = true → noEmbed c = true → idxFree c = true →
      callsOK gs c = true →
      ∀ (Fi Fo D Ei Eo : VarEnv) (Wi Wo : Nat → Nat), (∀ p ∈ Fo, p.1 ∈ formals gs) →
        (∀ x, ScalarEnv.get Ei x = ScalarEnv.get (Fi ++ D) x) →
        (∀ x, ScalarEnv.get Eo x = ScalarEnv.get (Fo ++ D) x) →
        Rel gs ae σ π Fi Fo D Wi Wo c → ∀ (s : WState) (d' : Nat), d ≤ d' →
          (exec gs' ae dim false tape d' c' Ei Wi s).Ext
            (exec gs ae dim true tape d c Eo Wo s) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IHd =>
  intro k st σ π c c' hw hs hn hidc hnsc Fi Fo D Ei Eo Wi Wo hFo hEi hEo R s d' hdd
  cases d with
  | zero => exact fun hne ↦ absurd rfl hne
  | succ d0 =>
  obtain ⟨d1, rfl⟩ : ∃ d1, d' = d1 + 1 := ⟨d' - 1, by omega⟩
  have hd01 : d0 ≤ d1 := by omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    cases k with
    | zero => simp [walk] at hw
    | succ k' => exact ⟨k', rfl⟩
  change walkC gs (walk gs k') st σ π c = some c' at hw
  show (execC gs' ae dim false tape (exec gs' ae dim false tape d1) c' Ei Wi s).Ext
    (execC gs ae dim true tape (exec gs ae dim true tape d0) c Eo Wo s)
  induction c generalizing st σ π c' Fi Fo D Ei Eo Wi Wo s with
  | skip =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      exact WRun.Ext.refl _
  | X q =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      have h1 := wireX R hEi hEo q (fun x hx ↦ by simp [freeIn, hx])
      intro _
      simp only [execC, h1]
  | H q =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      have h1 := wireX R hEi hEo q (fun x hx ↦ by simp [freeIn, hx])
      intro _
      simp only [execC, h1]
  | CX a b =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      have h1 := wireX R hEi hEo a (fun x hx ↦ by simp [freeIn, hx])
      have h2 := wireX R hEi hEo b (fun x hx ↦ by simp [freeIn, hx])
      intro _
      simp only [execC, h1, h2]
  | CCX a b t =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      have h1 := wireX R hEi hEo a (fun x hx ↦ by simp [freeIn, hx])
      have h2 := wireX R hEi hEo b (fun x hx ↦ by simp [freeIn, hx])
      have h3 := wireX R hEi hEo t (fun x hx ↦ by simp [freeIn, hx])
      intro _
      simp only [execC, h1, h2, h3]
  | Rz q t =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      have h1 := wireX R hEi hEo q (fun x hx ↦ by simp [freeIn, hx])
      have h2 := exprX R hEi hEo t (fun x hx ↦ by simp [freeIn, hx])
      intro _
      simp only [execC, h1, h2]
  | measure q r =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      have h1 := wireX R hEi hEo q (fun x hx ↦ by simp [freeIn, hx])
      have h2 := exprX R hEi hEo r (fun x hx ↦ by simp [freeIn, hx])
      intro _
      simp only [execC, h1, h2]
  | prim nm args => simp [shapeB] at hs
  | ctrl q b ih =>
      cases b with
      | Rz t u =>
          simp only [walkC, Option.map_some, Option.some.injEq] at hw; subst hw
          have h1 := wireX R hEi hEo q (fun x hx ↦ by simp [freeIn, hx])
          have h2 := wireX R hEi hEo t (fun x hx ↦ by simp [freeIn, hx])
          have h3 := exprX R hEi hEo u (fun x hx ↦ by simp [freeIn, hx])
          intro _
          simp only [execC, h1, h2, h3]
      | _ => simp [shapeB] at hs
  | embed o b ih => simp [noEmbed] at hn
  | cif r b ih =>
      simp only [idxFree, Bool.and_eq_true] at hidc
      simp only [walkC] at hw
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
      have h1 := exprX R hEi hEo r (fun x hx ↦ by simp [freeIn, hx])
      show (guardStep dim tape ((r.subst σ).eval Ei ae)
          (execC gs' ae dim false tape (exec gs' ae dim false tape d1) b' Ei Wi) s).Ext
        (guardStep dim tape (r.eval Eo ae)
          (execC gs ae dim true tape (exec gs ae dim true tape d0) b Eo Wo) s)
      rw [h1]
      exact guardStep_ext dim tape _ (fun s' ↦ ih st σ π b' hs hn hidc.2 hnsc Fi Fo D Ei Eo
        Wi Wo hFo hEi hEo (Rel.sub gs ae R (fun x hx ↦ by simp [freeIn, hx])) s' hb') s
  | seq a b iha ihb =>
      simp only [shapeB, Bool.and_eq_true] at hs
      simp only [noEmbed, Bool.and_eq_true] at hn
      simp only [idxFree, Bool.and_eq_true] at hidc
      simp only [callsOK, Bool.and_eq_true] at hnsc
      simp only [walkC] at hw
      split at hw
      · rename_i a' b' ha' hb'
        cases hw
        exact (iha st σ π a' hs.1 hn.1 hidc.1 hnsc.1 Fi Fo D Ei Eo Wi Wo hFo hEi hEo
          (Rel.sub gs ae R (fun x hx ↦ by simp [freeIn, hx])) s ha').bind
          (fun s' ↦ ihb st σ π b' hs.2 hn.2 hidc.2 hnsc.2 Fi Fo D Ei Eo Wi Wo hFo hEi hEo
            (Rel.sub gs ae R (fun x hx ↦ by simp [freeIn, hx])) s' hb')
      · exact absurd hw (by simp)
  | ite p a b iha ihb =>
      simp only [shapeB, Bool.and_eq_true] at hs
      simp only [noEmbed, Bool.and_eq_true] at hn
      simp only [idxFree, Bool.and_eq_true] at hidc
      simp only [callsOK, Bool.and_eq_true] at hnsc
      simp only [walkC] at hw
      split at hw
      · rename_i a' b' ha' hb'
        cases hw
        have h1 := predX R hEi hEo p (fun x hx ↦ by simp [freeIn, hx])
        show (if (p.subst σ).eval Ei ae = true then
            execC gs' ae dim false tape (exec gs' ae dim false tape d1) a' Ei Wi s
          else execC gs' ae dim false tape (exec gs' ae dim false tape d1) b' Ei Wi s).Ext
          (if p.eval Eo ae = true then
            execC gs ae dim true tape (exec gs ae dim true tape d0) a Eo Wo s
          else execC gs ae dim true tape (exec gs ae dim true tape d0) b Eo Wo s)
        rw [h1]
        by_cases hp : p.eval Eo ae = true
        · rw [if_pos hp, if_pos hp]
          exact iha st σ π a' hs.1 hn.1 hidc.1.2 hnsc.1 Fi Fo D Ei Eo Wi Wo hFo hEi hEo
            (Rel.sub gs ae R (fun x hx ↦ by simp [freeIn, hx])) s ha'
        · rw [if_neg hp, if_neg hp]
          exact ihb st σ π b' hs.2 hn.2 hidc.2 hnsc.2 Fi Fo D Ei Eo Wi Wo hFo hEi hEo
            (Rel.sub gs ae R (fun x hx ↦ by simp [freeIn, hx])) s hb'
      · exact absurd hw (by simp)
  | forRange v lo hi b ih =>
      simp only [idxFree, Bool.and_eq_true] at hidc
      simp only [walkC] at hw
      split at hw
      · rename_i σ' hb
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
        have hlo := exprX R hEi hEo lo (fun x hx ↦ by simp [freeIn, hx])
        have hhi := exprX R hEi hEo hi (fun x hx ↦ by simp [freeIn, hx])
        show (runList (List.range ((hi.subst σ).eval Ei ae - (lo.subst σ).eval Ei ae))
            (fun j ↦ execC gs' ae dim false tape (exec gs' ae dim false tape d1) b'
              ((v, (lo.subst σ).eval Ei ae + j) :: Ei) Wi) s).Ext
          (runList (List.range (hi.eval Eo ae - lo.eval Eo ae))
            (fun j ↦ execC gs ae dim true tape (exec gs ae dim true tape d0) b
              ((v, lo.eval Eo ae + j) :: Eo) Wo) s)
        rw [hlo, hhi]
        exact runList_ext _ (fun j _ s' ↦ ih st σ' π b' hs hn hidc.2 hnsc _ _ _ _ _ Wi Wo
          (fun p hp ↦ hFo p (List.mem_of_mem_filter hp)) (get_bind Fi D Ei hEi v _)
          (get_bind Fo D Eo hEo v _)
          (Rel.bind gs ae R hb (fun x hx hxv ↦ by simp [freeIn, hx, hxv]) _) s' hb') s
      · exact absurd hw (by simp)
  | forRangeH v lo hi b ih =>
      simp only [idxFree, Bool.and_eq_true] at hidc
      simp only [walkC] at hw
      split at hw
      · rename_i σ' hb
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
        have hlo := exprX R hEi hEo lo (fun x hx ↦ by simp [freeIn, hx])
        have hhi := exprX R hEi hEo hi (fun x hx ↦ by simp [freeIn, hx])
        show (runList (List.range ((hi.subst σ).eval Ei ae - (lo.subst σ).eval Ei ae))
            (fun j ↦ execC gs' ae dim false tape (exec gs' ae dim false tape d1) b'
              ((v, (lo.subst σ).eval Ei ae + j) :: Ei) Wi) s).Ext
          (runList (List.range (hi.eval Eo ae - lo.eval Eo ae))
            (fun j ↦ execC gs ae dim true tape (exec gs ae dim true tape d0) b
              ((v, lo.eval Eo ae + j) :: Eo) Wo) s)
        rw [hlo, hhi]
        exact runList_ext _ (fun j _ s' ↦ ih st σ' π b' hs hn hidc.2 hnsc _ _ _ _ _ Wi Wo
          (fun p hp ↦ hFo p (List.mem_of_mem_filter hp)) (get_bind Fi D Ei hEi v _)
          (get_bind Fo D Eo hEo v _)
          (Rel.bind gs ae R hb (fun x hx hxv ↦ by simp [freeIn, hx, hxv]) _) s' hb') s
      · exact absurd hw (by simp)
  | forRangeDown v hi b ih =>
      simp only [idxFree, Bool.and_eq_true] at hidc
      simp only [walkC] at hw
      split at hw
      · rename_i σ' hb
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
        have hhi := exprX R hEi hEo hi (fun x hx ↦ by simp [freeIn, hx])
        show (runList (List.range ((hi.subst σ).eval Ei ae)).reverse
            (fun j ↦ execC gs' ae dim false tape (exec gs' ae dim false tape d1) b'
              ((v, j) :: Ei) Wi) s).Ext
          (runList (List.range (hi.eval Eo ae)).reverse
            (fun j ↦ execC gs ae dim true tape (exec gs ae dim true tape d0) b
              ((v, j) :: Eo) Wo) s)
        rw [hhi]
        exact runList_ext _ (fun j _ s' ↦ ih st σ' π b' hs hn hidc.2 hnsc _ _ _ _ _ Wi Wo
          (fun p hp ↦ hFo p (List.mem_of_mem_filter hp)) (get_bind Fi D Ei hEi v _)
          (get_bind Fo D Eo hEo v _)
          (Rel.bind gs ae R hb (fun x hx hxv ↦ by simp [freeIn, hx, hxv]) _) s' hb') s
      · exact absurd hw (by simp)
  | cifPar v kk r q b ih =>
      simp only [idxFree, Bool.and_eq_true] at hidc
      simp only [walkC] at hw
      split at hw
      · rename_i σ' hb
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
        have hkk := exprX R hEi hEo kk (fun x hx ↦ by simp [freeIn, hx])
        show (runList (List.range ((kk.subst σ).eval Ei ae))
            (fun j s ↦ if (q.subst σ').eval ((v, j) :: Ei) ae = true then
                guardStep dim tape ((r.subst σ').eval ((v, j) :: Ei) ae)
                  (execC gs' ae dim false tape (exec gs' ae dim false tape d1) b'
                    ((v, j) :: Ei) Wi) s
              else .st s) s).Ext
          (runList (List.range (kk.eval Eo ae))
            (fun j s ↦ if q.eval ((v, j) :: Eo) ae = true then
                guardStep dim tape (r.eval ((v, j) :: Eo) ae)
                  (execC gs ae dim true tape (exec gs ae dim true tape d0) b ((v, j) :: Eo) Wo) s
              else .st s) s)
        rw [hkk]
        refine runList_ext _ (fun j _ s' ↦ ?_) s
        have Rj := Rel.bind gs ae R hb (b := Circ.ite q (Circ.cif r b) Circ.skip)
          (fun x hx hxv ↦ by
            simp only [freeIn, Bool.or_eq_true, Bool.or_false] at hx
            simp [freeIn, hxv]
            tauto) j
        have hEi' := get_bind Fi D Ei hEi v j
        have hEo' := get_bind Fo D Eo hEo v j
        rw [predX Rj hEi' hEo' q (fun x hx ↦ by simp [freeIn, hx]),
          exprX Rj hEi' hEo' r (fun x hx ↦ by simp [freeIn, hx])]
        by_cases hqv : q.eval ((v, j) :: Eo) ae = true
        · rw [if_pos hqv, if_pos hqv]
          exact guardStep_ext dim tape _ (fun s'' ↦ ih st σ' π b' hs hn hidc.2 hnsc _ _ _ _ _
            Wi Wo (fun p hp ↦ hFo p (List.mem_of_mem_filter hp)) hEi' hEo'
            (Rel.sub gs ae Rj (fun x hx ↦ by simp [freeIn, hx])) s'' hb') s'
        · rw [if_neg hqv, if_neg hqv]
          exact WRun.Ext.refl _
      · exact absurd hw (by simp)
  | call g args m =>
      have hrev : isRev g = false := by
        simp only [shapeB, Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.1
      obtain ⟨x, rfl⟩ : ∃ x, m = .gen x := by
        cases m with
        | gen x => exact ⟨x, rfl⟩
        | table _ => simp [shapeB] at hs
      have hargs : ∀ a ∈ args, ∀ y, mentions y a = true →
          freeIn y (.call g args (.gen x)) = true :=
        fun a ha y hy ↦ by
          simp only [freeIn, Bool.or_eq_true, List.any_eq_true]; exact Or.inl ⟨a, ha, hy⟩
      have hmap : ∀ y, mentions y x = true → y ≠ idxVar →
          freeIn y (.call g args (.gen x)) = true :=
        fun y hy hyi ↦ by simp [freeIn, hy, hyi]
      have hvals : (args.map (fun e => e.subst σ)).map (fun a => a.eval Ei ae) =
          args.map (fun a => a.eval Eo ae) := by
        rw [List.map_map]
        exact List.map_congr_left (fun a ha ↦ exprX R hEi hEo a (hargs a ha))
      have hvF : args.map (fun a => a.eval Eo ae) = args.map (fun a => a.eval (Fo ++ D) ae) :=
        List.map_congr_left (fun a _ ↦ ev_congr ae hEo a)
      have hσ' : ∀ p ∈ σ.filter (fun q => q.1 != idxVar), mentions idxVar p.2 = false :=
        fun p hp ↦ R.sig p (List.mem_of_mem_filter hp)
      -- the source's run of the call
      cases hfind : gs.find g with
      | none =>
          intro hne
          exact absurd (by simp only [execC, hrev, hfind, true_or, and_self, if_true]) hne
      | some dd =>
      have hdm : dd ∈ gs := List.mem_of_find?_eq_some hfind
      have hds : shapeB dd.body = true := List.all_eq_true.mp hlib.shape dd hdm
      have hdn : noEmbed dd.body = true := hlib.embed dd hdm
      have hsrc : execC gs ae dim true tape (exec gs ae dim true tape d0)
          (.call g args (.gen x)) Eo Wo s =
          exec gs ae dim true tape d0 dd.body
            (dd.params.zip (args.map (fun a => a.eval Eo ae)) ++ Eo)
            (fun w ↦ Wo (x.eval ((idxVar, w) :: Eo) ae)) s := by
        simp only [execC, hrev, hfind, true_or, and_self, if_true]
      rw [hsrc]
      simp only [callsOK, hfind, Bool.and_eq_true, beq_iff_eq] at hnsc
      obtain ⟨hshift, hlenA⟩ := hnsc
      have hPform : ∀ p ∈ dd.params.zip (args.map (fun a => a.eval Eo ae)),
          p.1 ∈ formals gs := fun p hp ↦
        List.mem_flatMap.mpr ⟨dd, hdm, (List.of_mem_zip hp).1⟩
      simp only [walkC] at hw
      split at hw
      · -- the call is kept: its callee is the inlined library's walked body
        rename_i hkeep
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hkeep
        obtain ⟨hπ, haff⟩ := hkeep
        subst hπ
        have hx : x = .var idxVar := kept_idx hσ' x hshift haff
        subst hx
        have hx' : (GExpr.var idxVar).subst (σ.filter (fun q => q.1 != idxVar)) =
            .var idxVar := by
          have := MapExpr.subst_idM σ
          simp only [MapExpr.idM, MapExpr.subst, MapExpr.gen.injEq] at this
          exact this
        rw [hx'] at hw
        cases hw
        obtain ⟨d', hd', hpar, hwd⟩ := hI g dd hfind
        have hinl : execC gs' ae dim false tape (exec gs' ae dim false tape d1)
            (.call g (args.map (fun e => e.subst σ)) (.gen (.var idxVar))) Ei Wi s =
            exec gs' ae dim false tape d1 d'.body
              (dd.params.zip (args.map (fun a => a.eval Eo ae)) ++ Ei)
              (fun w ↦ Wi ((GExpr.var idxVar).eval ((idxVar, w) :: Ei) ae)) s := by
          simp only [execC, hrev, hd', MapExpr.isId, idxVar, beq_self_eq_true, or_true, and_self,
            if_true, hvals, hpar]
        rw [hinl]
        have hWi : (fun w ↦ Wi ((GExpr.var idxVar).eval ((idxVar, w) :: Ei) ae)) = Wi :=
          funext fun w ↦ by rw [idx_eval]
        have hWo : (fun w ↦ Wo ((GExpr.var idxVar).eval ((idxVar, w) :: Eo) ae)) = Wo :=
          funext fun w ↦ by rw [idx_eval]
        rw [hWi, hWo]
        refine IHd d0 (Nat.lt_succ_self d0) K [g] [] none dd.body d'.body hwd hds hdn
          (hidx dd hdm) (hns dd hdm)
          (dd.params.zip (args.map (fun a => a.eval Eo ae)) ++ Fi)
          (dd.params.zip (args.map (fun a => a.eval Eo ae)) ++ Fo) D _ _ Wi Wo ?_ ?_ ?_ ?_ s d1
          hd01
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hPform p hp
          · exact hFo p hp
        · intro y
          rw [List.append_assoc]
          exact get_append_congr hEi _ y
        · intro y
          rw [List.append_assoc]
          exact get_append_congr hEo _ y
        · refine ⟨fun y hy ↦ ?_, fun w ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ absurd hp (by simp)⟩
          · simp only [sigVals, List.map_nil, List.nil_append]
            rw [List.append_assoc, List.append_assoc]
            by_cases hyp : y ∈ dd.params
            · exact get_append_of_key _ _ _ y
                ((zip_keys (by simp [List.length_map, hlenA]) y).mpr hyp)
            · have hnk : ∀ p ∈ dd.params.zip (args.map (fun a => a.eval Eo ae)), p.1 ≠ y :=
                fun p hp hpy ↦ hyp (hpy ▸ (List.of_mem_zip hp).1)
              rw [get_append_of_not_key _ _ y hnk, get_append_of_not_key _ _ y hnk]
              have hyf := hamb dd hdm y hy hyp
              rw [get_append_of_not_key Fo D y (fun p hp hpy ↦ hyf (hpy ▸ hFo p hp)),
                get_append_of_not_key Fi D y (fun p hp hpy ↦ hyf (hpy ▸ R.forms p hp))]
          · have := R.wire w
            simpa [pEval] using this
          · rcases List.mem_append.mp hp with hp | hp
            · exact hPform p hp
            · exact R.forms p hp
      · split at hw
        · exact absurd hw (by simp)
        · split at hw
          · exact absurd hw (by simp)
          · rename_i dd2 hd2
            have hdd : dd2 = dd := by
              rw [hfind] at hd2
              exact (Option.some.inj hd2).symm
            subst hdd
            split at hw
            · exact absurd hw (by simp)
            · -- the call is inlined: its walked body sits in place
              rename_i hlen
              have hlen' : dd2.params.length = args.length := by simpa using hlen
              refine IHd d0 (Nat.lt_succ_self d0) k' _ _ _ dd2.body c' hw hds hdn (hidx dd2 hdm)
                (hns dd2 hdm) Fi (dd2.params.zip (args.map (fun a => a.eval Eo ae)) ++ Fo) D Ei _
                Wi _ ?_ hEi ?_ ?_ s (d1 + 1) (by omega)
              · intro p hp
                rcases List.mem_append.mp hp with hp | hp
                · exact hPform p hp
                · exact hFo p hp
              · intro y
                rw [List.append_assoc]
                exact get_append_congr hEo _ y
              · refine ⟨fun y hy ↦ ?_, fun w ↦ ?_, R.forms, fun p hp ↦ ?_⟩
                · rw [sigVals_zip, List.append_assoc]
                  have hv2 : (args.map (fun e => e.subst σ)).map
                      (fun a => a.eval (Fi ++ D) ae) = args.map (fun a => a.eval Eo ae) := by
                    rw [← hvals]
                    exact List.map_congr_left (fun a _ ↦ (ev_congr ae hEi a).symm)
                  rw [hv2]
                  by_cases hyp : y ∈ dd2.params
                  · exact get_append_of_key _ _ _ y
                      ((zip_keys (by simp [List.length_map, hlen']) y).mpr hyp)
                  · have hnk : ∀ p ∈ dd2.params.zip (args.map (fun a => a.eval Eo ae)),
                        p.1 ≠ y := fun p hp hpy ↦ hyp (hpy ▸ (List.of_mem_zip hp).1)
                    rw [get_append_of_not_key _ _ y hnk, get_append_of_not_key _ _ y hnk]
                    have hyf := hamb dd2 hdm y hy hyp
                    rw [get_append_of_not_key Fo D y (fun p hp hpy ↦ hyf (hpy ▸ hFo p hp)),
                      get_append_of_not_key Fi D y (fun p hp hpy ↦ hyf (hpy ▸ R.forms p hp))]
                · rw [R.wire]
                  congr 1
                  have hxo : x.eval ((idxVar, w) :: Eo) ae =
                      x.eval ((idxVar, w) :: (Fo ++ D)) ae :=
                    ev_congr ae (fun y ↦ get_cons_congr hEo (idxVar, w) y) x
                  rw [hxo]
                  simp only [pEval]
                  cases π with
                  | none =>
                      simp only [placeW]
                      rw [Rel.mapEval gs ae R x hmap w]
                  | some mm =>
                      simp only [placeW]
                      rw [eval_subst]
                      simp only [List.map, List.cons_append, List.nil_append]
                      rw [Rel.mapEval gs ae R x hmap w]
                      apply eval_congr_mentions
                      intro z _
                      rw [ScalarEnv.get_cons, ScalarEnv.get_cons, ScalarEnv.get_cons]
                      split_ifs <;> rfl
                · obtain ⟨_, ha⟩ := List.of_mem_zip hp
                  obtain ⟨a, haa, hpa⟩ := List.mem_map.mp ha
                  rw [← hpa]
                  rcases Bool.eq_false_or_eq_true (mentions idxVar (a.subst σ)) with h1 | h1
                  · rcases mentions_subst idxVar σ a h1 with h2 | ⟨q, hq, h2⟩
                    · simp only [idxFree, List.all_eq_true, Bool.not_eq_true'] at hidc
                      rw [hidc a haa] at h2
                      exact absurd h2 (by simp)
                    · rw [R.sig q hq] at h2
                      exact absurd h2 (by simp)
                  · exact h1

/-- **Map inlining keeps the run on words.**  When `mapInline gs prog` returns `(gs', prog')` and
changes the file, every run of the source, its placed calls run through their maps, that is not
refused is the run of the inlined source, at every depth at least the source's. -/
theorem mapInline_exec {prog : Circ} {gs' : GadgetEnv} {prog' : Circ}
    (h : mapInline gs prog = some (gs', prog'))
    (hneed : (gs.any (fun d => needed d.body) || needed prog) = true) (hlib : LibOK gs)
    (hamb : AmbientOK gs) (hidx : IdxOK gs) (hns : ∀ d ∈ gs, callsOK gs d.body = true)
    (hps : shapeB prog = true) (hpn : noEmbed prog = true) (hpi : idxFree prog = true)
    (hpns : callsOK gs prog = true) (tape : Nat → Bool) (env : VarEnv) (W : Nat → Nat) (d : Nat)
    (s : WState) (d' : Nat) (hd : d ≤ d') :
    (exec gs' ae dim false tape d' prog' env W s).Ext (exec gs ae dim true tape d prog env W s) := by
  unfold mapInline at h
  rw [hneed] at h
  simp only [Bool.not_true, Bool.false_eq_true, if_false] at h
  split at h
  · rename_i L p hL hp
    cases h
    have hspec := walkGadgets_spec gs (gs.length + 1) gs gs' hL
    have hI : InlinedFrom gs gs' (gs.length + 1) := fun g dd hdd ↦ by
      obtain ⟨d', hd', hpar, hw⟩ := find_of_forall₂_fwd hspec g dd hdd
      have hname : dd.name = g := by simpa using List.find?_some hdd
      exact ⟨d', hd', hpar, hname ▸ hw⟩
    exact walk_exec gs ae dim hI hlib hamb hidx hns tape d (gs.length + 1) [] [] none prog prog'
      hp hps hpn hpi hpns [] [] env env env W W (fun _ hp ↦ absurd hp (by simp)) (fun _ ↦ rfl)
      (fun _ ↦ rfl)
      ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ hp ↦ absurd hp (by simp), fun _ hp ↦ absurd hp (by simp)⟩
      s d' hd
  · exact absurd h (by simp)

#verify_clean kept_idx
#verify_clean walk_exec
#verify_clean mapInline_exec

end FormalRV.Descent.Passes.MapInline
