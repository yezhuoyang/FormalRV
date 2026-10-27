import FormalRV.Descent.Passes.MapInline.MapInlineAt

/-!
# Map inlining keeps what the source executes to

Map inlining (`MapInline.mapInline`) replaces a non-affinely placed call by its callee's body, the
formals bound to the actual expressions and the wires sent through the placement.  This module
proves that every command the inlined source executes to (`GAt`, the canonical path: `toBaseCom`
of the elaboration `Circ.instantiate` from some fuel on) is one the source executes to.

The walk relates two contexts (`Rel`): inside an inlined body the inlined term reads its callee's
formals through their actual expressions (`σ`) and its wires through the composed placement
(`π`); the source reads the same values from its own formals.  Both sides are the elaborator's own
terms: the term placed by a frozen map and its formals substituted by literal values
(`Circ.place (.gen e) (c.substE (litSub T))`), as the elaborator places a callee body.

`walk_sound` is proved by induction on the inlined side's execution witness (`AtFrom`, which
drops at every node and so bounds a kept call's unfolding, a recursive callee included), then on
the inlining depth (an inlined call has no node on the inlined side), then on the source term; the
source side is built with the `GAt` rules of `GroundSource`.  `mapInline_gAt` reads it at the top,
with no formals and the identity placement.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.MapInline

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpecPPM.SourceExecution (At)
open FormalRV.Contract.CircIR (eval_subst eval_subst_pred)

variable (gs : GadgetEnv) (ae : ArrEnv) (dim : Nat)

/-! ## The two contexts of the walk -/

/-- A predicate mentions a variable. -/
def pmentions (x : String) : GPred → Bool
  | .testBit c n => mentions x c || mentions x n
  | .isZero e | .nonzero e => mentions x e

/-- A variable is free in a term (a call's map binds `#i`). -/
def freeIn (x : String) : Circ → Bool
  | .skip => false
  | .X q | .H q => mentions x q
  | .CX a b | .Rz a b | .measure a b => mentions x a || mentions x b
  | .CCX a b c => mentions x a || mentions x b || mentions x c
  | .cif c b | .ctrl c b | .embed c b => mentions x c || freeIn x b
  | .ite p a b => pmentions x p || freeIn x a || freeIn x b
  | .seq a b => freeIn x a || freeIn x b
  | .prim _ args => args.any (mentions x)
  | .call _ args m => args.any (mentions x) ||
      (match m with
       | .gen e => x != idxVar && mentions x e
       | .table es => es.any (mentions x))
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      mentions x lo || mentions x hi || (x != v && freeIn x b)
  | .forRangeDown v hi b => mentions x hi || (x != v && freeIn x b)
  | .cifPar v n c q b => mentions x n || (x != v && (mentions x c || pmentions x q || freeIn x b))

/-- The formals' actual expressions, read in the inlined context. -/
def sigVals (σ : List (String × GExpr)) (Fi D : VarEnv) : VarEnv :=
  σ.map (fun p => (p.1, p.2.eval (Fi ++ D) ae))

/-- A wire through the symbolic placement, read in the inlined context. -/
def pEval (π : Option GExpr) (Fi D : VarEnv) (w : Nat) : Nat :=
  match π with
  | none => w
  | some m => m.eval ((idxVar, w) :: (Fi ++ D)) ae

/-- Every formal name of the library. -/
def formals (gs : GadgetEnv) : List String := gs.flatMap (·.params)

/-- ★ **The relation between the source's context and the inlined term's**: the source reads
every free variable as the inlined term reads it through its actual expressions, its wire map is
the inlined one after the symbolic placement, the inlined formals are formal names, and no actual
expression mentions `#i`. -/
structure Rel (σ : List (String × GExpr)) (π : Option GExpr) (Fi Fo D : VarEnv)
    (Wi Wo : Nat → Nat) (c : Circ) : Prop where
  look : ∀ x, freeIn x c = true → FormalRV.Symbolic.ScalarEnv.get (Fo ++ D) x =
    FormalRV.Symbolic.ScalarEnv.get (sigVals ae σ Fi D ++ (Fi ++ D)) x
  wire : ∀ w, Wo w = Wi (pEval ae π Fi D w)
  forms : ∀ p ∈ Fi, p.1 ∈ formals gs
  sig : ∀ p ∈ σ, mentions idxVar p.2 = false

/-- An expression of the term reads alike. -/
theorem Rel.eval {σ : List (String × GExpr)} {π : Option GExpr} {Fi Fo D : VarEnv}
    {Wi Wo : Nat → Nat} {c : Circ} (R : Rel gs ae σ π Fi Fo D Wi Wo c) (e : GExpr)
    (he : ∀ x, mentions x e = true → freeIn x c = true) :
    (e.subst σ).eval (Fi ++ D) ae = e.eval (Fo ++ D) ae := by
  rw [eval_subst]
  exact (eval_congr_mentions ae _ _ e (fun x hx ↦ (R.look x (he x hx)).symm))

theorem Rel.pred {σ : List (String × GExpr)} {π : Option GExpr} {Fi Fo D : VarEnv}
    {Wi Wo : Nat → Nat} {c : Circ} (R : Rel gs ae σ π Fi Fo D Wi Wo c) (p : GPred)
    (hp : ∀ x, pmentions x p = true → freeIn x c = true) :
    (p.subst σ).eval (Fi ++ D) ae = p.eval (Fo ++ D) ae := by
  rw [eval_subst_pred]
  exact pred_congr_mentions ae _ _ p (fun x hx ↦ (R.look x (hp x (by
    cases p <;> simpa [pmentions] using hx))).symm)

/-- A wire of the term lands alike. -/
theorem Rel.wireAt {σ : List (String × GExpr)} {π : Option GExpr} {Fi Fo D : VarEnv}
    {Wi Wo : Nat → Nat} {c : Circ} (R : Rel gs ae σ π Fi Fo D Wi Wo c) (q : GExpr)
    (hq : ∀ x, mentions x q = true → freeIn x c = true) :
    Wi ((placeW π (q.subst σ)).eval (Fi ++ D) ae) = Wo (q.eval (Fo ++ D) ae) := by
  rw [R.wire, ← Rel.eval gs ae R q hq]
  cases π with
  | none => rfl
  | some m =>
      simp only [placeW, pEval]
      rw [eval_subst]
      rfl

theorem find_filter_ne (A : VarEnv) {v x : String} (hx : x ≠ v) :
    (A.filter (fun p => p.1 != v)).find? (fun p => p.1 == x) = A.find? (fun p => p.1 == x) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
      obtain ⟨k, n⟩ := a
      by_cases ha : k = v
      · subst ha
        have h1 : ((k, n) :: A).filter (fun p => p.1 != k) = A.filter (fun p => p.1 != k) := by
          simp
        have h2 : (k == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hx)
        rw [h1, ih, List.find?_cons]
        simp only [h2]
      · have h1 : ((k, n) :: A).filter (fun p => p.1 != v) =
            (k, n) :: A.filter (fun p => p.1 != v) := by
          simp [ha]
        rw [h1, List.find?_cons, List.find?_cons, ih]

theorem get_filter_cons_ne (A B : VarEnv) {v x : String} (hx : x ≠ v) (j : Nat) :
    FormalRV.Symbolic.ScalarEnv.get (A.filter (fun p => p.1 != v) ++ (v, j) :: B) x =
      FormalRV.Symbolic.ScalarEnv.get (A ++ B) x := by
  simp only [FormalRV.Symbolic.ScalarEnv.get_varEnv, List.find?_append, find_filter_ne A hx,
    List.find?_cons]
  have hne : (v == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hx)
  simp only [hne]

theorem get_filter_cons_self (A B : VarEnv) (v : String) (j : Nat) :
    FormalRV.Symbolic.ScalarEnv.get (A.filter (fun p => p.1 != v) ++ (v, j) :: B) v = j := by
  have hn : (A.filter (fun p => p.1 != v)).find? (fun p => p.1 == v) = none :=
    List.find?_eq_none.mpr (fun a ha ↦ by
      have := (List.mem_filter.mp ha).2
      simp only [bne_iff_ne, ne_eq] at this
      simpa using this)
  simp [FormalRV.Symbolic.ScalarEnv.get_varEnv, List.find?_append, hn]

theorem bindV_some {v : String} {σ σ' : List (String × GExpr)} {π : Option GExpr}
    (h : bindV v σ π = some σ') :
    σ' = σ.filter (fun q => q.1 != v) ∧ (∀ p ∈ σ', mentions v p.2 = false) ∧
      (∀ m, π = some m → mentions v m = false) := by
  cases π with
  | none =>
      simp only [bindV, Bool.or_false] at h
      split_ifs at h with hc
      injection h with h'
      subst h'
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hc
      exact ⟨rfl, fun p hp ↦ hc p hp, fun m hm ↦ by cases hm⟩
  | some m0 =>
      simp only [bindV] at h
      split_ifs at h with hc
      injection h with h'
      subst h'
      simp only [Bool.or_eq_true, not_or, List.any_eq_true, not_exists, not_and,
        Bool.not_eq_true] at hc
      refine ⟨rfl, fun p hp ↦ hc.1 p hp, fun m hm ↦ ?_⟩
      cases hm; exact hc.2

theorem get_cons (k : String) (n : Nat) (E : VarEnv) (x : String) :
    FormalRV.Symbolic.ScalarEnv.get ((k, n) :: E) x =
      if k = x then n else FormalRV.Symbolic.ScalarEnv.get E x := by
  by_cases h : k = x
  · subst h; simp
  · simp [h]

/-- ★ **The relation under a binder `v`**: both sides bind `v` in the dynamic environment and drop
the formals it shadows. -/
theorem Rel.bind {v : String} {σ σ' : List (String × GExpr)} {π : Option GExpr}
    {Fi Fo D : VarEnv} {Wi Wo : Nat → Nat} {c b : Circ} (R : Rel gs ae σ π Fi Fo D Wi Wo c)
    (hb : bindV v σ π = some σ') (hfree : ∀ x, freeIn x b = true → x ≠ v → freeIn x c = true)
    (j : Nat) :
    Rel gs ae σ' π (Fi.filter (fun p => p.1 != v)) (Fo.filter (fun p => p.1 != v)) ((v, j) :: D)
      Wi Wo b := by
  obtain ⟨rfl, hσ, hπ⟩ := bindV_some hb
  -- the inlined environment agrees off `v`
  have hagree : ∀ x, x ≠ v → FormalRV.Symbolic.ScalarEnv.get
      (Fi.filter (fun p => p.1 != v) ++ (v, j) :: D) x =
      FormalRV.Symbolic.ScalarEnv.get (Fi ++ D) x := fun x hx ↦ get_filter_cons_ne Fi D hx j
  have hsv : sigVals ae (σ.filter (fun q => q.1 != v)) (Fi.filter (fun p => p.1 != v))
      ((v, j) :: D) = (sigVals ae σ Fi D).filter (fun p => p.1 != v) := by
    simp only [sigVals, List.filter_map]
    rw [List.map_congr_left (fun p hp ↦ by
      have hpm : mentions v p.2 = false := hσ p hp
      show (p.1, p.2.eval (Fi.filter (fun p => p.1 != v) ++ (v, j) :: D) ae) =
        (p.1, p.2.eval (Fi ++ D) ae)
      rw [eval_congr_mentions ae _ _ p.2 (fun x hx ↦ hagree x (by rintro rfl; simp [hpm] at hx))])]
    rfl
  refine ⟨fun x hx ↦ ?_, fun w ↦ ?_, fun p hp ↦ R.forms p (List.mem_of_mem_filter hp),
    fun p hp ↦ R.sig p (List.mem_of_mem_filter hp)⟩
  · rw [hsv, ← List.append_assoc, ← List.filter_append]
    by_cases hxv : x = v
    · subst hxv
      rw [get_filter_cons_self, get_filter_cons_self]
    · rw [get_filter_cons_ne _ _ hxv, get_filter_cons_ne _ _ hxv, List.append_assoc]
      exact R.look x (hfree x hx hxv)
  · rw [R.wire]
    congr 1
    cases π with
    | none => rfl
    | some m =>
        simp only [pEval]
        apply eval_congr_mentions
        intro x hx
        have hxv : x ≠ v := by rintro rfl; simp [hπ m rfl] at hx
        rw [get_cons, get_cons, hagree x hxv]

/-- The relation at a subterm. -/
theorem Rel.sub {σ : List (String × GExpr)} {π : Option GExpr} {Fi Fo D : VarEnv}
    {Wi Wo : Nat → Nat} {c b : Circ} (R : Rel gs ae σ π Fi Fo D Wi Wo c)
    (h : ∀ x, freeIn x b = true → freeIn x c = true) : Rel gs ae σ π Fi Fo D Wi Wo b :=
  ⟨fun x hx ↦ R.look x (h x hx), R.wire, R.forms, R.sig⟩

theorem mentions_subst (y : String) (σ : List (String × GExpr)) : ∀ (e : GExpr),
    mentions y (e.subst σ) = true → mentions y e = true ∨ ∃ p ∈ σ, mentions y p.2 = true := by
  intro e
  induction e with
  | var s =>
      intro h
      simp only [FormalRV.Symbolic.NExpr.subst] at h
      split at h
      · rename_i p hp
        exact Or.inr ⟨p, List.mem_of_find?_eq_some hp, h⟩
      · exact Or.inl h
  | lit n => intro h; simp [FormalRV.Symbolic.NExpr.subst, mentions] at h
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | pow a b iha ihb
  | mod a b iha ihb =>
      intro h
      simp only [FormalRV.Symbolic.NExpr.subst, mentions, Bool.or_eq_true] at h
      rcases h with h | h
      · rcases iha h with h' | h'
        · exact Or.inl (by simp [mentions, h'])
        · exact Or.inr h'
      · rcases ihb h with h' | h'
        · exact Or.inl (by simp [mentions, h'])
        · exact Or.inr h'
  | idx n i ih =>
      intro h
      simp only [FormalRV.Symbolic.NExpr.subst, mentions] at h
      rcases ih h with h' | h'
      · exact Or.inl (by simp [mentions, h'])
      · exact Or.inr h'
  | ifLt a b c d iha ihb ihc ihd =>
      intro h
      simp only [FormalRV.Symbolic.NExpr.subst, mentions, Bool.or_eq_true] at h
      rcases h with ((h | h) | h) | h
      · rcases iha h with h' | h'
        · exact Or.inl (by simp [mentions, h'])
        · exact Or.inr h'
      · rcases ihb h with h' | h'
        · exact Or.inl (by simp [mentions, h'])
        · exact Or.inr h'
      · rcases ihc h with h' | h'
        · exact Or.inl (by simp [mentions, h'])
        · exact Or.inr h'
      · rcases ihd h with h' | h'
        · exact Or.inl (by simp [mentions, h'])
        · exact Or.inr h'
  | tableMax n b ih =>
      intro h
      simp only [FormalRV.Symbolic.NExpr.subst, mentions] at h
      rcases ih h with h' | h'
      · exact Or.inl (by simp [mentions, h'])
      · exact Or.inr h'
  | recBand a b c iha ihb ihc =>
      intro h
      simp only [FormalRV.Symbolic.NExpr.subst, mentions, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · rcases iha h with h' | h'
        · exact Or.inl (by simp [mentions, h'])
        · exact Or.inr h'
      · rcases ihb h with h' | h'
        · exact Or.inl (by simp [mentions, h'])
        · exact Or.inr h'
      · rcases ihc h with h' | h'
        · exact Or.inl (by simp [mentions, h'])
        · exact Or.inr h'

/-- A call's map reads alike in the two contexts. -/
theorem Rel.mapEval {σ : List (String × GExpr)} {π : Option GExpr} {Fi Fo D : VarEnv}
    {Wi Wo : Nat → Nat} {c : Circ} (R : Rel gs ae σ π Fi Fo D Wi Wo c) (x : GExpr)
    (hx : ∀ y, mentions y x = true → y ≠ idxVar → freeIn y c = true) (w : Nat) :
    (x.subst (σ.filter (fun q => q.1 != idxVar))).eval ((idxVar, w) :: (Fi ++ D)) ae =
      x.eval ((idxVar, w) :: (Fo ++ D)) ae := by
  rw [eval_subst]
  apply eval_congr_mentions
  intro y hy
  have hsv : (σ.filter (fun q => q.1 != idxVar)).map
      (fun p => (p.1, p.2.eval ((idxVar, w) :: (Fi ++ D)) ae)) =
      (sigVals ae σ Fi D).filter (fun q => q.1 != idxVar) := by
    simp only [sigVals, List.filter_map]
    refine List.map_congr_left (fun p hp ↦ ?_)
    have hpm : mentions idxVar p.2 = false := R.sig p (List.mem_of_mem_filter hp)
    show (p.1, p.2.eval ((idxVar, w) :: (Fi ++ D)) ae) = (p.1, p.2.eval (Fi ++ D) ae)
    congr 1
    apply eval_congr_mentions
    intro z hz
    have hz' : z ≠ idxVar := by rintro rfl; simp [hpm] at hz
    rw [get_cons, if_neg (Ne.symm hz')]
  rw [hsv]
  by_cases hyi : y = idxVar
  · subst hyi
    rw [get_filter_cons_self, get_cons, if_pos rfl]
  · rw [get_filter_cons_ne _ _ hyi, get_cons, if_neg (Ne.symm hyi)]
    exact (R.look y (hx y hy hyi)).symm

theorem sigVals_zip (params : List String) (actuals : List GExpr) (Fi D : VarEnv) :
    sigVals ae (params.zip actuals) Fi D = params.zip (actuals.map (fun a => a.eval (Fi ++ D) ae)) := by
  induction params generalizing actuals with
  | nil => rfl
  | cons p ps ih =>
      cases actuals with
      | nil => rfl
      | cons a as =>
          show (p, a.eval (Fi ++ D) ae) :: sigVals ae (ps.zip as) Fi D = _
          rw [ih as]; rfl

theorem get_append_of_not_key (A B : VarEnv) (y : String) (hy : ∀ p ∈ A, p.1 ≠ y) :
    FormalRV.Symbolic.ScalarEnv.get (A ++ B) y = FormalRV.Symbolic.ScalarEnv.get B y := by
  have hn : A.find? (fun p => p.1 == y) = none :=
    List.find?_eq_none.mpr (fun p hp ↦ by simpa using hy p hp)
  simp [FormalRV.Symbolic.ScalarEnv.get_varEnv, List.find?_append, hn]

theorem get_append_of_key (A B C : VarEnv) (y : String) (hy : ∃ p ∈ A, p.1 = y) :
    FormalRV.Symbolic.ScalarEnv.get (A ++ B) y = FormalRV.Symbolic.ScalarEnv.get (A ++ C) y := by
  obtain ⟨p, hp, rfl⟩ := hy
  have hs : (A.find? (fun q => q.1 == p.1)).isSome = true :=
    List.find?_isSome.mpr ⟨p, hp, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  simp [FormalRV.Symbolic.ScalarEnv.get_varEnv, List.find?_append, hq]

theorem zip_keys {params : List String} {vals : List Nat} (hl : params.length = vals.length)
    (y : String) : (∃ p ∈ params.zip vals, p.1 = y) ↔ y ∈ params := by
  constructor
  · rintro ⟨p, hp, rfl⟩; exact (List.of_mem_zip hp).1
  · intro hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact ⟨(params[i], vals[i]'(by omega)), List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_zip]; omega, by simp⟩, rfl⟩

/-- `gs'` is `gs` with every body walked at depth `K`. -/
def InlinedLib (gs gs' : GadgetEnv) (K : Nat) : Prop :=
  ∀ g d', gs'.find g = some d' → ∃ d, gs.find g = some d ∧ d'.params = d.params ∧
    walk gs K [g] [] none d.body = some d'.body

/-- A gadget's implicit reads are no formal's name. -/
def AmbientOK (gs : GadgetEnv) : Prop :=
  ∀ d ∈ gs, ∀ y, freeIn y d.body = true → y ∉ d.params → y ∉ formals gs

/-- `#i` occurs only inside call maps, and no binder is named `#i`. -/
def idxFree : Circ → Bool
  | .skip => true
  | .X q | .H q => !mentions idxVar q
  | .CX a b | .Rz a b | .measure a b => !mentions idxVar a && !mentions idxVar b
  | .CCX a b c => !mentions idxVar a && !mentions idxVar b && !mentions idxVar c
  | .cif c b | .ctrl c b | .embed c b => !mentions idxVar c && idxFree b
  | .ite p a b => !pmentions idxVar p && idxFree a && idxFree b
  | .seq a b => idxFree a && idxFree b
  | .prim _ args | .call _ args _ => args.all (fun a => !mentions idxVar a)
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      v != idxVar && !mentions idxVar lo && !mentions idxVar hi && idxFree b
  | .forRangeDown v hi b => v != idxVar && !mentions idxVar hi && idxFree b
  | .cifPar v n c q b =>
      v != idxVar && !mentions idxVar n && !mentions idxVar c && !pmentions idxVar q && idxFree b

/-- `#i` occurs only inside call maps, in every body. -/
def IdxOK (gs : GadgetEnv) : Prop := ∀ d ∈ gs, idxFree d.body = true

/-- The walk keeps the covered shapes, and adds no `embed`. -/
theorem walk_shape (hlib : LibOK gs) : ∀ (k : Nat) (st : List String) (σ : List (String × GExpr))
    (π : Option GExpr) (c c' : Circ), walk gs k st σ π c = some c' → shapeB c = true →
      noEmbed c = true → shapeB c' = true ∧ noEmbed c' = true := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ hw; simp [walk] at hw
  | succ k ihk =>
  intro st σ π c
  induction c generalizing σ π with
  | skip => intro c' hw _ _; simp only [walk, walkC, Option.some.injEq] at hw; subst hw; simp [shapeB, noEmbed]
  | X q => intro c' hw _ _; simp only [walk, walkC, Option.some.injEq] at hw; subst hw; simp [shapeB, noEmbed]
  | H q => intro c' hw _ _; simp only [walk, walkC, Option.some.injEq] at hw; subst hw; simp [shapeB, noEmbed]
  | CX a b => intro c' hw _ _; simp only [walk, walkC, Option.some.injEq] at hw; subst hw; simp [shapeB, noEmbed]
  | CCX a b d => intro c' hw _ _; simp only [walk, walkC, Option.some.injEq] at hw; subst hw; simp [shapeB, noEmbed]
  | Rz q t => intro c' hw _ _; simp only [walk, walkC, Option.some.injEq] at hw; subst hw; simp [shapeB, noEmbed]
  | measure q r => intro c' hw _ _; simp only [walk, walkC, Option.some.injEq] at hw; subst hw; simp [shapeB, noEmbed]
  | prim nm args => intro c' _ hs; simp [shapeB] at hs
  | ctrl q b ih =>
      intro c' hw hs _
      cases b with
      | Rz t u =>
          simp only [walk, walkC, Option.map_some, Option.some.injEq] at hw; subst hw
          simp [shapeB, noEmbed]
      | _ => simp [shapeB] at hs
  | embed o b ih => intro c' _ _ hn; simp [noEmbed] at hn
  | cif r b ih =>
      intro c' hw hs hn
      simp only [walk, walkC] at hw
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
      exact ih σ π b' hb' hs hn
  | cifPar v kk r q b ih =>
      intro c' hw hs hn
      simp only [walk, walkC] at hw
      split at hw
      · obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
        exact ih _ π b' hb' hs hn
      · exact absurd hw (by simp)
  | forRange v lo hi b ih =>
      intro c' hw hs hn
      simp only [walk, walkC] at hw
      split at hw
      · obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
        exact ih _ π b' hb' hs hn
      · exact absurd hw (by simp)
  | forRangeH v lo hi b ih =>
      intro c' hw hs hn
      simp only [walk, walkC] at hw
      split at hw
      · obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
        exact ih _ π b' hb' hs hn
      · exact absurd hw (by simp)
  | forRangeDown v hi b ih =>
      intro c' hw hs hn
      simp only [walk, walkC] at hw
      split at hw
      · obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
        exact ih _ π b' hb' hs hn
      · exact absurd hw (by simp)
  | seq a b iha ihb =>
      intro c' hw hs hn
      simp only [shapeB, noEmbed, Bool.and_eq_true] at hs hn
      simp only [walk, walkC] at hw
      split at hw
      · rename_i a' b' ha' hb'
        cases hw
        obtain ⟨h1, h2⟩ := iha σ π a' ha' hs.1 hn.1
        obtain ⟨h3, h4⟩ := ihb σ π b' hb' hs.2 hn.2
        simp [shapeB, noEmbed, h1, h2, h3, h4]
      · exact absurd hw (by simp)
  | ite p a b iha ihb =>
      intro c' hw hs hn
      simp only [shapeB, noEmbed, Bool.and_eq_true] at hs hn
      simp only [walk, walkC] at hw
      split at hw
      · rename_i a' b' ha' hb'
        cases hw
        obtain ⟨h1, h2⟩ := iha σ π a' ha' hs.1 hn.1
        obtain ⟨h3, h4⟩ := ihb σ π b' hb' hs.2 hn.2
        simp [shapeB, noEmbed, h1, h2, h3, h4]
      · exact absurd hw (by simp)
  | call g args m =>
      intro c' hw hs _
      have hrev : isRev g = false := by
        simp only [shapeB, Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.1
      simp only [walk, walkC] at hw
      split at hw
      · exact absurd hw (by simp)
      · split at hw
        · cases hw; simp [shapeB, noEmbed, hrev]
        · split at hw
          · exact absurd hw (by simp)
          · split at hw
            · exact absurd hw (by simp)
            · rename_i d hd
              split at hw
              · exact absurd hw (by simp)
              · have hdm : d ∈ gs := List.mem_of_find?_eq_some hd
                exact ihk _ _ _ d.body c' hw (List.all_eq_true.mp hlib.shape d hdm) (hlib.embed d hdm)

/-- The walked library, gadget by gadget. -/
theorem walkGadgets_spec (K : Nat) : ∀ (L L' : List GadgetDef), walkGadgets gs K L = some L' →
    List.Forall₂ (fun d d' => d'.name = d.name ∧ d'.params = d.params ∧
      walk gs K [d.name] [] none d.body = some d'.body) L L'
  | [], L', h => by simp [walkGadgets] at h; subst h; exact List.Forall₂.nil
  | d :: ds, L', h => by
      simp only [walkGadgets] at h
      split at h
      · rename_i b ds' hb hds
        cases h
        exact List.Forall₂.cons ⟨rfl, rfl, hb⟩ (walkGadgets_spec K ds ds' hds)
      · exact absurd h (by simp)

theorem find_of_forall₂ {P : GadgetDef → GadgetDef → Prop} : ∀ {L L' : List GadgetDef},
    List.Forall₂ (fun d d' => d'.name = d.name ∧ P d d') L L' → ∀ (g : String) (d' : GadgetDef),
      GadgetEnv.find L' g = some d' → ∃ d, GadgetEnv.find L g = some d ∧ P d d'
  | [], [], .nil, g, d', hd' => by simp [GadgetEnv.find] at hd'
  | a :: L, b :: L', .cons hab hrest, g, d', hd' => by
      simp only [GadgetEnv.find, List.find?_cons] at hd' ⊢
      rw [hab.1] at hd'
      by_cases hg : (a.name == g) = true
      · simp only [hg] at hd' ⊢
        cases hd'
        exact ⟨a, rfl, hab.2⟩
      · have hg' : (a.name == g) = false := by simpa using hg
        simp only [hg'] at hd' ⊢
        exact find_of_forall₂ hrest g d' hd'

theorem mem_of_forall₂ {P : GadgetDef → GadgetDef → Prop} : ∀ {L L' : List GadgetDef},
    List.Forall₂ P L L' → ∀ d' ∈ L', ∃ d ∈ L, P d d'
  | [], [], .nil, d', hd' => by simp at hd'
  | a :: L, b :: L', .cons hab hrest, d', hd' => by
      rcases List.mem_cons.mp hd' with rfl | hd'
      · exact ⟨a, List.mem_cons_self, hab⟩
      · obtain ⟨d, hd, hP⟩ := mem_of_forall₂ hrest d' hd'
        exact ⟨d, List.mem_cons_of_mem _ hd, hP⟩

/-! ## Reading alike in the two contexts -/

/-- A wire of the term, placed and substituted on each side, lands alike. -/
theorem wire_rel {σ : List (String × GExpr)} {π : Option GExpr} {Ti To D : VarEnv} {ei eo : GExpr}
    {c : Circ} (hei : Frozen ae (some ei)) (heo : Frozen ae (some eo))
    (R : Rel gs ae σ π Ti To D (wOf ae (some ei)) (wOf ae (some eo)) c) (q : GExpr)
    (hq : ∀ x, mentions x q = true → freeIn x c = true) :
    (ei.subst [(idxVar, (placeW π (q.subst σ)).subst (litSub Ti))]).eval D ae =
      (eo.subst [(idxVar, q.subst (litSub To))]).eval D ae := by
  rw [show (ei.subst [(idxVar, (placeW π (q.subst σ)).subst (litSub Ti))]).eval D ae =
      wOf ae (some ei) ((placeW π (q.subst σ)).eval (Ti ++ D) ae) from placeE_eval ae hei Ti D _,
    show (eo.subst [(idxVar, q.subst (litSub To))]).eval D ae =
      wOf ae (some eo) (q.eval (To ++ D) ae) from placeE_eval ae heo To D q]
  exact Rel.wireAt gs ae R q hq

/-- An index that is not a wire reads alike. -/
theorem expr_rel {σ : List (String × GExpr)} {π : Option GExpr} {Ti To D : VarEnv}
    {Wi Wo : Nat → Nat} {c : Circ} (R : Rel gs ae σ π Ti To D Wi Wo c) (e : GExpr)
    (he : ∀ x, mentions x e = true → freeIn x c = true) :
    ((e.subst σ).subst (litSub Ti)).eval D ae = (e.subst (litSub To)).eval D ae := by
  rw [litSub_eval, litSub_eval]
  exact Rel.eval gs ae R e he

theorem pred_rel {σ : List (String × GExpr)} {π : Option GExpr} {Ti To D : VarEnv}
    {Wi Wo : Nat → Nat} {c : Circ} (R : Rel gs ae σ π Ti To D Wi Wo c) (p : GPred)
    (hp : ∀ x, pmentions x p = true → freeIn x c = true) :
    ((p.subst σ).subst (litSub Ti)).eval D ae = (p.subst (litSub To)).eval D ae := by
  rw [litSub_pred, litSub_pred]
  exact Rel.pred gs ae R p hp

/-! ## The walk keeps what the source executes to -/

set_option maxHeartbeats 8000000 in
/-- ★★ **The walk keeps what the source executes to**: when the inlined term, placed and
substituted as the elaborator would (`ei`, `Ti`), executes from fuel `f` on in the inlined library,
the source term, placed and substituted in the related context (`eo`, `To`), executes to the same
command in the source library. -/
theorem walk_sound {gs' : GadgetEnv} {K : Nat} (hI : InlinedLib gs gs' K) (hlib : LibOK gs)
    (hamb : AmbientOK gs) (hidx : IdxOK gs) :
    ∀ (f k : Nat) (st : List String) (σ : List (String × GExpr)) (π : Option GExpr) (c c' : Circ),
      walk gs k st σ π c = some c' → shapeB c = true → noEmbed c = true → idxFree c = true →
      ∀ (Ti To D : VarEnv) (ei eo : GExpr) (off : Nat) (C : BaseCom dim) (ui : Circ),
        Frozen ae (some ei) → Frozen ae (some eo) → keysOK Ti → keysOK To →
        Rel gs ae σ π Ti To D (wOf ae (some ei)) (wOf ae (some eo)) c →
        Circ.place (.gen ei) (c'.substE (litSub Ti)) = some ui →
        AtFrom gs' ae dim f D off ui C →
        ∃ uo, Circ.place (.gen eo) (c.substE (litSub To)) = some uo ∧ GAt gs ae dim D off uo C := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f IHf =>
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IHk =>
  intro st σ π c c' hw hs hn hidc Ti To D ei eo off C ui hei heo hTi hTo R hti hX
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    cases k with
    | zero => simp [walk] at hw
    | succ k' => exact ⟨k', rfl⟩
  change walkC gs (walk gs k') st σ π c = some c' at hw
  induction c generalizing st σ π c' Ti To D ei eo off C ui with
  | skip =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      simp only [Circ.substE, Circ.place, Option.some.injEq] at hti; subst hti
      have hC := atFrom_skip (hX.mono (Nat.le_succ f))
      subst hC
      exact ⟨.skip, rfl, GAt.skip D off⟩
  | X q =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      simp only [Circ.substE, Circ.place, MapExpr.apply, Option.map_some, Option.some.injEq] at hti
      subst hti
      refine ⟨_, by simp only [Circ.substE, Circ.place, MapExpr.apply, Option.map_some]; rfl,
        gAt_leaf (by rfl) ?_⟩
      have h := atFrom_leaf (by rfl) hX
      simp only [elabAt, Circ.instantiate] at h ⊢
      rwa [wire_rel gs ae hei heo R q (fun x hx ↦ by simp [freeIn, hx])] at h
  | H q =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      simp only [Circ.substE, Circ.place, MapExpr.apply, Option.map_some, Option.some.injEq] at hti
      subst hti
      refine ⟨_, by simp only [Circ.substE, Circ.place, MapExpr.apply, Option.map_some]; rfl,
        gAt_leaf (by rfl) ?_⟩
      have h := atFrom_leaf (by rfl) hX
      simp only [elabAt, Circ.instantiate] at h ⊢
      rwa [wire_rel gs ae hei heo R q (fun x hx ↦ by simp [freeIn, hx])] at h
  | CX a b =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      simp only [Circ.substE, Circ.place, MapExpr.apply, Option.some.injEq] at hti
      subst hti
      refine ⟨_, by simp only [Circ.substE, Circ.place, MapExpr.apply]; rfl,
        gAt_leaf (by rfl) ?_⟩
      have h := atFrom_leaf (by rfl) hX
      simp only [elabAt, Circ.instantiate] at h ⊢
      rwa [wire_rel gs ae hei heo R a (fun x hx ↦ by simp [freeIn, hx]),
        wire_rel gs ae hei heo R b (fun x hx ↦ by simp [freeIn, hx])] at h
  | CCX a b d =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      simp only [Circ.substE, Circ.place, MapExpr.apply, Option.some.injEq] at hti
      subst hti
      refine ⟨_, by simp only [Circ.substE, Circ.place, MapExpr.apply]; rfl,
        gAt_leaf (by rfl) ?_⟩
      have h := atFrom_leaf (by rfl) hX
      simp only [elabAt, Circ.instantiate] at h ⊢
      rwa [wire_rel gs ae hei heo R a (fun x hx ↦ by simp [freeIn, hx]),
        wire_rel gs ae hei heo R b (fun x hx ↦ by simp [freeIn, hx]),
        wire_rel gs ae hei heo R d (fun x hx ↦ by simp [freeIn, hx])] at h
  | Rz q t =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      simp only [Circ.substE, Circ.place, MapExpr.apply, Option.map_some, Option.some.injEq] at hti
      subst hti
      refine ⟨_, by simp only [Circ.substE, Circ.place, MapExpr.apply, Option.map_some]; rfl,
        gAt_leaf (by rfl) ?_⟩
      have h := atFrom_leaf (by rfl) hX
      simp only [elabAt, Circ.instantiate] at h ⊢
      rwa [wire_rel gs ae hei heo R q (fun x hx ↦ by simp [freeIn, hx]),
        expr_rel gs ae R t (fun x hx ↦ by simp [freeIn, hx])] at h
  | measure q r =>
      simp only [walkC, Option.some.injEq] at hw; subst hw
      simp only [Circ.substE, Circ.place, MapExpr.apply, Option.map_some, Option.some.injEq] at hti
      subst hti
      refine ⟨_, by simp only [Circ.substE, Circ.place, MapExpr.apply, Option.map_some]; rfl,
        gAt_leaf (by rfl) ?_⟩
      have h := atFrom_leaf (by rfl) hX
      simp only [elabAt, Circ.instantiate] at h ⊢
      rwa [wire_rel gs ae hei heo R q (fun x hx ↦ by simp [freeIn, hx]),
        expr_rel gs ae R r (fun x hx ↦ by simp [freeIn, hx])] at h
  | prim nm args => simp [shapeB] at hs
  | ctrl q b ih =>
      cases b with
      | Rz t u =>
          simp only [walkC, Option.map_some, Option.some.injEq] at hw; subst hw
          simp only [Circ.substE, Circ.place, MapExpr.apply, Option.map_some,
            Option.some.injEq] at hti
          subst hti
          refine ⟨_, by simp only [Circ.substE, Circ.place, MapExpr.apply, Option.map_some]; rfl,
            gAt_leaf (by rfl) ?_⟩
          have h := atFrom_leaf (by rfl) hX
          simp only [elabAt, Circ.instantiate] at h ⊢
          rwa [wire_rel gs ae hei heo R q (fun x hx ↦ by simp [freeIn, hx]),
            wire_rel gs ae hei heo R t (fun x hx ↦ by simp [freeIn, hx]),
            expr_rel gs ae R u (fun x hx ↦ by simp [freeIn, hx])] at h
      | _ => simp [shapeB] at hs
  | embed o b ih => simp [noEmbed] at hn
  | cif r b ih =>
      simp only [walkC] at hw
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
      simp only [Circ.substE, Circ.place] at hti
      obtain ⟨tb, htb, rfl⟩ := Option.map_eq_some_iff.mp hti
      obtain ⟨B, hB, rfl⟩ := atFrom_cif (hX.mono (Nat.le_succ f))
      obtain ⟨ub, hub, hgB⟩ := ih st σ π b' hs hn
        (by simp only [idxFree, Bool.and_eq_true] at hidc; exact hidc.2) Ti To D ei eo off B tb
        hei heo hTi hTo (Rel.sub gs ae R (fun x hx ↦ by simp [freeIn, hx])) htb hB hb'
      refine ⟨_, by simp only [Circ.substE, Circ.place, hub, Option.map_some]; rfl, ?_⟩
      refine GAt.cif_iff.mpr ⟨B, hgB, ?_⟩
      rw [expr_rel gs ae R r (fun x hx ↦ by simp [freeIn, hx])]
  | seq a b iha ihb =>
      simp only [shapeB, noEmbed, idxFree, Bool.and_eq_true] at hs hn hidc
      simp only [walkC] at hw
      split at hw
      · rename_i a' b' ha' hb'
        cases hw
        simp only [Circ.substE, Circ.place] at hti
        split at hti
        · rename_i ta tb hta htb
          cases hti
          obtain ⟨A, B, hA, hB, rfl⟩ := atFrom_seq (hX.mono (Nat.le_succ f))
          obtain ⟨ua, hua, hgA⟩ := iha st σ π a' hs.1 hn.1 hidc.1 Ti To D ei eo off A ta hei heo
            hTi hTo (Rel.sub gs ae R (fun x hx ↦ by simp [freeIn, hx])) hta hA ha'
          obtain ⟨ub, hub, hgB⟩ := ihb st σ π b' hs.2 hn.2 hidc.2 Ti To D ei eo off B tb hei heo
            hTi hTo (Rel.sub gs ae R (fun x hx ↦ by simp [freeIn, hx])) htb hB hb'
          exact ⟨.seq ua ub, by simp only [Circ.substE, Circ.place, hua, hub], GAt.seq hgA hgB⟩
        · exact absurd hti (by simp)
      · exact absurd hw (by simp)
  | ite p a b iha ihb =>
      simp only [shapeB, noEmbed, idxFree, Bool.and_eq_true] at hs hn hidc
      simp only [walkC] at hw
      split at hw
      · rename_i a' b' ha' hb'
        cases hw
        simp only [Circ.substE, Circ.place] at hti
        split at hti
        · rename_i ta tb hta htb
          cases hti
          have h := atFrom_ite (hX.mono (Nat.le_succ f))
          rw [pred_rel gs ae R p (fun x hx ↦ by simp [freeIn, hx])] at h
          obtain ⟨ua0, hua0⟩ := place_some eo (a.substE (litSub To))
            (by rw [shapeB_substE]; exact hs.1) (by rw [noEmbed_substE]; exact hn.1)
          obtain ⟨ub0, hub0⟩ := place_some eo (b.substE (litSub To))
            (by rw [shapeB_substE]; exact hs.2) (by rw [noEmbed_substE]; exact hn.2)
          refine ⟨.ite (p.subst (litSub To)) ua0 ub0,
            by simp only [Circ.substE, Circ.place, hua0, hub0], GAt.ite_iff.mpr ?_⟩
          by_cases hpv : (p.subst (litSub To)).eval D ae = true
          · rw [if_pos hpv] at h ⊢
            obtain ⟨ua, hua, hgA⟩ := iha st σ π a' hs.1 hn.1 hidc.1.2 Ti To D ei eo off C ta hei
              heo hTi hTo (Rel.sub gs ae R (fun x hx ↦ by simp [freeIn, hx])) hta h ha'
            rw [hua0] at hua
            cases hua
            exact hgA
          · rw [if_neg hpv] at h ⊢
            obtain ⟨ub, hub, hgB⟩ := ihb st σ π b' hs.2 hn.2 hidc.2 Ti To D ei eo off C tb hei
              heo hTi hTo (Rel.sub gs ae R (fun x hx ↦ by simp [freeIn, hx])) htb h hb'
            rw [hub0] at hub
            cases hub
            exact hgB
        · exact absurd hti (by simp)
      · exact absurd hw (by simp)
  | forRange v lo hi b ih =>
      simp only [idxFree, Bool.and_eq_true] at hidc
      simp only [walkC] at hw
      split at hw
      · rename_i σ' hb
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
        simp only [Circ.substE, Circ.place, litSub_filter] at hti
        obtain ⟨tb, htb, rfl⟩ := Option.map_eq_some_iff.mp hti
        obtain ⟨X, hXk, rfl⟩ := atFrom_forRange (hX.mono (Nat.le_succ f))
        obtain ⟨ub, hub⟩ := place_some eo (b.substE (litSub (To.filter (fun p => p.1 != v))))
          (by rw [shapeB_substE]; exact hs) (by rw [noEmbed_substE]; exact hn)
        have hlo := expr_rel gs ae R lo (fun x hx ↦ by simp [freeIn, hx])
        have hhi := expr_rel gs ae R hi (fun x hx ↦ by simp [freeIn, hx])
        refine ⟨.forRange v (lo.subst (litSub To)) (hi.subst (litSub To)) ub,
          by simp only [Circ.substE, Circ.place, litSub_filter, hub, Option.map_some], ?_⟩
        refine GAt.forRange_iff.mpr ⟨X, fun j hj ↦ ?_, by rw [hlo, hhi]⟩
        rw [← hlo, ← hhi] at hj
        rw [← hlo]
        obtain ⟨ub', hub', hg⟩ := ih st σ' π b' hs hn hidc.2 _ _ _ ei eo off (X j) tb hei heo
          (keysOK_filter hTi v) (keysOK_filter hTo v)
          (Rel.bind gs ae R hb (fun x hx hxv ↦ by simp [freeIn, hx, hxv]) _) htb (hXk j hj) hb'
        rw [hub] at hub'
        cases hub'
        exact hg
      · exact absurd hw (by simp)
  | forRangeH v lo hi b ih =>
      simp only [idxFree, Bool.and_eq_true] at hidc
      simp only [walkC] at hw
      split at hw
      · rename_i σ' hb
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
        simp only [Circ.substE, Circ.place, litSub_filter] at hti
        obtain ⟨tb, htb, rfl⟩ := Option.map_eq_some_iff.mp hti
        obtain ⟨X, hXk, rfl⟩ := atFrom_forRangeH (hX.mono (Nat.le_succ f))
        obtain ⟨ub, hub⟩ := place_some eo (b.substE (litSub (To.filter (fun p => p.1 != v))))
          (by rw [shapeB_substE]; exact hs) (by rw [noEmbed_substE]; exact hn)
        have hlo := expr_rel gs ae R lo (fun x hx ↦ by simp [freeIn, hx])
        have hhi := expr_rel gs ae R hi (fun x hx ↦ by simp [freeIn, hx])
        refine ⟨.forRangeH v (lo.subst (litSub To)) (hi.subst (litSub To)) ub,
          by simp only [Circ.substE, Circ.place, litSub_filter, hub, Option.map_some], ?_⟩
        refine GAt.forRangeH_iff.mpr ⟨X, fun j hj ↦ ?_, by rw [hlo, hhi]⟩
        rw [← hlo, ← hhi] at hj
        rw [← hlo]
        obtain ⟨ub', hub', hg⟩ := ih st σ' π b' hs hn hidc.2 _ _ _ ei eo off (X j) tb hei heo
          (keysOK_filter hTi v) (keysOK_filter hTo v)
          (Rel.bind gs ae R hb (fun x hx hxv ↦ by simp [freeIn, hx, hxv]) _) htb (hXk j hj) hb'
        rw [hub] at hub'
        cases hub'
        exact hg
      · exact absurd hw (by simp)
  | forRangeDown v hi b ih =>
      simp only [idxFree, Bool.and_eq_true] at hidc
      simp only [walkC] at hw
      split at hw
      · rename_i σ' hb
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
        simp only [Circ.substE, Circ.place, litSub_filter] at hti
        obtain ⟨tb, htb, rfl⟩ := Option.map_eq_some_iff.mp hti
        obtain ⟨X, hXk, rfl⟩ := atFrom_forRangeDown (hX.mono (Nat.le_succ f))
        obtain ⟨ub, hub⟩ := place_some eo (b.substE (litSub (To.filter (fun p => p.1 != v))))
          (by rw [shapeB_substE]; exact hs) (by rw [noEmbed_substE]; exact hn)
        have hhi := expr_rel gs ae R hi (fun x hx ↦ by simp [freeIn, hx])
        refine ⟨.forRangeDown v (hi.subst (litSub To)) ub,
          by simp only [Circ.substE, Circ.place, litSub_filter, hub, Option.map_some], ?_⟩
        refine GAt.forRangeDown_iff.mpr ⟨X, fun j hj ↦ ?_, by rw [hhi]⟩
        rw [← hhi] at hj
        obtain ⟨ub', hub', hg⟩ := ih st σ' π b' hs hn hidc.2 _ _ _ ei eo off (X j) tb hei heo
          (keysOK_filter hTi v) (keysOK_filter hTo v)
          (Rel.bind gs ae R hb (fun x hx hxv ↦ by simp [freeIn, hx, hxv]) _) htb (hXk j hj) hb'
        rw [hub] at hub'
        cases hub'
        exact hg
      · exact absurd hw (by simp)
  | cifPar v kk r q b ih =>
      simp only [idxFree, Bool.and_eq_true] at hidc
      simp only [walkC] at hw
      split at hw
      · rename_i σ' hb
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hw
        simp only [Circ.substE, Circ.place, litSub_filter] at hti
        obtain ⟨tb, htb, rfl⟩ := Option.map_eq_some_iff.mp hti
        obtain ⟨X, hXj, rfl⟩ := atFrom_forRange (atFrom_cifPar (hX.mono (Nat.le_succ f)))
        obtain ⟨ub, hub⟩ := place_some eo (b.substE (litSub (To.filter (fun p => p.1 != v))))
          (by rw [shapeB_substE]; exact hs) (by rw [noEmbed_substE]; exact hn)
        have hkk := expr_rel gs ae R kk (fun x hx ↦ by simp [freeIn, hx])
        refine ⟨.cifPar v (kk.subst (litSub To)) (r.subst (litSub (To.filter (fun p => p.1 != v))))
          (q.subst (litSub (To.filter (fun p => p.1 != v)))) ub,
          by simp only [Circ.substE, Circ.place, litSub_filter, hub, Option.map_some], ?_⟩
        refine GAt.cifPar_unfold.mpr (GAt.forRange_iff.mpr ⟨X, fun j hj ↦ ?_, by rw [hkk]⟩)
        rw [← hkk] at hj
        have Rj := Rel.bind gs ae R hb (b := Circ.ite q (Circ.cif r b) Circ.skip)
          (fun x hx hxv ↦ by
            simp only [freeIn, Bool.or_eq_true, Bool.or_false] at hx
            simp [freeIn, hxv]
            tauto) ((GExpr.lit 0).eval D ae + j)
        have h2 := atFrom_ite (hXj j hj)
        rw [pred_rel gs ae Rj q (fun x hx ↦ by simp [freeIn, hx])] at h2
        refine GAt.ite_iff.mpr ?_
        by_cases hqv : (q.subst (litSub (To.filter (fun p => p.1 != v)))).eval
            ((v, (GExpr.lit 0).eval D ae + j) :: D) ae = true
        · rw [if_pos hqv] at h2 ⊢
          obtain ⟨B, hB, hXe⟩ := atFrom_cif h2
          obtain ⟨ub', hub', hgB⟩ := ih st σ' π b' hs hn hidc.2 _ _ _ ei eo off B tb hei heo
            (keysOK_filter hTi v) (keysOK_filter hTo v)
            (Rel.sub gs ae Rj (fun x hx ↦ by simp [freeIn, hx])) htb hB hb'
          rw [hub] at hub'
          cases hub'
          refine GAt.cif_iff.mpr ⟨B, hgB, ?_⟩
          rw [hXe, expr_rel gs ae Rj r (fun x hx ↦ by simp [freeIn, hx])]
        · rw [if_neg hqv] at h2 ⊢
          rw [atFrom_skip h2]
          exact GAt.skip _ _
      · exact absurd hw (by simp)
  | call g args m =>
      have hrev : isRev g = false := by
        simp only [shapeB, Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.1
      obtain ⟨x, rfl⟩ : ∃ x, m = .gen x := by
        cases m with
        | gen x => exact ⟨x, rfl⟩
        | table _ => simp [shapeB] at hs
      have hargs : ∀ a ∈ args, ∀ y, mentions y a = true → freeIn y (.call g args (.gen x)) = true :=
        fun a ha y hy ↦ by simp only [freeIn, Bool.or_eq_true, List.any_eq_true]; exact Or.inl ⟨a, ha, hy⟩
      have hmap : ∀ y, mentions y x = true → y ≠ idxVar → freeIn y (.call g args (.gen x)) = true :=
        fun y hy hyi ↦ by simp [freeIn, hy, hyi]
      have hvals : (args.map (fun e => e.subst σ)).map (fun a => a.eval (Ti ++ D) ae) =
          args.map (fun a => a.eval (To ++ D) ae) := by
        rw [List.map_map]
        exact List.map_congr_left (fun a ha ↦ Rel.eval gs ae R a (hargs a ha))
      have hxo : (litSub To).filter (fun p => p.1 != idxVar) = litSub To := by
        rw [litSub_filter, List.filter_eq_self.mpr (fun p hp ↦ by simpa using hTo p hp)]
      have hxi : (litSub Ti).filter (fun p => p.1 != idxVar) = litSub Ti := by
        rw [litSub_filter, List.filter_eq_self.mpr (fun p hp ↦ by simpa using hTi p hp)]
      -- the source call, placed and substituted
      have hplo : Circ.place (.gen eo) ((Circ.call g args (.gen x)).substE (litSub To)) =
          some (.call g (args.map (fun a => a.subst (litSub To)))
            (.gen (eo.subst [(idxVar, x.subst (litSub To))]))) := by
        simp only [Circ.substE, MapExpr.subst, hxo, Circ.place, MapExpr.comp, MapExpr.apply,
          Option.map_some]
      have hvo : (args.map (fun a => a.subst (litSub To))).map (fun a => a.eval D ae) =
          args.map (fun a => a.eval (To ++ D) ae) := by
        rw [List.map_map]
        exact List.map_congr_left (fun a _ ↦ litSub_eval ae To D a)
      -- its wires: the source map read through the outer placement
      have hwire_o : ∀ w, (eo.subst [(idxVar, x.subst (litSub To))]).eval ((idxVar, w) :: D) ae =
          wOf ae (some eo) (x.eval ((idxVar, w) :: (To ++ D)) ae) := fun w ↦ by
        rw [show (eo.subst [(idxVar, x.subst (litSub To))]).eval ((idxVar, w) :: D) ae =
            wOf ae (some eo) (x.eval (To ++ (idxVar, w) :: D) ae)
          from placeE_eval ae heo To _ x, eval_idx_reorder ae hTo D w x]
      -- the source callee's placed body
      have src : ∀ d, gs.find g = some d →
          ∃ e_o bo, Frozen ae (some e_o) ∧
            (∀ w, wOf ae (some e_o) w = wOf ae (some eo) (x.eval ((idxVar, w) :: (To ++ D)) ae)) ∧
            Circ.place (.gen e_o) (d.body.substE (litSub (d.params.zip
              (args.map (fun a => a.eval (To ++ D) ae))))) = some bo ∧
            (GAt gs ae dim D off (.call g (args.map (fun a => a.subst (litSub To)))
              (.gen (eo.subst [(idxVar, x.subst (litSub To))]))) C ↔ GAt gs ae dim D off bo C) := by
        intro d hd
        have hdm : d ∈ gs := List.mem_of_find?_eq_some hd
        have hds : shapeB d.body = true := List.all_eq_true.mp hlib.shape d hdm
        have hdn : noEmbed d.body = true := hlib.embed d hdm
        obtain ⟨bo, hbo⟩ := callBody_some ae (env := D) (args := args.map (fun a => a.subst (litSub To)))
          (y := eo.subst [(idxVar, x.subst (litSub To))]) hds hdn
        obtain ⟨e_o, hfo, hwo, hpo⟩ := callBody_frozen ae hds hdn hbo
        rw [hvo] at hpo
        exact ⟨e_o, bo, hfo, fun w ↦ by rw [hwo, hwire_o], hpo, gAt_call hd hrev hbo⟩
      simp only [walkC] at hw
      split at hw
      · -- the call is kept: its callee is the inlined library's walked body
        rename_i hkeep
        have hπ : π = none := by
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hkeep; exact hkeep.1
        cases hw
        simp only [Circ.substE, MapExpr.subst, hxi, Circ.place, MapExpr.comp, MapExpr.apply,
          Option.map_some, Option.some.injEq] at hti
        subst hti
        cases f with
        | zero => exact (atFrom_call_zero hX).elim
        | succ f' =>
          cases hd' : gs'.find g with
          | none => exact (atFrom_call_none hd' hrev hX).elim
          | some d' =>
            obtain ⟨d, hd, hpar, hwd⟩ := hI g d' hd'
            have hdm : d ∈ gs := List.mem_of_find?_eq_some hd
            have hds : shapeB d.body = true := List.all_eq_true.mp hlib.shape d hdm
            have hdn : noEmbed d.body = true := hlib.embed d hdm
            obtain ⟨hds', hdn'⟩ := walk_shape gs hlib _ _ _ _ _ _ hwd hds hdn
            obtain ⟨bi, hbi⟩ := callBody_some ae (env := D) (d := d')
              (args := (args.map (fun e => e.subst σ)).map (fun a => a.subst (litSub Ti)))
              (y := ei.subst [(idxVar, (x.subst (σ.filter (fun q => q.1 != idxVar))).subst (litSub Ti))])
              hds' hdn'
            obtain ⟨e_i, hfi, hwi, hpi⟩ := callBody_frozen ae hds' hdn' hbi
            have hvi : ((args.map (fun e => e.subst σ)).map (fun a => a.subst (litSub Ti))).map
                (fun a => a.eval D ae) = args.map (fun a => a.eval (To ++ D) ae) := by
              rw [← hvals, List.map_map]
              exact List.map_congr_left (fun a _ ↦ litSub_eval ae Ti D a)
            rw [hvi, hpar] at hpi
            obtain ⟨e_o, bo, hfo, hwo, hpo, hgo⟩ := src d hd
            have R' : Rel gs ae [] none (d.params.zip (args.map (fun a => a.eval (To ++ D) ae)))
                (d.params.zip (args.map (fun a => a.eval (To ++ D) ae))) D (wOf ae (some e_i))
                (wOf ae (some e_o)) d.body := by
              refine ⟨fun y _ ↦ by simp only [sigVals, List.map_nil, List.nil_append],
                fun w ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ absurd hp (by simp)⟩
              · simp only [pEval]
                rw [hwo, hwi, R.wire, hπ]
                simp only [pEval]
                rw [show (ei.subst [(idxVar, (x.subst (σ.filter (fun q => q.1 != idxVar))).subst
                    (litSub Ti))]).eval ((idxVar, w) :: D) ae =
                    wOf ae (some ei) ((x.subst (σ.filter (fun q => q.1 != idxVar))).eval
                      (Ti ++ (idxVar, w) :: D) ae) from placeE_eval ae hei Ti _ _,
                  eval_idx_reorder ae hTi D w, Rel.mapEval gs ae R x hmap w]
              · have := (List.of_mem_zip hp).1
                exact List.mem_flatMap.mpr ⟨d, hdm, this⟩
            obtain ⟨uo', huo', hg⟩ := IHf f' (by omega) K [g] [] none d.body d'.body hwd hds hdn
              (hidx d hdm) _ _ D e_i e_o off C bi hfi hfo (keysOK_zip (hlib.params d hdm) _)
              (keysOK_zip (hlib.params d hdm) _) R' hpi (atFrom_call hd' hrev hbi hX)
            rw [hpo] at huo'
            cases huo'
            exact ⟨_, hplo, hgo.mpr hg⟩
      · split at hw
        · exact absurd hw (by simp)
        · split at hw
          · exact absurd hw (by simp)
          · rename_i d hd
            split at hw
            · exact absurd hw (by simp)
            · -- the call is inlined: its walked body sits in place
              rename_i hlen
              have hlen' : d.params.length = args.length := by
                simpa using hlen
              have hdm : d ∈ gs := List.mem_of_find?_eq_some hd
              have hds : shapeB d.body = true := List.all_eq_true.mp hlib.shape d hdm
              have hdn : noEmbed d.body = true := hlib.embed d hdm
              obtain ⟨e_o, bo, hfo, hwo, hpo, hgo⟩ := src d hd
              have R'' : Rel gs ae (d.params.zip (args.map (fun e => e.subst σ)))
                  (some (placeW π (x.subst (σ.filter (fun q => q.1 != idxVar))))) Ti
                  (d.params.zip (args.map (fun a => a.eval (To ++ D) ae))) D (wOf ae (some ei))
                  (wOf ae (some e_o)) d.body := by
                refine ⟨fun y hy ↦ ?_, fun w ↦ ?_, R.forms, fun p hp ↦ ?_⟩
                · rw [sigVals_zip, hvals]
                  by_cases hyp : y ∈ d.params
                  · exact get_append_of_key _ _ _ y ((zip_keys (by simp [hlen']) y).mpr hyp)
                  · have hnk : ∀ p ∈ d.params.zip (args.map (fun a => a.eval (To ++ D) ae)), p.1 ≠ y :=
                      fun p hp hpy ↦ hyp (hpy ▸ (List.of_mem_zip hp).1)
                    rw [get_append_of_not_key _ _ y hnk, get_append_of_not_key _ _ y hnk]
                    have hyf := hamb d hdm y hy hyp
                    exact (get_append_of_not_key Ti D y (fun p hp hpy ↦
                      hyf (hpy ▸ R.forms p hp))).symm
                · rw [hwo, R.wire]
                  congr 1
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
                      rw [get_cons, get_cons, get_cons]
                      split_ifs <;> rfl
                · obtain ⟨_, ha⟩ := List.of_mem_zip hp
                  obtain ⟨a, haa, hpa⟩ := List.mem_map.mp ha
                  rw [← hpa]
                  rcases Bool.eq_false_or_eq_true (mentions idxVar (a.subst σ)) with h1 | h1
                  · rcases mentions_subst idxVar σ a h1 with h2 | ⟨q, hq, h2⟩
                    · simp only [idxFree, List.all_eq_true, Bool.not_eq_true'] at hidc
                      rw [hidc a haa] at h2; exact absurd h2 (by simp)
                    · rw [R.sig q hq] at h2; exact absurd h2 (by simp)
                  · exact h1
              obtain ⟨uo', huo', hg⟩ := IHk k' (by omega) _ _ _ d.body c' hw hds hdn (hidx d hdm)
                Ti _ D ei e_o off C ui hei hfo hTi (keysOK_zip (hlib.params d hdm) _) R'' hti hX
              rw [hpo] at huo'
              cases huo'
              exact ⟨_, hplo, hgo.mpr hg⟩


/-- ★★★★ **Map inlining preserves eventual source execution**: when `mapInline gs prog` returns
`(gs', prog')`, every command the inlined source eventually lowers to is one the source eventually
lowers to.  The source's conditions: the covered shapes (`LibOK`, `shapeB`, no `embed`), no
implicit read named like a formal (`AmbientOK`), and `#i` only inside maps (`IdxOK`, `idxFree`). -/
theorem mapInline_gAt {prog : Circ} {gs' : GadgetEnv} {prog' : Circ}
    (h : mapInline gs prog = some (gs', prog')) (hlib : LibOK gs) (hamb : AmbientOK gs)
    (hidx : IdxOK gs) (hps : shapeB prog = true) (hpn : noEmbed prog = true)
    (hpi : idxFree prog = true) (env : VarEnv) (off : Nat) (C : BaseCom dim) :
    GAt gs' ae dim env off prog' C → GAt gs ae dim env off prog C := by
  unfold mapInline at h
  split at h
  · cases h; exact id
  · simp only at h
    split at h
    · rename_i L p hL hp
      cases h
      intro hG
      have hspec := walkGadgets_spec gs (gs.length + 1) gs gs' hL
      have hI : InlinedLib gs gs' (gs.length + 1) := fun g d' hd' ↦ by
        obtain ⟨d, hd, hpar, hw⟩ := find_of_forall₂ hspec g d' hd'
        have hname : d.name = g := by simpa using List.find?_some hd
        exact ⟨d, hd, hpar, hname ▸ hw⟩
      obtain ⟨hps', hpn'⟩ := walk_shape gs hlib _ _ _ _ _ _ hp hps hpn
      -- at the top: no formals, the identity placement
      have hid : ∀ c, shapeB c = true → noEmbed c = true →
          Circ.place (.gen (.var idxVar)) (c.substE (litSub [])) = some c := fun c hs hn ↦ by
        rw [show litSub [] = [] from rfl, substE_nil]
        exact place_id c hs hn
      obtain ⟨f, hf⟩ := hG
      obtain ⟨uo, huo, hg⟩ := walk_sound gs ae dim hI hlib hamb hidx f (gs.length + 1) [] [] none
        prog prog' hp hps hpn hpi [] [] env (.var idxVar) (.var idxVar) off C prog'
        (frozen_id ae) (frozen_id ae) (fun _ h ↦ absurd h (by simp)) (fun _ h ↦ absurd h (by simp))
        ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ hp ↦ absurd hp (by simp), fun _ hp ↦ absurd hp (by simp)⟩
        (hid prog' hps' hpn') hf
      rw [hid prog hps hpn] at huo
      cases huo
      exact hg
    · exact absurd h (by simp)

#verify_clean walk_sound
#verify_clean mapInline_gAt

/-! ## The conditions, decided -/

/-- Every name an expression mentions. -/
def exprVars : GExpr → List String
  | .var s => [s]
  | .lit _ => []
  | .add a b | .sub a b | .mul a b | .div a b | .pow a b | .mod a b => exprVars a ++ exprVars b
  | .idx _ i => exprVars i
  | .ifLt x y a b => exprVars x ++ exprVars y ++ exprVars a ++ exprVars b
  | .tableMax _ b => exprVars b
  | .recBand lo hi st => exprVars lo ++ exprVars hi ++ exprVars st

theorem mem_exprVars {y : String} : ∀ (e : GExpr), mentions y e = true → y ∈ exprVars e := by
  intro e
  induction e <;> simp_all [mentions, exprVars] <;> tauto

/-- Every name a predicate mentions. -/
def predVars : GPred → List String
  | .testBit c n => exprVars c ++ exprVars n
  | .isZero e | .nonzero e => exprVars e

/-- Every name a term mentions. -/
def circVars : Circ → List String
  | .skip => []
  | .X q | .H q => exprVars q
  | .CX a b | .Rz a b | .measure a b => exprVars a ++ exprVars b
  | .CCX a b c => exprVars a ++ exprVars b ++ exprVars c
  | .cif c b | .ctrl c b | .embed c b => exprVars c ++ circVars b
  | .ite p a b => predVars p ++ circVars a ++ circVars b
  | .seq a b => circVars a ++ circVars b
  | .prim _ args => args.flatMap exprVars
  | .call _ args m => args.flatMap exprVars ++
      (match m with | .gen e => exprVars e | .table es => es.flatMap exprVars)
  | .forRange _ lo hi b | .forRangeH _ lo hi b => exprVars lo ++ exprVars hi ++ circVars b
  | .forRangeDown _ hi b => exprVars hi ++ circVars b
  | .cifPar _ n c q b => exprVars n ++ exprVars c ++ predVars q ++ circVars b

theorem mem_predVars {y : String} (p : GPred) (hp : pmentions y p = true) : y ∈ predVars p := by
  cases p with
  | testBit c n =>
      simp only [pmentions, Bool.or_eq_true] at hp
      simp only [predVars, List.mem_append]
      rcases hp with h | h
      · exact Or.inl (mem_exprVars c h)
      · exact Or.inr (mem_exprVars n h)
  | isZero e => exact mem_exprVars e hp
  | nonzero e => exact mem_exprVars e hp

theorem mem_circVars {y : String} : ∀ (c : Circ), freeIn y c = true → y ∈ circVars c := by
  intro c
  induction c with
  | skip => intro h; simp [freeIn] at h
  | X q => intro h; exact mem_exprVars q h
  | H q => intro h; exact mem_exprVars q h
  | CX a b =>
      intro h
      simp only [freeIn, Bool.or_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with h | h
      · exact Or.inl (mem_exprVars a h)
      · exact Or.inr (mem_exprVars b h)
  | Rz a b =>
      intro h
      simp only [freeIn, Bool.or_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with h | h
      · exact Or.inl (mem_exprVars a h)
      · exact Or.inr (mem_exprVars b h)
  | measure a b =>
      intro h
      simp only [freeIn, Bool.or_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with h | h
      · exact Or.inl (mem_exprVars a h)
      · exact Or.inr (mem_exprVars b h)
  | CCX a b c =>
      intro h
      simp only [freeIn, Bool.or_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (mem_exprVars a h))
      · exact Or.inl (Or.inr (mem_exprVars b h))
      · exact Or.inr (mem_exprVars c h)
  | cif c b ih =>
      intro h
      simp only [freeIn, Bool.or_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with h | h
      · exact Or.inl (mem_exprVars c h)
      · exact Or.inr (ih h)
  | ctrl c b ih =>
      intro h
      simp only [freeIn, Bool.or_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with h | h
      · exact Or.inl (mem_exprVars c h)
      · exact Or.inr (ih h)
  | embed c b ih =>
      intro h
      simp only [freeIn, Bool.or_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with h | h
      · exact Or.inl (mem_exprVars c h)
      · exact Or.inr (ih h)
  | ite p a b iha ihb =>
      intro h
      simp only [freeIn, Bool.or_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (mem_predVars p h))
      · exact Or.inl (Or.inr (iha h))
      · exact Or.inr (ihb h)
  | seq a b iha ihb =>
      intro h
      simp only [freeIn, Bool.or_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with h | h
      · exact Or.inl (iha h)
      · exact Or.inr (ihb h)
  | prim n args =>
      intro h
      simp only [freeIn, List.any_eq_true] at h
      obtain ⟨a, ha, hm⟩ := h
      exact List.mem_flatMap.mpr ⟨a, ha, mem_exprVars a hm⟩
  | call n args m =>
      intro h
      simp only [freeIn, Bool.or_eq_true, List.any_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with ⟨a, ha, hm⟩ | h
      · exact Or.inl (List.mem_flatMap.mpr ⟨a, ha, mem_exprVars a hm⟩)
      · right
        cases m with
        | gen e =>
            simp only [Bool.and_eq_true] at h
            exact mem_exprVars e h.2
        | table es =>
            simp only [List.any_eq_true] at h
            obtain ⟨a, ha, hm⟩ := h
            exact List.mem_flatMap.mpr ⟨a, ha, mem_exprVars a hm⟩
  | forRange v lo hi b ih =>
      intro h
      simp only [freeIn, Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with (h | h) | ⟨_, h⟩
      · exact Or.inl (Or.inl (mem_exprVars lo h))
      · exact Or.inl (Or.inr (mem_exprVars hi h))
      · exact Or.inr (ih h)
  | forRangeH v lo hi b ih =>
      intro h
      simp only [freeIn, Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with (h | h) | ⟨_, h⟩
      · exact Or.inl (Or.inl (mem_exprVars lo h))
      · exact Or.inl (Or.inr (mem_exprVars hi h))
      · exact Or.inr (ih h)
  | forRangeDown v hi b ih =>
      intro h
      simp only [freeIn, Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with h | ⟨_, h⟩
      · exact Or.inl (mem_exprVars hi h)
      · exact Or.inr (ih h)
  | cifPar v n c q b ih =>
      intro h
      simp only [freeIn, Bool.or_eq_true, Bool.and_eq_true] at h
      simp only [circVars, List.mem_append]
      rcases h with h | ⟨_, ((h | h) | h)⟩
      · exact Or.inl (Or.inl (Or.inl (mem_exprVars n h)))
      · exact Or.inl (Or.inl (Or.inr (mem_exprVars c h)))
      · exact Or.inl (Or.inr (mem_predVars q h))
      · exact Or.inr (ih h)

/-- `LibOK`, decided. -/
def libOKB (gs : GadgetEnv) : Bool :=
  libShapeB gs && gs.all (fun d => noEmbed d.body) && gs.all (fun d => d.params.all (· != idxVar))

theorem libOK_of_b {gs : GadgetEnv} (h : libOKB gs = true) : LibOK gs := by
  simp only [libOKB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨by simpa [libShapeB, List.all_eq_true] using h.1.1, fun d hd ↦ h.1.2 d hd,
    fun d hd p hp ↦ by simpa using h.2 d hd p hp⟩

/-- `AmbientOK`, decided. -/
def ambientOKB (gs : GadgetEnv) : Bool :=
  gs.all (fun d => (circVars d.body).all (fun y =>
    !freeIn y d.body || d.params.contains y || !(formals gs).contains y))

theorem ambientOK_of_b {gs : GadgetEnv} (h : ambientOKB gs = true) : AmbientOK gs := by
  intro d hd y hy hyp
  have h1 := List.all_eq_true.mp h d hd
  have h2 := List.all_eq_true.mp h1 y (mem_circVars d.body hy)
  simp only [hy, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at h2
  rcases h2 with h2 | h2
  · exact absurd h2 hyp
  · simpa using h2

/-- `IdxOK`, decided. -/
def idxOKB (gs : GadgetEnv) : Bool := gs.all (fun d => idxFree d.body)

theorem idxOK_of_b {gs : GadgetEnv} (h : idxOKB gs = true) : IdxOK gs :=
  fun d hd ↦ List.all_eq_true.mp h d hd

#verify_clean libOK_of_b
#verify_clean ambientOK_of_b

end FormalRV.Descent.Passes.MapInline
