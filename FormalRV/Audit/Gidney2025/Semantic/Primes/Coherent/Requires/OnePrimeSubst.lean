import FormalRV.QParamSpec.QParam.QParamCtxCongr

/-!
# Transporting a callee's clause to the caller's context

A callee's clause read at the callee's context is the caller's clause read at the caller's context, once
each rebound parameter is replaced by its argument. This module defines the substitution `sbP` and its side
conditions `okP` and `envOK`, the context agreement `Ag`, and proves the transport as `transport` and, for
leaf values that also read the caller's arrays, `transportA`. The side conditions are decidable: the clause
reads a rebound name only through the replacement, and every `define` reads a rebound name only through a
parameter the call binds.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed.Subst

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.CtxCongr

/-- `nm`, called with `n` arguments, binds every parameter it declares -/
def arityOK (de : DefEnv) (nm : String) (n : Nat) : Bool :=
  match de.find? (fun p => p.1 == nm) with
  | some (_, d) => decide (d.params.length ≤ n)
  | none => true

mutual
/-- `e` reads no name of `S` and no amplitude, and binds every parameter of each call -/
def av (de : DefEnv) (S : List String) (e : SExpr) : Bool :=
  match e with
  | .var s => !(S.elem s)
  | .lit _ => true
  | .pi => true
  | .iota => true
  | .neg a => av de S a
  | .sqrt a => av de S a
  | .log2 a => av de S a
  | .exp a => av de S a
  | .sin a => av de S a
  | .cos a => av de S a
  | .isqrt a => av de S a
  | .ilog2 a => av de S a
  | .floorE a => av de S a
  | .add a b => av de S a && av de S b
  | .sub a b => av de S a && av de S b
  | .mul a b => av de S a && av de S b
  | .div a b => av de S a && av de S b
  | .fdiv a b => av de S a && av de S b
  | .mod a b => av de S a && av de S b
  | .pow a b => av de S a && av de S b
  | .shr a b => av de S a && av de S b
  | .max a b => av de S a && av de S b
  | .min a b => av de S a && av de S b
  | .xor a b => av de S a && av de S b
  | .omega a b => av de S a && av de S b
  | .sum _ bd bo => av de S bd && av de S bo
  | .prod _ bd bo => av de S bd && av de S bo
  | .idx _ i => av de S i
  | .amp _ _ => false
  | .app nm as => avL de S as && arityOK de nm as.length
  | .appFun _ _ _ => false
  | .bandRead _ lo hi st => av de S lo && av de S hi && av de S st
  | .iteCmp _ l r a b => av de S l && av de S r && av de S a && av de S b
termination_by structural e
/-- every argument satisfies `av` -/
def avL (de : DefEnv) (S : List String) (as : List SExpr) : Bool :=
  match as with
  | [] => true
  | a :: t => av de S a && avL de S t
termination_by structural as
end

/-- every `define` reads a name of `S` only through one of its own parameters -/
def envOK (de : DefEnv) (S : List String) : Bool :=
  de.all (fun p => av de (S.filter (fun s => !(p.2.params.elem s))) p.2.body)

theorem avL_iff (de : DefEnv) (S : List String) (as : List SExpr) :
    avL de S as = true ↔ ∀ a ∈ as, av de S a = true := by
  induction as with
  | nil => simp [avL]
  | cons a t ih => simp [avL, ih]

theorem av_mono (de : DefEnv) (S S' : List String) (hS : ∀ s ∈ S', s ∈ S) :
    ∀ e, av de S e = true → av de S' e = true := by
  intro e
  induction e using SExpr.recAll with
  | var s =>
      intro h
      simp only [av, Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not] at h ⊢
      exact fun hs => h (hS s hs)
  | app f as ih =>
      intro h
      simp only [av, Bool.and_eq_true, avL_iff] at h ⊢
      exact ⟨fun a ha => ih a ha (h.1 a ha), h.2⟩
  | appFun f as x _ _ => intro h; simp [av] at h
  | amp nm i _ => intro h; simp [av] at h
  | lit n => intro _; rfl
  | pi => intro _; rfl
  | iota => intro _; rfl
  | neg a ih | sqrt a ih | log2 a ih | exp a ih | sin a ih | cos a ih | isqrt a ih
  | ilog2 a ih | floorE a ih | idx _ a ih =>
      intro h; simp only [av] at h ⊢; exact ih h
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
  | fdiv a b iha ihb | mod a b iha ihb | pow a b iha ihb | shr a b iha ihb
  | max a b iha ihb | min a b iha ihb | xor a b iha ihb | omega a b iha ihb
  | sum _ a b iha ihb | prod _ a b iha ihb =>
      intro h; simp only [av, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | bandRead _ lo hi st ihl ihh ihs =>
      intro h; simp only [av, Bool.and_eq_true] at h ⊢
      exact ⟨⟨ihl h.1.1, ihh h.1.2⟩, ihs h.2⟩
  | iteCmp _ l r a b ihl ihr iha ihb =>
      intro h; simp only [av, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨ihl h.1.1.1, ihr h.1.1.2⟩, iha h.1.2⟩, ihb h.2⟩

theorem envOK_mono (de : DefEnv) (S S' : List String) (hS : ∀ s ∈ S', s ∈ S)
    (h : envOK de S = true) : envOK de S' = true := by
  unfold envOK at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro p hp
  refine av_mono de _ _ (fun s hs => ?_) _ (h p hp)
  simp only [List.mem_filter] at hs ⊢
  exact ⟨hS s hs.1, hs.2⟩

/-- two contexts agreeing off `S`, amplitudes aside -/
structure Ag (S : List String) (c1 c2 : Ctx) : Prop where
  vars : ∀ s, s ∉ S → c1.lookupVar s = c2.lookupVar s
  arrs : c1.arrs = c2.arrs
  regs : c1.regs = c2.regs

theorem Ag.symm {S : List String} {c1 c2 : Ctx} (h : Ag S c1 c2) : Ag S c2 c1 :=
  ⟨fun s hs => (h.vars s hs).symm, h.arrs.symm, h.regs.symm⟩

theorem Ag.lookupArr {S : List String} {c1 c2 : Ctx} (h : Ag S c1 c2) :
    c1.lookupArr = c2.lookupArr := by
  funext s; simp only [Ctx.lookupArr, h.arrs]

theorem Ag.withVar {S : List String} {c1 c2 : Ctx} (h : Ag S c1 c2) (nm : String) (z : ℂ) :
    Ag S (c1.withVar nm z) (c2.withVar nm z) where
  vars := by
    intro s hs
    rw [lookupVar_withVar, lookupVar_withVar]
    by_cases hn : nm = s
    · simp [hn]
    · simp [hn, h.vars s hs]
  arrs := h.arrs
  regs := h.regs

theorem lookupVar_prefix_mem (c1 c2 : Ctx) (pre : List (String × ℂ)) (s : String)
    (hs : s ∈ pre.map Prod.fst) :
    ({ c1 with vars := pre ++ c1.vars } : Ctx).lookupVar s
      = ({ c2 with vars := pre ++ c2.vars } : Ctx).lookupVar s := by
  induction pre with
  | nil => simp at hs
  | cons p t ih =>
      cases hp : (p.1 == s) with
      | true => simp [Ctx.lookupVar, hp]
      | false =>
          have hne : p.1 ≠ s := by simpa using! hp
          have ht : s ∈ t.map Prod.fst := by
            rw [List.map_cons, List.mem_cons] at hs
            rcases hs with h | h
            · exact absurd h.symm hne
            · exact h
          simpa [Ctx.lookupVar, hp] using! ih ht

/-- binding a call's parameters keeps the contexts agreeing off the names left unbound -/
theorem Ag.prefix {S : List String} {c1 c2 : Ctx} (h : Ag S c1 c2) (ps : List String)
    (vals : List ℂ) (hl : ps.length ≤ vals.length) :
    Ag (S.filter (fun s => !(ps.elem s)))
      { c1 with vars := ps.zip vals ++ c1.vars } { c2 with vars := ps.zip vals ++ c2.vars } where
  vars := by
    intro s hs
    by_cases hp : s ∈ ps
    · refine lookupVar_prefix_mem c1 c2 _ s ?_
      rw [List.map_fst_zip hl]; exact hp
    · have hsS : s ∉ S := fun hS => hs (by simp [List.mem_filter, hS, hp])
      exact lookupVar_prepend_congr c1 c2 _ s (h.vars s hsS)
  arrs := h.arrs
  regs := h.regs

/-- one fuel level of the congruence, the call arm supplied -/
theorem evalF_av_step (de : DefEnv) (S : List String) (fuel : Nat)
    (happ : ∀ (nm : String) (as : List SExpr), av de S (.app nm as) = true →
      ∀ c1 c2 : Ctx, Ag S c1 c2 →
        SExpr.evalF de fuel c1 (.app nm as) = SExpr.evalF de fuel c2 (.app nm as)) :
    ∀ e : SExpr, av de S e = true → ∀ c1 c2 : Ctx, Ag S c1 c2 →
      SExpr.evalF de fuel c1 e = SExpr.evalF de fuel c2 e := by
  intro e
  induction e using SExpr.recAll with
  | var s =>
      intro hf c1 c2 h
      simp only [av, Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not] at hf
      simp only [SExpr.evalF]
      exact h.vars s hf
  | lit n => intro _ _ _ _; simp only [SExpr.evalF]
  | pi => intro _ _ _ _; simp only [SExpr.evalF]
  | iota => intro _ _ _ _; simp only [SExpr.evalF]
  | neg a ih | sqrt a ih | log2 a ih | exp a ih | sin a ih | cos a ih
  | isqrt a ih | ilog2 a ih | floorE a ih =>
      intro hf c1 c2 h
      simp only [av] at hf
      simp only [SExpr.evalF, ih hf c1 c2 h]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
  | fdiv a b iha ihb | mod a b iha ihb | pow a b iha ihb | shr a b iha ihb
  | max a b iha ihb | min a b iha ihb | xor a b iha ihb | omega a b iha ihb =>
      intro hf c1 c2 h
      simp only [av, Bool.and_eq_true] at hf
      simp only [SExpr.evalF, iha hf.1 c1 c2 h, ihb hf.2 c1 c2 h]
  | idx nm i ih =>
      intro hf c1 c2 h
      simp only [av] at hf
      simp only [SExpr.evalF, ih hf c1 c2 h, h.lookupArr]
  | amp nm i _ => intro hf; simp [av] at hf
  | appFun f as x _ _ => intro hf; simp [av] at hf
  | bandRead sp lo hi st ihlo ihhi ihst =>
      intro hf c1 c2 h
      simp only [av, Bool.and_eq_true] at hf
      simp only [SExpr.evalF, ihlo hf.1.1 c1 c2 h, ihhi hf.1.2 c1 c2 h, ihst hf.2 c1 c2 h, h.regs]
  | iteCmp op l r a b ihl ihr iha ihb =>
      intro hf c1 c2 h
      simp only [av, Bool.and_eq_true] at hf
      simp only [SExpr.evalF, ihl hf.1.1.1 c1 c2 h, ihr hf.1.1.2 c1 c2 h, iha hf.1.2 c1 c2 h,
        ihb hf.2 c1 c2 h]
  | sum v bd bo ihbd ihbo =>
      intro hf c1 c2 h
      simp only [av, Bool.and_eq_true] at hf
      have hbo : ∀ z : ℂ,
          SExpr.evalF de fuel (c1.withVar v z) bo = SExpr.evalF de fuel (c2.withVar v z) bo :=
        fun z => ihbo hf.2 _ _ (h.withVar v z)
      simp only [SExpr.evalF, ihbd hf.1 c1 c2 h, hbo]
  | prod v bd bo ihbd ihbo =>
      intro hf c1 c2 h
      simp only [av, Bool.and_eq_true] at hf
      have hbo : ∀ z : ℂ,
          SExpr.evalF de fuel (c1.withVar v z) bo = SExpr.evalF de fuel (c2.withVar v z) bo :=
        fun z => ihbo hf.2 _ _ (h.withVar v z)
      simp only [SExpr.evalF, ihbd hf.1 c1 c2 h, hbo]
  | app f as _ => exact happ f as

/-- contexts agreeing off `S` evaluate alike every expression reading no name of `S` -/
theorem evalF_av (de : DefEnv) : ∀ (fuel : Nat) (S : List String), envOK de S = true →
    ∀ e : SExpr, av de S e = true → ∀ c1 c2 : Ctx, Ag S c1 c2 →
      SExpr.evalF de fuel c1 e = SExpr.evalF de fuel c2 e := by
  intro fuel
  induction fuel with
  | zero =>
      intro S _
      exact evalF_av_step de S 0 (fun nm as _ c1 c2 _ => by simp only [SExpr.evalF])
  | succ f ihf =>
      intro S hS
      refine evalF_av_step de S (f + 1) ?_
      intro nm as hav c1 c2 h
      simp only [av, Bool.and_eq_true, avL_iff] at hav
      have hvals : as.map (fun a => SExpr.evalF de f c1 a)
          = as.map (fun a => SExpr.evalF de f c2 a) :=
        List.map_congr_left (fun a ha => ihf S hS a (hav.1 a ha) c1 c2 h)
      simp only [SExpr.evalF]
      cases hfind : List.find? (fun p => p.1 == nm) de with
      | none => rfl
      | some pd =>
          obtain ⟨nm', d⟩ := pd
          have har : d.params.length ≤ as.length := by
            have h2 := hav.2
            simp only [arityOK, hfind, decide_eq_true_eq] at h2
            exact h2
          have hmem := List.mem_of_find?_eq_some hfind
          have hbody : av de (S.filter (fun s => !(d.params.elem s))) d.body = true := by
            unfold envOK at hS
            rw [List.all_eq_true] at hS
            exact hS _ hmem
          have hS' := envOK_mono de S (S.filter (fun s => !(d.params.elem s)))
            (fun s hs => (List.mem_filter.mp hs).1) hS
          exact ihf _ hS' d.body hbody _ _ (by
            rw [hvals]
            exact h.prefix d.params _ (by simpa using! har))

/-! ### Replacing rebound parameters by their arguments -/

/-- `e` calls no `define` -/
def appFree (e : SExpr) : Bool :=
  match e with
  | .var _ => true
  | .lit _ => true
  | .pi => true
  | .iota => true
  | .neg a => appFree a
  | .sqrt a => appFree a
  | .log2 a => appFree a
  | .exp a => appFree a
  | .sin a => appFree a
  | .cos a => appFree a
  | .isqrt a => appFree a
  | .ilog2 a => appFree a
  | .floorE a => appFree a
  | .add a b => appFree a && appFree b
  | .sub a b => appFree a && appFree b
  | .mul a b => appFree a && appFree b
  | .div a b => appFree a && appFree b
  | .fdiv a b => appFree a && appFree b
  | .mod a b => appFree a && appFree b
  | .pow a b => appFree a && appFree b
  | .shr a b => appFree a && appFree b
  | .max a b => appFree a && appFree b
  | .min a b => appFree a && appFree b
  | .xor a b => appFree a && appFree b
  | .omega a b => appFree a && appFree b
  | .sum _ bd bo => appFree bd && appFree bo
  | .prod _ bd bo => appFree bd && appFree bo
  | .idx _ i => appFree i
  | .amp _ i => appFree i
  | .app _ _ => false
  | .appFun _ _ _ => false
  | .bandRead _ lo hi st => appFree lo && appFree hi && appFree st
  | .iteCmp _ l r a b => appFree l && appFree r && appFree a && appFree b
termination_by structural e

/-- a call-free expression does not read the fuel -/
theorem evalF_appFree (de : DefEnv) (f g : Nat) :
    ∀ e : SExpr, appFree e = true → ∀ c : Ctx, SExpr.evalF de f c e = SExpr.evalF de g c e := by
  intro e
  induction e using SExpr.recAll with
  | var s => intro _ c; simp only [SExpr.evalF]
  | lit n => intro _ c; simp only [SExpr.evalF]
  | pi => intro _ c; simp only [SExpr.evalF]
  | iota => intro _ c; simp only [SExpr.evalF]
  | neg a ih | sqrt a ih | log2 a ih | exp a ih | sin a ih | cos a ih
  | isqrt a ih | ilog2 a ih | floorE a ih =>
      intro hf c; simp only [appFree] at hf; simp only [SExpr.evalF, ih hf c]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
  | fdiv a b iha ihb | mod a b iha ihb | pow a b iha ihb | shr a b iha ihb
  | max a b iha ihb | min a b iha ihb | xor a b iha ihb | omega a b iha ihb =>
      intro hf c
      simp only [appFree, Bool.and_eq_true] at hf
      simp only [SExpr.evalF, iha hf.1 c, ihb hf.2 c]
  | idx nm i ih => intro hf c; simp only [appFree] at hf; simp only [SExpr.evalF, ih hf c]
  | amp nm i ih => intro hf c; simp only [appFree] at hf; simp only [SExpr.evalF, ih hf c]
  | app _ _ _ => intro hf; simp [appFree] at hf
  | appFun _ _ _ _ _ => intro hf; simp [appFree] at hf
  | bandRead sp lo hi st ihlo ihhi ihst =>
      intro hf c
      simp only [appFree, Bool.and_eq_true] at hf
      simp only [SExpr.evalF, ihlo hf.1.1 c, ihhi hf.1.2 c, ihst hf.2 c]
  | iteCmp op l r a b ihl ihr iha ihb =>
      intro hf c
      simp only [appFree, Bool.and_eq_true] at hf
      simp only [SExpr.evalF, ihl hf.1.1.1 c, ihr hf.1.1.2 c, iha hf.1.2 c, ihb hf.2 c]
  | sum v bd bo ihbd ihbo =>
      intro hf c
      simp only [appFree, Bool.and_eq_true] at hf
      simp only [SExpr.evalF, ihbd hf.1 c, fun z => ihbo hf.2 (c.withVar v z)]
  | prod v bd bo ihbd ihbo =>
      intro hf c
      simp only [appFree, Bool.and_eq_true] at hf
      simp only [SExpr.evalF, ihbd hf.1 c, fun z => ihbo hf.2 (c.withVar v z)]

mutual
/-- replace each rebound parameter by its argument -/
def sb (σ : List (String × SExpr)) (e : SExpr) : SExpr :=
  match e with
  | .var s => (List.lookup s σ).getD (.var s)
  | .lit n => .lit n
  | .pi => .pi
  | .iota => .iota
  | .neg a => .neg (sb σ a)
  | .sqrt a => .sqrt (sb σ a)
  | .log2 a => .log2 (sb σ a)
  | .exp a => .exp (sb σ a)
  | .sin a => .sin (sb σ a)
  | .cos a => .cos (sb σ a)
  | .isqrt a => .isqrt (sb σ a)
  | .ilog2 a => .ilog2 (sb σ a)
  | .floorE a => .floorE (sb σ a)
  | .add a b => .add (sb σ a) (sb σ b)
  | .sub a b => .sub (sb σ a) (sb σ b)
  | .mul a b => .mul (sb σ a) (sb σ b)
  | .div a b => .div (sb σ a) (sb σ b)
  | .fdiv a b => .fdiv (sb σ a) (sb σ b)
  | .mod a b => .mod (sb σ a) (sb σ b)
  | .pow a b => .pow (sb σ a) (sb σ b)
  | .shr a b => .shr (sb σ a) (sb σ b)
  | .max a b => .max (sb σ a) (sb σ b)
  | .min a b => .min (sb σ a) (sb σ b)
  | .xor a b => .xor (sb σ a) (sb σ b)
  | .omega a b => .omega (sb σ a) (sb σ b)
  | .sum v bd bo => .sum v (sb σ bd) (sb σ bo)
  | .prod v bd bo => .prod v (sb σ bd) (sb σ bo)
  | .idx nm i => .idx nm (sb σ i)
  | .amp nm i => .amp nm (sb σ i)
  | .app nm as => .app nm (sbL σ as)
  | .appFun nm as x => .appFun nm (sbL σ as) (sb σ x)
  | .bandRead sp lo hi st => .bandRead sp (sb σ lo) (sb σ hi) (sb σ st)
  | .iteCmp op l r a b => .iteCmp op (sb σ l) (sb σ r) (sb σ a) (sb σ b)
termination_by structural e
/-- `sb` on each argument -/
def sbL (σ : List (String × SExpr)) (as : List SExpr) : List SExpr :=
  match as with
  | [] => []
  | a :: t => sb σ a :: sbL σ t
termination_by structural as
end

theorem sbL_eq (σ : List (String × SExpr)) (as : List SExpr) : sbL σ as = as.map (sb σ) := by
  induction as with
  | nil => simp [sbL]
  | cons a t ih => simp [sbL, ih]

mutual
/-- `e` reads a name of `S` only as a replaced parameter, binds no name of `B`, and replaces a
parameter by a call only outside every call -/
def ok (de : DefEnv) (S B : List String) (σ : List (String × SExpr)) (under : Bool)
    (e : SExpr) : Bool :=
  match e with
  | .var s => match List.lookup s σ with
    | some t => !under || appFree t
    | none => !(S.elem s)
  | .lit _ => true
  | .pi => true
  | .iota => true
  | .neg a => ok de S B σ under a
  | .sqrt a => ok de S B σ under a
  | .log2 a => ok de S B σ under a
  | .exp a => ok de S B σ under a
  | .sin a => ok de S B σ under a
  | .cos a => ok de S B σ under a
  | .isqrt a => ok de S B σ under a
  | .ilog2 a => ok de S B σ under a
  | .floorE a => ok de S B σ under a
  | .add a b => ok de S B σ under a && ok de S B σ under b
  | .sub a b => ok de S B σ under a && ok de S B σ under b
  | .mul a b => ok de S B σ under a && ok de S B σ under b
  | .div a b => ok de S B σ under a && ok de S B σ under b
  | .fdiv a b => ok de S B σ under a && ok de S B σ under b
  | .mod a b => ok de S B σ under a && ok de S B σ under b
  | .pow a b => ok de S B σ under a && ok de S B σ under b
  | .shr a b => ok de S B σ under a && ok de S B σ under b
  | .max a b => ok de S B σ under a && ok de S B σ under b
  | .min a b => ok de S B σ under a && ok de S B σ under b
  | .xor a b => ok de S B σ under a && ok de S B σ under b
  | .omega a b => ok de S B σ under a && ok de S B σ under b
  | .sum v bd bo => !(B.elem v) && ok de S B σ under bd && ok de S B σ under bo
  | .prod v bd bo => !(B.elem v) && ok de S B σ under bd && ok de S B σ under bo
  | .idx _ i => ok de S B σ under i
  | .amp _ _ => false
  | .app nm as => okL de S B σ as && arityOK de nm as.length
  | .appFun _ _ _ => false
  | .bandRead _ lo hi st => ok de S B σ under lo && ok de S B σ under hi && ok de S B σ under st
  | .iteCmp _ l r a b =>
      ok de S B σ under l && ok de S B σ under r && ok de S B σ under a && ok de S B σ under b
termination_by structural e
/-- every argument of a call satisfies `ok`, inside the call -/
def okL (de : DefEnv) (S B : List String) (σ : List (String × SExpr)) (as : List SExpr) :
    Bool :=
  match as with
  | [] => true
  | a :: t => ok de S B σ true a && okL de S B σ t
termination_by structural as
end

theorem okL_iff (de : DefEnv) (S B : List String) (σ : List (String × SExpr)) (as : List SExpr) :
    okL de S B σ as = true ↔ ∀ a ∈ as, ok de S B σ true a = true := by
  induction as with
  | nil => simp [okL]
  | cons a t ih => simp [okL, ih]

section transport
variable (de : DefEnv) (S B : List String) (σ : List (String × SExpr)) (F : Nat)
  (Inv : Ctx → Ctx → Prop) (hS : envOK de S = true)
  (hag : ∀ c1 c2, Inv c1 c2 → Ag S c1 c2)
  (hleaf : ∀ c1 c2, Inv c1 c2 → ∀ x t, List.lookup x σ = some t →
    SExpr.evalF de F c2 t = c1.lookupVar x)
  (hbind : ∀ c1 c2, Inv c1 c2 → ∀ j, j ∉ B → ∀ z : ℂ, Inv (c1.withVar j z) (c2.withVar j z))
include hS hag hleaf hbind

/-- the replaced expression at the caller's context is the expression at the callee's -/
theorem evalF_sb : ∀ (e : SExpr) (under : Bool), ok de S B σ under e = true →
    ∀ (f : Nat) (c1 c2 : Ctx), Inv c1 c2 → (under = false → f = F) →
      SExpr.evalF de f c2 (sb σ e) = SExpr.evalF de f c1 e := by
  intro e
  induction e using SExpr.recAll with
  | var s =>
      intro under hok f c1 c2 hi hu
      simp only [ok] at hok
      cases hl : List.lookup s σ with
      | none =>
          rw [hl] at hok
          simp only [Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not] at hok
          simp only [sb, hl, Option.getD_none, SExpr.evalF]
          exact ((hag c1 c2 hi).vars s hok).symm
      | some t =>
          rw [hl] at hok
          simp only [sb, hl, Option.getD_some, SExpr.evalF]
          cases under with
          | false => rw [hu rfl]; exact hleaf c1 c2 hi s t hl
          | true =>
              simp only [Bool.not_true, Bool.false_or] at hok
              rw [evalF_appFree de f F t hok c2]
              exact hleaf c1 c2 hi s t hl
  | lit n => intro _ _ _ _ _ _ _; simp only [sb, SExpr.evalF]
  | pi => intro _ _ _ _ _ _ _; simp only [sb, SExpr.evalF]
  | iota => intro _ _ _ _ _ _ _; simp only [sb, SExpr.evalF]
  | neg a ih | sqrt a ih | log2 a ih | exp a ih | sin a ih | cos a ih
  | isqrt a ih | ilog2 a ih | floorE a ih =>
      intro under hok f c1 c2 hi hu
      simp only [ok] at hok
      simp only [sb, SExpr.evalF, ih under hok f c1 c2 hi hu]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
  | fdiv a b iha ihb | mod a b iha ihb | pow a b iha ihb | shr a b iha ihb
  | max a b iha ihb | min a b iha ihb | xor a b iha ihb | omega a b iha ihb =>
      intro under hok f c1 c2 hi hu
      simp only [ok, Bool.and_eq_true] at hok
      simp only [sb, SExpr.evalF, iha under hok.1 f c1 c2 hi hu, ihb under hok.2 f c1 c2 hi hu]
  | idx nm i ih =>
      intro under hok f c1 c2 hi hu
      simp only [ok] at hok
      simp only [sb, SExpr.evalF, ih under hok f c1 c2 hi hu, (hag c1 c2 hi).lookupArr]
  | amp nm i _ => intro _ hok; simp [ok] at hok
  | appFun _ _ _ _ _ => intro _ hok; simp [ok] at hok
  | bandRead sp lo hi st ihlo ihhi ihst =>
      intro under hok f c1 c2 hi' hu
      simp only [ok, Bool.and_eq_true] at hok
      simp only [sb, SExpr.evalF, ihlo under hok.1.1 f c1 c2 hi' hu,
        ihhi under hok.1.2 f c1 c2 hi' hu, ihst under hok.2 f c1 c2 hi' hu, (hag c1 c2 hi').regs]
  | iteCmp op l r a b ihl ihr iha ihb =>
      intro under hok f c1 c2 hi hu
      simp only [ok, Bool.and_eq_true] at hok
      simp only [sb, SExpr.evalF, ihl under hok.1.1.1 f c1 c2 hi hu,
        ihr under hok.1.1.2 f c1 c2 hi hu, iha under hok.1.2 f c1 c2 hi hu,
        ihb under hok.2 f c1 c2 hi hu]
  | sum v bd bo ihbd ihbo =>
      intro under hok f c1 c2 hi hu
      simp only [ok, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
        decide_eq_false_iff_not] at hok
      have hbo : ∀ z : ℂ, SExpr.evalF de f (c2.withVar v z) (sb σ bo) =
          SExpr.evalF de f (c1.withVar v z) bo :=
        fun z => ihbo under hok.2 f _ _ (hbind c1 c2 hi v hok.1.1 z) hu
      simp only [sb, SExpr.evalF, ihbd under hok.1.2 f c1 c2 hi hu, hbo]
  | prod v bd bo ihbd ihbo =>
      intro under hok f c1 c2 hi hu
      simp only [ok, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
        decide_eq_false_iff_not] at hok
      have hbo : ∀ z : ℂ, SExpr.evalF de f (c2.withVar v z) (sb σ bo) =
          SExpr.evalF de f (c1.withVar v z) bo :=
        fun z => ihbo under hok.2 f _ _ (hbind c1 c2 hi v hok.1.1 z) hu
      simp only [sb, SExpr.evalF, ihbd under hok.1.2 f c1 c2 hi hu, hbo]
  | app nm as ih =>
      intro under hok f c1 c2 hi _
      simp only [ok, Bool.and_eq_true, okL_iff] at hok
      cases f with
      | zero => simp only [sb, SExpr.evalF]
      | succ g =>
          have hvals : as.map (fun a => SExpr.evalF de g c2 (sb σ a))
              = as.map (fun a => SExpr.evalF de g c1 a) :=
            List.map_congr_left (fun a ha => ih a ha true (hok.1 a ha) g c1 c2 hi
              (fun h => absurd h (by decide)))
          simp only [sb, sbL_eq, SExpr.evalF, List.map_map]
          cases hfind : List.find? (fun p => p.1 == nm) de with
          | none => rfl
          | some pd =>
              obtain ⟨nm', d⟩ := pd
              have har : d.params.length ≤ as.length := by
                have h2 := hok.2
                simp only [arityOK, hfind, decide_eq_true_eq] at h2
                exact h2
              have hmem := List.mem_of_find?_eq_some hfind
              have hbody : av de (S.filter (fun s => !(d.params.elem s))) d.body = true := by
                have h3 := hS
                unfold envOK at h3
                rw [List.all_eq_true] at h3
                exact h3 _ hmem
              have hS' := envOK_mono de S (S.filter (fun s => !(d.params.elem s)))
                (fun s hs => (List.mem_filter.mp hs).1) hS
              refine evalF_av de g _ hS' d.body hbody _ _ ?_
              have hv' : List.map (SExpr.evalF de g c2 ∘ sb σ) as =
                  as.map (fun a => SExpr.evalF de g c1 a) := hvals
              rw [hv']
              exact ((hag c1 c2 hi).prefix d.params _ (by simpa using! har)).symm

/-- `ok` for a proposition: every expression outside calls, no amplitude binder -/
def okP : SProp' → Bool
  | .tt => true
  | .ff => true
  | .cmp _ l r => ok de S B σ false l && ok de S B σ false r
  | .not p => okP p
  | .and l r => okP l && okP r
  | .or l r => okP l && okP r
  | .imp l r => okP l && okP r
  | .iff l r => okP l && okP r
  | .allLt v bd bo => !(B.elem v) && ok de S B σ false bd && okP bo
  | .exLt v bd bo => !(B.elem v) && ok de S B σ false bd && okP bo
  | .allAmp _ _ => false

omit hS hag hleaf hbind in
/-- replace each rebound parameter of a proposition by its argument -/
def sbP : SProp' → SProp'
  | .tt => .tt
  | .ff => .ff
  | .cmp op l r => .cmp op (sb σ l) (sb σ r)
  | .not p => .not (sbP p)
  | .and l r => .and (sbP l) (sbP r)
  | .or l r => .or (sbP l) (sbP r)
  | .imp l r => .imp (sbP l) (sbP r)
  | .iff l r => .iff (sbP l) (sbP r)
  | .allLt v bd bo => .allLt v (sb σ bd) (sbP bo)
  | .exLt v bd bo => .exLt v (sb σ bd) (sbP bo)
  | .allAmp a bo => .allAmp a (sbP bo)

/-- the replaced clause holds at the caller's context iff the clause holds at the callee's -/
theorem holds_sbP : ∀ (P : SProp'), okP de S B σ P = true → ∀ c1 c2 : Ctx, Inv c1 c2 →
    (SProp'.holds de F c2 (sbP σ P) ↔ SProp'.holds de F c1 P) := by
  have E := evalF_sb de S B σ F Inv hS hag hleaf hbind
  intro P
  induction P with
  | tt => intro _ _ _ _; simp only [sbP, SProp'.holds]
  | ff => intro _ _ _ _; simp only [sbP, SProp'.holds]
  | cmp op l r =>
      intro hok c1 c2 hi
      simp only [okP, Bool.and_eq_true] at hok
      simp only [sbP, SProp'.holds, E l false hok.1 F c1 c2 hi (fun _ => rfl),
        E r false hok.2 F c1 c2 hi (fun _ => rfl)]
  | not p ih =>
      intro hok c1 c2 hi
      simp only [okP] at hok
      simp only [sbP, SProp'.holds, ih hok c1 c2 hi]
  | and l r ihl ihr | or l r ihl ihr | imp l r ihl ihr | iff l r ihl ihr =>
      intro hok c1 c2 hi
      simp only [okP, Bool.and_eq_true] at hok
      simp only [sbP, SProp'.holds, ihl hok.1 c1 c2 hi, ihr hok.2 c1 c2 hi]
  | allLt v bd bo ih =>
      intro hok c1 c2 hi
      simp only [okP, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
        decide_eq_false_iff_not] at hok
      simp only [sbP, SProp'.holds, E bd false hok.1.2 F c1 c2 hi (fun _ => rfl)]
      exact forall_congr' fun k => imp_congr_right fun _ =>
        ih hok.2 _ _ (hbind c1 c2 hi v hok.1.1 (k : ℂ))
  | exLt v bd bo ih =>
      intro hok c1 c2 hi
      simp only [okP, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
        decide_eq_false_iff_not] at hok
      simp only [sbP, SProp'.holds, E bd false hok.1.2 F c1 c2 hi (fun _ => rfl)]
      exact exists_congr fun k => and_congr_right fun _ =>
        ih hok.2 _ _ (hbind c1 c2 hi v hok.1.1 (k : ℂ))
  | allAmp a bo _ => intro hok; simp [okP] at hok

end transport

/-- contexts read as numbers agree off the names whose numbers differ -/
theorem Ag.of_values (S : List String) (c1 c2 : Ctx) (w v : String → Nat)
    (h1 : ∀ s, c1.lookupVar s = (w s : ℂ)) (h2 : ∀ s, c2.lookupVar s = (v s : ℂ))
    (hwv : ∀ s, s ∉ S → w s = v s) (ha : c1.arrs = c2.arrs) (hr : c1.regs = c2.regs) :
    Ag S c1 c2 :=
  ⟨fun s hs => by rw [h1, h2, hwv s hs], ha, hr⟩

/-- a callee's clause from the caller's: the callee's context binds each rebound name to
the number its argument has at the caller's -/
theorem transport (de : DefEnv) (S B : List String) (σ : List (String × SExpr)) (F : Nat)
    (v w : String → Nat) (hS : envOK de S = true) (hSB : ∀ s ∈ S, s ∈ B)
    (hkeys : ∀ x t, List.lookup x σ = some t → x ∈ S)
    (hleaf : ∀ c2 : Ctx, (∀ s ∈ B, s ∉ S → c2.lookupVar s = (v s : ℂ)) →
      ∀ x t, List.lookup x σ = some t → SExpr.evalF de F c2 t = (w x : ℂ))
    (P : SProp') (hok : okP de S B σ P = true) (c1 c2 : Ctx) (hag : Ag S c1 c2)
    (h2 : ∀ s ∈ B, s ∉ S → c2.lookupVar s = (v s : ℂ))
    (h1 : ∀ s ∈ S, c1.lookupVar s = (w s : ℂ))
    (h : SProp'.holds de F c2 (sbP σ P)) : SProp'.holds de F c1 P := by
  let Inv : Ctx → Ctx → Prop := fun d1 d2 => Ag S d1 d2 ∧
    (∀ s ∈ B, s ∉ S → d2.lookupVar s = (v s : ℂ)) ∧ (∀ s ∈ S, d1.lookupVar s = (w s : ℂ))
  refine (holds_sbP de S B σ F Inv hS (fun _ _ hi => hi.1) ?_ ?_ P hok c1 c2
    ⟨hag, h2, h1⟩).mp h
  · intro d1 d2 hi x t hx
    rw [hleaf d2 hi.2.1 x t hx, hi.2.2 x (hkeys x t hx)]
  · intro d1 d2 hi j hj z
    refine ⟨hi.1.withVar j z, fun s hs hsS => ?_, fun s hs => ?_⟩
    · have hne : j ≠ s := fun e => hj (e ▸ hs)
      rw [lookupVar_withVar, ite_eq_right hne]; exact hi.2.1 s hs hsS
    · have hne : j ≠ s := fun e => hj (e ▸ hSB s hs)
      rw [lookupVar_withVar, ite_eq_right hne]; exact hi.2.2 s hs

/-- `transport` whose leaf values may also read the caller's arrays: every context the
substitution visits keeps the caller's arrays -/
theorem transportA (de : DefEnv) (S B : List String) (σ : List (String × SExpr)) (F : Nat)
    (v w : String → Nat) (hS : envOK de S = true) (hSB : ∀ s ∈ S, s ∈ B)
    (hkeys : ∀ x t, List.lookup x σ = some t → x ∈ S)
    (P : SProp') (hok : okP de S B σ P = true) (c1 c2 : Ctx)
    (hleaf : ∀ d : Ctx, d.arrs = c2.arrs → (∀ s ∈ B, s ∉ S → d.lookupVar s = (v s : ℂ)) →
      ∀ x t, List.lookup x σ = some t → SExpr.evalF de F d t = (w x : ℂ))
    (hag : Ag S c1 c2)
    (h2 : ∀ s ∈ B, s ∉ S → c2.lookupVar s = (v s : ℂ))
    (h1 : ∀ s ∈ S, c1.lookupVar s = (w s : ℂ))
    (h : SProp'.holds de F c2 (sbP σ P)) : SProp'.holds de F c1 P := by
  let Inv : Ctx → Ctx → Prop := fun d1 d2 => Ag S d1 d2 ∧
    (∀ s ∈ B, s ∉ S → d2.lookupVar s = (v s : ℂ)) ∧ (∀ s ∈ S, d1.lookupVar s = (w s : ℂ)) ∧
    d2.arrs = c2.arrs
  refine (holds_sbP de S B σ F Inv hS (fun _ _ hi => hi.1) ?_ ?_ P hok c1 c2
    ⟨hag, h2, h1, rfl⟩).mp h
  · intro d1 d2 hi x t hx
    rw [hleaf d2 hi.2.2.2 hi.2.1 x t hx, hi.2.2.1 x (hkeys x t hx)]
  · intro d1 d2 hi j hj z
    refine ⟨hi.1.withVar j z, fun s hs hsS => ?_, fun s hs => ?_, hi.2.2.2⟩
    · have hne : j ≠ s := fun e => hj (e ▸ hs)
      rw [lookupVar_withVar, ite_eq_right hne]; exact hi.2.1 s hs hsS
    · have hne : j ≠ s := fun e => hj (e ▸ hSB s hs)
      rw [lookupVar_withVar, ite_eq_right hne]; exact hi.2.2.1 s hs

end FormalRV.Audit.Gidney2025.OnePrimeFramed.Subst
